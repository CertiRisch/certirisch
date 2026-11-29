# Local CI runs of f62cdadfca68e2fb48df57228d00e2a5e557ebed

Written by `scripts/ci_local.sh`.

## Run 2026-11-29T13:38:59Z: passed

- Commit: `f62cdadfca68e2fb48df57228d00e2a5e557ebed` (Merge debt21-g5-s8: debt 21's G5 half (S5–S8): the 57 G5 wrap targets are wrappers of Risch.G5.K a)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `92e8abdfdbc5dabb2971547b0880352d6e8f5dbd` (a commit with this tree has the same sources)
- Started 2026-11-29T13:38:59Z, wall time 0h41m24s (2484 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: no: outside the container, mean 0.1 / max 0.3 busy cores of 32 (>= 2 cores in 0 of 82 samples), up to 5 active lean/lake processes, up to 12 GB used; min MemAvailable 96 GB. Container peak memory 35.2 GB
- Load wait (gate_merge.sh, before the gate): waited 60 s (busy cores at start 0.2, at the start of the gate 0.2; threshold 4 over 60 s)
- Host clone's Lean packages: symlinked from /home/claude/risch/.lake/packages (lake-manifest.json byte-identical)
- routecheck: skipped (no relevant change) (paths checked against first parent 9acdf840b47e: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent 9acdf840b47e: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent 9acdf840b47e: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent 9acdf840b47e: 61 Lean input(s), e.g. .github/workflows/ci.yml); 3 row(s):  3 passed;
- statement checks: auto (each statement script against first parent 9acdf840b47e (65 file(s) changed)); 22 run, 42 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr20m2_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr28F_statements.py, test_adr19F_statements.py, test_adr46_statements.py, test_adr48_statements.py, test_adr49_statements.py, test_adr47_statements.py, test_adr50_statements.py, test_adr52_statements.py, test_adr57k03_statements.py, test_adr58as1_statements.py, test_adr53_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 35.3 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.3 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| H4 | Host self-test: scripts/ci_local/test_host_packages.sh | passed | 0 | 0.1 | host | | |
| H5 | Host self-test: scripts/test_lean_caps.py | passed | 0 | 7.2 | host | | |
| H6 | Host self-test: scripts/test_t1_interleave.sh | passed | 0 | 2.0 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 859.5 | S1-build | 1.9 | 861.4 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.3 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.4 |
| 6 | Axiom audit | passed | 0 | 6.5 | L4 | 861.5 | 868.1 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 43.2 | L4 | 868.2 | 911.4 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 1194.4 | L2 | 861.5 | 2056.0 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.4 | S1 | 0.4 | 0.8 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.8 | 1.8 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 180.7 | L4 | 911.4 | 1092.1 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.0 | S3 | 2260.1 | 2293.1 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.5 | S3 | 2293.1 | 2297.6 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.8 | S3 | 2297.6 | 2301.4 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.8 | 1.9 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 55.8 | S3 | 2301.4 | 2357.2 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.3 | S3 | 2357.2 | 2415.5 |
| 18 | Test files (parallel phase) | passed | 0 | 1398.5 | L1 | 861.5 | 2260.1 |
| 19 | Test files (timed phase) | passed | 0 | 66.5 | S3 | 2415.5 | 2481.9 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 15.8 | L4 | 1092.1 | 1107.9 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 132.1 | L4 | 1107.9 | 1240.1 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 1167.4 | L3 | 861.5 | 2028.9 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 9acdf840b47e: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 2260.1 | 2260.1 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 243 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 239 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 338 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 248 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 237 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 272 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | skipped (no relevant change; none of its 328 inputs changed; Lean files Test/Adr20M2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 276 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 307 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 335 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 427 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 307 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 335 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 357 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 338 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 382 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 337 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 345 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 598 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 242 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 260 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | passed | 0 | 430.1 | Adr38Statements negative control passed (2 positive, 57 negative controls) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 341 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 388 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 390 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 347 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 439 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 72.9 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 49.4 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 54.5 | Adr44Statements negative control passed (2 positive, 23 negative controls; 25 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 290 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 245 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | skipped (no relevant change; none of its 504 inputs changed; Lean files Test/Adr46.lean, Test/Adr46Path.lean, Test/Adr46Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | skipped (no relevant change; none of its 504 inputs changed; Lean files Test/Adr46Path.lean, Test/Adr48.lean, Test/Adr48Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr49.lean, Test/Adr49Statements.lean, Test/Kernel/Adr49Atan.lean, Test/Kernel/Adr49K1.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | skipped (no relevant change; none of its 219 inputs changed; Lean files Test/Adr47Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | skipped (no relevant change; none of its 350 inputs changed; Lean files Test/Adr50.lean, Test/Adr50Statements.lean, Test/Kernel/Adr50LogAtan.lean, Test/Kernel/Adr50Roots.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | skipped (no relevant change; none of its 260 inputs changed; Lean files Test/Adr52Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | passed | 0 | 501.1 | Adr54Statements negative control passed (2 positive, 78 negative controls; 80 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr54_statements.py.log` |
| test_adr55_statements.py | passed | 0 | 365.0 | Adr55Statements negative control passed (2 positive controls; 49 perturbed copies rejected by Lean; 7 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete onl | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr55_statements.py.log` |
| test_adr56_statements.py | passed | 0 | 68.6 | Adr56Statements negative control passed (2 positive, 15 negative controls; 17 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | passed | 0 | 44.9 | Adr57Statements negative control passed (2 positive, 9 negative controls) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr57_statements.py.log` |
| test_adr57k03_statements.py | skipped (no relevant change; none of its 639 inputs changed; Lean files Test/Adr57K03Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr57k03_statements.py.log` |
| test_adr57k03_scans.py | passed | 0 | 643.1 | Adr57K03 scans negative control passed (4 positive, 15 negative controls) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr57k03_scans.py.log` |
| test_adr58as1_statements.py | skipped (no relevant change; none of its 393 inputs changed; Lean files Test/Adr58AS1Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr58as1_statements.py.log` |
| test_k0_compat.py | passed | 0 | 36.1 | all controls behave | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 386.5 | all controls behave (20 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 737.2 | all controls behave | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_k0_wrappers.py.log` |
| test_k0g5_wrappers.py | passed | 0 | 247.4 | all controls behave | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_k0g5_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.1 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_t1_watch.py.log` |
| check_no_implemented_by.py | passed | 0 | 5.6 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 28.1 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 5.8 | checked 54117 declarations in 1216 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | skipped (no relevant change; none of its 421 inputs changed; Lean files Test/Adr53Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 3.0 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.8 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_lemma_map_merge.sh.log` |
| test_heavy_run.sh | passed | 0 | 0.6 | test_heavy_run: all 13 cases ok | `/home/claude/scratch/ci-local/runs/f62cdadfca68-20261129T133807Z/out/selftests/test_heavy_run.sh.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| `Test/Adr39M5b.lean` | ok | 239.7 | 300 | 0.799 |
| `Test/Adr39M1.lean` | ok | 212.3 | 300 | 0.708 |
| `Test/Adr44TwoLog.lean` | ok | 211.2 | 300 | 0.704 |
| `Test/Adr39M5c.lean` | ok | 209.8 | 300 | 0.699 |
| `Test/Kernel/Adr50Roots.lean` | ok | 208.0 | 300 | 0.693 |
| `Test/Adr44Forge.lean` | ok | 197.9 | 300 | 0.660 |
| `Test/Adr53Tan.lean` | ok | 194.2 | 300 | 0.647 |
| `Test/Adr39M2.lean` | ok | 190.7 | 300 | 0.636 |
| `Test/Adr38Tests.lean` | ok | 188.2 | 300 | 0.627 |
| `Test/Adr39M5d.lean` | ok | 174.3 | 300 | 0.581 |
| `Test/Adr38HGenus.lean` | ok | 171.3 | 300 | 0.571 |
| `Test/Route2SqSlow04.lean` | ok | 237.9 | 420 | 0.566 |
| `Test/Adr44.lean` | ok | 225.2 | 400 | 0.563 |
| `Test/Adr38CTests.lean` | ok | 166.4 | 300 | 0.555 |
| `Test/RouteRunSlow.lean` | ok | 232.9 | 420 | 0.555 |
| `Test/Route2SqSlow01.lean` | ok | 231.7 | 420 | 0.552 |
| `Test/Route2SqSlow02.lean` | ok | 227.0 | 420 | 0.540 |
| `Test/Route2SqSlow03.lean` | ok | 224.8 | 420 | 0.535 |
| `Test/Adr57K03HiddenMaps.lean` | ok | 159.7 | 300 | 0.532 |
| `Test/Adr39M5a.lean` | ok | 158.9 | 300 | 0.530 |
| `Test/Adr38FTests.lean` | ok | 158.5 | 300 | 0.528 |
| `Test/M2IChecks.lean` | ok | 219.4 | 420 | 0.522 |
| `Test/Adr38HGenus6.lean` | ok | 156.4 | 300 | 0.521 |
| `Test/Adr38HGenus6b.lean` | ok | 155.7 | 300 | 0.519 |
| `Test/LogPartFast.lean` | ok | 204.9 | 400 | 0.512 |
| `Test/Adr45Checks.lean` | ok | 360.8 | 720 | 0.501 |
