# Local CI runs of c4deeb3da7bf5d161ce17e83875101cdad5dddde

Written by `scripts/ci_local.sh`.

## Run 2026-11-21T13:14:11Z: passed

- Commit: `c4deeb3da7bf5d161ce17e83875101cdad5dddde` (Merge adr48-a5b-build: ADR 0048 A5b-b (the trig route's integral answers pulled back along t = tan(q)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `45cf035d324cb58c2988aa1f5884547698772c1f` (a commit with this tree has the same sources)
- Started 2026-11-21T13:14:11Z, wall time 0h34m09s (2049 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 3.4 / max 27.2 busy cores of 32 (>= 2 cores in 12 of 57 samples), up to 12 active lean/lake processes, up to 122 GB used; min MemAvailable 1 GB. Container peak memory 23.7 GB
- routecheck: skipped (no relevant change) (paths checked against first parent 25522a9a1f58: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent 25522a9a1f58: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent 25522a9a1f58: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent 25522a9a1f58: 9 Lean input(s), e.g. .github/workflows/ci.yml); 3 row(s):  3 passed;
- statement checks: auto (each statement script against first parent 25522a9a1f58 (14 file(s) changed)); 9 run, 33 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr38_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr28F_statements.py, test_adr19F_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 1.9 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.0 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 982.0 | S1-build | 1.7 | 983.7 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.3 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 8.6 | L4 | 983.9 | 992.5 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 49.5 | L4 | 992.6 | 1042.2 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 261.9 | L2 | 983.9 | 1245.8 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 | S1 | 0.3 | 0.6 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.1 | S1 | 0.6 | 1.7 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 110.0 | L4 | 1042.2 | 1152.2 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.5 | S3 | 1819.2 | 1852.7 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 1852.7 | 1857.3 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.2 | S3 | 1857.3 | 1861.5 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.7 | 1.7 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 56.9 | S3 | 1861.5 | 1918.4 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.5 | S3 | 1918.4 | 1976.9 |
| 18 | Test files (parallel phase) | passed | 0 | 835.3 | L1 | 983.9 | 1819.2 |
| 19 | Test files (timed phase) | passed | 0 | 70.4 | S3 | 1976.9 | 2047.2 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 11.1 | L4 | 1152.2 | 1163.2 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 81.0 | L4 | 1163.2 | 1244.2 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 574.7 | L3 | 983.9 | 1558.6 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent 25522a9a1f58: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1819.2 | 1819.2 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 242 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 238 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 337 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 247 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 236 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 271 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr20_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 275 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 306 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 281 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 426 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 306 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 281 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 356 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 337 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 348 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 328 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 290 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 344 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 545 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 241 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 259 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | skipped (no relevant change; none of its 605 inputs changed; Lean files Test/Adr38Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 314 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 387 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 389 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 346 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 438 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | passed | 0 | 84.9 | Adr43Statements negative control passed (2 positive, 17 negative controls) | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | passed | 0 | 61.0 | Adr45Statements negative control passed (2 positive, 11 negative controls) | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | passed | 0 | 60.3 | Adr44Statements negative control passed (2 positive, 21 negative controls; 23 compiles, 2 at a time) | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 289 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 244 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | passed | 0 | 196.2 | Adr46Statements negative control passed (3 positive, 25 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | passed | 0 | 200.4 | Adr48Statements negative control passed (3 positive, 23 negative controls; path-test statement check passed, 4 negative controls) | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_adr48_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.5 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.8 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.2 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/c4deeb3da7bf-20261121T131401Z/out/selftests/test_lemma_map_merge.sh.log` |
