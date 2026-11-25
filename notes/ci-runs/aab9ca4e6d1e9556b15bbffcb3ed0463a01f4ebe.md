# Local CI runs of aab9ca4e6d1e9556b15bbffcb3ed0463a01f4ebe

Written by `scripts/ci_local.sh`.

## Run 2026-11-25T00:50:57Z: passed

- Commit: `aab9ca4e6d1e9556b15bbffcb3ed0463a01f4ebe` (Merge k0-prep: K0 control scripts under the rule-18 memory cap; T1's data-driven watch list (gate re)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `9df4d16482e051dabf4144386cee2e27b29043d7` (a commit with this tree has the same sources)
- Started 2026-11-25T00:50:57Z, wall time 0h31m36s (1896 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 2.7 / max 5.9 busy cores of 32 (>= 2 cores in 57 of 63 samples), up to 14 active lean/lake processes, up to 13 GB used; min MemAvailable 96 GB. Container peak memory 30.3 GB
- routecheck: skipped (no relevant change) (paths checked against first parent ae8ce7e90575: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/)
- mutation harness self-test: scope fast (no harness change; paths checked against first parent ae8ce7e90575: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py); step log: 'test_mutate_common: scope fast (skips s3 t1 t2 t3 t4 t5 t6 t7 t8 t9); no harness change; paths checked against first parent ae8ce7e90575: scripts/mutate_common.py scripts/test_mutate_common.py scripts/proclimit.py', 0 t1 line(s) passing
- Lean lanes (Test files, kernel examples): run (changed since first parent ae8ce7e90575: 1 Lean input(s), e.g. .github/workflows/ci.yml); 3 row(s):  3 passed;
- statement checks: auto (each statement script against first parent ae8ce7e90575 (9 file(s) changed)); 11 run, 47 skipped (no relevant change); skipped: test_adr7_statements.py, test_adr6_statements.py, test_adr17_statements.py, test_g0k_statements.py, test_adr14_statements.py, test_adr8_statements.py, test_adr20_statements.py, test_adr20m2_statements.py, test_adr21_statements.py, test_adr22_statements.py, test_adr23_statements.py, test_adr24_statements.py, test_adr25_statements.py, test_adr27_statements.py, test_adr28_statements.py, test_adr29_statements.py, test_adr30_statements.py, test_adr28R_statements.py, test_adr31_statements.py, test_adr31R_statements.py, test_adr32_statements.py, test_adr33_statements.py, test_adr26_statements.py, test_adr35_statements.py, test_adr37_statements.py, test_adr36_statements.py, test_adr38_statements.py, test_adr39_statements.py, test_adr40_statements.py, test_adr41_statements.py, test_adr42_statements.py, test_adr11A_statements.py, test_adr43_statements.py, test_adr45_statements.py, test_adr44_statements.py, test_adr28F_statements.py, test_adr19F_statements.py, test_adr46_statements.py, test_adr48_statements.py, test_adr49_statements.py, test_adr47_statements.py, test_adr50_statements.py, test_adr52_statements.py, test_adr54_statements.py, test_adr56_statements.py, test_adr57_statements.py, test_adr53_statements.py
- Full log: `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) | Lane | Start (s) | End (s) |
|---|------|--------|------|----------|------|-----------|---------|
| H1 | Host self-test: scripts/test_preflight.sh | passed | 0 | 33.3 | host | | |
| H2 | Host self-test: scripts/test_docs_only.sh | passed | 0 | 1.1 | host | | |
| H3 | Host self-test: scripts/ci_local/test_run_steps.py | passed | 0 | 5.5 | host | | |
| 1 | actions/checkout@v4 | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 712.8 | S1-build | 1.8 | 714.6 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 | S1 | 0.0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.3 | S1 | 0.0 | 0.3 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 | S1 | 0.3 | 0.3 |
| 6 | Axiom audit | passed | 0 | 8.4 | L4 | 714.8 | 723.1 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 55.6 | L4 | 723.4 | 778.9 |
| 8 | Trust-base self-tests (the statement controls and the kill-guard hook, 4 at a time) | passed | 0 | 256.3 | L2 | 714.8 | 971.1 |
| 9 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.4 | S1 | 0.3 | 0.8 |
| 10 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 | S1 | 0.8 | 1.8 |
| 11 | Mutation harness self-test (scripts/mutate_common.py) | passed | 0 | 145.6 | L4 | 778.9 | 924.5 |
| 12 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 33.2 | S3 | 1667.0 | 1700.2 |
| 13 | Harness self-test (process-group cleanup) | passed | 0 | 4.6 | S3 | 1700.2 | 1704.8 |
| 14 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 4.0 | S3 | 1704.8 | 1708.8 |
| 15 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 | S1 | 1.8 | 1.8 |
| 16 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 55.0 | S3 | 1708.8 | 1763.8 |
| 17 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 58.2 | S3 | 1763.8 | 1822.0 |
| 18 | Test files (parallel phase) | passed | 0 | 952.2 | L1 | 714.8 | 1667.0 |
| 19 | Test files (timed phase) | passed | 0 | 72.0 | S3 | 1822.0 | 1894.0 |
| 20 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 12.3 | L4 | 924.5 | 936.9 |
| 21 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 80.1 | L4 | 936.9 | 1017.0 |
| 22 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 854.8 | L3 | 714.8 | 1569.6 |
| 23 | routecheck (compiled routed check, ADR 0017; local only) | skipped (no relevant change; paths checked against first parent ae8ce7e90575: Risch/Route/ Risch/Build/ Risch/Sqrt/ Scripts/RouteCheck.lean Scripts/RouteCheck/) |  | 0.0 | L5 | 1667.0 | 1667.0 |

Stages (scripts/ci_local/run_steps.py): S1 checkout, source-only checks, build; S2 lanes L1-L5 concurrently (L5 after L1); S3 the timing-sensitive steps alone.
Host self-test logs: `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/host_selftests/`.

### Trust-base self-tests (each script's output)

| Script | Status | Exit | Time (s) | Last line of output | Log |
|---|---|---|---|---|---|
| test_adr7_statements.py | skipped (no relevant change; none of its 243 inputs changed; Lean files Test/Adr7Statements.lean, Test/Kernel/QLogSemantic.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr7_statements.py.log` |
| test_adr6_statements.py | skipped (no relevant change; none of its 239 inputs changed; Lean files Test/Adr6Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr6_statements.py.log` |
| test_adr17_statements.py | skipped (no relevant change; none of its 338 inputs changed; Lean files Test/Adr17Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr17_statements.py.log` |
| test_g0k_statements.py | skipped (no relevant change; none of its 248 inputs changed; Lean files Test/G0KSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_g0k_statements.py.log` |
| test_adr14_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr14Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr14_statements.py.log` |
| test_adr8_statements.py | skipped (no relevant change; none of its 237 inputs changed; Lean files Test/Adr8Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr8_statements.py.log` |
| test_adr20_statements.py | skipped (no relevant change; none of its 272 inputs changed; Lean files Test/Adr20Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr20_statements.py.log` |
| test_adr20m2_statements.py | skipped (no relevant change; none of its 328 inputs changed; Lean files Test/Adr20M2Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr20m2_statements.py.log` |
| test_adr21_statements.py | skipped (no relevant change; none of its 276 inputs changed; Lean files Test/Adr21Statements.lean, Test/BQSignedOff.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr21_statements.py.log` |
| test_adr22_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr22Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr22_statements.py.log` |
| test_adr23_statements.py | skipped (no relevant change; none of its 307 inputs changed; Lean files Test/Adr23Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr23_statements.py.log` |
| test_adr24_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr24Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr24_statements.py.log` |
| test_adr25_statements.py | skipped (no relevant change; none of its 282 inputs changed; Lean files Test/Adr25Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr25_statements.py.log` |
| test_adr27_statements.py | skipped (no relevant change; none of its 427 inputs changed; Lean files Test/Adr27Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr27_statements.py.log` |
| test_adr28_statements.py | skipped (no relevant change; none of its 307 inputs changed; Lean files Test/Adr28Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr28_statements.py.log` |
| test_adr29_statements.py | skipped (no relevant change; none of its 282 inputs changed; Lean files Test/Adr29Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr29_statements.py.log` |
| test_adr30_statements.py | skipped (no relevant change; none of its 357 inputs changed; Lean files Test/Adr30Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr30_statements.py.log` |
| test_adr28R_statements.py | skipped (no relevant change; none of its 338 inputs changed; Lean files Test/Adr28RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr28R_statements.py.log` |
| test_adr31_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr31Statements.lean, Test/G0FControls.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr31_statements.py.log` |
| test_adr31R_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr31RStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr31R_statements.py.log` |
| test_adr32_statements.py | skipped (no relevant change; none of its 330 inputs changed; Lean files Test/Adr32Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr32_statements.py.log` |
| test_adr33_statements.py | skipped (no relevant change; none of its 291 inputs changed; Lean files Test/Adr33Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr33_statements.py.log` |
| test_adr26_statements.py | skipped (no relevant change; none of its 345 inputs changed; Lean files Test/Adr26Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr26_statements.py.log` |
| test_adr35_statements.py | skipped (no relevant change; none of its 547 inputs changed; Lean files Test/Adr35Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr35_statements.py.log` |
| test_adr37_statements.py | skipped (no relevant change; none of its 242 inputs changed; Lean files Test/Adr37Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr37_statements.py.log` |
| test_const_frontend.py | passed | 0 | 0.1 | all passed | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_const_frontend.py.log` |
| test_adr36_statements.py | skipped (no relevant change; none of its 260 inputs changed; Lean files Test/Adr36Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr36_statements.py.log` |
| test_adr38_statements.py | skipped (no relevant change; none of its 608 inputs changed; Lean files Test/Adr38Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr38_statements.py.log` |
| test_adr39_statements.py | skipped (no relevant change; none of its 315 inputs changed; Lean files Test/Adr39Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr39_statements.py.log` |
| test_adr40_statements.py | skipped (no relevant change; none of its 388 inputs changed; Lean files Test/Adr40.lean, Test/Adr40Statements.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr40_statements.py.log` |
| test_adr41_statements.py | skipped (no relevant change; none of its 390 inputs changed; Lean files Test/Adr41.lean, Test/Adr41Statements.lean, Test/RouteNorm02.lean, Test/RouteNorm03.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr41_statements.py.log` |
| test_adr42_statements.py | skipped (no relevant change; none of its 347 inputs changed; Lean files Test/Adr42.lean, Test/Adr42Statements.lean, Test/Kernel/Adr42Atan.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr42_statements.py.log` |
| test_adr11A_statements.py | skipped (no relevant change; none of its 439 inputs changed; Lean files Test/Adr11AStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr11A_statements.py.log` |
| test_adr43_statements.py | skipped (no relevant change; none of its 1075 inputs changed; Lean files Test/Adr43Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr43_statements.py.log` |
| test_adr45_statements.py | skipped (no relevant change; none of its 1075 inputs changed; Lean files Test/Adr45Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr45_statements.py.log` |
| test_adr44_statements.py | skipped (no relevant change; none of its 1075 inputs changed; Lean files Test/Adr44Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr44_statements.py.log` |
| test_adr28F_statements.py | skipped (no relevant change; none of its 290 inputs changed; Lean files Test/Adr28FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr28F_statements.py.log` |
| test_adr19F_statements.py | skipped (no relevant change; none of its 245 inputs changed; Lean files Test/Adr19FStatements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr19F_statements.py.log` |
| test_adr46_statements.py | skipped (no relevant change; none of its 504 inputs changed; Lean files Test/Adr46.lean, Test/Adr46Path.lean, Test/Adr46Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr46_statements.py.log` |
| test_adr48_statements.py | skipped (no relevant change; none of its 504 inputs changed; Lean files Test/Adr46Path.lean, Test/Adr48.lean, Test/Adr48Statements.lean, Test/Kernel/Adr46Hyp.lean, Test/Kernel/Adr46HypB.lean, Test/Kernel/Adr46HypK.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr48_statements.py.log` |
| test_adr49_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr49.lean, Test/Adr49Statements.lean, Test/Kernel/Adr49Atan.lean, Test/Kernel/Adr49K1.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr49_statements.py.log` |
| test_adr47_statements.py | skipped (no relevant change; none of its 219 inputs changed; Lean files Test/Adr47Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr47_statements.py.log` |
| test_adr50_statements.py | skipped (no relevant change; none of its 349 inputs changed; Lean files Test/Adr50.lean, Test/Adr50Statements.lean, Test/Kernel/Adr50LogAtan.lean, Test/Kernel/Adr50Roots.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr50_statements.py.log` |
| test_adr52_statements.py | skipped (no relevant change; none of its 260 inputs changed; Lean files Test/Adr52Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr52_statements.py.log` |
| test_adr54_statements.py | skipped (no relevant change; none of its 859 inputs changed; Lean files Test/Adr54Cex.lean, Test/Adr54Dex.lean, Test/Adr54Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr54_statements.py.log` |
| test_adr56_statements.py | skipped (no relevant change; none of its 573 inputs changed; Lean files Test/Adr56Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr56_statements.py.log` |
| test_adr57_statements.py | skipped (no relevant change; none of its 590 inputs changed; Lean files Test/Adr57Statements.lean, Test/K0AmendB.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr57_statements.py.log` |
| test_k0_compat.py | passed | 0 | 36.4 | all controls behave | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_k0_compat.py.log` |
| test_k0_iface.py | passed | 0 | 254.8 | all controls behave (20 controls, 4 at a time) | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_k0_iface.py.log` |
| test_k0_wrappers.py | passed | 0 | 169.7 | all controls behave | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_k0_wrappers.py.log` |
| test_t1_watch.py | passed | 0 | 0.1 | test_t1_watch: all cases ok | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_t1_watch.py.log` |
| check_no_implemented_by.py | passed | 0 | 6.5 | no implemented_by/extern in Risch/ | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/check_no_implemented_by.py.log` |
| test_no_implemented_by_lean.py | passed | 0 | 29.7 | test_no_implemented_by_lean: all cases ok | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_no_implemented_by_lean.py.log` |
| check_no_implemented_by_lean.py | passed | 0 | 4.9 | checked 49315 declarations in 1068 Risch modules: no implemented_by/extern | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/check_no_implemented_by_lean.py.log` |
| test_adr53_statements.py | skipped (no relevant change; none of its 420 inputs changed; Lean files Test/Adr53Statements.lean) |  | 0.0 |  | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_adr53_statements.py.log` |
| test_no_pattern_kill.py | passed | 0 | 2.8 | test_no_pattern_kill: 83 of 83 cases ok | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_no_pattern_kill.py.log` |
| test_install_user_hook.py | passed | 0 | 0.8 | install_user_hook self-test passed (positive: install, keep, idempotent, the copy blocks; 6 negative --check controls) | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_install_user_hook.py.log` |
| test_lemma_map_merge.sh | passed | 0 | 0.3 | test_lemma_map_merge: all cases ok | `/home/claude/scratch/ci-local/runs/aab9ca4e6d1e-20261125T005017Z/out/selftests/test_lemma_map_merge.sh.log` |

### Test headroom (files over 50% of their run_tests.py limit, and files that did not pass)

<!-- headroom: ok -->
| File | Status | Time (s) | Limit (s) | Ratio |
|---|---|---|---|---|
| `Test/RouteRunSlow.lean` | ok | 184.6 | 300 | 0.615 |
