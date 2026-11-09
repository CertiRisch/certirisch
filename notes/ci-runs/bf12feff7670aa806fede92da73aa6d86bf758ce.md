# Local CI runs of bf12feff7670aa806fede92da73aa6d86bf758ce

Written by `scripts/ci_local.sh`.

## Run 2026-11-09T00:54:11Z: FAILED

- Commit: `bf12feff7670aa806fede92da73aa6d86bf758ce` (Merge o2-hensel: complete rational root finding (ADR 0007 option 2, signed off 2026-11-08): fastRati)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `56f59b8113a281caa89bdfefb43b699d0c4540a6` (a commit with this tree has the same sources)
- Started 2026-11-09T00:54:11Z, wall time 0h10m46s (646 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: no: outside the container, mean 1.2 / max 2.0 busy cores of 32 (>= 2 cores in 1 of 21 samples), up to 4 active lean/lake processes, up to 7 GB used; min MemAvailable 115 GB. Container peak memory 14.2 GB
- Full log: `/home/claude/scratch/ci-local/runs/bf12feff7670-20261109T005410Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/bf12feff7670-20261109T005410Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/bf12feff7670-20261109T005410Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) |
|---|------|--------|------|----------|
| 1 | actions/checkout@v4 | passed | 0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 628.4 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.1 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 |
| 6 | Axiom audit | passed | 0 | 2.2 |
| 7 | Lemma map (every `proved` row names audited declarations) | FAILED | 1 | 14.4 |
| 8 | Failure-site check self-test (scripts/check_failure_sites.py) | skipped |  | 0.0 |
| 9 | Report extraction self-test (scripts/extract_subagent_report.py) | skipped |  | 0.0 |
| 10 | Array-based elimination timing (P10a.1; closure-based control must time out) | skipped |  | 0.0 |
| 11 | Harness self-test (process-group cleanup) | skipped |  | 0.0 |
| 12 | Array timing self-test (a memory kill of the closure control must fail) | skipped |  | 0.0 |
| 13 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | skipped |  | 0.0 |
| 14 | Test runner self-test (scripts/run_tests.py, which runs the next step) | skipped |  | 0.0 |
| 15 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | skipped |  | 0.0 |
| 16 | Test files | skipped |  | 0.0 |
| 17 | Set.Iic mutation check (ElementaryTower indexing) | skipped |  | 0.0 |
| 18 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | skipped |  | 0.0 |
| 19 | Kernel examples (local only; 600 s, 20 GB cap) | skipped |  | 0.0 |
