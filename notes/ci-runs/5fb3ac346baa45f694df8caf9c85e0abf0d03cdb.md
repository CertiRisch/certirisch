# Local CI runs of 5fb3ac346baa45f694df8caf9c85e0abf0d03cdb

Written by `scripts/ci_local.sh`.

## Run 2026-11-07T00:26:32Z: passed

- Commit: `5fb3ac346baa45f694df8caf9c85e0abf0d03cdb` (Merge valuation-citation: Cor. 4.4.2 page in Valuation.lean docstrings)
- Started 2026-11-07T00:26:32Z, wall time 0h53m01s (3181 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold)
- Busy: yes: other sessions had lean/lake processes in 106 of 106 samples (max 10 procs, max 16 GB RSS); max 1-min load 5.08 on 32 cores; min MemAvailable 107 GB
- Full log: `/home/claude/scratch/ci-local/runs/5fb3ac346baa-20261107T002632Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/5fb3ac346baa-20261107T002632Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/5fb3ac346baa-20261107T002632Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) |
|---|------|--------|------|----------|
| 1 | actions/checkout@v4 | passed | 0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 599.5 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.1 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 |
| 6 | Axiom audit | passed | 0 | 2.1 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 17.9 |
| 8 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 32.6 |
| 9 | Harness self-test (process-group cleanup) | passed | 0 | 1.2 |
| 10 | Test files | passed | 0 | 2387.4 |
| 11 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 6.0 |
| 12 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 48.8 |
| 13 | Kernel examples (local only; 600 s, 20 GB cap) | passed | 0 | 84.0 |
