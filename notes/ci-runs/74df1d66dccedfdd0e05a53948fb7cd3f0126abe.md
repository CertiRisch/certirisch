# Local CI runs of 74df1d66dccedfdd0e05a53948fb7cd3f0126abe

Written by `scripts/ci_local.sh`.

## Run 2026-11-10T19:45:32Z: passed

- Commit: `74df1d66dccedfdd0e05a53948fb7cd3f0126abe` (Merge rubi-zero-noresult: corpus runners treat Rubi's 0 antiderivative as no result (test; no commit)
- Image: `9be3692f65e4` (scripts/ci_local/Containerfile; base and elan pinned there)
- Tree: `5d3f752e5bcfca25f63a13ff4324b769ee77d0a5` (a commit with this tree has the same sources)
- Started 2026-11-10T19:45:32Z, wall time 0h15m46s (946 s, container only)
- Container: 90g memory (no swap), 16 CPUs; download caches: none (cold); out of memory: no
- Busy: yes: outside the container, mean 9.7 / max 14.3 busy cores of 32 (>= 2 cores in 31 of 31 samples), up to 10 active lean/lake processes, up to 12 GB used; min MemAvailable 102 GB. Container peak memory 21.7 GB
- Full log: `/home/claude/scratch/ci-local/runs/74df1d66dcce-20261110T194531Z/out/full.log`; step logs `/home/claude/scratch/ci-local/runs/74df1d66dcce-20261110T194531Z/out/steps/`; host samples `/home/claude/scratch/ci-local/runs/74df1d66dcce-20261110T194531Z/out/host.tsv`

| # | Step | Status | Exit | Time (s) |
|---|------|--------|------|----------|
| 1 | actions/checkout@v4 | passed | 0 | 0.0 |
| 2 | Build with Mathlib cache | passed | 0 | 304.3 |
| 3 | Reject sorry and admit | passed | 0 | 0.0 |
| 4 | Every Risch/*.lean imported from Risch.lean | passed | 0 | 0.2 |
| 5 | Axiom audit self-test | passed | 0 | 0.0 |
| 6 | Axiom audit | passed | 0 | 2.6 |
| 7 | Lemma map (every `proved` row names audited declarations) | passed | 0 | 20.3 |
| 8 | Failure-site check self-test (scripts/check_failure_sites.py) | passed | 0 | 0.3 |
| 9 | Report extraction self-test (scripts/extract_subagent_report.py) | passed | 0 | 1.0 |
| 10 | Array-based elimination timing (P10a.1; closure-based control must time out) | passed | 0 | 32.8 |
| 11 | Harness self-test (process-group cleanup) | passed | 0 | 1.2 |
| 12 | Array timing self-test (a memory kill of the closure control must fail) | passed | 0 | 3.5 |
| 13 | Full-suite runner self-test (scripts/fullsuite.sh pass/fail logic) | passed | 0 | 0.0 |
| 14 | Test runner self-test (scripts/run_tests.py, which runs the next step) | passed | 0 | 32.6 |
| 15 | Gate lock self-test (load-sensitive scripts wait for a running local gate) | passed | 0 | 22.4 |
| 16 | Test files | passed | 0 | 344.9 |
| 17 | Set.Iic mutation check (ElementaryTower indexing) | passed | 0 | 6.0 |
| 18 | Checker mutation check (every conjunct of checkDerivK/checkRootK is needed) | passed | 0 | 50.1 |
| 19 | Kernel examples (local only; every Test/Kernel/*.lean, one at a time, with run_tests.py's limits) | passed | 0 | 123.1 |
