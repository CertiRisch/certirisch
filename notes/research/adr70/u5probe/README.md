# ADR 0070 U5: the runE probe (2026-12-17)

Evidence for ADR 0070 §8.2 ("The probe"): the parametric run `runE (towerBuilderFQ k) repCanon true` measured on 32
textbook-style parametric integrands, under a 16 GB cap and 120 s each.

- `U5Probe.lean`: the probe (untrusted measurement code). It was built as a separate executable through
  `lakefile.patch`, which is **not applied** to the repository's `lakefile.toml` (a pinned file); to re-run, apply
  the patch in a scratch worktree.
- `u5_probe.py`: the driver (time and memory limits, one entry per process).
- `entries.json`: the 32 inputs; `results.json`: the run of 2026-12-17 (all 32 decided by `viaP`: 27 `integral`, 5
  `notElementary`; wall time 0.12–0.53 s, median 0.13 s).

Not built and not run by any check; kept so the §8.2 numbers can be reproduced.
