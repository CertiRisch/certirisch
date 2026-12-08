# ADR 0051 route A, benchmark (b): the scratch Lake package (the lead's Q2)

Re-run (the repository's `lakefile.toml` stays unchanged):

1. Copy a checkout of the commit under test into a scratch directory, e.g.
   `git archive <commit> | tar -x -C ~/scratch/benchpkg`; symlink `.lake/packages` to the shared
   checkout's, and copy a built `.lake/build`.
2. Copy `CanonBench.lean` to `Scripts/CanonBench.lean` there and append to that copy's
   `lakefile.toml`:

   ```toml
   [[lean_exe]]
   name = "canonbench"
   root = "Scripts.CanonBench"
   ```
3. `lake build canonbench` (a heavy job: `scripts/heavy_run.sh`), then, as a timing measurement,
   `flock ~/scratch/ci-local/lock timeout 1800 .lake/build/bin/canonbench SEED`.

Build pitfall (2026-12-08): three `.olean`s copied from another worktree
(`Risch/TB/{PtEnum,GoodPoint2,DecEntryGood}`) carried no package name, so the C of their importers
called `initialize_Risch_TB_…` instead of `initialize_risch_Risch_TB_…` and the link failed. Deleting
those modules' outputs (and `GoodPoint3`'s) in the copy and rebuilding fixed it.

Outputs: `bench1.out`, `bench2.out`, `bench3.out` (seeds 1–3).
