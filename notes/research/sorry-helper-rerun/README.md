# `sorry_helper` re-runs (2026-11-25)

The re-runs that `notes/known-debt.md` entry 24 ("`sorry_helper` kept the proofs of helpers proved in
term mode or by equations") reports, with the fixed harness.

- `adr*.out`: `scripts/mutate_common.py`'s output for each spec, with `exit N` appended.
  `batch1.sh` is the command for ADRs 0011A, 0038F, 0047 and 0057. ADR 0044 used the same command
  with `--root` set to a detached worktree at its recorded root `ee6d52bc`. ADR 0055 v5 used
  `mutants_{s0,s1,s2,s3,ed}.json --root <wt-adr53 at 26ee56c3> --timeout 3000 --memory-max 12288 --strict-listings`.
- `cmp.py OLD NEW`: compares two outputs verdict by verdict (and the summary and exit code).
- `scan_all.py` / `scan2.out`: the old function's cut against the new one's for every helper of
  every spec found (942 single-file specs, 7 list-draft specs); a MISFIRE is an old cut outside
  the helper.
