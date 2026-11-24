# ADR 0055 v4: the reach runner, recorded (checklist item 9)

As `../../v3/runner/README.md`, with v4's files. The worktree is `~/scratch/wt-tb`, detached at
`bff968770cae7461c59cf5fa3027761cd9ea1460`. Its `Risch/TBDraft.lean` is byte-identical to
`../Draft.lean` (`SHA256SUMS`). The runner `p2s.py` and the sample are v3's (`../../v3/runner/`,
same checksums).

- `SpecCorpus.patch` is the final runner. `tbdraftIO` computes `passesC` once (`let pc`); the
  `tbsfin` mode prints `sfIn` and `fuelOf` alone.
- The 200-entry run (`p_tbdraft_s200v4.jsonl`) used the same patch, except that `passesC` was called
  twice (`(passesC cf e).1` and `(passesC cf e).2`), each a second full pass 1. The 8 re-run entries
  (`slow8v4.json` → `p_tbdraft_slow8v4.jsonl`, 900 s) used the final patch.
- `p_tbsfin_s200v4.jsonl` is `sfIn` on all 200 entries (`tbsfin` mode, 60 s per entry).
- `reach_v4.py` reads the three outputs (in `~/scratch/tb-scope/rt/`) and v3's
  `p_tbdraft_s200v3.jsonl`.
