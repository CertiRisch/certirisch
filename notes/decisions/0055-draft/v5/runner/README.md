# ADR 0055 v5: the reach runner, recorded (checklist item 9)

As `../../v4/runner/README.md`, with v5's draft. The worktree is `~/scratch/wt-tb`, detached at
`bff968770cae7461c59cf5fa3027761cd9ea1460`. Its `Risch/TBDraft.lean` is byte-identical to
`../Draft.lean` (`SHA256SUMS`). `SpecCorpus.patch` is byte-identical to v4's final patch
(`passesC` called once). The runner `p2s.py` and the sample are v3's (`../../v3/runner/`, same
checksums). `speccorpus` was rebuilt with v5's draft (16 GB scope, nice 19, exit 0).

- `p_tbdraft_s200v5.jsonl`: the 200-entry run (360 s per entry, 8 in parallel).
- `p_tbsfin_s200v5.jsonl`: `sfIn` on all 200 entries (`tbsfin` mode, 60 s per entry).
- `slow1v5.json` → `p_tbdraft_slow1v5.jsonl`: the one entry v4 built and this run timed out,
  re-run at 900 s.
- `reach_v5.py` reads these (in `~/scratch/tb-scope/rt/`) and v4's outputs (`../../v4/runner/`).

A first launch passed the sample as a relative path; the binary, run from the worktree, could not
open it, and every entry failed in 0.2 s ("no such file or directory"). Its output was overwritten by
the run above, which passes the absolute path (as v4's).
