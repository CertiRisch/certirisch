# ADR 0055 v3: the reach runner, recorded (checklist item 9's numbers)

The lead (2026-11-24): "Commit the v3 measurement runner changes from ~/scratch/wt-tb, or record
precisely what they were, so the reach numbers are reproducible." They are recorded here, not
committed to code. The worktree's `Scripts/SpecCorpus.lean` diff also carries the R-T scoping
prototypes (`decideR`, `buildR`, `proto`, marked "never committed" in the file). Only `tbdraftIO`
and the representative `repR` are v3's measurement code.

## What the run used

- **Worktree:** `~/scratch/wt-tb`, detached at `bff968770cae7461c59cf5fa3027761cd9ea1460`
  (`origin/main` then), `.lake/packages` the shared checkout's.
- **`Risch/TBDraft.lean`** (untracked there): byte-identical to `../Draft.lean` (sha256
  `25272dc5…2507`, both files).
- **`Scripts/SpecCorpus.lean`:** `bff96877`'s file plus `SpecCorpus.patch` (sha256 `7845a3d3…c017`).
  The patch adds `import Risch.TBDraft`, the scoping prototypes, the `tbdraft` mode and `tbdraftIO`.
  `tbdraftIO` runs `buildCT (cfFQ repR k (nEL e₀)) e₀` once, re-checks with `repOfC`, and prints
  `sfIn`, `sfB` on the trace, `fuelOf`, the status, `n`, the ledger's size, the exp steps, the
  nonzero shifts, the witness count and `ledgerFreeB`. `repR` is the compiled `Quot.unquot`
  representative (H4: outside `Risch/`).
- **Build:** `lake build speccorpus` (16 GB scope, nice 19, exit 0). The binary's sha256 is
  `f63406f9…137e`.
- **Runner:** `p2s.py` (sha256 `1cd00f65…5c47`). It hard-codes `ROOT = ~/scratch/wt-tb` and writes
  `~/scratch/tb-scope/rt/p_<mode>_<tag>.jsonl`. It runs `speccorpus ENTRYFILE ID tbdraft` per entry
  under `scripts/proclimit.py`'s limits (RSS 6,144 MB, the given seconds), with `take=False` on the
  gate lock (correctness mode, rule 12).
- **Sample:** `sample200_seed55.json` (sha256 `614f1207…467d`): `random.seed(55);
  random.sample(entries, 200)` over the 1,929 R2 producer-failure entries with an expression.
- **Output:** `p_tbdraft_s200v3.jsonl` (sha256 `de7b34f5…499c`). `../reach_v3.py` reads it, with
  v2's `p_tbdraft_s200.jsonl` and `p_tbdraft_slow10.jsonl` (in `~/scratch/tb-scope/rt/`) for the
  comparison.

## To reproduce

```
git worktree add --detach ~/scratch/wt-tb-repro bff968770cae7461c59cf5fa3027761cd9ea1460
cd ~/scratch/wt-tb-repro && ln -s /home/claude/risch/.lake/packages .lake/packages
cp <this dir>/../Draft.lean Risch/TBDraft.lean
git apply <this dir>/SpecCorpus.patch
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue \
  nice -n 19 lake build speccorpus
# p2s.py with ROOT changed to the new worktree:
nice -n 19 python3 p2s.py 360 8 tbdraft <this dir>/sample200_seed55.json s200v3
python3 ../reach_v3.py
```

Expected: `[('abs', 145), ('timeout', 37), ('gen', 18)]`. The timeouts depend on the machine's
load: 360 s per entry, 8 in parallel, nice 19.
