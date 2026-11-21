# General-curve producers (untrusted)

Moved to `main` on 2026-11-15 (lead) from the scratch of the G1–G3 spikes:
- `maxcert.py`: `spike/general-curves`, G1;
- `emit.py`, `places.py`: ADR 0025's `~/scratch/adr25`;
- `rr.py`, `curves.py`, `test_rr.py` (was `run_all.py`): the G3 prototype `~/scratch/g3proto`;
- `prod.py`, `test_bezout_pair.py`: ADR 0029's `~/scratch/adr29`;
- `prod32.py`, `test_prod32.py`: ADR 0032's `~/scratch/adr32/prod` (2026-11-16).
- `prodP.py`, `PHelpers.lean`: ADR 0045's stage P (the automatic producer for `wⁿ = T`, its Lean-side
  helpers), from `~/scratch/adr45/stageP` (2026-11-21); `prodP.py --selftest` runs in `fullsuite.sh`.
- `zcert.py`: ADR 0033's `ZCert` producer (`~/scratch/adr33/py`), used by `prodP.py` (2026-11-21).
- `prod5b.py`, `rt_front.py`, `rt_roots.py`, `P5bHelpers.lean`: ADR 0043's GI5b root-term producer on
  top of stage P (lead, 2026-11-21; from `~/scratch/gi5b-producer`): Rubi's log terms turned into root
  terms by Galois averaging (PARI/GP's `gp` does the number-field arithmetic), mapped onto stage P's
  curve and basis, and run through `routeExpr6` in Lean; `prod5b.py --selftest` (not yet in
  `fullsuite.sh`). `prodP.produce` gained optional `extra_primes`, `g_vec`, `inf_pad` for it (defaults
  unchanged; `prodP.py --selftest` passes).

The only changes are import paths (now this directory), `prod.py`'s `meta.json` (written to the
current directory), and usage lines. The modules import each other from this directory. Run them
from the repo root with `~/venvs/risch/bin/python -I scripts/gc/<file>`.

Self-tests and the rule for running them: `README.md`, "Untrusted producers: notes".
