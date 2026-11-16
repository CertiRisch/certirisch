# General-curve producers (untrusted)

Moved to `main` on 2026-11-15 (lead) from the scratch of the G1–G3 spikes:
- `maxcert.py`: `spike/general-curves`, G1;
- `emit.py`, `places.py`: ADR 0025's `~/scratch/adr25`;
- `rr.py`, `curves.py`, `test_rr.py` (was `run_all.py`): the G3 prototype `~/scratch/g3proto`;
- `prod.py`, `test_bezout_pair.py`: ADR 0029's `~/scratch/adr29`;
- `prod32.py`, `test_prod32.py`: ADR 0032's `~/scratch/adr32/prod` (2026-11-16).

The only changes are import paths (now this directory), `prod.py`'s `meta.json` (written to the
current directory), and usage lines. The modules import each other from this directory. Run them
from the repo root with `~/venvs/risch/bin/python -I scripts/gc/<file>`.

Self-tests and the rule for running them: `README.md`, "Untrusted producers: notes".
