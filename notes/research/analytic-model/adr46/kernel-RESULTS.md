# A7-D3 kernel measurements (2026-11-20; worktree ~/scratch/wt-a7 at origin/main b05626d3)

Each probe runs `decide +kernel` on a Bool constructor test on the smallest trig-corpus entry of
its family. Every run had its own `flock ~/scratch/ci-local/lock timeout 400 python3 measure.py
<file> <cap MB> <wall s>`. `measure.py` stops the process tree (its own PIDs) above the cap. Peak
memory is GNU time's `%M` (`TIME` lines) where the run finished, otherwise the tree's sampled RSS.
The budget is `Test/Kernel/`'s: 120 s and 12 GB (A5a-S3).

| family | entry | route (`routeExpr3`) | entry point, input computed (`toXY`/`normXY`) | entry point, literal input |
|---|---|---|---|---|
| Hyp | E4_7_7_Trig_functions_m_657 | 99.98 s, 18,981,656 KB | > 12 GB at 51.8 s | **19.88 s, 7,444,128 KB: fits** |
| HypB | E4_6_7_..._csc..._m_59 | 105.34 s, 19,322,016 KB | > 12 GB at 58.3 s | **19.97 s, 7,573,580 KB: fits** |
| HypK | E4_5_7_..._sec..._m_458 | 115.16 s, 21,931,788 KB | > 12 GB at 53.3 s | **28.77 s, 8,990,136 KB: fits** |
| G0 | E4_7_7_Trig_functions_m_1336 | > 300 s (exit 124 at the outer 400 s); > 12 GB at 110.2 s | > 12 GB at 137.2 s | > 12 GB at 31.6 s: **does not fit** |

Input stages, on the Hyp entry (kernel, uncapped within 12 GB):
- `toTrig`: 14.19 s, 6,229,600 KB;
- `toXY`: 48.87 s, 8,130,596 KB;
- `normXY`: 49.62 s, 8,693,364 KB.

The baseline is about 4.5 GB, the imports alone (guard-only runs: 2.9–3.6 s, 4.51 GB).

Checks before each kernel run (no lock, `nice 19`):
- every family test passes under `#guard`;
- each route test is false on the other families' entries (`N*.lean`);
- a certificate moved by 1 makes the entry test false (`EC*.lean`; rule 12);
- the literal input equals the router's computed one (`#guard` in `ELN*.lean`, the recorded stand-in for the dispatch).

Run files:
- `measure-run1.out`: first route run. Its tree walk was faulty, so its RSS is invalid; times kept.
- `measure-run2.out`: route runs, 12,000 MB cap.
- `measure.out`: route runs, 40,000 MB cap.
- `measure-entry.out`, `measure-stage.out`.
- `EL*.lean` / `ELN*.lean`: the literal-input probes; `lit.py`, `litg0.py` generate them.

**Outcome (the lead's A7-D3 rule, 2026-11-20):**
- **Hyp, HypB, HypK:** the path test kernel-checks the family's entry point on the literal stored
  input. The router's dispatch, and the agreement of the literal input with `normXY (toXY e)`, are
  pinned by `#guard` as a recorded stand-in.
- **G0:** the stand-in for the whole path. The route's answer is pinned by the corpus `#guard`,
  and the germ statement is applied with `hr` as a hypothesis. It is recorded with these
  measurements.
