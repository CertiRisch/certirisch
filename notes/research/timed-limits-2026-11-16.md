# Timed test limits: the CPU-time measurement and the decision (2026-11-16)

**Decision (lead, 2026-11-16):** no CPU-time budgets. In `scripts/run_tests.py`'s TIMED table:
`Test/M2ISplit368.lean` 300 → 450 s, `Test/M2ISplit364.lean` 300 → 420 s, `Test/P10cAccept.lean`
None → 300 s (the lead's 5-minute bound written in the file, now enforced); every other limit kept.
`cpu_secs` stays in the test log as a diagnostic (step 1, merged `e59b79c`).

**Why:** on this machine CPU time tracks wall time, alone and under memory contention, so a CPU
budget would not make the limits more robust to load. The two `M2ISplit` files had the only thin
margins (1.41× and 1.47× of the highest wall time seen) and the only recorded timeouts.

## Data

21 local gate runs with `cpu_secs` (2026-11-15 15:00 to 2026-11-16 15:00; 10 quiet, 11 busy by
each record's own `Busy:` flag; mean busy cores outside the container 1.6–7.3, max 24.1). Every
timed file ran in each, every run `ok`. Per file (min / median / max, quiet vs busy, statuses, peak
memory): `timed-limits-2026-11-16.json` beside this note. Seconds:

| file | limit before | wall min / median / max | CPU quiet | CPU busy | busy max vs quiet max | limit now |
|---|---|---|---|---|---|---|
| M2ISplit368 | 300 | 198.6 / 203.0 / 212.2 | 198.6–208.2 | 199.7–212.3 | +2% | **450** |
| M2ISplit364 | 300 | 191.3 / 195.1 / 204.5 | 191.4–199.0 | 191.4–204.5 | +3% | **420** |
| Kernel/ExitExamples | 600 | 138.4 / 160.6 / 194.6 | 103.3–124.6 | 103.1–150.4 | +21% | 600 |
| Kernel/QLogSemantic | 300 | 107.8 / 121.1 / 154.3 | 82.5–96.7 | 81.7–119.5 | +24% | 300 |
| RouteRunSlow | 300 | 100.5 / 102.5 / 107.1 | 100.6–104.7 | 101.3–107.2 | +2% | 300 |
| LogPartFast | 400 | 88.9 / 90.8 / 94.6 | 89.3–91.1 | 89.0–94.7 | +4% | 400 |
| FastResultant | 120 | 29.4 / 29.9 / 31.1 | 29.5–30.4 | 29.7–31.3 | +3% | 120 |
| HermiteGcdU | 120 | 10.4 / 10.7 / 11.1 | 10.5–10.8 | 10.4–11.2 | +4% | 120 |
| CorpusCertificates | 300 (task 11) | 11.3 / 12.0 / 12.7 | 11.8–12.8 | 12.2–13.3 | +4% | 300 |
| ManyLogsCertificates | 300 (task 11) | 5.1 / 5.4 / 5.9 | 5.3–5.7 | 5.3–6.1 | +7% | 300 |
| P10cAccept | none | 7.7 / 8.0 / 8.4 | 7.8–8.1 | 7.8–8.4 | +4% | **300** |
| ArrayTiming | none (`array_timing.py`) | 2.8 / 3.0 / 3.2 | 2.9–3.3 | 2.9–3.3 | +0% | none |

- **Timed phase (run alone):** CPU/wall 1.00–1.07; load moves either by at most 7%.
- **Kernel files (lane L3, beside the parallel phase):** CPU/wall 0.74–0.79; under load CPU rose as
  much as wall (fastest to slowest run: CPU +46%, wall +41%).
- **Parallel-phase budget files** (for comparison): CPU/wall 0.72–0.84; quiet to busy maxima, wall
  about +30% and CPU about +33% (e.g. UnknownIffExample wall 140.8 → 183.0, CPU 108.5 → 143.9).
- **Timeouts in all 126 run directories:** only M2ISplit368 and M2ISplit364, killed at 300.1 s in
  gates `1b3c0ef` and `689cd0a` (2026-11-13, busy, then in the parallel phase; before `cpu_secs`).

Scripts (copies beside this note, run from `~/scratch/p3/`): `timed-limits-2026-11-16-analysis.py` (per file, quiet and busy, from each run's
`out/run_tests.tsv` and `kernel_examples.tsv` and the record's `Busy:` line) and
`timed-limits-2026-11-16-analysis2.py` (non-ok rows in every run directory; the budget files).
