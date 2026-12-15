# The 1,517 `expArgHasLog` entries against ADR 0063's run-dependent scope (2026-12-14)

**Question (the lead, 2026-12-14).** How many of the 1,517 `sfIn` entries that `expArgHasLog`
excludes from `S2bInR` (ADR 0051, "What each narrowing excludes") now fall inside `S2bInW` or
`S2bInW₂` (ADR 0063), the scope of the headline `integrateE_completeOn`? Shapes: 1,507 Rubi `u^m`
written `exp(m·log u)` with `m` a parameter, plus constructed inputs.

**Answer.** Every entry passes at least one of the run's two scope checks (none fails both). 1,443
are answered by `runE`; 73 pass the scope checks but `runE` did not finish within its time limit;
1 (`exp(½·log x)`, constructed) is refused by the builder and is outside.

| group | entries | of which |
|---|---|---|
| **in scope, answered** | **1,443** | `S2bInW`: 19 (`noLedgerB` true); `S2bInW₂`: 1,424 (`noLedgerB` false, `noWitB` true) |
| **in scope, `runE` timed out** | **73** | all `S2bInW₂` by the run checks; by FQ level and limit below |
| **outside** | **1** | `C-exp_half_logx` = `exp(½·log x)`: `noLedgerB` true, `runE` refused `builder.rootOverLog` |

"In scope" means: the run checks pass, and so the entry is in `S2bInW` (empty pass-1 ledger) or in
`S2bInW₂`, given the class conditions the run does not decide, `InTransClass`, and for `S2bInW₂`
also `LedgerIndep` (part of `InTransClassI`). Both are hypotheses on the actual parameter values
(ADR 0063 S3-D1, S4-D5; ADR 0051's update of 2026-12-14). An answered entry also shows the builder
built its tower, so it was not refused `rootOverLog`. For the 73 timed-out entries that is not
known.

## Method

- Code: main `2ef96c94`, compiled. A scratch executable (`~/scratch/wt-explog-run`,
  `Scripts/ExplogCount.lean`, not committed) parses one entry, prints `sfIn`, `expArgHasLog`,
  `noLedgerB` and `noWitB` (each with `repCanon`, timed), then the kind of
  `runE (towerBuilderFQ k) repCanon true e`.
- Entries: the 1,517 of ADR 0051's count (`~/scratch/explog-count/entries.txt`, from
  `~/scratch/xc-probe/explog1517.json`): 1,496 Rubi, 19 constructed (`C-`), 2 hand-written (`H-`).
- Driver: `~/scratch/explog-count/drive.py`, one process per entry, 2 at a time, through
  `scripts/heavy_run.sh --light`, each under `scripts/capped.sh 8192` and `timeout`. Limit 300 s per
  entry; from entry 743 on, 30 s for `FQ ≥ 10` (the lead, 2026-12-14: `runE` cut to 30 s there,
  the scope checks kept for every entry). Wall time about 1 h 25 min + 1 h 10 min.
- The 9 `FQ 13` and `FQ 15` entries whose scope checks did not finish within 30 s were re-run for
  the scope checks only (`scope_only.py`, limit 900 s, then 1,800 s for R-3.2.3-116: the process
  is stopped once `noWitB` prints, so `runE` had no more than its 30 s).
- Controls (rule 9): the four entries of ADR 0051's probe table matched it; a malformed entry line
  gives `parseError` with exit 3. `noLedgerB` takes both values here (true on 20, false on 1,497).
  `noWitB` was true on all 1,517, and this count has **no negative control for it**: no input in
  `Test/` or in ADR 0063 makes it false (ADR 0063 reports no corpus entry with a witness
  generator). What it means rests on `noWitB_spec` (ADR 0063 S4-S7, proved), not on this count.
- Results: `2026-12-explog-scope-count.tsv` beside this note (one row per entry: id, `FQ k`, the
  two checks, `runE`'s kind, seconds, exit code, limit).

## In scope, answered (1,443)

| scope | answers |
|---|---|
| `S2bInW` (19) | `viaP integral` 15, `viaP notElementary` 4 |
| `S2bInW₂` (1,424) | `abs integral` 463, `abs notElementary` 765, `gen integral` 94, `gen notElementary` 99, `rel integral` 2, `rel notElementary` 1 |

574 `integral`, 869 `notElementary`. The 19 in `S2bInW` are 4 Rubi entries (R-2.1-111, R-2.3-342,
R-2.3-1017, R-3.5-497), 13 constructed and the 2 hand-written ones; among them `x^{c₀}`,
`exp(2·log x)` and `x^{c₀}·x^{2c₀}`. The 1,492 other Rubi entries have a non-empty pass-1 ledger,
(the probed ones hold `log c` from `log(c·xⁿ)`, ADR 0051's probe table), which is why
`LedgerIndep` matters for them.

**Change since ADR 0051's sample (2026-12-07).** The constructed `eZ`, `eS` and `e₄`, refused
`notFree` then, are answered now (`rel integral`, `rel notElementary`, `rel integral`). The cause was not
traced here.

**The slow inputs of ADR 0051's performance table** ("Known performance item: `FQ` arithmetic"),
re-timed here (compiled, wall time of the whole process):

| input | then | now |
|---|---|---|
| R-3.5-28 (`FQ 4`) | `integrateE` about 233 s | 0.4 s, `abs integral` |
| R-3.1.5-69 (`FQ 5`) | `integrateE` about 437 s | 1.3 s, `abs notElementary` |
| R-3.3-1191 (`FQ 11`) | over 300 s | 4.8 s, `gen notElementary` |
| R-3.2.3-108 (`FQ 15`) | over 300 s, in the builder | `runE` over 30 s; scope checks 210 s (`S2bInW₂`) |

R-3.5-28 and R-3.1.5-69, the two inputs ADR 0051 notes as outside `S2bInR`, are inside `S2bInW₂`
and answered.

## In scope, `runE` timed out (73)

| `FQ k` | limit | timed out | of entries at this `k` |
|---|---|---|---|
| 5 | 300 s | 6 | 451 |
| 6 | 300 s | 1 | 78 |
| 7 | 300 s | 6 | 290 |
| 8 | 300 s | 8 | 105 |
| 9 | 300 s | 19 | 206 |
| 10 | 300 s | 1 | 42 |
| 10 | 30 s | 21 | (same 42) |
| 11 | 30 s | 2 | 36 |
| 13 | 30 s | 5 | 5 |
| 15 | 30 s | 4 | 4 |

By section: R-3.2.3 27, R-3.2.1 18, R-3.2.2 14, R-3.3 6, R-3.4 3, R-3.5 3, R-3.1.4 2.

All 73 have `noLedgerB` false and `noWitB` true, so they are `S2bInW₂` by the run checks; whether
`runE` would answer them, and whether the builder accepts their tower, is not measured.
For the 9 `FQ 13`/`15` entries the scope checks themselves needed more than 30 s; they were re-run
alone (`noLedgerB` 71–335 s, `noWitB` 135–560 s). R-3.2.3-116 needed a second re-run (1,800 s
limit): in the first, processes of earlier entries were not stopped with their driver and kept
running beside it, so its `noWitB` did not finish within 900 s.

**Cost.** This is the `FQ` arithmetic cost already recorded in ADR 0051, "Known performance item:
`FQ` arithmetic" (2026-12-08), and its re-profile ("FQ performance: the re-profile after (A),
(A′)", 2026-12-10), which deferred fix (D), a cheaper multivariate `SP.gcd`, until many-parameter
inputs become the benchmark. It is not a new debt. Here the time grows with the number of
parameters: mean wall time per entry 0.1–0.9 s for `FQ 0`–`4`, 6–31 s for `FQ 5`–`9`, and every
`FQ 13`/`15` entry over 30 s. The scope checks are cheap below `FQ 13` (at most 6.6 s for
`noLedgerB`, 14.4 s for `noWitB`), but at `FQ 13`/`15` `noWitB` took 135–160 s at `FQ 15` and
480–560 s at `FQ 13` (R-3.2.3-116 alone, nothing beside it: 557 s).

## Outside (1)

`C-exp_half_logx`, `exp(½·log x)` = `√x`: `noLedgerB` true, but `runE` is refused
`builder.rootOverLog` (`√x` is algebraic over `ℚ(x, log x)`), so `InTransClass` fails. The run
checks pass here and the entry is still outside: the checks alone do not establish membership.
Known debt 48 records that no front end hands this shape to the algebraic side.

No entry fails both run checks.
