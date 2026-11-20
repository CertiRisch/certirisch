# ADR 0028, amendment R: routing G0X into the user-facing run

- **Status:** **signed off (lead, 2026-11-15) as draft v2**, after the independent review
  (`notes/reviews/2026-11-15-adr28R.md`) and the lead's resolution. Build: stages R1–R2 (§5).
- **Branch:** `adr28-routing` (`~/scratch/wt-adr28r`), with `main` merged (review N-1). Lean draft:
  `~/scratch/adr28r/Draft.lean` (Appendix A), tests `~/scratch/adr28r/Tests.lean` (Appendix B).
  **Compiled in a worktree at `origin/main` `3ff55f7`** (`lake build` green), which contains ADR
  0028's build (`d46507b`).
- **Ids:** `RR1`–`RR14` (review N-2: distinct from ADR 0028's review controls R1–R3).

## Summary

- **Decision:** a new run `routeExpr4` calls ADR 0024's `routeExpr3` first and acts **only where
  `routeExpr3` has no verdict**. There it runs ADR 0028's `runG0X` on the same `e`, and returns
  its answer unless `runG0X` refuses. `routeExpr3`, its definitions and its signed-off statements
  are unchanged, as ADR 0024 kept `routeExpr2`; `routeTrig3` is unchanged too (review N-4: G0X's
  exponentials are `e^{qx}` with `q ∈ ℚ`, and trig inputs become `e^{ix}`, so no trig input
  reaches it).
- **Definitions for sign-off:** RR1 `Routed4`, RR2 `routeExpr4`, RR3 `Routed4.Holds` (the meaning:
  `routeExpr3`'s on `base`, ADR 0028's X9 on `g0x`), RR4 `Routed4.verdict`.
- **Statements** (standard axioms):
  - proved in the draft: RR5 conservativity; RR6 no answer lost and no flip (same producers); RR7
    the refusal fall-back; RR8 provenance (rule 9c); RR9 soundness; v2 (review L-1): RR10
    `routeExpr4_integral`, RR11 `verdict4_false_holds`, RR12 `routed4_no_flip` (W8b–W8d's forms,
    any two producer pairs, with a model `hmod`);
  - stated, proved at stage R1 (review L-3): RR13 `toG0X_toXY` (on a G0X input `toXY` and `toXYk`
    are `none`) and its corollary RR14 `routeExpr4_producers` (on a G0X input `routeExpr4` does
    not depend on the producers).
- **Reach (checklist item 9, through Lean):** `routeExpr4` answers **all 16** G0X entries (10
  `integral`, 6 `notElementary`, each as ADR 0028's table and Rubi's kind); on each, `routeExpr3`
  has no verdict and its answer is a report. It changes nothing else: ADR 0028's X5 run shows
  `runG0X` refuses the other 244 entries, so RR7 applies. Measured with empty producers; exact for
  any producers because on G0X inputs the producers are never consulted (RR14).
- **RR12's model hypothesis on the 16:** ADR 0030's follow-up F5 ("once `runG0X` lands, its no-flip
  is S2 plus its soundness") discharges it.
- **Cost:** stage R1 (definitions verbatim, statements, RR13/RR14's proofs, the statement check with
  its pins, `Test/` file) and stage R2 (routed runners and `routecheck` on `routeExpr4`, results,
  README, build log); caps 1 + 1 days, 260–500 Lean lines + Python 100–200.

## 1. Context and decision

ADR 0028 built `runG0X` standalone (the lead's answer 2: routing "in a later amendment once ADR
0024 has landed"). The 16 G0X corpus entries are reports through every routed entry point today
(`integrateExpr` `expRoot`; the router `report rootOverLog`).

- **A new run, not an edit of `routeExpr3`:** `routeExpr3` and its statements W6–W10 are signed
  off and checked verbatim by `Test/Adr24Statements.lean`; changing them reopens ADR 0024. A
  wrapper keeps them and states its own conservativity (RR5, RR6), ADR 0024's pattern for
  `routeExpr2`.
- **The trigger, "no verdict"** (review L-4, option (b), kept): `runG0X` refuses everything
  outside its class (X-S8: never inside it), so asking it wherever `routeExpr3` has no verdict
  loses no verdict and needs no report-kind bookkeeping. **Which no-verdict answers it may
  replace is recorded, not assumed:** `Routed3.verdict = none` also covers `unknown` with cited
  questions, `invalidTower`, the `undefined` report and `failed`; every measured `g0x` answer
  (the 16 corpus entries, the review's 28 probes) replaces a `report rootOverLog`. A guard family
  checks it (Appendix B, `replacesReport`), the failure-site table has the row, and stage R2's
  runner stops if a `g0x` answer replaces anything but a report (stop trigger).
- **Producers:** `routeExpr4` takes `routeExpr3`'s producers and adds none; `runG0X` is computed
  from `e` alone (rule 9c); on G0X inputs the producers are never consulted (RR13, RR14), so no
  producer can steer which inputs reach `runG0X` (review question 3).

## 2. Definitions and statements (Lean text: Appendix A)

| id | name | content | status |
|---|---|---|---|
| RR1 | `Routed4` | `base (r : Routed3 e)` or `g0x (r : G0XResult e)` | for sign-off |
| RR2 | `routeExpr4` | `routeExpr3` first; only on no verdict, `runG0X e`; a refusal gives `routeExpr3`'s answer back | for sign-off |
| RR3 | `Routed4.Holds` | `routeExpr3`'s meaning (ADR 0024 Q6) on `base`; ADR 0028's X9 on `g0x` | for sign-off |
| RR4 | `Routed4.verdict` | `routeExpr3`'s on `base`; `integral` / `notElementary` / none on `g0x` | for sign-off |
| RR5 | `routeExpr4_base_of_verdict` | conservativity | proved |
| RR6 | `routeExpr4_verdict_of` | no answer lost, no flip (same producers) | proved |
| RR7 | `routeExpr4_base_of_refused` | a `runG0X` refusal gives `routeExpr3`'s answer | proved |
| RR8 | `routeExpr4_g0x` | provenance: `r = runG0X e`, after no verdict, never a refusal | proved |
| RR9 | `routeExpr4_sound` | every answer holds (RR3) under E2E's hypotheses | proved |
| RR10 | `routeExpr4_integral` | a `true` verdict is an elementary integral (W8b's form) | proved (v2) |
| RR11 | `verdict4_false_holds` | a `false` verdict that holds excludes one (W8c's form) | proved (v2) |
| RR12 | `routed4_no_flip` | no `true`/`false` pair from two runs, any producers, with `hmod` (W8d's form) | proved (v2) |
| RR13 | `toG0X_toXY` | on a G0X input, `toXY e = none ∧ toXYk e = none` | stated (v2); proof at R1 |
| RR14 | `routeExpr4_producers` | on a G0X input, `routeExpr4` does not depend on the producers | stated (v2); proof at R1 |

## 3. Pre-sign-off checklist (CLAUDE.md), re-run on draft v2

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `pr`, `pr2` | `routeExpr3` (passed through unchanged) | witnesses (ADR 0014/0017's untrusted producers' offers); never consulted on G0X inputs (RR14) |
| `e` | `routeExpr4`, `routeExpr3`, `runG0X` | problem data |
| the G0X problem `P` | `runG0X` | computed from `e` by `toG0X` (ADR 0028, signed off) |

No problem data is supplied; RR8 states the provenance of every `g0x` answer.

### 2. Degenerate settings (machine-checked in Appendix B)

| setting | outcome | check |
|---|---|---|
| `routeExpr3` has a verdict from `integrateExpr` (`e = x`) | `routeExpr3`'s answer, not `g0x` | `#guard`s; RR5, RR6 |
| `routeExpr3` has a producer-backed verdict through ADR 0024's normalized Hyp route, `notElementary` (`eHn`) and `integral` (`eHi`), where `routeExpr2` has none (review M-1) | `routeExpr4` keeps the verdict **and the route** | the review's 9 `#guard`s; RR5, RR6 |
| `runG0X` refuses: `b` a square (O3, `(x − 2)/√(eˣ + x²)`, elementary) | `routeExpr3`'s answer back, no `notElementary` | `#guard`s; RR7 |
| `runG0X` refuses: `b = 0` (`√(eˣ)`, hyperexponential) | `routeExpr3`'s answer back | `#guard`s; RR7 |
| empty producers | on G0X inputs the same as any producers | RR14; on the normalized-route inputs, a report in both runs (`#guard`) |
| a `g0x` answer replacing a no-verdict answer with content (`unknown` with questions, `invalidTower`, `undefined`) | not met: every measured `g0x` answer replaces a report | `replacesReport` guards; stop trigger at R2 |
| characteristic `p`, zero derivation, constant inputs | inherited: RR9's hypotheses are E2E's | RR9 |

### 3. Honest-input controls

- The `notElementary` exit: R-exp-1226 `(eˣ + 1)/√(x + eˣ)` (elementary) is answered `integral`;
  `e = x` and `eHi` keep `routeExpr3`'s `integral`.
- The fall-back: O3 (elementary, outside G0X by the guard) is not answered by `g0x`.

### 4. No unstated signatures

Every definition has a stated role and every claim a statement (RR5–RR14).

### 5. Path coverage

`routeExpr4` has three exits: `base` after a verdict (RR5; producer-free and producer-backed
inputs), `base` after a refusal (RR7), and `g0x` (RR8, RR9). End-to-end on the target class:
R-exp-1226, R-exp-1248, R-exp-1255 (`n = 3`) flow through `routeExpr3` (a report, no verdict),
`runG0X` (`toG0X`, the chain), to a `g0x` answer (Appendix B).

### 6. Stand-ins

None in the statements. The tests and the reach run use empty producers on G0X inputs, where RR14
makes them exact; the producer-backed guards use ADR 0024's recorded producers (`prHn`, `prHi`).

### 7. Failure-site table

| failure site | what goes wrong | excluded by |
|---|---|---|
| a `routeExpr3` verdict replaced by a G0X answer | an answer lost or flipped | `routeExpr4_base_of_verdict`, `routeExpr4_verdict_of` |
| a `routeExpr3` answer dropped or rewritten on the verdict branch (review M-1: C1–C4) | a producer-backed or normalized-route answer lost | `routeExpr4_base_of_verdict` |
| a `runG0X` refusal surfacing as the run's answer | a report lost | `routeExpr4_base_of_refused`, `routeExpr4_g0x` |
| a G0X answer on a problem not computed from `e` | rule 9c | `routeExpr4_g0x` |
| a producer steering which inputs reach `runG0X` (review L-3) | an answer chosen by a witness | `routeExpr4_producers`, `toG0X_toXY` |
| a no-verdict answer with content (cited questions, `invalidTower`, `undefined`) overwritten (review L-4) | a diagnosis lost | `routeExpr4_g0x` (only where `routeExpr3` has no verdict); Appendix B's report guard family; stop trigger 4; **amended by R2** (§8): `routeExpr4_g0x_trigger`, `routeExpr4_base_of_undefined` |
| a wrong G0X answer reaching the user | unsound | `routeExpr4_sound` |
| two runs of the routed entry points disagreeing | a flip across runs | `routed4_no_flip` |

`python3 scripts/check_failure_sites.py <this file> --section "7. Failure-site table" --draft
~/scratch/adr28r/Draft.lean`: 8 rows ok, "failure-site check passed", exit 0.

### 8. Mutation table (shared harness `scripts/mutate_common.py`, spec `notes/decisions/0028R-mutants.json`)

`python3 scripts/mutate_common.py ~/scratch/adr28r/mutants.json` (exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 never route to G0X: 6 #guard failures, 0 other errors -> caught
M2 runG0X tried before routeExpr3's verdict: 0 #guard failures, 0 other errors -> survives (required by routeExpr4_base_of_verdict, routeExpr4_verdict_of: RR5/RR6: where routeExpr3 has a verdict, the run is routeExpr3's. No input reaches M2: a G0X answer needs toG0X e = some P, which forces toXY e = toXYk e = none (RR13), so routeExpr3 is ADR 0008's report rootOverLog there (review L-3))
M3 a G0X refusal surfaces: 3 #guard failures, 0 other errors -> caught
M4 G0X notElementary read as integral: 2 #guard failures, 0 other errors -> caught
M5 G0X integral dropped: 1 #guard failures, 0 other errors -> caught
M6 G0X runs only where routeExpr3 answers: 6 #guard failures, 0 other errors -> caught
C1 verdict branch keeps only routeExpr2 (drops ADR 0024's normalized answers): 4 #guard failures, 0 other errors -> caught
C2 verdict branch ignores the producers: 4 #guard failures, 0 other errors -> caught
C3 R4 drops routeExpr3's normalized-route verdicts: 2 #guard failures, 0 other errors -> caught
C4 routeExpr3's notElementary answers dropped: 2 #guard failures, 0 other errors -> caught
summary: 9 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors []
```

- **C1–C4** (review M-1) drop or rewrite a `routeExpr3` answer on the verdict branch (or in RR4);
  v1's guards missed all four, the review's 9 guards catch them. Their flipped control: each of
  the 9 guards with its expectation flipped, 9 of 9 fail.
- **M2** (`runG0X` asked before `routeExpr3`'s verdict) is reached by no input: a G0X answer needs
  `toG0X e = some P`, which forces `toXY e = toXYk e = none` (RR13), so `routeExpr3` gives ADR
  0008's report there. Its debt is discharged: with M2 applied and the proofs kept, RR5, RR8 and
  RR9 fail.
- **C5/C6** (review L-2: RR3's `g0x` or `base` meaning replaced by `True`) cannot be reached by a
  `#guard` (a `Prop`). They are **statement-check controls** at stage R1: three `rfl` pins in
  `Test/Adr28RStatements.lean` (`(Routed4.g0x r).Holds C S X = r.Holds S X`,
  `(Routed4.base r).Holds C S X = r.Holds C S X`, `(Routed4.base r).verdict = r.verdict`; the
  review's `Pin.lean`) pass on the draft and fail on C5 and on C6 (checked on draft v2: the pins'
  own lines fail, not only RR9's proof).

### 9. Corpus reach through the Lean entry points

- **Measured in Lean** (`~/scratch/adr28r/reach_r.py`: the draft's `routeExpr4` and `routeExpr3`,
  each entry through the library's sugar, one `lake env lean` file, 118 s). **The script asserts**
  (review N-3): it stops on any flip, any lost or missing table entry, any `routeExpr3` verdict on
  the 16, any `g0x` answer replacing a non-report, any entry outside the table; `--selftest`
  rejects 6 negative controls. Result: 16/16 through `g0x` as ADR 0028's table (10 `integral`, 6
  `notElementary`); `routeExpr3` has no verdict, a report, on all 16.
- **The other 244 corpus entries with an expression:** `runG0X` refuses every one (ADR 0028's X5
  run), so `routeExpr4` is `routeExpr3` there by RR7, whatever `routeExpr3` answers. Stage R2's
  compiled `routecheck` on `routeExpr4` makes this corpus-wide on every CI run.

## 4. Corpus impact (rule 14)

- The 16 G0X entries go from report (`rootOverLog`) to ADR 0028's answers (10 `integral`,
  6 `notElementary`), each of Rubi's kind. No `integral` / `notElementary` flip: RR6, RR12, and the
  reach run.
- Results files to change at stage R2: the routed runners' (`scripts/run_route_corpus.py`,
  `scripts/run_norm_route_corpus.py`) on `routeExpr4`, with `routeExpr3`'s recorded verdicts kept
  beside the new ones and old/new recorded in the build log.

## 5. Stages, caps, stop triggers

| stage | content | lines | cap |
|---|---|---|---|
| R1 | `Risch/Route/Run4.lean` (RR1–RR4 verbatim, RR5–RR14, with RR13/RR14's proofs); `Test/Adr28RStatements.lean` (the statements verbatim, `type_of%`/`#same_binders`, and the three `rfl` pins) with its negative control including C5/C6 (trust base: sign-off); `Test/Route4Checks.lean` (Appendix B) | 260–500 | 1 day |
| R2 | the routed corpus runners and `routecheck` on `routeExpr4` (with `routeExpr3`'s verdicts beside), asserting as `reach_r.py`; results; README (`routeExpr4` the user-facing run; `routeTrig3` unchanged; the 16 answers' non-vacuity waits on ADR 0030 F5); build log | Python 100–200 | 1 day |

**Stop and report:**
1. any statement or definition has to change;
2. a routed verdict of `routeExpr3` differs under `routeExpr4` on the corpus (RR6 says none can);
3. reach on the 16 drops below 16;
4. **a `g0x` answer replaces a `routeExpr3` answer other than a report** (review L-4);
5. RR13 or RR14 does not prove (then the producer-independence claims and M2's `required` reason
   fall back to guards on the review's forgery set, reported first);
6. a stage exceeds its cap.

## 6. The lead's decisions (2026-11-15, on the review's recommendations)

1. **A new run `routeExpr4`**; `routeExpr3` and ADR 0024 untouched.
2. **An amendment of ADR 0028** (this file), with a row in `RESERVED.md` (rule 14b's ledger).
3. **`routecheck` extended to `routeExpr4`** at stage R2.
4. **`routeExpr4` the user-facing default** (README, front ends) after M-1 and L-1, both done in v2.

## Sign-off record (lead, 2026-11-15)

The lead's instructions on the review: resolve M-1, L-1–L-4 and N-1–N-4 as in §7, take §6's
decisions, re-run the checklist, and, if the only statement changes are RR10–RR12 and the lemma
(RR13, with its corollary RR14), record amendment R as signed off, merge it (docs-only, under the
lock) and build it. The checklist was re-run on draft v2 (§3: 26 `#guard`s pass; failure-site check
8 rows, exit 0; mutation table 9 caught, M2 required, 0 unexplained, exit 0; reach 16/16 with the
asserting script); the statement changes are exactly RR10–RR14. Recorded as signed off.

## Build log (stages R1–R2, 2026-11-15; branch `adr28r-build`)

**R1.** `Risch/Route/Run4.lean`: RR1–RR14 verbatim from Appendix A (only the module docstring and
RR13/RR14's docstrings differ, saying they are proved), with the helper namespace `Risch.Route.RR`
for RR13 (kernels of `d/dt` and of coefficientwise `d/dx` on `nf`'s coefficients; the guard rejects
a constant `b`) and RR14 (`routeExpr3_of_none`). Axioms of RR5–RR14: `propext`, `Classical.choice`,
`Quot.sound`. Stop trigger 5 did not fire.
- `Test/Route4Checks.lean` (Appendix B, 26 `#guard`s): passes, 65 s, 3.7 GB peak RSS.
- `Test/Adr28RStatements.lean` (trust base, **awaiting sign-off**): RR5–RR14 verbatim with
  `type_of%` `rfl` and `#same_binders`, and review L-2's three `rfl` pins of RR3/RR4; 2 s.
  Negative control `scripts/test_adr28R_statements.py` (fullsuite step): 3 positive, 16 negative,
  41 s. C5/C6 mutate RR3 in a copy of `Run4.lean` followed by the check's pin section, and count
  only if an error lands **inside the pin section** (the mutation also breaks RR9–RR11's proofs);
  the binder-kind perturbation must fail at `#same_binders`. Control of the control: with the
  `g0x` pin made trivial, C5 is reported as not caught.
- Lemma map: RISCH-181 (drafted as RISCH-177; renumbered at the gate merges, main had taken 177–180).

**R2.** No `routeExpr3` verdicts had been recorded on the exp/log corpus (ADR 0024 ran it only
through `routeTrig3`), so the R4 family computes them:
- `routecheck` (decision 3) gains the **R4 family**: one check per exp/log entry with an expression
  (260), `r4 pr pr2 e` = `routeExpr3`'s verdict and whether it is a report, beside `routeExpr4`'s
  verdict and constructor. 56 entries run with their recorded routed producers (the files of
  `corpus/route2_conservativity.json`, SHA-256 recorded), the rest through the sugar with empty
  producers. Generator: `run_route_corpus.py --write-routecheck` (regenerating without the family
  reproduces the committed modules byte for byte); `routecheck --prefix P` selects a family.
- `scripts/run_route4_corpus.py` records the family's expectations and **stops** on any entry
  outside the 16 where `routeExpr4` differs from `routeExpr3`, any of the 16 not answered through
  `g0x` as ADR 0028's table, a `routeExpr3` verdict on the 16, or a `g0x` answer replacing anything
  but a report (stop triggers 2–4); `--selftest`: 8 negative controls rejected.
- Result (`corpus/ROUTE4_RESULTS.md`): `routeExpr3` answers 171 `integral`, 52 `notElementary`,
  37 reports; `routeExpr4` keeps all 223 verdicts and the 21 reports outside the 16, and answers
  the 16 through `g0x` as the table (10 `integral`, 6 `notElementary`). `routecheck --prefix R4:`
  passes 260/260; `--wrong --prefix R4:` fails 260/260.
- **Time.** The full `routecheck` (633 checks: 369 Sq, 4 R3, 260 R4), 16 jobs, under the gate
  lock: all pass, 1081 s wall (CI records before R2: about 600 s for the step; its limit is
  30 min). One check dominates: `S-issue23948`, 605 s (`routeExpr3`, which `routeExpr4` calls
  again); the other 259 R4 checks sum to 574 s.
- **Slowest-first scheduling** (lead, 2026-11-15; `S-issue23948` kept in the family): each check
  carries its recorded compiled time (`corpus/routecheck_times.json`, from the run above), and
  `routecheck` runs the selection slowest first from a shared queue (`--limit` still applies in data
  order, so CI's `--wrong --limit 16` control is unchanged: 16/16 fail, 26 s). Full check, 16 jobs,
  under the gate lock: 633/633 pass, **749 s** (was 1081 s); the wall time is now `S-issue23948`'s.
- README: `routeExpr4` the user-facing exp/log run (decision 4); `routeTrig3` unchanged; the 16
  answers' non-vacuity waits on ADR 0030 F5. No front end calls `routeExpr3` (the `expcorpus`
  executable feeds the producers only), so the README is the only place to change.

## 7. Review resolutions (draft v1 → v2)

| finding | resolution |
|---|---|
| **M-1** conservativity tested only on `e = x` with empty producers | the review's 9 guards (producer-backed `routeExpr3` verdicts through ADR 0024's normalized Hyp route, both kinds, route kept) in Appendix B; C1–C4 in the spec (all caught); flipped control 9/9 fail |
| **L-1** no W8b–W8d counterparts | RR10–RR12 stated and proved; ADR 0030 F5 named as the follow-up discharging RR12's `hmod` on the 16 |
| **L-2** RR3/RR4's bodies pinned only by RR9's proof | the three `rfl` pins go into `Test/Adr28RStatements.lean` at R1; C5/C6 are its negative controls (checked on v2) |
| **L-3** producer independence argued, not stated | RR13 `toG0X_toXY` and RR14 `routeExpr4_producers` stated (proofs at R1; stop trigger 5); M2's `required` hypothesis now gives the reason |
| **L-4** the trigger may overwrite answers with content | option (b): the trigger kept; the `replacesReport` guard family, the failure-site row, stop trigger 4 |
| **N-1** branch predates ADR 0028's build | `main` merged; Appendix A compiled at `origin/main` `3ff55f7` (header) |
| **N-2** id clash with ADR 0028's R1–R3 | ids `RR1`–`RR14` |
| **N-3** reach scripts compare without asserting | `reach_r.py` asserts, with a self-test (6 negative controls) |
| **N-4** `routeTrig3` not mentioned | §1 and stage R2's README: `routeTrig3` unchanged |
| v1's "13 guards" | v1 had 12 `#guard`s (the review repeated the count); v2 has 26 |

## 8. Amendment R2: the trigger as an allowlist (signed off by the lead, 2026-11-16)

**Why.** RR2's trigger, "`routeExpr3` has no verdict", also covers a checked report of another kind
(`undefined` among them), `unknown` with cited questions, `invalidTower` and `failed`. Only
measurements and a report-level guard (`replacesReport`) kept `runG0X` off them; the failure-site row
above cited `routeExpr4_g0x`, which does not exclude them. ADR 0031 amendment R's review (H-1) found
exactly this in `routeExpr5`: a checked `undefined` report (`√(x−x)`, `√0`) replaced by
`g0f integral`. For consistency the lead narrowed amendment R's trigger too (2026-11-16).

**Probe before the change** (`~/scratch/p3/probe28/Undef28.lean`, on main's `Risch.Route.Run4`): no
input found where `routeExpr4` replaces anything but `report rootOverLog`. `toG0X` refuses
`eI + 1/(x−x)`, `eI · (x−x)^(−1)`, `eN + 1/(x−x)`, `eI + 1/0` (`routeExpr3`: `report rootOverLog`,
the first problem met), and a zero radicand (`a = 0` or `b = 0`). The narrowing is preventive: it
makes the allowlist a definition and a lemma instead of an observation.

**Definitions** (`Risch/Route/Run4.lean`): `g0xTrigger` (`true` exactly on
`.base (.base (.direct (.report _ o _)))` with `o.kind = .rootOverLog`) and **RR2′** `routeExpr4`:
`if g0xTrigger (routeExpr3 pr pr2 e) then (runG0X, its refusal falling back) else .base (routeExpr3 …)`.
RR1, RR3, RR4 unchanged. Helpers `g0xTrigger_iff`, `verdict_of_g0xTrigger` (a trigger implies no
verdict, so RR5/RR6 still hold).

**Statements** (proved; standard axioms; checked verbatim by `Test/Adr28RStatements.lean`, with
`rfl` pins of `g0xTrigger`'s report case and of RR2′'s body):
- **RR15 `routeExpr4_g0x_trigger`:** `routeExpr4 pr pr2 e = .g0x r` ⇒ `routeExpr3 pr pr2 e` is a
  checked report with `o.kind = .rootOverLog`.
- **RR16 `routeExpr4_base_of_not_trigger`:** `g0xTrigger (routeExpr3 pr pr2 e) = false` ⇒
  `routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e)`.
- **RR17 `routeExpr4_base_of_undefined`:** a checked `undefined` report of `routeExpr3` is kept.
- RR5–RR14 re-proved under RR2′ (statements unchanged).

**Guards** (`Test/Route4R2Checks.lean`, 41 s, 4.3 GB alone): H-1's inputs `√(x−x)` and `√0` give
`routeExpr3` the checked `undefined` report, the trigger is false, and `routeExpr4` keeps it (no
verdict); the four undefined variants above are refused by `toG0X` and keep `routeExpr3`'s answer;
the G0X entries `eI`, `eN`, `eN3` are `rootOverLog` with the trigger true (and still answer through
`g0x`: `Test/Route4Checks.lean`); the trigger is false on `x` (a verdict). The guards on `g0xTrigger`
itself are what catch the mutant "allowlist dropped" (`runG0X` refuses all of those inputs, so the
run alone cannot show it).

**Mutation** (shared harness, spec `notes/decisions/0028R2-mutants.json`, draft and tests in
`~/scratch/adr28r2/`: copies of the R2 definitions and statements and of the guards; exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
R2-M1 allowlist dropped (every report triggers): 2 #guard failures, 0 other errors -> caught
R2-M2 trigger back to 'no verdict' (amendment R's RR2): 0 #guard failures, 0 other errors -> survives (required by routeExpr4_g0x_trigger: RR15: a g0x answer replaces exactly a checked report rootOverLog. No input reaches R2-M2: on every measured input where runG0X answers, routeExpr3's answer is report rootOverLog (the 16 corpus entries, the probes), which is why the trigger is stated, not observed (ADR 0031 R review H-1). Debt discharged at the build: R2-M2 applied to Risch/Route/Run4.lean breaks RR15's proof)
R2-M3 kind check inverted: 6 #guard failures, 0 other errors -> caught
R2-M4 never route to G0X: 3 #guard failures, 0 other errors -> caught
summary: 3 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors []
```

R2-M2 (amendment R's RR2 restored) is reached by no input (the probe above); it is required by RR15.
Debt discharged at the build: R2-M2 applied to `Risch/Route/Run4.lean` breaks RR15's proof (line 752,
and RR5's and RR8's).

### R2 failure-site table

| failure site | what goes wrong | excluded by |
|---|---|---|
| a no-verdict answer with content (a report of another kind, `undefined` among them; cited questions; `invalidTower`; `failed`) overwritten by `runG0X` (review L-4; ADR 0031 R's H-1) | a diagnosis lost | `routeExpr4_g0x_trigger`, `routeExpr4_base_of_not_trigger`, `routeExpr4_base_of_undefined` |
| the allowlist too narrow (a G0X entry no longer answered) | reach lost | `g0xTrigger_iff`; `Test/Route4R2Checks.lean`'s trigger guards; the gate's routecheck R4 family (all 260 entries, the 16 G0X answers) |

**Corpus reach (checklist item 9):** unchanged by construction on the 16 G0X entries (each is a
`rootOverLog` report under `routeExpr3`, amendment R's stage R2 record); confirmed through Lean by the
gate's `routecheck` R4 family, which runs because `Risch/Route/` changed and checks every entry's
`routeExpr4` answer against `corpus/route4_results.json`.

**Lemma map:** RISCH-0028-1 (the first row in ADR-scoped IDs).

## Appendix A: the Lean draft v2 (`~/scratch/adr28r/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0028, amendment R (draft v2): routing G0X into the user-facing run

`routeExpr4` calls ADR 0024's `routeExpr3` first and acts only where it has **no verdict** (a
report or a refusal): there it runs ADR 0028's `runG0X` (standalone, signed off) on the same
`e`, and returns its answer unless `runG0X` refuses. `routeExpr3` is unchanged (as ADR 0024
kept `routeExpr2`). Definitions RR1–RR4 for sign-off; statements RR5–RR12 proved in this draft; the lemma RR13 and its
corollary RR14 stated (proved at stage R1).
-/

universe u

namespace Risch.Route

open Risch Risch.Build Risch.NLM
open scoped Differential

/-- **RR1.** The answer of the extended run: `routeExpr3`'s (`base`), or `runG0X`'s on `e`. -/
inductive Routed4 (e : Expr) where
  | base (r : Routed3 e)
  | g0x (r : G0XResult e)

/-- **RR2. The run.** `routeExpr3` first; only where it has no verdict, `runG0X e`; a refusal of
`runG0X` gives `routeExpr3`'s answer back. -/
def routeExpr4 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed4 e :=
  match (routeExpr3 pr pr2 e).verdict with
  | some _ => .base (routeExpr3 pr pr2 e)
  | none =>
    match runG0X e with
    | .refused _ => .base (routeExpr3 pr pr2 e)
    | r => .g0x r

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **RR3. The meaning**: `routeExpr3`'s on `base`, ADR 0028's X9 on `g0x`. -/
def Routed4.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed4 e → Prop
  | .base r => r.Holds C S X
  | .g0x r => r.Holds S X

end Meaning

/-- **RR4. The verdict.** -/
def Routed4.verdict {e : Expr} : Routed4 e → Option Bool
  | .base r => r.verdict
  | .g0x (.integral ..) => some true
  | .g0x (.notElementary ..) => some false
  | .g0x (.refused _) => none

/-- **RR5 (conservativity).** Where `routeExpr3` has a verdict, the extended run is `routeExpr3`'s
answer. **Proved.** -/
theorem routeExpr4_base_of_verdict (pr : Producers) (pr2 : Producers2) (e : Expr) {b : Bool}
    (h : (routeExpr3 pr pr2 e).verdict = some b) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  unfold routeExpr4; rw [h]

/-- **RR6 (no answer lost, no flip).** A verdict of `routeExpr3` is `routeExpr4`'s. **Proved.** -/
theorem routeExpr4_verdict_of (pr : Producers) (pr2 : Producers2) (e : Expr) (b : Bool)
    (h : (routeExpr3 pr pr2 e).verdict = some b) : (routeExpr4 pr pr2 e).verdict = some b := by
  rw [routeExpr4_base_of_verdict pr pr2 e h]; exact h

/-- **RR7 (where it acts).** Where `routeExpr3` has no verdict and `runG0X` refuses, the extended
run is `routeExpr3`'s answer. **Proved.** -/
theorem routeExpr4_base_of_refused (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : (routeExpr3 pr pr2 e).verdict = none) {msg : String} (hr : runG0X e = .refused msg) :
    routeExpr4 pr pr2 e = .base (routeExpr3 pr pr2 e) := by
  unfold routeExpr4; rw [h]; simp only; rw [hr]

/-- **RR8 (provenance, rule 9c).** A `g0x` answer is `runG0X e`, computed from `e` alone, after
`routeExpr3` had no verdict; never a refusal. **Proved.** -/
theorem routeExpr4_g0x (pr : Producers) (pr2 : Producers2) (e : Expr) (r : G0XResult e)
    (h : routeExpr4 pr pr2 e = .g0x r) :
    (routeExpr3 pr pr2 e).verdict = none ∧ r = runG0X e ∧ ∀ msg, r ≠ .refused msg := by
  unfold routeExpr4 at h
  split at h
  · cases h
  · rename_i hv
    refine ⟨hv, ?_⟩
    revert h
    cases hrun : runG0X e with
    | refused m => intro h; cases h
    | integral P hP v c₀ w => intro h; cases h; exact ⟨rfl, fun msg h' => by cases h'⟩
    | notElementary P hP j m => intro h; cases h; exact ⟨rfl, fun msg h' => by cases h'⟩

section Sound

variable {L : Type u} [Field L] [Differential L]
variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **RR9 (soundness).** Under E2E's hypotheses every answer of the extended run holds (RR3): ADR
0024's W8a on `base`, ADR 0028's X-S7 on `g0x`. **Proved.** -/
theorem routeExpr4_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr4 pr pr2 e).Holds C S X := by
  generalize hr : routeExpr4 pr pr2 e = r
  cases r with
  | base r =>
    have : r = routeExpr3 pr pr2 e := by
      unfold routeExpr4 at hr
      split at hr
      · injection hr with h; exact h.symm
      · split at hr
        · injection hr with h; exact h.symm
        · cases hr
    subst this
    exact routeExpr3_sound pr pr2 e hconst hC S X hX hgen hdef
  | g0x r =>
    obtain ⟨-, rfl, -⟩ := routeExpr4_g0x pr pr2 e r hr
    exact runG0X_sound e hconst hC S X hX hgen hdef

/-- **RR10 (W8b's form).** A `true` verdict is an elementary integral (any constants). **Proved.** -/
theorem routeExpr4_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr4 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  have hH := routeExpr4_sound pr pr2 e hconst hC S X hX hgen hdef
  generalize hr : routeExpr4 pr pr2 e = r at h hH
  cases r with
  | base r =>
    have : r = routeExpr3 pr pr2 e := by
      unfold routeExpr4 at hr
      split at hr
      · injection hr with h'; exact h'.symm
      · split at hr
        · injection hr with h'; exact h'.symm
        · cases hr
    subst this
    exact routeExpr3_integral pr pr2 e hconst hC S X hX hgen hdef h
  | g0x r =>
    cases r with
    | integral P hP v c₀ w => exact hH.1.anyConstants
    | notElementary P hP j m => simp [Routed4.verdict] at h
    | refused msg => simp [Routed4.verdict] at h

/-- **RR11 (W8c's form).** A `false` verdict that holds means no elementary integral. **Proved.** -/
theorem verdict4_false_holds {e : Expr} {S : ExpLog L} {X : L} (r : Routed4 e)
    (h : r.verdict = some false) (hH : r.Holds C S X) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval S X) := by
  cases r with
  | base r => exact verdict3_false_holds r h hH
  | g0x r =>
    cases r with
    | integral P hP v c₀ w => simp [Routed4.verdict] at h
    | notElementary P hP j m => exact hH
    | refused msg => simp [Routed4.verdict] at h

end Sound

/-- **RR12 (W8d's form, no flip).** No `true`/`false` pair from two runs (any producers) on one
`e` with a model of E2E's hypotheses; with RR6, also a `routeExpr3` run against a `routeExpr4`
run. **Proved.** (Its `hmod` on the 16 G0X entries: ADR 0030's follow-up F5.) -/
theorem routed4_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr4 pr pr2 e).verdict = some true ∧ (routeExpr4 pr' pr2' e).verdict = some false) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨L, _, _, _, S, X, hX, hconst, hC, hgen, hdef⟩ := hmod
  exact verdict4_false_holds (C := AlgebraicClosure ℚ) _ h₂
    (routeExpr4_sound pr' pr2' e hconst hC S X hX hgen hdef)
    (routeExpr4_integral pr pr2 e hconst hC S X hX hgen hdef h₁)

/-- **RR13 (review L-3).** On an input in G0X, neither of ADR 0014/0017's radical problems exists:
`toG0X` forces one radicand `a·e^{qx} + b` with `b` non-constant (`notPowerGuard`), so `toXY`'s
radical branch meets a bare `x` (`toLvl0 none` fails) and `toXYk` needs a rational radicand.
*Stated; proof at stage R1.* -/
theorem toG0X_toXY {e : Expr} {P : G0XProblem} (h : toG0X e = some P) :
    toXY e = none ∧ toXYk e = none := by
  sorry

/-- **RR14 (the corollary).** On an input in G0X, `routeExpr4` does not depend on the producers:
every producer call of `routeExpr`, `routeExpr2`, `routeExpr3` sits behind `toXY`/`toXYk`.
*Stated; proof at stage R1.* -/
theorem routeExpr4_producers {e : Expr} {P : G0XProblem} (h : toG0X e = some P)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    routeExpr4 pr pr2 e = routeExpr4 pr' pr2' e := by
  sorry

end Risch.Route
```

## Appendix B: the tests v2 (`~/scratch/adr28r/Tests.lean`, verbatim; 26 `#guard`s, all pass, 90 s)

```lean

/-! ## Appendix B: tests (draft v2) -/

namespace Risch.Route.R4Tests

open Risch.Build Risch.NLM Risch.Route

/-- Empty producers (witnesses only; R6 holds for any). -/
def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-- `A^c` as the corpus's sugar writes it. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))

/-- R-exp-1226: `(eˣ + 1)/√(x + eˣ)` (Rubi: elementary). -/
def eI : Expr := .mul (.add (.exp .x) (.rat 1)) (rpow (.add .x (.exp .x)) (-1/2))
/-- R-exp-1248: `x·eˣ/√(x + eˣ)` (Rubi: no result). -/
def eN : Expr := .mul (.mul .x (.exp .x)) (rpow (.add .x (.exp .x)) (-1/2))
/-- R-exp-1255: `x/(x + eˣ)^{1/3}` (`n = 3`, Rubi: no result). -/
def eN3 : Expr := .mul .x (rpow (.add .x (.exp .x)) (-1/3))
/-- O3 (ADR 0028's guard control): `(x − 2)/√(eˣ + x²)`, elementary; `b = x²` is a square, so
`runG0X` refuses and the run keeps `routeExpr3`'s answer. -/
def eO3 : Expr := .mul (.add .x (.rat (-2))) (rpow (.add (.exp .x) (.zpow .x 2)) (-1/2))
/-- Degenerate: `b = 0`, `√(eˣ)` (hyperexponential; `runG0X` refuses). -/
def eB0 : Expr := rpow (.exp .x) (1/2)

def isG0X {e : Expr} : Routed4 e → Bool | .g0x _ => true | .base _ => false

-- the G0X class: routeExpr3 has no verdict, routeExpr4 answers with runG0X's answer
#guard (routeExpr3 pr0 pr20 eI).verdict = none
#guard (routeExpr4 pr0 pr20 eI).verdict = some true
#guard isG0X (routeExpr4 pr0 pr20 eI)
#guard (routeExpr4 pr0 pr20 eN).verdict = some false
#guard (routeExpr4 pr0 pr20 eN3).verdict = some false
-- conservativity: where routeExpr3 answers, routeExpr4 is routeExpr3 (honest input `x`; producer-backed
-- verdicts: the reviewer's guards below)
#guard (routeExpr3 pr0 pr20 .x).verdict = some true
#guard (routeExpr4 pr0 pr20 .x).verdict = some true
#guard !isG0X (routeExpr4 pr0 pr20 .x)
-- runG0X refuses: routeExpr3's answer back (O3, and the degenerate b = 0)
#guard !isG0X (routeExpr4 pr0 pr20 eO3)
#guard (routeExpr4 pr0 pr20 eO3).verdict = (routeExpr3 pr0 pr20 eO3).verdict
#guard !isG0X (routeExpr4 pr0 pr20 eB0)
#guard (routeExpr4 pr0 pr20 eB0).verdict = (routeExpr3 pr0 pr20 eB0).verdict

end Risch.Route.R4Tests


/-! ## Review M-1 (the reviewer's 9 guards, `TestsExtra.lean`, verbatim below this line):
conservativity on producer-backed routeExpr3 verdicts -/

namespace Risch.Route.R4RevTests

open Risch Risch.Build Risch.NLM Risch.Route Risch.Hyp
open Risch.Run Risch.G0 CompPoly
local notation "X" => Lvl.x 0

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def ra (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))
def aN : Expr := .mul (.add (.zpow .x 3) (.rat 1)) (.zpow .x (-2))
-- ADR 0024's eHn: routeExpr3 answers `norm hyp notElementary` with Hyp's producer; routeExpr2 none
def eHn : Expr := .mul .x (ra (1/2) aN)
def sHn : HypStored := ⟨((0 : Lvl 0)), ((1 : Lvl 0))⟩
def cHn : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .incons [(-5/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩
def prHn : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHn, cHn)⟩
-- ADR 0024's eHi: `norm hyp integral`
def eHi : Expr := .mul (.mul (.rat (3/2)) .x) (ra (-1/2) aN)
def sHi : HypStored := ⟨((0 : Lvl 0)), (((3 : Lvl 0) * X ^ 2) / ((2 : Lvl 0) * X ^ 3 + (2 : Lvl 0)))⟩
def cHi : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .sol ((1 : Lvl 0))⟩
def prHi : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩

def isG0X' {e : Expr} : Routed4 e → Bool | .g0x _ => true | .base _ => false
/-- `routeExpr3`'s answer, read back through `routeExpr4`'s `base` (route kind). -/
def kind3 {e : Expr} : Routed3 e → String
  | .base (.base (.direct (.report ..))) => "base report"
  | .base _ => "base other"
  | .hyp _ _ _ _ _ (.integral ..) => "norm hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "norm hyp notElementary"
  | _ => "norm other"
def kind4 {e : Expr} : Routed4 e → String
  | .base r => kind3 r
  | .g0x _ => "g0x"

-- the precondition: routeExpr3 answers through ADR 0024's normalized route (not routeExpr2)
#guard (routeExpr2 prHn none₂ eHn).verdict = none
#guard (routeExpr3 prHn none₂ eHn).verdict = some false
#guard (routeExpr3 prHi none₂ eHi).verdict = some true
-- conservativity: routeExpr4 is routeExpr3's answer, same route, same verdict
#guard (routeExpr4 prHn none₂ eHn).verdict = some false
#guard kind4 (routeExpr4 prHn none₂ eHn) = "norm hyp notElementary"
#guard (routeExpr4 prHi none₂ eHi).verdict = some true
#guard kind4 (routeExpr4 prHi none₂ eHi) = "norm hyp integral"
-- with empty producers the same inputs are reports in both runs (no g0x: runG0X refuses)
#guard kind4 (routeExpr4 none₃ none₂ eHn) = "base report"
#guard (runG0X eHn).verdict = "refused: not in G0X (toG0X)"

end Risch.Route.R4RevTests

/-! ## Review L-4 (option (b)): every `g0x` answer replaces a `routeExpr3` report -/

namespace Risch.Route.R4L4

open Risch.Build Risch.NLM Risch.Route Risch.Route.R4Tests Risch.Route.R4RevTests

/-- `routeExpr3`'s answer is ADR 0008's report given back (no verdict, no content beyond the
report's structural meaning). -/
def isReport3 {e : Expr} : Routed3 e → Bool
  | .base (.base (.direct (.report ..))) => true
  | _ => false

/-- Where `routeExpr4` answers through `g0x`, the answer it replaces is a report. -/
def replacesReport (pr : Producers) (pr2 : Producers2) (e : Expr) : Bool :=
  match routeExpr4 pr pr2 e with
  | .g0x _ => isReport3 (routeExpr3 pr pr2 e)
  | .base _ => true

#guard replacesReport pr0 pr20 eI
#guard replacesReport pr0 pr20 eN
#guard replacesReport pr0 pr20 eN3
#guard isG0X (routeExpr4 pr0 pr20 eI) && isReport3 (routeExpr3 pr0 pr20 eI)
#guard isG0X (routeExpr4 pr0 pr20 eN) && isReport3 (routeExpr3 pr0 pr20 eN)

end Risch.Route.R4L4
```

## Amendment R2's mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0028R2-mutants.json` now
names the merged code instead of the scratch copies (`~/scratch/adr28r2/`).

- **Draft:** `Risch/Route/Run4.lean`, which holds the 4 patterns (each once), the 5 helpers and
  RR15 (`routeExpr4_g0x_trigger`, which R2-M2 is required by).
- **Tests:** two files, both with `import Risch` narrowed to `import Risch.Route.Run4`, the draft
  file, so the harness drops the import.
  - `Test/Route4R2Checks.lean`: §8's guards. It equals the scratch `Tests.lean` without that file's
    last block.
  - `Test/Route4Checks.lean`: this amendment's Appendix B. That last block's three guards (the G0X
    entries answer through `g0x`) live here on `main`, as §8 says.
  - **Equivalence checks:** each file shows the same messages and the same constants (21 and 41)
    with the same hashes. Peak memory went from 4484 to 3365 MB and from 4491 to 3371 MB.
  - **Negative controls:** `isG0X` changed in the first file, and `eB0`'s exponent changed in the
    second: each reports the two versions not equivalent.
- **Rule 12** sorries 44 library proofs in the executable phase and keeps none.
- **Result:** this run used main's harness (e2727aa7), at nice 19, in 7.5 min. The verdicts match
  §8's table mutant for mutant: 3 caught, 1 required, exit 0, with no unexplained survivors,
  timeouts, or stale or orphan listings. Two guard counts are higher because Appendix B now runs
  as well: R2-M3 fails 9 guards (6 before) and R2-M4 fails 6 (3 before).
- **Amendment R's own spec** (`0028R-mutants.json`) is not re-targeted here. 5 of its 10 mutants
  (M2, M6, C1, C2, C4) mutate RR2's `| some _ => .base (routeExpr3 pr pr2 e)` branch, which RR2′
  replaced, so their patterns match nothing in the library. The lead decides how it is handled.

```
$ python3 scripts/mutate_common.py notes/decisions/0028R2-mutants.json --strict-listings
proofs sorried (rule 12): 44; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (97.0 s)
R2-M1 allowlist dropped (every report triggers): 2 #guard failures, 0 other errors -> caught
R2-M2 trigger back to 'no verdict' (amendment R's RR2): 0 #guard failures, 0 other errors -> survives (required by routeExpr4_g0x_trigger: RR15: a g0x answer replaces exactly a checked report rootOverLog. No input reaches R2-M2: on every measured input where runG0X answers, routeExpr3's answer is report rootOverLog (the 16 corpus entries, the probes), which is why the trigger is stated, not observed (ADR 0031 R review H-1). Debt discharged at the build: R2-M2 applied to Risch/Route/Run4.lean breaks RR15's proof)
R2-M3 kind check inverted: 9 #guard failures, 0 other errors -> caught
R2-M4 never route to G0X: 6 #guard failures, 0 other errors -> caught
summary: 3 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```

## Amendment R's mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0028R-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr28r/Draft.lean`), whose `import
Risch` redeclared it. The library has amendment R2's RR2′ (§8), not RR2, so the spec was adapted
as the lead decided (2026-11-20).

- **Draft:** `Risch/Route/Run4.lean`. It holds the remaining patterns (each once) and the 8
  helpers.
- **Tests:** `Test/Route4Checks.lean` (Appendix B), which holds exactly the scratch tests' 26
  `#guard`s. Its import was already narrowed to `Risch.Route.Run4` when R2's spec was re-targeted.
- **C1, C2 and C4** are rewritten against RR2′'s replacement branch,
  `else .base (routeExpr3 pr pr2 e)`. That branch carries the content RR2's `| some _ =>` branch
  did, the answers kept from `routeExpr3`.
  - C1 keeps only `routeExpr2`.
  - C2 runs `routeExpr3` with empty producers.
  - C4 turns a `some false` verdict into a failure.
  - Their names are unchanged. "Verdict branch" now means RR2′'s non-trigger branch.
- **M2 and M6 are removed.** They mutated RR2's own branching, which R2's spec covers:
  - M2 (G0X tried before `routeExpr3`'s verdict) is covered by **R2-M1** (allowlist dropped: every
    report triggers).
  - M6 (G0X only where `routeExpr3` answers) is covered by **R2-M3** (the kind check inverted).
  - M2's `required` entry (RR5/RR6) goes with it. Both statements are still helpers, and
    R2-M2 is required by RR15.
- **Rule 12** sorries 44 library proofs in the executable phase and keeps none.
- **Result:** this run used main's harness, at nice 19, in 11.5 min. All 8 remaining mutants are
  caught, as at sign-off, exit 0.
  - C1, C2 and C4 fail as many guards as before (4, 4 and 2).
  - M1 fails 6 guards and M3 fails 2 (3 before).

```
$ python3 scripts/mutate_common.py notes/decisions/0028R-mutants.json --strict-listings
proofs sorried (rule 12): 44; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (74.4 s)
M1 never route to G0X: 6 #guard failures, 0 other errors -> caught
M3 a G0X refusal surfaces: 2 #guard failures, 0 other errors -> caught
M4 G0X notElementary read as integral: 2 #guard failures, 0 other errors -> caught
M5 G0X integral dropped: 1 #guard failures, 0 other errors -> caught
C1 verdict branch keeps only routeExpr2 (drops ADR 0024's normalized answers): 4 #guard failures, 0 other errors -> caught
C2 verdict branch ignores the producers: 4 #guard failures, 0 other errors -> caught
C3 R4 drops routeExpr3's normalized-route verdicts: 2 #guard failures, 0 other errors -> caught
C4 routeExpr3's notElementary answers dropped: 2 #guard failures, 0 other errors -> caught
summary: 8 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
