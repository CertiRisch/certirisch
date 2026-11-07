# ADR 0007: Part B, option B1: answering the cited questions by integrating one level down

**Date:** 2026-11-07
**Status:** **draft v1, for sign-off** (definitions D1–D7; statements S1–S5, H-B1–H-B13; R1 as a
separate item). Not reviewed yet: a top-level review (rule 10) is next. The Lean draft is
`~/scratch/adr7/Draft.lean` (Appendix A, verbatim), with its tests `~/scratch/adr7/DraftTests.lean`
(Appendix B), and the path test `~/scratch/adr7/DraftPathTest.lean`. Branch `partB-adr`, rebased on
`main` after Part A landed (`bc84cd1`) and I-1 (`2564c47`, record `ea2eae0`).

**Inputs:**
- ADR 0006 "Part B" (the options, the spike plan and its exit criteria);
- the spike report `notes/research/partB-spike.md` (branch `partB-spike`), and its code in `Spike/`
  on that branch;
- the lead's decision (2026-11-07): **B1, on one condition**, below.

## Decision (lead, 2026-11-07) and the condition

- **B1:** the cited element-form questions `α = m·η + Dz/z` are answered by integrating `η` and `α`
  one level down with the run itself, then using S1 (ADR 0006) and root extraction.
- **The condition:** until root extraction is proved complete (R1), **"no root found" answers
  `undecided`, not `no`**. The upgrade to `no` (R2) is a follow-up, gated on a proof of R1.

**What the condition costs (measured):** `qT4`, the question behind the corpus's only `unknown`
(`H-unknown-T4`), is decided only by root extraction. Its `ℚ`-system has the integer solution
`m = 0`, and then `z² = c·e^{−x}` has no root. So under the condition, **`H-unknown-T4` stays
`unknown`** until R2. The spike's `notElementary` there used the upgraded answer. B1's gains under
the condition are the questions decided by the other two exits: a non-integer `m`, no solution of
the system, or `α` not elementary one level down (see "What changes", and the measurements).

## Context

- The spike (`notes/research/partB-spike.md`) prototyped B1 as an `ElemOracleFam`, the oracle
  interface P11b's run already takes (`runUW orc`).
- Its soundness rests on S1, not on provenance (option B2) or the constant-coefficient theorem.
  Proved there:
  - the linear-system exits (`b1_system`, `b1_m_unique`, `b1_no_of_spanQ_none`,
    `b1_no_of_m_not_int`);
  - the not-elementary exit (`notElemExit`, for `expFam` one level down).
- Every run-level theorem P11b proved is **generic in the oracle**: `runUW_sound`, `runUW_total`,
  `runUW_int_check` and `runUW_cited` take any `OracleCorrectAll` family. The `unknown` iff's right
  side is the true-oracle run (`runUW_trueOracle_int_iff`), independent of the run's oracle. So the
  switch needs one new fact, **`OracleCorrectAll b1Fam`** (S4), and not a re-proof of the run.

## Decisions proposed

- **A1. The B1 oracle** (D1–D4): root extraction, integration one level down, the answer at one exp
  step, recursion on the level.
- **A2. The switch without touching ADR 0006's signed-off texts** (D5–D7).
  - A new checked run `rischB` (the run with `b1Fam`).
  - A new tower-checked wrapper `rischW` (as `rischV`).
  - `risch := rischW`.
  - `rischV`, `risch'`, and every statement ADR 0005 and ADR 0006 signed off about them stay, true
    and unchanged. The fates below are for statements about `risch`.
- **A3. Recursion on the level** (D4, ADR 0006 review I-5). One level down, the run consults B1
  itself, at levels `< j`. Levels `≥ j` are never consulted there, and answer `undecided` in the
  family passed down (`b1Below`), which keeps the definition well-founded.
- **A4. Root sums stay `undecided`.** A certificate with root sums carries irrational residues
  (the producer splits rational ones off, `restQ`). Deciding those needs `CC_9_3_1` (deferred,
  below).
- **A5. The element form stays.** `PLDQ.Good`, `yesOkX`, `boundExpX` and the local iff are
  unchanged. Form (3) was proved a valid degree bound in the spike, but is not adopted: it would
  change signed-off definitions, for one site only.

## Definitions for sign-off (Lean text: Appendix A)

| | names | what |
|---|---|---|
| D1 | `monicRoot`, `rootFrac`, `nthRootC` | root extraction up to a rational constant: some `z` with `z^N = c·u`, `c ∈ ℚ*`, or `none`; recursive over the levels (monic roots of the reduced numerator and denominator, the leading coefficient one level down). `monicRoot`'s answer is checked (`r^N = p`) |
| D2 | `IntOut`, `integrateWith` | integrate one level down with a given oracle family (`runUW`), the certificate checked as in `risch'` |
| D3 | `logProd`, `denList`, `b1Target`, `b1Core` | the ℚ-system (`spanQ` on `(v_η, θ₁, …, θⱼ, 1)`), then root extraction; **"no root found" is `undecided`** (the condition) |
| D4 | `b1At`, `b1Fam`, `b1Below` | B1 by strong recursion on the level (`termination_by j`) |
| D5 | `rischB` | the run on every tower with `b1Fam`, certificate checked (as `risch'` with `expFam`) |
| D6 | `rischW` | `checkTower`, then `rischB` (as `rischV`) |
| D7 | `risch := rischW` | the switch (in the draft: `rischN`, to avoid the name clash) |

**Sanity tests** (Appendix B, all `#guard`s pass; 35 s interpreted):
- D1: positive and negative root-extraction controls, and `N = 0`, `u = 0`.
- D3/D4: §10 **no**; §12 **yes** `m = 1`; M-1 **yes** `m = 1` and its variant **no**.
- One honest control per "no" exit (below).
- The condition: `qT4` and `½·log(x+1)` answer `undecided`.
- Root sums answer `undecided`.
- `α = 0` answers `yes 0`.

## Statements for sign-off (Appendix A)

**Stage statements:**
- **S1 `notElem_exit`:** for any correct family one level down, `α` not elementary there ⇒
  unsolvable. The spike proved it for `expFam`; the proof does not use `expFam`'s specifics.
- **S2 `b1Target_none`:** `b1Target`'s `none` is a correct no, on root-sum-free checked
  certificates. Its proof assembles `b1_no_of_spanQ_none` and `b1_no_of_m_not_int`, which are proved
  in the draft.
- **S3 `b1Core_correct`:** `b1Core` meets `OracleCorrectAll`'s per-question spec, given a correct
  family one level down.
- **S4 `b1Fam_correct`:** `OracleCorrectAll b1Fam`, by strong induction on the level from S3 with
  `b1Below j`.
- **S5 `b1At_undecided`:** where B1 still leaves a question undecided, exactly:
  - `η` not integrated one level down;
  - a certificate with root sums;
  - `α`'s integration one level down undecided;
  - or no root found / the final check failing.

**Headline fates under the switch.** The texts are copied from `Risch/Structure/Switch.lean` with
`risch` read as `rischN`.

| headline | fate | text | proof route |
|---|---|---|---|
| H-B1 `risch_sound` | kept | unchanged | `rischW`'s branches; `runUW_sound` with S4 |
| H-B2 `risch_ne_internal` | kept | unchanged | `runUW_total`, `runUW_int_check` with S4 |
| H-B3 `risch_unknown_sound` | kept | unchanged | `runUW_undecided` with S4 |
| H-B4 `risch_ne_unknown_of_logTower` | kept | unchanged | on log towers the oracle is never consulted (`runX` branch of `runUW`) |
| H-B5 `risch_correct_logTower` | kept, with `hreg` | unchanged | H-B1, H-B4, `exists_realization` |
| H-B6 `risch_correct` | kept, with `hreg` | unchanged | H-B1, `exists_realization` |
| H-B7, H-B8 (C1, C2) | kept | unchanged | H-B6, H-B5, S6 |
| H-B9 `Exp.risch_cited_undecided` | **restated** | **changed**: names `b1At` instead of `expLogDerivX` | `runUW_cited` for `b1Fam` |
| H-B10 `Exp.risch_unknown_iff` | kept | unchanged | `runUW_trueOracle_int_iff` (oracle-independent) |
| H-B11, H-B12 (local corollary) | kept | unchanged | `runUWith_local_*` (generic in an `OracleCorrect` oracle) for `b1Fam` on P11a towers; **to check**: that `runUW b1Fam` is `runUcoreWith b1Fam` there (`runUW_exp_of_logBelowExp` is generic) |
| lemma `risch_eq_risch'` | **replaced** | `rischN_eq_rischB` (H-B13) | `rischW`'s regular branch |
| lemma `risch_eq_rischP11a` | **retired** | — | false after the switch (B1 decides questions P11a's heuristic leaves); used only by the local corollary's old proofs |

The P11b totality headline (`risch_ne_internal`) and the ADR 0006 statements on `rischV` are
untouched.

## R1, R2: root extraction (a separate item)

- **R1 `NthRootComplete`** (statement for sign-off; no proof yet): if `c·u` is an `N`-th power for
  some `c ∈ ℚ*`, `nthRootC` finds an `N`-th root of some `c′·u`.
  - Evidence: the spike's fuzz (784 positive cases at levels 0–1, `N = 2, 3`, 0 failures; negative
    families 0 wrongly accepted).
  - Proof route: uniqueness of reduced fractions (monic denominator, coprime); monic `N`-th roots
    in `Poly K` through `toPoly` and Mathlib's `Polynomial`; induction on the level for the
    leading coefficient.
- **R2 `noRoot_no`** (**follow-up, gated on a proof of R1**): with R1, "no root found" is a correct
  `no`. The upgrade then changes D3's last branch from `undecided` to `no`. **That is a definition
  change, for its own sign-off.** With R2, `H-unknown-T4` becomes `notElementary` (shown in the
  spike).

## Deferred research item: `CC_9_3_1`

- **Statement:** the constant-coefficient structure theorem, in Rosenlicht's parametric form with
  Bronstein's rational coefficients. The Lean text is in the spike, `Spike/Statements.lean`. Over
  constants `C ⊇ ℚ`: if `Dv = Σₖ γₖ·DUₖ/Uₖ` with `γₖ` ℚ-independent, every `DUₖ/Uₖ` is a
  ℚ-combination of the `wᵢ`, and `v` is the matching `C`-combination of the `θᵢ` plus a constant.
  No source states it: Bronstein p.283 has its `s = 1` case, and Rosenlicht 1976 Thm 2 (p.490) its
  one-step version.
- **What it would close:** B1's root-sum case (A4). A certificate whose root sums leave an
  irrational residual would then answer `no`, proved. This is the only `undecided` left on regular
  towers once R2 is in, apart from `η` not being integrated, which the run never asks.
- **Route:** extend the tracked cores (`exists_liouville_form_*_tracked`, which already allow
  constant coefficients) to Rosenlicht's parametric descent with the `uᵢ` tracked, plus a
  rationality step (Lemma 9.3.1-type).
- **Estimate:** 1,500–3,000 lines (guess). Not scheduled.

## What changes for users

- **Answers.**
  - `unknown` now cites only questions B1 left undecided (H-B9).
  - Every question B1 decides becomes a decided answer of the run.
  - **The corpus does not change** under the condition. All 115 exp-corpus entries
    (`corpus/explog.json`, the ids `S-`, `H-`, `X-`, `B-`, `R-exp-`, `R-log-` that build exp or log
    towers) give the same answer in both modes:
    - 82 `integral`, 31 `notElementary`, 1 `unknown` (`H-unknown-T4`, as above);
    - 1 timeout at 600 s in both modes (`S-issue23948`; at 1,800 s: the quiet pass below).
    - No flip between `integral` and `notElementary` (rule 14), and no `unknown` decided.
- **Gain example** (an `unknown` the switch decides): `H-unknown-T4`'s tower with `b₀` changed.
  - **V1:** `ℚ(x)(eˣ)(e^{x²})(ψ = e^{b₀})`, `b₀ = −x²/2 − eˣ/((1 − 2x)·e^{x²})`, `∫ψ`.
    - The shipped algorithm answers `unknown`, citing one question at the degree-bound site.
    - The switched one answers `notElementary`: B1's `m ∉ ℤ` exit, no root extraction, so this
      holds under the condition.
    - This is the path test (checklist item 5).
  - The same holds for the variants with `−x²/2` replaced by `x²/4`, `x²/3` and `x³/6`: `unknown`
    shipped, `notElementary` switched (native runs, `~/scratch/adr7/variants.json`).
  - With `3x/2` both answer `unknown`. Its question needs a root, so it waits for R2.
  - These are `unknown → notElementary` changes, not rule 14 flips, and none is a corpus entry.
    Whether to add V1 to the corpus is a question for the lead.
- **Cost:** two integrations one level down per question, nested once per exp level by the
  recursion (measurements below).

## Performance of the recursion (measured)

Native runs (`~/scratch/adr7/b1run`), linked by hand against the objects of
`lake build expcorpus`; `lakefile.toml` is not changed. The modes:
- `ship`: `runUW expFam`, today's `risch'`;
- `b1`: `rischB`.

Each run used `scripts/proclimit.py`, with 600 s per corpus entry and 1,800 s per P14 input, and
12 GB.

Two passes, with the same settings: 6 runs in parallel (4 for the slow entries) on the 32-core
machine. Load is the 1-minute load average, sampled every 60 s (`~/scratch/adr7/meas/load.log`).

- **First pass (busy)**, 2026-11-06, 23:31–23:59. Mean load 8.0, minimum 0.95, maximum 13.9.
  - Most of it was this session's own work: the corpus pass and the P14 pass ran at the same time
    (12 runs).
  - Another session ran `Test/Kernel/ExitExamples.lean` at the start (`meas/load_start.txt`).
  - C03, C28 and the slow pass were stopped for local CI and not finished.
- **Second pass (quiet)**, as the lead asked, 2026-11-07, 02:22–03:48, after the I-1 local CI run.
  - Start load 0.5, with no other Lean or CI jobs (`meas/load_start_quiet.txt`).
  - Mean load 3.7, median 2.6, maximum 6.8: the pass's own runs (at most 6).
  - The P14, slow and corpus parts ran one after another.

**The corpus** (115 exp entries, 600 s each). The answers are identical in both modes and in both
passes (82 `integral`, 31 `notElementary`, 1 `unknown`, 1 timeout).

| pass | ship, total | b1, total | b1 / ship | entries with b1 > 10% slower (ship > 1 s) |
|---|---|---|---|---|
| busy | 613.8 s | 618.3 s | +0.7% | 2: `H-log-over-exp` 2.73 → 3.03 s, `R-log-423` 3.61 → 3.98 s |
| quiet | 594.3 s | 592.4 s | −0.3% | none |

- Totals leave out the timeout `S-issue23948` (600 s in both modes).
- The two busy-pass entries are noise. `R-log-423` is a log tower, where the oracle is never
  consulted (H-B4), and neither entry is slower in the quiet pass.
- Slowest in the quiet pass, ship vs b1:
  - `S-hexp-logx2`: 216.6 vs 213.9 s;
  - `R-exp-1161`: 92.0 vs 92.8 s;
  - `H-nested-exp`: 79.7 vs 79.2 s;
  - `R-exp-1198`: 75.1 vs 74.7 s.
- **The slow entries at 1,800 s (quiet pass):**
  - `S-hexp-logx2`: 211.9 s ship, 212.0 s b1, `notElementary` in both;
  - `S-issue23948`: times out in both modes (peak 93 MB, so it is time, not memory).

**The P14 slow inputs** (`notes/p14-slow-inputs.md`; `~/scratch/adr7/p14.json`; 1,800 s each). The
answers are identical in both modes and both passes: M1, M3, M5 and M-C-int `integral`; M2, M4 and M6
`notElementary`.

| input | busy: ship | busy: b1 | quiet: ship | quiet: b1 | quiet b1 / ship |
|---|---|---|---|---|---|
| M1 | 94.8 s | 95.5 s | 93.2 s | 93.7 s | +0.5% |
| M2 | 52.4 s | 51.3 s | 51.2 s | 51.5 s | +0.6% |
| M3 | 219.5 s | 217.3 s | 213.8 s | 213.9 s | +0.0% |
| M4 | 182.1 s | 179.2 s | 176.5 s | 174.7 s | −1.0% |
| M5 | 334.6 s | 338.7 s | 329.0 s | 328.1 s | −0.3% |
| M6 | 294.3 s | 291.3 s | 286.3 s | 287.4 s | +0.4% |
| M-C-int | 869.4 s | 858.8 s | 853.7 s | 841.2 s | −1.5% |
| C03 | stopped | stopped | > 1,800 s | > 1,800 s | — |
| C28 | stopped | stopped | > 1,800 s | > 1,800 s | — |

**Reading.**
- On every input that finishes, B1 costs nothing measurable: −1.5% to +0.7%, inside the run-to-run
  spread, and the quiet pass is 1–3% faster than the busy one in both modes.
- The reason: on these inputs the oracle is consulted rarely or never. The questions are cheap
  next to the run, and the recursion (A3) only nests where an exp level asks a question.
- C03 and C28 time out in both modes, so they say nothing about B1. They stay P14's problem.
- The cost of the recursion itself shows up only where questions nest: the path test's recursion
  question, about 28 min interpreted for its 4 `#guard`s together. No native corpus or P14 input
  exercises it. A native measurement of nested questions would need new inputs, which is
  follow-up work if the review asks for it.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

**1. Rule 9c table.** B1 takes no witnesses: everything is computed from the question.

| stage | input | kind |
|---|---|---|
| `b1At j T η α` | `T`, `η`, `α` | problem data: the question the run asks (the run fixes it; `runUW_cited`) |
| `integrateWith orc T η`, `… T α` | — | computed by the run one level down, from `η`, `α` |
| `b1Target T cη cα` | `cη`, `cα` | computed (D2's checked certificates); the family `(v_η, θ, 1)` computed from `T` |
| `nthRootC j N u` | `N`, `u` | computed by `b1Target` |
| the answer `yes m z` | `m`, `z` | computed, and checked (`z ≠ 0 ∧ α = m·η + Dz/z`) |
| recursion | the family one level down | `b1Below j`, computed; no question is chosen: B1 cites nothing itself, and the top-level run cites only its own questions (H-B9) |

**2. Degenerate settings** (each backed by a `#guard` in Appendix B, or by the statement's
hypotheses):

| setting | behaviour | backed by |
|---|---|---|
| `α = 0` | `yes 0 1` | `#guard ans (b1At 0 T0 1 0) == "yes 0"` |
| `η = 0` or `η` a radical's log-derivative (irregular step) | excluded by `OracleCorrectAll`'s hypothesis; `rischW` refuses irregular towers first | S4's statement; the spike's filtered fuzz (`b = log(eˣ+1)` discarded) |
| `N = 0`, `u = 0` in root extraction | `none` | two `#guard`s |
| empty logs, no `θ` (level 0) | the system is `(v_η, 1)` | §10, §12 `#guard`s at level 0 |
| constant `u` (`N = 1`, `u = 1`) | root `1` | §12 `#guard` (`yes 1`, `z = 1`) |
| a zero witness `z` | refused by the final check | `b1Core`'s check; S3 |
| root sums in a certificate | `undecided` | `#guard ans (b1At 0 T0 1 (1/(x²+1))) == "undecided"` |
| characteristic `p`, zero derivation | not applicable: `Lvl` has characteristic 0 and the tower's derivation | — |

**3. Honest-input controls**, one per "no" exit:

| exit | rejecting input | honest control (not rejected) |
|---|---|---|
| `m ∉ ℤ` | §10 `α = −1/2`: no | §12 `α = 1`: yes 1 |
| system has no solution | `α = 1/x²`: no | `α = 1/(x+1)`: yes 0 |
| `α` not elementary one level down | `α = e^{x²}` over `ℚ(x)(e^{x²})`: no | `α = 2x`: yes 0 |
| no root found | `qT4`, `½·log(x+1)`: **`undecided`** (the condition) | `α = 1/(x+1)`: yes 0 |

**4. No unstated signatures.** Every definition has a stated lemma: D1 (R1), D2 (S1), D3 (S2, S3),
D4 (S4, S5), D5–D7 (H-B1–H-B13).

**5. Path coverage.**
- `b1Core`'s branches, each landing in a stated stage:
  - `α = 0`;
  - `η` not integrated (S5);
  - `η` with root sums (S5);
  - `α` not elementary (S1);
  - `α` undecided below (S5);
  - `α` with root sums (S5);
  - `b1Target = none` (S2);
  - a root found and checked (S3);
  - a root found but the check failing (S5);
  - no root (S5).
- **End-to-end path test** (`~/scratch/adr7/DraftPathTest.lean`, `#guard`s, evaluated): V1
  (above), the real target class: a question the shipped run leaves `unknown`.
  - `risch V1 ψ` (shipped) is `unknown` with 1 question.
  - `rischN V1 ψ` (switched) is `notElementary`. Every stage of B1 is computed, and none is
    supplied: both integrations one level down, the `ℚ`-system, and the `m ∉ ℤ` exit.
  - **The recursion:** a question over V1 with `α = ψ` (`η = D(x³)`).
    - One level down, `∫ψ` needs B1 itself.
    - Recursive `b1At` answers **no**.
    - The same question with `expFam` one level down (no recursion) answers `undecided`.
  - All 4 `#guard`s pass (interpreted, about 28 min).

**6. Stand-ins:** none. Every test computes every stage.

**7. Failure-site table.**

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a `yes` with a wrong `(m, z)` | a false solution | `b1Core_correct` (the final check) |
| the not-elementary exit | a false no | `notElem_exit` |
| `b1Target = none` | a false no | `b1Target_none`, `b1_no_of_spanQ_none`, `b1_no_of_m_not_int` |
| a wrong answer one level down | a false no or yes by recursion | `b1Fam_correct` |
| no root found | (none: `undecided`) | `b1At_undecided` |
| the run's certificate check | `internalError` | `rischN_ne_internal` |
| an irregular tower | wrong answers with a new constant | `rischN_sound` (through `rischW`'s check, `checkTower_regular_iff`) |

`python3 scripts/check_failure_sites.py notes/decisions/0007-partB-integration-oracle.md --section
"Pre-sign-off checklist (CLAUDE.md), run on draft v1" --draft ~/scratch/adr7/Draft.lean`:

```
ok   row a `yes` with a wrong `(m, z)`: b1Core_correct
ok   row the not-elementary exit: notElem_exit
ok   row `b1Target = none`: b1Target_none, b1_no_of_spanQ_none, b1_no_of_m_not_int
ok   row a wrong answer one level down: b1Fam_correct
ok   row no root found: b1At_undecided
ok   row the run's certificate check: rischN_ne_internal
ok   row an irregular tower: rischN_sound, rischW, checkTower_regular_iff
failure-site check passed (7 rows, draft /home/claude/scratch/adr7/Draft.lean)
```

Negative control: the same ADR with `notElem_exit` renamed to `notElem_exitX` in its row fails
(`FAIL row the not-elementary exit: names no theorem/lemma of the draft; undeclared:
notElem_exitX`, exit 1).

## Estimates

| item | lines (guess) | weeks |
|---|---|---|
| D1–D7 into `Risch/B1/`, S1–S5 (S2's parts and S1 are proved in the spike or draft) | 600–1,000 | 1–2 |
| the switch: H-B1–H-B13 on the generic run theorems, tests, flips (rule 14) | 300–800 | 1–2 |
| R1 (root extraction complete) | 500–1,200 | 1–3 |
| R2 (the upgrade), after R1 | 50–150 | — |
| **total without `CC_9_3_1`** | **1,450–3,150** | **3–7** |

## Review

Not yet. A top-level review session (rule 10), briefed by the lead, is next.

## Appendix A: the Lean draft v1 (`~/scratch/adr7/Draft.lean`, verbatim)

DRAFT_APPENDIX

## Appendix B: the draft's tests (`~/scratch/adr7/DraftTests.lean`, verbatim)

TESTS_APPENDIX
