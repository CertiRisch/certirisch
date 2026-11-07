# ADR 0007: Part B, option B1: answering the cited questions by integrating one level down

**Date:** 2026-11-07
**Status:** **draft v1, for sign-off** (definitions D1–D7; statements S1–S5, H-B1–H-B13; R1 as a
separate item). Not reviewed yet: a top-level review (rule 10) is next. The Lean draft is
`~/scratch/adr7/Draft.lean` (Appendix A, verbatim), with its tests `~/scratch/adr7/DraftTests.lean`
(Appendix B), and the path test `~/scratch/adr7/DraftPathTest.lean` (Appendix C), and the native recursion test (Appendix D). Branch `partB-adr`, rebased on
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

**Sanity tests** (Appendix B, all `#guard`s pass; 32 s interpreted, rerun on the final draft against
`main` at `ea2eae0`):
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
| H-B11, H-B12 (local corollary) | kept | unchanged (as amended by I-1, without `hreg`) | **proved in the draft from S4**: the bridge `rischN_unknown_runUW` (regularity from `rischW`'s branch by `checkTower_regular_iff`, and `runUW b1Fam T f = .undecided qs`), then `runUW_of_logBelowExp b1Fam` (generic in the oracle: `runUW orc = runUWith orc` on P11a towers) and `runUWith_local_imp`/`_iff` with `b1Fam_correct.toOracleCorrect` |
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
  - **The existing corpus does not change** under the condition. All 115 exp-corpus entries
    measured below (`corpus/explog.json`, the ids `S-`, `H-`, `X-`, `B-`, `R-exp-`, `R-log-` that
    build exp or log towers) give the same answer in both modes:
    - 82 `integral`, 31 `notElementary`, 1 `unknown` (`H-unknown-T4`, as above);
    - 1 timeout at 600 s in both modes (`S-issue23948`; at 1,800 s: the quiet pass below).
    - No flip between `integral` and `notElementary` (rule 14), and no `unknown` decided.
  - **One new entry, `H-unknown-V1`** (V1 below, added as a constructed input, lead 2026-11-07),
    is the switch's **recorded flip**:

    | entry | expected | answer today (`risch`) | answer after the switch (`rischN`) | why |
    |---|---|---|---|---|
    | `H-unknown-V1` | `notElementary` (presumed) | `unknown`, 1 question (degree-bound site) | `notElementary` | B1 answers the cited question **no** by its `m ∉ ℤ` exit (`b1_no_of_m_not_int`); no root extraction, so under the condition |

    - It is an `unknown → notElementary` change, not an `integral`/`notElementary` flip, so rule
      14's stop does not apply. It is recorded here as rule 14 asks for changed answers.
    - Its expected answer is `presumed`: the steps are proved (`b1_no_of_m_not_int` in the draft,
      the local corollary on `main`), but the argument for this input is not machine-checked end
      to end.
    - The entry was added through `scripts/make_expcorpus.py` (hand-written entries). Only its
      record was spliced into `corpus/explog.json`, because a full regeneration is not
      byte-identical: six Rubi entries (`R-exp-1079`, `-1116`, `-1128`, `-1162`, `R-log-403`,
      `-423`) come out with a different but equivalent tower from SymPy, with the same expected
      answers. That is listed for the lead, not changed here.
- **Gain example** (an `unknown` the switch decides): `H-unknown-T4`'s tower with `b₀` changed.
  - **V1:** `ℚ(x)(eˣ)(e^{x²})(ψ = e^{b₀})`, `b₀ = −x²/2 − eˣ/((1 − 2x)·e^{x²})`, `∫ψ`.
    - The shipped algorithm answers `unknown`, citing one question at the degree-bound site.
    - The switched one answers `notElementary`: B1's `m ∉ ℤ` exit, no root extraction, so this
      holds under the condition.
    - This is the path test (checklist item 5).
  - The same holds for the variants with `−x²/2` replaced by `x²/4`, `x²/3` and `x³/6`: `unknown`
    shipped, `notElementary` switched (native runs, `~/scratch/adr7/variants.json`).
  - With `3x/2` both answer `unknown`. Its question needs a root, so it waits for R2.
  - These are `unknown → notElementary` changes, not rule 14 flips. V1 is now in the corpus
    (`H-unknown-V1`, above); the other variants are not.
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
- The cost of the recursion itself shows up only where questions nest. No corpus or P14 input
  makes B1 call itself.
  - Checklist item 8 measures it natively on V1's recursion question: 90.8 s recursive against
    89.5 s without (+1.5%).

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
  - All 4 `#guard`s pass: interpreted, 27 min, against `main` at `ea2eae0`.
    - Run on the draft before H-B11 and H-B12 were proved. That change adds proofs only (no
      definition or computation changes), so the path test was not rerun after it.
    - The draft's tests (Appendix B, 32 s) and the native recursion test (item 8) were rerun on
      the final draft, and pass.
- **The draft compiles** against `ea2eae0` (`lake env lean -o …/Draft7.olean`, exit 0). Its warnings
  are the 17 `sorry`s (the statements for sign-off) and 4 style-linter notes. (Draft v1 had 19;
  H-B11 and H-B12 are now proved from S4.)

**6. Stand-ins:** none. Every test computes every stage.

**8. Native test of B1's recursion one level down** (added for this ADR, lead 2026-11-07).
- **Why:** the path test checks the recursion only interpreted, and no corpus or P14 input makes
  B1 call itself (see "Performance").
- **What:** `~/scratch/adr7/rec/rec_test.sh` (Appendix D) runs the native runner `b1run` on
  `corpus/explog.json`, 1,800 s and 12 GB per run, and compares each answer with a fixed
  expectation. Its two new modes ask the question `η = D(x³)`, `α = f` over the entry's tower:
  - `rec`: the recursive family, `b1At`, whose integrations one level down consult B1 itself;
  - `norec`: `b1Core` with `expFam` one level down, no recursion.
- **Result** on `H-unknown-V1`: quiet machine, load 0.4 at the start; built against `main` at
  `ea2eae0` with the final draft.

  ```
  ok   H-unknown-V1 rec: no (90.8 s)
  ok   H-unknown-V1 norec: undecided (89.5 s)
  ok   H-unknown-V1 ship: unknown (1) (40.4 s)
  ok   H-unknown-V1 b1: notElementary (40.7 s)
  recursion test passed
  ```

  - The recursion decides a question that the non-recursive family leaves `undecided`.
  - Its cost here is +1.5% (90.8 s against 89.5 s).
  - The question costs about twice a whole run of `∫ψ`, because it integrates `ψ` one level down
    and `D(x³)` as well.
- **Negative control:** the same script with the expectation `H-unknown-V1 rec undecided` reports
  `FAIL H-unknown-V1 rec: got 'no', expected 'undecided' (90.6 s)` and exits 1.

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
notElem_exitX`, exit 1). So does the real ADR against a draft with `b1Fam_correct` renamed
(`~/scratch/adr7/Draft_neg.lean`: `FAIL row a wrong answer one level down: names no theorem/lemma
of the draft; undeclared: b1Fam_correct`, exit 1). Rerun on the final draft (after I-1's text
change to H-B11, H-B12): same output, passed.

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

````lean
import Risch

/-!
# ADR 0007 draft v1: Part B, option B1 (the integration oracle), for sign-off

**Draft, not library code.** Definitions D1–D7 and statements for sign-off; the stage lemmas
proved in the spike (`partB-spike`, `Spike/B1Sound.lean`, `Spike/NotElem.lean`) are included with
their proofs; every other statement ends in `sorry`. The library would put D1–D6 in
`Risch/B1/*.lean` and make D7 the new `Risch.risch`. Here the new top-level algorithm is called
`rischN` so that it does not clash with today's `Risch.risch` (= `rischV`).

**The lead's condition (2026-11-07):** until root extraction is proved complete (R1,
`NthRootComplete`), "no root found" answers **`undecided`**, not `no` (D3, `b1Core`'s last branch).
The upgrade to `no` is a follow-up gated on that proof (R2).
-/

universe u

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-! ## D1: root extraction up to a rational constant -/

section Root

variable {K : Type} [Field K] [DecidableEq K]

/-- **D1a.** The monic `N`-th root of a monic polynomial, if it is a perfect `N`-th power:
coefficients top-down (the coefficient of `X^(Nd−i)` in `r^N` is `N·r_{d−i}` plus terms in the
higher ones), then **checked** (`r^N = p`). -/
def monicRoot (N : ℕ) (p : Poly K) : Option (Poly K) :=
  if N = 0 then none else
  let D := p.natDegree
  if D % N ≠ 0 then none else
  let d := D / N
  let r := (List.range d).foldl (fun r i =>
      let e := p - r ^ N
      let co := e.coeff (N * d - (i + 1))
      r + C (co / (N : K)) * X ^ (d - (i + 1))) (X ^ d)
  if r ^ N = p then some r else none

/-- **D1b.** An `N`-th root of `c·u` for a constant `c` (found by `base` on the leading
coefficient): `u = lc·p/q`, `p`, `q` monic (reduced form, monic denominator). -/
def rootFrac (N : ℕ) (base : K → Option K) (u : Frac K) : Option (Frac K) :=
  let num := u.1.num
  let den := u.1.den
  if num = 0 then none else
  let lc := num.leadingCoeff
  match monicRoot N den, monicRoot N (C lc⁻¹ * num), base lc with
  | some rd, some rn, some s => some (Frac.cst s * ofP rn / ofP rd)
  | _, _, _ => none

/-- **D1.** Root extraction up to a rational constant in `Lvl k`: some `z` with `z^N = c·u`,
`c ∈ ℚ*`, or `none`. At level 0 the leading coefficient is in `ℚ` and is absorbed by `c`. -/
def nthRootC : (k : ℕ) → ℕ → Lvl k → Option (Lvl k)
  | 0, N, u => (rootFrac N (fun _ => some 1) (ofL0 u)).map toL0
  | k + 1, N, u => (rootFrac N (nthRootC k N) (ofL u)).map toL

end Root

/-! ## D2: integration one level down -/

/-- **D2a.** The outcome of integrating one level down, with the checked certificate. -/
inductive IntOut {n : ℕ} (T : Tower n) (f : Lvl n) where
  | int (c : TowerIntegralCert T f)
  | no
  | other

/-- **D2.** Integrate with a given oracle family (`runUW`), the certificate checked as in
`risch'`. -/
def integrateWith (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) : IntOut T f :=
  match runUW orc T f with
  | .int v logs roots =>
    if checkTowerIntegral T f (certOf v logs roots) = true then .int (certOf v logs roots) else .other
  | .no => .no
  | _ => .other

/-! ## D3: the B1 answer at one exp step -/

/-- `Π ℓᵢ^{eᵢ}`. -/
def logProd {n : ℕ} (ls : List (ℤ × Lvl n)) : Lvl n := (ls.map fun p => p.2 ^ p.1).prod

/-- The common denominator of a list of rationals. -/
def denList (qs : List ℚ) : ℕ := qs.foldr (fun q acc => Nat.lcm q.den acc) 1

/-- **D3a. The ℚ-system** (step 2): from root-sum-free certificates of `η` and `α`, solve
`v_α = m·v_η + Σ rᵢθᵢ + q` over `ℚ` (`spanQ` on `(v_η, θ₁, …, θⱼ, 1)`). `none`: no solution or
`m ∉ ℤ` (answer **no**); `some (m, N, u)`: the root-extraction target, `N·(α − m·η) = Du/u`. -/
def b1Target {j : ℕ} (T : Tower j) {η α : Lvl j} (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α) :
    Option (ℤ × ℕ × Lvl j) :=
  let fam : Fin (j + 2) → Lvl j := Fin.cons cη.v (Fin.snoc T.theta 1)
  match spanQ fam cα.v with
  | none => none
  | some c =>
    let m : ℚ := c 0
    if m.den ≠ 1 then none else
    let r : Fin j → ℚ := fun i => c i.castSucc.succ
    let N : ℕ := denList ((List.ofFn r) ++ cα.logs.map (·.1) ++ cη.logs.map (fun p => m * p.1))
    let e : ℚ → ℤ := fun q => ((N : ℚ) * q).num
    some (m.num, N, logProd ((List.ofFn fun i => (e (r i), T.rad i)) ++
      cα.logs.map (fun p => (e p.1, p.2)) ++ cη.logs.map (fun p => (e (-(m * p.1)), p.2))))

/-- **D3. B1 at one exp step**, given the integrations of `η` and `α` one level down.
**No root found answers `undecided`** (the lead's condition; R2 would make it `no`). -/
def b1Core {j : ℕ} (T : Tower j) (η α : Lvl j) (iη : IntOut T η) (iα : IntOut T α) :
    ExpLogDerivAns (Lvl j) :=
  if α = 0 then .yes 0 1 else
  match iη with
  | .int cη =>
    if cη.roots ≠ [] then .undecided else
    match iα with
    | .no => .no
    | .int cα =>
      if cα.roots ≠ [] then .undecided else
      match b1Target T cη cα with
      | none => .no
      | some (m, N, u) =>
        match nthRootC j N u with
        | some z => if z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z then .yes m z else .undecided
        | none => .undecided
    | .other => .undecided
  | _ => .undecided

/-! ## D4: recursion on the level -/

/-- **D4. B1 by strong recursion on the level** (ADR 0006 review I-5): one level down, the run
consults B1 itself at the exp steps below (levels `< j`); levels `≥ j` are never consulted there. -/
def b1At : (j : ℕ) → Tower j → Lvl j → Lvl j → ExpLogDerivAns (Lvl j)
  | j, T, η, α =>
    let below : ElemOracleFam := fun {i} T' η' α' =>
      if h : i < j then b1At i T' η' α' else .undecided
    if α = 0 then .yes 0 1 else
    b1Core T η α (integrateWith below T η) (integrateWith below T α)
termination_by j => j

/-- **D4b.** The oracle family at every level. -/
def b1Fam : ElemOracleFam := fun {j} T => b1At j T

/-- The family B1 consults one level down from level `j`. -/
def b1Below (j : ℕ) : ElemOracleFam := fun {i} T' η' α' =>
  if i < j then b1At i T' η' α' else .undecided

/-! ## D5–D7: the run with B1, the tower check, the switch -/

/-- **D5.** The run on every tower with the B1 family, its certificate checked (as `risch'`
with `expFam`). -/
def rischB {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runUW b1Fam T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then
      .integral (certOf v logs roots) h
    else .unknown .internalError
  | .no => .notElementary
  | .undecided qs =>
    if h : qs ≠ [] then .unknown (.parametricLogDeriv qs h) else .unknown .internalError
  | .internalError => .unknown .internalError
  | .notYetImplemented => .unknown .notYetImplemented

/-- **D6.** The tower check, then `rischB` (as `rischV` with `risch'`). -/
def rischW {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match checkTower T with
  | .regular => rischB T f
  | .relation w => .invalidTower w
  | .failed => .unknown .internalError

/-- **D7. The switch** (in the library: `def risch … := rischW T f`, replacing `rischV`).
`rischV`, `risch'` and their ADR 0006 / ADR 0005 statements stay, unchanged. -/
def rischN {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := rischW T f

/-! ## Stage lemmas (proved in the spike; copied with their proofs) -/

/-- `Σ qᵢ·Dℓᵢ/ℓᵢ` over a list of rational logs. -/
def sumLogs {n : ℕ} (T : Tower n) (ls : List (ℚ × Lvl n)) : Lvl n :=
  (ls.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum

theorem radical_of_sumLogs {n : ℕ} (T : Tower n) :
    ∀ ls : List (ℚ × Lvl n), (∀ p ∈ ls, p.2 ≠ 0) →
      ∃ (N : ℤ) (u : Lvl n), N ≠ 0 ∧ u ≠ 0 ∧ (N : Lvl n) * sumLogs T ls = T.D u / u
  | [], _ => ⟨1, 1, one_ne_zero, one_ne_zero, by
      simp [sumLogs, show T.D (1 : Lvl n) = 0 from T.D.map_one_eq_zero]⟩
  | p :: ls, h => by
    letI : Differential (Lvl n) := ⟨T.D⟩
    obtain ⟨N, u, hN, hu, hNu⟩ := radical_of_sumLogs T ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.2 ≠ 0 := h p List.mem_cons_self
    have hden : (p.1.den : ℤ) ≠ 0 := by exact_mod_cast p.1.den_nz
    refine ⟨N * p.1.den, p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ), mul_ne_zero hN hden,
      mul_ne_zero (zpow_ne_zero _ hp) (zpow_ne_zero _ hu), ?_⟩
    have hlog : ∀ (a : Lvl n) (k : ℤ), a ≠ 0 →
        T.D (a ^ k) / a ^ k = (k : Lvl n) * (T.D a / a) := by
      intro a k ha
      show Differential.logDeriv (a ^ k) = (k : Lvl n) * Differential.logDeriv a
      rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
      · rw [zpow_natCast, Differential.logDeriv_pow]; push_cast; ring
      · rw [zpow_neg, zpow_natCast, Risch.Exp.OracleSpec.logDeriv_inv', Differential.logDeriv_pow]
        push_cast; ring
    have hmul : T.D (p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ)) /
        (p.2 ^ (p.1.num * N) * u ^ (p.1.den : ℤ)) =
        T.D (p.2 ^ (p.1.num * N)) / p.2 ^ (p.1.num * N) +
          T.D (u ^ (p.1.den : ℤ)) / u ^ (p.1.den : ℤ) :=
      Differential.logDeriv_mul _ _ (zpow_ne_zero _ hp) (zpow_ne_zero _ hu)
    rw [hmul, hlog _ _ hp, hlog _ _ hu, ← hNu]
    simp only [sumLogs, List.map_cons, List.sum_cons]
    have hq : (p.1 : Lvl n) = (p.1.num : Lvl n) / (p.1.den : Lvl n) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    have hd : (p.1.den : Lvl n) ≠ 0 := by exact_mod_cast p.1.den_nz
    rw [hq]
    push_cast
    field_simp

theorem sumLogs_append {n : ℕ} (T : Tower n) (a b : List (ℚ × Lvl n)) :
    sumLogs T (a ++ b) = sumLogs T a + sumLogs T b := by
  simp [sumLogs, List.map_append, List.sum_append]

theorem sumLogs_scale {n : ℕ} (T : Tower n) (c : ℚ) (a : List (ℚ × Lvl n)) :
    sumLogs T (a.map fun p => (c * p.1, p.2)) = (c : Lvl n) * sumLogs T a := by
  induction a with
  | nil => simp [sumLogs]
  | cons p a ih =>
    simp only [sumLogs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; ring

/-- **A solution gives a solution of the ℚ-system** (S1). -/
theorem b1_system {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (η α vη vα : Lvl n)
    (Lη Lα : List (ℚ × Lvl n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogs T Lη) (hα : α = T.D vα + sumLogs T Lα)
    (m : ℤ) (z : Lvl n) (hz : z ≠ 0) (hsol : α = (m : Lvl n) * η + T.D z / z) :
    ∃ (r : Fin n → ℚ) (q : ℚ), vα - (m : Lvl n) * vη + combQ r T.theta = (q : Lvl n) := by
  let ls : List (ℚ × Lvl n) :=
    [((1 : ℚ), z)] ++ Lα.map (fun p => ((-1 : ℚ) * p.1, p.2)) ++ Lη.map (fun p => ((m : ℚ) * p.1, p.2))
  have hls : ∀ p ∈ ls, p.2 ≠ 0 := by
    intro p hp
    simp only [ls, List.mem_append, List.mem_singleton, List.mem_map] at hp
    rcases hp with (rfl | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hz
    · exact hLα q hq
    · exact hLη q hq
  obtain ⟨N, u, hN, hu, hNu⟩ := radical_of_sumLogs T ls hls
  refine structure_radical T hT N hN _ u ?_
  rw [← hNu]
  congr 1
  have hD : T.D (vα - (m : Lvl n) * vη) = T.D vα - (m : Lvl n) * T.D vη := by
    letI : Differential (Lvl n) := ⟨T.D⟩
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show T.D ((m : ℤ) : Lvl n) = 0 by rw [← Rat.cast_intCast]; exact Run.deriv_ratCast (L := Lvl n) _,
      MulZeroClass.mul_zero, add_zero]
  rw [hD, sumLogs_append, sumLogs_append, sumLogs_scale, sumLogs_scale]
  simp only [sumLogs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have : T.D vα = α - sumLogs T Lα := by rw [hα]; ring
  have h2 : T.D vη = η - sumLogs T Lη := by rw [hη]; ring
  rw [this, h2, hsol]
  simp only [sumLogs]
  push_cast
  ring

/-- `D` of a ℚ-combination of the `θᵢ` is a ℚ-combination of log-derivatives of the `ρᵢ`. -/
theorem D_combQ_theta_eq_sumLogs {n : ℕ} (T : Tower n) (r : Fin n → ℚ) :
    T.D (combQ r T.theta) = sumLogs T (List.ofFn fun i => (r i, T.rad i)) := by
  rw [D_combQ]
  simp only [combQ, sumLogs, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tower.D_theta, (Tower.rad_spec T i).2, mul_div_assoc, div_self (Tower.rad_spec T i).1, mul_one]

/-- **The system's `m` is unique** when `η` is not the log-derivative of a radical. -/
theorem b1_m_unique {n : ℕ} (T : Tower n) (η vη : Lvl n) (Lη : List (ℚ × Lvl n))
    (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hη : η = T.D vη + sumLogs T Lη)
    (hηr : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (vα : Lvl n) (m₁ m₂ : ℚ) (r₁ r₂ : Fin n → ℚ) (q₁ q₂ : ℚ)
    (h₁ : vα - (m₁ : Lvl n) * vη + combQ r₁ T.theta = (q₁ : Lvl n))
    (h₂ : vα - (m₂ : Lvl n) * vη + combQ r₂ T.theta = (q₂ : Lvl n)) : m₁ = m₂ := by
  by_contra hne
  apply hηr
  have hd : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  -- `(m₂ − m₁)·vη = combQ (r₂ − r₁) θ + (q₁ − q₂)`, so `vη = combQ s θ + const`
  let s : Fin n → ℚ := fun i => (r₂ i - r₁ i) / (m₂ - m₁)
  have hv : (m₂ - m₁ : ℚ) • vη = combQ (fun i => r₂ i - r₁ i) T.theta + ((q₁ - q₂ : ℚ) : Lvl n) := by
    have : ((m₂ - m₁ : ℚ) : Lvl n) * vη =
        (combQ r₂ T.theta - combQ r₁ T.theta) + ((q₁ - q₂ : ℚ) : Lvl n) := by
      push_cast; linear_combination h₁ - h₂
    rw [Rat.smul_def, this]
    congr 1
    simp only [combQ]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have hDv : T.D vη = combQ s (fun i => T.D (T.theta i)) := by
    letI : Differential (Lvl n) := ⟨T.D⟩
    have hc : ((m₂ - m₁ : ℚ) : Lvl n) ≠ 0 := by exact_mod_cast hd
    have := congrArg T.D hv
    rw [Rat.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      show T.D (((m₂ - m₁ : ℚ)) : Lvl n) = 0 from Run.deriv_ratCast (L := Lvl n) _, MulZeroClass.mul_zero,
      add_zero, map_add, show T.D (((q₁ - q₂ : ℚ)) : Lvl n) = 0 from Run.deriv_ratCast (L := Lvl n) _,
      add_zero, D_combQ] at this
    rw [show T.D vη = ((m₂ - m₁ : ℚ) : Lvl n)⁻¹ * (((m₂ - m₁ : ℚ) : Lvl n) * T.D vη) by
      field_simp, this]
    simp only [combQ, s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; field_simp
  have hη' : η = sumLogs T (List.ofFn fun i => (s i, T.rad i) ) + sumLogs T Lη := by
    rw [hη, hDv, ← D_combQ, D_combQ_theta_eq_sumLogs]
  obtain ⟨N, u, hN, hu, hNu⟩ := radical_of_sumLogs T ((List.ofFn fun i => (s i, T.rad i)) ++ Lη)
    (by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact (Tower.rad_spec T i).1
      · exact hLη p hp)
  exact ⟨N, u, hN, hu, by rw [hη', ← sumLogs_append]; exact hNu⟩

/-- The B1 family `(v_η, θ₁, …, θₙ, 1)`, split. -/
theorem combQ_cons_snoc {n : ℕ} (c : Fin (n + 2) → ℚ) (a : Lvl n) (g : Fin n → Lvl n) :
    combQ c (Fin.cons a (Fin.snoc g 1) : Fin (n + 2) → Lvl n) =
      (c 0 : Lvl n) * a + combQ (fun i => c i.castSucc.succ) g + (c (Fin.last _) : Lvl n) := by
  unfold combQ
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← Fin.succ_last]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  ring

/-- **No, by an inconsistent system.** -/
theorem b1_no_of_spanQ_none {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (η α vη vα : Lvl n)
    (Lη Lα : List (ℚ × Lvl n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogs T Lη) (hα : α = T.D vα + sumLogs T Lα)
    (h : spanQ (Fin.cons vη (Fin.snoc T.theta 1) : Fin (n + 2) → Lvl n) vα = none) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m, z, hz, hsol⟩
  obtain ⟨r, q, hrq⟩ := b1_system T hT η α vη vα Lη Lα hLη hLα hη hα m z hz hsol
  apply (spanQ_spec _ vα).2 h (Fin.cons (m : ℚ) (Fin.snoc (-r) q))
  rw [combQ_cons_snoc]
  have hl : (Fin.cons (m : ℚ) (Fin.snoc (-r) q) : Fin (n + 2) → ℚ) (Fin.last (n + 1)) = q := by
    rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  have hr : combQ (fun i => (Fin.cons (m : ℚ) (Fin.snoc (-r) q) : Fin (n + 2) → ℚ) i.castSucc.succ)
      T.theta = -combQ r T.theta := by
    simp only [Fin.cons_succ, Fin.snoc_castSucc]; exact combQ_neg r T.theta
  rw [hl, hr, Fin.cons_zero]
  push_cast
  linear_combination -hrq

/-- **No, by a non-integer `m`.** Any solution of the system has the unique `m`, which a solution of
the question makes an integer. -/
theorem b1_no_of_m_not_int {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (η α vη vα : Lvl n)
    (Lη Lα : List (ℚ × Lvl n)) (hLη : ∀ p ∈ Lη, p.2 ≠ 0) (hLα : ∀ p ∈ Lα, p.2 ≠ 0)
    (hη : η = T.D vη + sumLogs T Lη) (hα : α = T.D vα + sumLogs T Lα)
    (hηr : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (c : Fin (n + 2) → ℚ)
    (hc : combQ c (Fin.cons vη (Fin.snoc T.theta 1) : Fin (n + 2) → Lvl n) = vα)
    (hm : (c 0).den ≠ 1) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m, z, hz, hsol⟩
  obtain ⟨r, q, hrq⟩ := b1_system T hT η α vη vα Lη Lα hLη hLα hη hα m z hz hsol
  have h2 : vα - ((c 0 : ℚ) : Lvl n) * vη + combQ (fun i => -c i.castSucc.succ) T.theta =
      ((c (Fin.last _) : ℚ) : Lvl n) := by
    rw [← hc, combQ_cons_snoc, show (fun i => -c i.castSucc.succ) = -(fun i : Fin n => c i.castSucc.succ)
      from rfl, combQ_neg]
    ring
  have := b1_m_unique T η vη Lη hLη hη hηr vα (m : ℚ) (c 0) r _ q _ (by push_cast; exact hrq) h2
  exact hm (by rw [← this]; rfl)



/-! ## Statements for sign-off -/

/-- **S1. The not-elementary exit**, for any correct oracle family one level down (generalizes the
spike's `notElemExit`, proved there for `expFam`). -/
theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)
    (hη : integrateWith orc T η = .int cη) (hα : integrateWith orc T α = .no) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := sorry

/-- **S2. `b1Target`'s `none` is a correct no** (from `b1_no_of_spanQ_none`, `b1_no_of_m_not_int`),
on root-sum-free certificates. -/
theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1Target T cη cα = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := sorry

/-- **S3. `b1Core` is correct** given correct integrations one level down: a `yes` solves, a `no`
is correct (on a regular `T`, at a regular `η`). -/
theorem b1Core_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    match b1Core T η α (integrateWith orc T η) (integrateWith orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := sorry

/-- **S4. The B1 family is correct on every regular tower** (strong induction on the level, from
S3 with `orc = b1Below j`). This is what every run-level theorem needs (`runUW_sound`,
`runUW_total`, `runUW_cited` take any `OracleCorrectAll` family). -/
theorem b1Fam_correct : OracleCorrectAll b1Fam := sorry

/-- **S5. Where B1 still leaves a question undecided** (the remaining incompleteness, exactly):
`η` not integrated one level down, a certificate with root sums, the integration of `α` one level
down not decided, or no `N`-th root found / the final check failing. -/
theorem b1At_undecided {j : ℕ} (T : Tower j) (η α : Lvl j) (h : b1At j T η α = .undecided) :
    α ≠ 0 ∧
    ((∀ c, integrateWith (b1Below j) T η ≠ .int c) ∨
     (∃ c, integrateWith (b1Below j) T η = .int c ∧ c.roots ≠ []) ∨
     integrateWith (b1Below j) T α = .other ∨
     (∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots ≠ []) ∨
     (∃ cη cα m N u, integrateWith (b1Below j) T η = .int cη ∧
        integrateWith (b1Below j) T α = .int cα ∧ b1Target T cη cα = some (m, N, u) ∧
        ∀ z, nthRootC j N u = some z →
          ¬ (z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z))) := sorry

/-! ### The headline fates under the switch (D7). Texts copied from `Risch/Structure/Switch.lean`
with `risch` read as `rischN`; every one is **unchanged** except `risch_cited_undecided` (H-B9),
whose text names the shipped oracle. -/

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **H-B1** (`risch_sound`, text unchanged). -/
theorem rischN_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischN T f).Holds ρ := sorry

/-- **H-B2** (`risch_ne_internal`, text unchanged). -/
theorem rischN_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischN T f ≠ .unknown .notYetImplemented ∧ rischN T f ≠ .unknown .internalError := sorry

/-- **H-B3** (`risch_unknown_sound`, text unchanged). -/
theorem rischN_unknown_sound {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- **H-B4** (`risch_ne_unknown_of_logTower`, text unchanged). -/
theorem rischN_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) (r : UnknownReason T) :
    rischN T f ≠ .unknown r := sorry

/-- **H-B5** (`risch_correct_logTower`, text unchanged; keeps `hreg`). -/
theorem rischN_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ) ∧
    ∀ r, rischN T f ≠ .unknown r := sorry

/-- **H-B6** (`risch_correct`, text unchanged; keeps `hreg`). -/
theorem rischN_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ := sorry

/-- **H-B7** (C1 `risch_correct_of_check`, text unchanged). -/
theorem rischN_correct_of_check {n : ℕ} (T : Tower n) (hc : checkTower T = .regular) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ := sorry

/-- **H-B8** (C2 `risch_correct_logTower_of_check`, text unchanged). -/
theorem rischN_correct_logTower_of_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hc : checkTower T = .regular) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ) ∧
    ∀ r, rischN T f ≠ .unknown r := sorry

/-- **H-B9** (`Exp.risch_cited_undecided`, **text changed**: the run's oracle is now B1, so every
cited question is one B1 left undecided). -/
theorem rischN_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      b1At q.j (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

/-- **H-B10** (`Exp.risch_unknown_iff`, text unchanged: its right side is the true-oracle run,
independent of the run's oracle). -/
theorem rischN_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : rischN T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

/-- **The bridge for H-B11, H-B12** (resolves draft v1's "to check"): an `unknown` answer of the
switched algorithm comes from `rischW`'s regular branch, so the tower is regular (S6,
`checkTower_regular_iff`) and the run with B1 left exactly the cited questions undecided. -/
theorem rischN_unknown_runUW {n : ℕ} {T : Tower n} {f : Lvl n} {qs : List (PLDQ T)} {hne : qs ≠ []}
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) :
    IsRegularTower T ∧ runUW b1Fam T f = .undecided qs := by
  unfold rischN rischW at h
  cases hc : checkTower T with
  | regular =>
    rw [hc] at h
    refine ⟨(checkTower_regular_iff T).mp hc, ?_⟩
    unfold rischB at h
    cases hr : runUW b1Fam T f with
    | int v logs roots => rw [hr] at h; simp only at h; split_ifs at h <;> cases h
    | no => rw [hr] at h; cases h
    | undecided qs' =>
      rw [hr] at h
      simp only at h
      split_ifs at h with h'
      · cases h; rfl
      · cases h
    | internalError => rw [hr] at h; cases h
    | notYetImplemented => rw [hr] at h; cases h
  | relation w => rw [hc] at h; cases h
  | failed => rw [hc] at h; cases h

/-- **H-B11** (`Exp.risch_unknown_local_imp`, text unchanged: as amended by ADR 0006's I-1, without
`hreg`). **Proved here from S4** (`b1Fam_correct`): `runUW_of_logBelowExp` is generic in the
oracle, so on P11a towers `runUW b1Fam` is `runUWith b1Fam`, and `runUWith_local_imp` takes any
`OracleCorrect` family. -/
theorem rischN_unknown_local_imp {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good := by
  obtain ⟨hreg, hr⟩ := rischN_unknown_runUW h
  exact runUWith_local_imp b1Fam b1Fam_correct.toOracleCorrect T hT hreg f qs
    (by rw [← runUW_of_logBelowExp b1Fam T hT f]; exact hr) ρ

/-- **H-B12** (`Exp.risch_unknown_local_iff`, text unchanged: as amended by I-1, without `hreg`).
**Proved here from S4**, as H-B11, with `runUWith_local_iff`. -/
theorem rischN_unknown_local_iff {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good := by
  obtain ⟨hreg, hr⟩ := rischN_unknown_runUW h
  exact runUWith_local_iff b1Fam b1Fam_correct.toOracleCorrect T hT hreg f q
    (by rw [← runUW_of_logBelowExp b1Fam T hT f]; exact hr) hs htop ρ

/-- **H-B13** (replaces the lemma `risch_eq_risch'`): on a regular tower the algorithm is the run
with B1. (`risch_eq_rischP11a` is **retired**: on P11a towers B1 decides questions P11a's
heuristic leaves undecided, so the two runs differ; the local corollary no longer needs it.) -/
theorem rischN_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    rischN T f = rischB T f := sorry

/-! ## R1, R2: root extraction (a separate item) -/

/-- **R1. Root extraction is complete** (statement for sign-off; its proof is the gate for R2). -/
def NthRootComplete : Prop :=
  ∀ (k N : ℕ) (u : Lvl k), 0 < N → u ≠ 0 →
    (∃ (z : Lvl k) (c : ℚ), c ≠ 0 ∧ z ^ N = (c : Lvl k) * u) →
    ∃ z, nthRootC k N u = some z ∧ ∃ c : ℚ, c ≠ 0 ∧ z ^ N = (c : Lvl k) * u

/-- **R2 (follow-up, gated on a proof of R1):** with R1, B1's "no root found" may answer `no`.
The statement the upgrade needs: if `b1Target` gives `(m, N, u)` and no root is found, the
question is unsolvable. -/
theorem noRoot_no (hR : NthRootComplete) {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (η α : Lvl j) (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := sorry

end Risch.B1
````

## Appendix B: the draft's tests (`~/scratch/adr7/DraftTests.lean`, verbatim)

````lean
import Draft7

/-!
# ADR 0007 draft v1: sanity tests and checklist controls (evaluated, `#guard`)

Expected answers come from machine-checked facts where cited (`Test/UnknownIffControl.lean`,
`Test/UnknownIffExample.lean`). Under the lead's condition, "no root found" is `undecided`.
-/

namespace Risch.B1.DraftTests

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def t : Lvl 1 := Lvl.t 0
-- ℚ(x)(e^{x²})
def G1 : Tower 1 := T0.snoc (.exp (x ^ 2))
def XG : Lvl 1 := Lvl.up x
def g : Lvl 1 := Lvl.t 0
-- the §10 tower ℚ(x)(eˣ)(φ), φ = exp(x/2 + e^{−x})
def P2 : Tower 2 := T1.snoc (.exp (X / 2 + t⁻¹))
def X2 : Lvl 2 := Lvl.up X
def φ : Lvl 2 := Lvl.t 1

def ans {j : ℕ} : ExpLogDerivAns (Lvl j) → String
  | .yes m _ => s!"yes {m}"
  | .no => "no"
  | .undecided => "undecided"

/-! ## D1 root extraction: positive and negative controls -/
#guard (nthRootC 0 2 ((x + 1) ^ 2)).isSome
#guard (nthRootC 0 2 (4 * (x + 1) ^ 2)).isSome
#guard (nthRootC 0 2 x).isNone
#guard (nthRootC 0 3 ((x + 1) ^ 2)).isNone
#guard (nthRootC 1 2 (t ^ 2 * (X + 1) ^ 2 / X ^ 4)).isSome
#guard (nthRootC 1 2 t).isNone
#guard (nthRootC 1 2 t⁻¹).isNone
-- degenerate: N = 0, u = 0
#guard (nthRootC 0 0 (x + 1)).isNone
#guard (nthRootC 0 2 0).isNone

/-! ## D3/D4: the plan's inputs, the condition, and one control per exit -/
-- degenerate: α = 0 is `yes 0` (z = 1)
#guard ans (b1At 0 T0 1 0) == "yes 0"
-- §10: m = −1/2 (the m ∉ ℤ exit): no
#guard ans (b1At 0 T0 1 (-1 / 2)) == "no"
-- honest control for the m ∉ ℤ exit, §12: yes, m = 1
#guard ans (b1At 0 T0 1 1) == "yes 1"
-- M-1: yes, m = 1;  M-1 variant α = x: m = 1/2, no
#guard ans (b1At 1 T1 (2 * X) (2 * X)) == "yes 1"
#guard ans (b1At 1 T1 (2 * X) X) == "no"
-- spanQ-none exit: α = 1/x², ∫ = −1/x: no;  honest control α = 1/(x+1): yes 0 (z = x + 1)
#guard ans (b1At 0 T0 1 (1 / x ^ 2)) == "no"
#guard ans (b1At 0 T0 1 (1 / (x + 1))) == "yes 0"
-- THE CONDITION: no root found is undecided. qT4 (proved unsolvable): undecided, not no
#guard ans (b1At 1 T1 (2 * X) (-1 / 2)) == "undecided"
#guard ans (b1At 0 T0 1 (1 / (2 * (x + 1)))) == "undecided"
-- root sums: undecided
#guard ans (b1At 0 T0 1 (1 / (x ^ 2 + 1))) == "undecided"
-- not-elementary exit: over ℚ(x)(e^{x²}) with η = 1, α = e^{x²}: ∫ not elementary, no
#guard ans (b1At 1 G1 1 g) == "no"
-- honest control: α = 2x = D(e^{x²})/e^{x²}: yes 0
#guard ans (b1At 1 G1 1 (2 * XG)) == "yes 0"

/-! ## Recursion (D4): a question whose α needs B1 one level down -/
-- one level down, ∫ φ asks §10's question, which B1 decides (m ∉ ℤ); so B1 at P2 answers no,
-- while B1 with the shipped run below (non-recursive) leaves it undecided
#eval ans (b1At 2 P2 (P2.D (X2 ^ 3)) φ)
#eval ans (b1Core P2 (P2.D (X2 ^ 3)) φ (integrateWith expFam P2 (P2.D (X2 ^ 3)))
  (integrateWith expFam P2 φ))

end Risch.B1.DraftTests
````

## Appendix C: the path test (`~/scratch/adr7/DraftPathTest.lean`, verbatim)

`Draft7` is `Draft.lean` compiled as a module (`lake env lean -o .lake/build/lib/lean/Draft7.olean`,
from a temporary copy in the worktree root, which `lean -o` requires).

````lean
import Draft7

/-!
# ADR 0007 draft v1: the end-to-end path test and the recursion test (evaluated, `#guard`)

`V1`: the tower `ℚ(x)(eˣ)(e^{x²})(ψ = e^{b₀})`, `b₀ = −x²/2 − eˣ/((1 − 2x)·e^{x²})` (a variant of
`H-unknown-T4`'s `b₀`). The shipped run answers `unknown` on `∫ψ` (one cited question at the
degree-bound site, decided by no shipped stage); B1 decides it by its `m ∉ ℤ` exit, with no root
extraction, so the switched algorithm answers `notElementary` under the lead's condition.
-/

namespace Risch.B1.DraftPathTest

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x
def θ : Lvl 1 := Lvl.t 0
def T3 : Tower 2 := T1.snoc (.exp (X ^ 2))
def φ3 : Lvl 2 := Lvl.t 1
def θ3 : Lvl 2 := Lvl.up θ
def X3 : Lvl 2 := Lvl.up X
def b0 : Lvl 2 := -(X3 ^ 2) / 2 - θ3 / ((1 - 2 * X3) * φ3)
def V1 : Tower 3 := T3.snoc (.exp b0)
def ψ : Lvl 3 := Lvl.t 2
def X4 : Lvl 3 := Lvl.up X3

def res {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown (.parametricLogDeriv qs _) => s!"unknown {qs.length}"
  | .unknown _ => "unknown other"
  | .invalidTower _ => "invalidTower"

def ans {j : ℕ} : ExpLogDerivAns (Lvl j) → String
  | .yes m _ => s!"yes {m}"
  | .no => "no"
  | .undecided => "undecided"

-- the shipped algorithm: unknown, one question
#guard res (risch V1 ψ) == "unknown 1"
-- the switched algorithm (path test: every stage of B1 computed): notElementary
#guard res (rischN V1 ψ) == "notElementary"
-- recursion: a question over V1 whose α = ψ; one level down ∫ψ needs B1 itself
#guard ans (b1At 3 V1 (V1.D (X4 ^ 3)) ψ) == "no"
#guard ans (b1Core V1 (V1.D (X4 ^ 3)) ψ (integrateWith expFam V1 (V1.D (X4 ^ 3)))
  (integrateWith expFam V1 ψ)) == "undecided"

end Risch.B1.DraftPathTest
````

## Appendix D: the native recursion test (checklist item 8)

`~/scratch/adr7/rec/rec_test.sh`:

````bash
#!/bin/bash
# ADR 0007 checklist item 8: native test of B1's recursion one level down.
# usage: rec_test.sh EXPECTATIONS   (lines: ID MODE EXPECTED-ANSWER)
# Runs ~/scratch/adr7/b1run on corpus/explog.json for each line (1,800 s, 12 GB each), prints
# the answer and wall time, and exits 1 if any answer differs from the expectation.
EXP=$(realpath "$1"); cd ~/scratch/wt-partBadr || exit 2
fail=0
while read -r id mode want; do
  [ -z "$id" ] && continue
  s=$(date +%s.%N)
  got=$(python3 scripts/proclimit.py --secs 1800 --rss-mb 12000 -- ~/scratch/adr7/b1run corpus/explog.json "$id" "$mode" 2>/dev/null | cut -d' ' -f3-)
  e=$(date +%s.%N); t=$(printf '%.1f' "$(echo "$e - $s" | bc)")
  if [ "$got" = "$want" ]; then echo "ok   $id $mode: $got (${t} s)"; else echo "FAIL $id $mode: got '$got', expected '$want' (${t} s)"; fail=1; fi
done < "$EXP"
[ $fail = 0 ] && echo "recursion test passed" || echo "recursion test FAILED"
exit $fail
````

Expectations (`expect.txt`):

```
H-unknown-V1 rec no
H-unknown-V1 norec undecided
H-unknown-V1 ship unknown (1)
H-unknown-V1 b1 notElementary
```

Negative control (`expect_neg.txt`):

```
H-unknown-V1 rec undecided
```

The runner's new modes (`~/scratch/adr7/B1Run.lean`, in its `main` function; the rest of the runner is the
measurement runner described under "Performance"):

````lean
          if mode == "rec" || mode == "norec" then
            -- B1's recursion one level down (ADR 0007 checklist item 8): the question
            -- `α = m·η + Dz/z` over the entry's tower with `η = D(x³)` and `α = f`. `rec` asks
            -- the recursive family (`b1At`, whose integrations one level down consult B1 itself);
            -- `norec` asks `b1Core` with `expFam` one level down (no recursion).
            let η := T.D (Lvl.x n ^ 3)
            let a := if mode == "rec" then b1At n T η f
              else b1Core T η f (integrateWith expFam T η) (integrateWith expFam T f)
            IO.println s!"{id} {mode} {ansStr a}"
            return 0
````
