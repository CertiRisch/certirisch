# ADR 0007: Part B, option B1: answering the cited questions by integrating one level down

**Date:** 2026-11-07
**Status:** **signed off (lead, 2026-11-07), draft v3** (`94078c4`), after the review of v1
(`notes/reviews/2026-11-07-adr7.md`) and the targeted re-review of v2
(`notes/reviews/2026-11-07-adr7-v2.md`: no High or Medium findings). What is signed off, and the
condition that holds: "Sign-off", below. Next: the proof plan (a proposal, at the end).
- **The Lean draft:** `~/scratch/adr7/Draft.lean` (Appendix A, verbatim).
- **Its tests:** `DraftTests.lean` (Appendix B) and the path test `DraftPathTest.lean` (Appendix C).
- **The native recursion test:** Appendix D.
- **The statement check and its negative control:** Appendix E.
- **H-1's negative control:** `R2Refute.lean`, Appendix F.
- **P4's stage statements (signed off 2026-11-07, `9640d44`):** Appendix G; the section "P4: the stage statements of R1's proof".
- **The D3-branch change (no root found answers `no`; signed off 2026-11-07, branch `d3-noroot`):** the section "D3: no root found answers no"; its open conjecture: the section "D3: open conjecture".
- **Branch:** `partB-adr`, on `main` at `ea2eae0` (Part A, `bc84cd1`; I-1, `2564c47`).

**v2 at a glance** (each item: the review finding and where it is resolved):

| finding | resolution |
|---|---|
| H-1: R2 lacks `¬ IsLogDerivRadical η` | added; the review's refutation kept as a negative control (Appendix F) |
| M-1: B1 alone can lose decisions | the combined family `combFam` (D4c) is the family the switch uses; S6 (correct), S7 (decides everything either family decides), for sign-off |
| M-2: fate table incomplete | completed below: the bridge and `isRegularTower_of_risch_unknown`, the kernel exit theorems, every test whose expectation comes from `risch`, the lemma-map rows |
| L-1: adopt the review's proofs | S1–S5, H-B9 and H-B13 are proved in the draft by the review's proofs (attribution below); the statement check confirms each proves its v1 text exactly |
| L-2 to L-7 | fixed (see the review note's resolutions) |

**v3 at a glance** (the re-review of v2):

| finding | resolution |
|---|---|
| L-1: `isRegularTower_of_risch_unknown`'s route; a false claim about `Adr6Statements` | the route is case analysis on `checkTower` with `checkTower_ne_failed` (the bridge covers only cited `unknown`s); proved in the draft (`isRegularTower_of_rischN_unknown`, the re-review's proof); the false claim dropped; RISCH-79's row fixed |
| L-2: the statement check cannot see binder kinds | `#same_binders` added to this ADR's statement check (Appendix E); its negative control gains the binder-kind change, which now fails; for `Test/Adr6Statements.lean`: a follow-up (it changes a repo test, so it goes through the local-CI gate) |
| L-3: prose docs on `unknown` | a follow-up, fixed when the switch lands (Follow-ups) |
| L-4: small points | the stray corpus-table cell fixed; row 1's estimate labelled as a revision; the variants' claim now cites the re-review's run with the combined family |
| I-1: adopt the R2 proof | adopted (attribution below): **R2 now depends only on R1**. The D3-branch change stays a separate sign-off, gated on R1 |
| I-2: run-level monotonicity may be provable | a follow-up |
| I-3: two failure-site rows cite still-unproved H-B1, H-B2 | known; in the proof plan |

## Sign-off (lead, 2026-11-07)

Recorded on draft v3 (`partB-adr` at `94078c4`; Lean text: Appendix A).

1. **Definitions:** D1–D7 (`monicRoot`, `rootFrac`, `nthRootC`; `IntOut`, `integrateWith`;
   `logProd`, `denList`, `b1Target`, `b1Core`; `b1At`, `b1Fam`, `b1Below`; `rischB`, `rischW`, and
   `risch := rischW`, in the draft `rischN`) **and D4c, `combFam`**.
2. **Statements:** the lead's instruction says "the 23 statements (S1–S7, R1–R2, H-B1–H-B13 as
   listed)". **The list names 22:**
   - S1–S7: `notElem_exit`, `b1Target_none`, `b1Core_correct`, `b1Fam_correct`, `b1At_undecided`,
     `combFam_correct`, `combFam_decides`;
   - R1 `NthRootComplete` (a `Prop`-valued definition) and R2 `noRoot_no`;
   - H-B1–H-B13: `rischN_sound`, `rischN_ne_internal`, `rischN_unknown_sound`,
     `rischN_ne_unknown_of_logTower`, `rischN_correct_logTower`, `rischN_correct`,
     `rischN_correct_of_check`, `rischN_correct_logTower_of_check`, `rischN_cited_undecided`
     (H-B9, changed text), `rischN_unknown_iff`, `rischN_unknown_local_imp`,
     `rischN_unknown_local_iff`, `rischN_eq_rischB`.
   - **Proof status:**
     - R2 is proved, from R1 alone.
     - S1–S5, H-B9 and H-B13 are proved by proofs adopted from the reviews (attribution in
       "Statements").
     - S6, S7, H-B11 and H-B12 are proved.
     - **Unproved:** H-B1–H-B8, H-B10 and R1.
   - **Plus the three proved helpers** (lead, 2026-11-07, confirming the count):
     - the bridge `rischN_unknown_runUW`;
     - `combFam_undecided`;
     - `isRegularTower_of_rischN_unknown`.

     So **25 statements are signed off**: the 22 named, plus these three. The statement check
     (Appendix E) covers 24 of them, all but R1, which is a definition.
3. **The oracle switch to `combFam`**, with its completed fate table ("Statements": headline
   fates, the tests and kernel theorems, the lemma-map rows).
4. **The condition holds.** "No root found" and a failed final check answer `undecided` until
   root-extraction completeness (R1) is proved. The D3 upgrade to `no` (R2's use) is a **later,
   gated sign-off**.
5. **Follow-ups recorded** ("Follow-ups"):
   - combining inside the recursion (A3);
   - run-level monotonicity (I-2);
   - the binder check for `Test/Adr6Statements.lean` (L-2);
   - the prose fixes at the switch (L-3);
   - also: the D3-branch change, and pinning the corpus towers.

**Inputs:**
- ADR 0006 "Part B" (the options, the spike plan and its exit criteria);
- the spike report `notes/research/partB-spike.md` (branch `partB-spike`), and its code in `Spike/`
  on that branch;
- the lead's decision (2026-11-07): **B1, on one condition**, below;
- the review of v1 (`notes/reviews/2026-11-07-adr7.md`) and the lead's instructions on it
  (2026-11-07).

## Decision (lead, 2026-11-07) and the condition

- **B1:** the cited element-form questions `α = m·η + Dz/z` are answered by integrating `η` and `α`
  one level down with the run itself, then using S1 (ADR 0006) and root extraction.
- **The condition:** until root extraction is proved complete (R1), **"no root found" answers
  `undecided`, not `no`**. The upgrade to `no` (R2) is a follow-up, gated on a proof of R1.
- **The combined family (lead, after the review, M-1):** the switch uses the shipped oracle's answer
  when it decides, and B1's otherwise (D4c).

**What the condition costs (measured):**
- `qT4` is the question behind the corpus's original `unknown`, `H-unknown-T4`. It is decided only
  by root extraction: its `ℚ`-system has the integer solution `m = 0`, and then `z² = c·e^{−x}` has
  no root.
- So under the condition, **`H-unknown-T4` stays `unknown`** until R2. The spike's `notElementary`
  there used the upgraded answer.
- B1's gains under the condition are the questions its other exits decide: a non-integer `m`, no
  solution of the system, or `α` not elementary one level down (see "What changes", and the
  measurements).

## Context

- The spike (`notes/research/partB-spike.md`) prototyped B1 as an `ElemOracleFam`, the oracle
  interface P11b's run already takes (`runUW orc`).
- Its soundness rests on S1, not on provenance (option B2) or the constant-coefficient theorem.
  Proved there:
  - the linear-system exits (`b1_system`, `b1_m_unique`, `b1_no_of_spanQ_none`,
    `b1_no_of_m_not_int`);
  - the not-elementary exit (`notElemExit`, for `expFam` one level down).
- Every run-level theorem P11b proved is **generic in the oracle**: `runUW_sound`, `runUW_total`,
  `runUW_int_check` and `runUW_cited` take any `OracleCorrectAll` family.
  - The `unknown` iff's right side is the true-oracle run (`runUW_trueOracle_int_iff`), independent
    of the run's oracle.
  - So the switch needs one new fact, **`OracleCorrectAll combFam`** (S6, from S4 and the shipped
    `expFam_correct_all`), and not a re-proof of the run.
  - **In v2 both S4 and S6 are proved** (S4 by the review's proof, L-1).

## Decisions proposed

- **A1. The B1 oracle** (D1–D4): root extraction, integration one level down, the answer at one exp
  step, recursion on the level.
- **A2. The switch without touching ADR 0006's signed-off texts** (D5–D7).
  - A new checked run `rischB`: the run with the combined family.
  - A new tower-checked wrapper `rischW` (as `rischV`).
  - `risch := rischW`.
  - `rischV`, `risch'`, and every statement ADR 0005 and ADR 0006 signed off about them stay, true
    and unchanged. The fates below are for statements about `risch`.
- **A3. Recursion on the level** (D4, ADR 0006 review I-5).
  - One level down, the run consults B1 itself, at levels `< j`.
  - Levels `≥ j` are never consulted there, and answer `undecided` in the family passed down
    (`b1Below`), which keeps the definition well-founded.
  - B1's own recursion uses B1 alone. Combining it with the shipped oracle at the lower levels too
    is possible (it would let B1 decide more), but it is not proposed: it changes D4 and S4's
    induction. **An open choice for the lead.**
- **A4. Root sums stay `undecided` in B1.** A certificate with root sums carries irrational residues
  (the producer splits rational ones off, `restQ`).
  - Deciding those needs `CC_9_3_1` (deferred, below).
  - Under A6 the shipped oracle still answers there where it can (Lemma 7.3.1, `cheapYes`).
- **A5. The element form stays.** `PLDQ.Good`, `yesOkX`, `boundExpX` and the local iff are
  unchanged. Form (3) was proved a valid degree bound in the spike, but is not adopted: it would
  change signed-off definitions, for one site only.
- **A6. The combined family** (D4c; new in v2, review M-1, lead).
  - The shipped oracle's answer when it decides, B1's otherwise. The switch uses it (D5).
  - **The oracle never loses a decision** (S7): it agrees with the shipped oracle wherever that one
    decides, and decides everything B1 decides.
  - **Not claimed:** that the *run* with the combined family decides every integral the shipped run
    decides.
    - That would need the run to be monotone in its oracle, which is not stated. A question the
      shipped oracle leaves undecided, which the run then works around, could now get a
      different, decided answer.
    - It is checked empirically instead: on the corpus, the P14 inputs and every test whose
      expectation comes from `risch`, the answers are unchanged (below).

## Definitions for sign-off (Lean text: Appendix A)

| | names | what |
|---|---|---|
| D1 | `monicRoot`, `rootFrac`, `nthRootC` | root extraction up to a rational constant: some `z` with `z^N = c·u`, `c ∈ ℚ*`, or `none`; recursive over the levels (monic roots of the reduced numerator and denominator, the leading coefficient one level down). `monicRoot`'s answer is checked (`r^N = p`) |
| D2 | `IntOut`, `integrateWith` | integrate one level down with a given oracle family (`runUW`), the certificate checked as in `risch'` |
| D3 | `logProd`, `denList`, `b1Target`, `b1Core` | the ℚ-system (`spanQ` on `(v_η, θ₁, …, θⱼ, 1)`), then root extraction; **"no root found" is `undecided`** (the condition) |
| D4 | `b1At`, `b1Fam`, `b1Below` | B1 by strong recursion on the level (`termination_by j`) |
| **D4c** (v2) | `combFam` | **the combined family**: `expFam`'s answer when it decides, `b1Fam`'s otherwise |
| D5 | `rischB` | the run on every tower with **`combFam`** (v1: `b1Fam`), certificate checked (as `risch'` with `expFam`) |
| D6 | `rischW` | `checkTower`, then `rischB` (as `rischV`) |
| D7 | `risch := rischW` | the switch (in the draft: `rischN`, to avoid the name clash) |

**Sanity tests** (Appendix B; 38 `#guard`s, all pass; 34 s interpreted, against `main` at
`ea2eae0`):
- **D1:** positive and negative root-extraction controls, and `N = 0`, `u = 0`.
- **D3/D4:**
  - §10 **no**; §12 **yes** `m = 1`; M-1 **yes** `m = 1`, and its variant **no**;
  - one honest control per "no" exit (below);
  - the condition: `qT4` and `½·log(x+1)` answer `undecided`;
  - root sums answer `undecided`;
  - `α = 0` answers `yes 0`.
- **D4's recursion over P2:** `#guard`s, where v1 had `#eval`s (L-5). v1's comment there was wrong:
  the non-recursive form also answers `no`, because the shipped run one level down already decides
  `∫φ`. The test whose answer *needs* the recursion is T4b's (Appendix C, item 8).
- **D4c, both directions:**
  - The shipped oracle decides and B1 does not: the review's four root-sum rows, and the
    condition's `½·log(x+1)`. The combined family gives the shipped answer.
  - B1 decides and the shipped oracle does not: `η = 2x, α = x` over `ℚ(x)(eˣ)`. The combined
    family gives B1's `no`.
  - Neither decides (`qT4`): `undecided`.
  - Both decide: they agree.

## Statements for sign-off (Appendix A)

**Stage statements.** S1–S5 are proved by proofs adopted from the review (L-1).
- **Attribution:** written by a forked agent of the review session
  (`~/scratch/review-adr7/mod/S1Port.lean` and `Proofs.lean`; transcript
  `4edbdc71…/subagents/agent-a77693ca3843a7ff9.jsonl`), and compiled and axiom-checked by the
  reviewer.
- **Copied verbatim**, with only the names changed (primes dropped, `notElem_exit'` →
  `notElem_exit`, `b1Target_none'` → `b1Target_none` inside S3, `b1Core_correct'` →
  `b1Core_correct` inside S4).
- **Axioms:** each depends on `propext`, `Classical.choice` and `Quot.sound` only (`~/scratch/adr7/Ax2.lean`: all 13 proved statements of v2 (S1–S7 with the helper, the bridge, H-B9, H-B11, H-B12, H-B13); the controls `rischN_sound` and `noRoot_no` show `sorryAx`, as they should).

| | statement | status |
|---|---|---|
| S1 | `notElem_exit`: for any correct family one level down, `α` not elementary there ⇒ unsolvable | proved (review) |
| S2 | `b1Target_none`: `b1Target`'s `none` is a correct no, on root-sum-free checked certificates | proved (review) |
| S3 | `b1Core_correct`: `b1Core` meets `OracleCorrectAll`'s per-question spec, given a correct family one level down | proved (review) |
| S4 | `b1Fam_correct`: `OracleCorrectAll b1Fam`, by strong induction on the level from S3 with `b1Below j` | proved (review) |
| S5 | `b1At_undecided`: **if** B1 leaves a question undecided, then one of: `η` not integrated one level down; a certificate with root sums; `α`'s integration one level down undecided; no root found or the final check failing. **One direction only** (v1 said "exactly": L-2). Its last case holds vacuously when `nthRootC` returns `none` | proved (review) |
| **S6** (v2) | `combFam_correct`: `OracleCorrectAll combFam`, from `expFam_correct_all` and S4 | proved |
| **S7** (v2) | `combFam_decides`: where the shipped oracle decides, the combined family gives its answer; and if either family decides, the combined family does | proved |
| (helper) | `combFam_undecided`: the combined family is `undecided` only where both are | proved |
| (v3) | `isRegularTower_of_rischN_unknown`: **any** `unknown` answer of `rischN` means a regular tower (`Exp.isRegularTower_of_risch_unknown`'s text, `risch` read as `rischN`) | proved (re-review's case analysis) |

**The statement check** (Appendix E; `stmt/DraftStmtCheck.lean`, generated by `stmt/gen.py`).
- **The method:** each statement's text is copied verbatim and proved by the draft lemma of the
  same name, plus `type_of% copy = type_of% draft := rfl`. This is the method of
  `Test/Adr6Statements.lean`.
- **The statements v2 left unchanged are copied from draft v1** (`Draft_v1.lean`). So the check
  confirms that the adopted proofs prove the v1 texts exactly. These are S1–S5, H-B1–H-B8, H-B10,
  H-B11, H-B12 and H-B13: 17 statements.
- **The statements v2 or v3 changed or added are copied from the current draft:** H-B9, R2, S6, S7,
  the bridge, `combFam_undecided` and `isRegularTower_of_rischN_unknown` (7).
- **Binder kinds (v3, re-review L-2):** `rfl` ignores binder kinds. So each pair is also compared by
  `#same_binders`, which fails unless the binders agree in number, kind and name (instance
  binders' generated names excepted).
- **Result:** all 24 pass, with the binder comparison (exit 0).
- **Negative control** (`stmt/neg.py`): 8 perturbed copies all fail. Three copies pass, as they
  should: the unmodified copy, a whitespace-only change, and the binder-kind change with every
  `#same_binders` removed (which shows that `rfl` alone is blind to it). Three of the eight
  perturbations are weakenings that only the `rfl` comparison catches, and one is the binder-kind
  change that only `#same_binders` catches. The perturbations:
  - an extra hypothesis on S3;
  - S4 weakened to `OracleCorrect`;
  - S1's `η` and `α` swapped;
  - v1's H-B9 text in place of v2's;
  - v1's R2 text (no `hηr`);
  - S7's second conjunct dropped;
  - H-B13 with an extra hypothesis;
  - `b1Target_none`'s explicit `T` made implicit (v3).

**Headline fates under the switch** (M-2: complete). The texts are copied from
`Risch/Structure/Switch.lean`, with `risch` read as `rischN`.

| item | fate | text | proof route / evidence |
|---|---|---|---|
| H-B1 `risch_sound` | kept | unchanged | `rischW`'s branches; `runUW_sound` with S6 |
| H-B2 `risch_ne_internal` | kept | unchanged | `runUW_total`, `runUW_int_check` with S6 |
| H-B3 `risch_unknown_sound` | kept | unchanged | `runUW_undecided` with S6 |
| H-B4 `risch_ne_unknown_of_logTower` | kept | unchanged | on log towers the oracle is never consulted (`runX` branch of `runUW`) |
| H-B5 `risch_correct_logTower` | kept, with `hreg` | unchanged | H-B1, H-B4, `exists_realization` |
| H-B6 `risch_correct` | kept, with `hreg` | unchanged | H-B1, `exists_realization` |
| H-B7, H-B8 (C1, C2) | kept | unchanged | H-B6, H-B5, `checkTower_regular_iff` (ADR 0006's S6) |
| H-B9 `Exp.risch_cited_undecided` | **restated**, proved | **changed**: every cited question is one `expLogDerivX` **and** `b1At` left undecided (v1: `b1At` only; today's text: `expLogDerivX` only) | `runUW_cited combFam`, then `combFam_undecided` (the review's proof, extended to the combined family) |
| H-B10 `Exp.risch_unknown_iff` | kept | unchanged | `runUW_trueOracle_int_iff` (oracle-independent) |
| H-B11, H-B12 (local corollary) | kept, proved | unchanged (as amended by I-1, without `hreg`) | the bridge, then `runUW_of_logBelowExp combFam` (generic in the oracle) and `runUWith_local_imp`/`_iff` with `combFam_correct.toOracleCorrect` |
| bridge `rischN_unknown_runUW` (new) | new, proved | regularity and `runUW combFam T f = .undecided qs` from an `unknown` answer | case analysis on `checkTower` and `runUW` |
| `Exp.isRegularTower_of_risch_unknown` (I-1's helper, RISCH-79) | **kept**, proved for `rischN` | unchanged | `isRegularTower_of_rischN_unknown` (v3): case analysis on `checkTower`, with `checkTower_ne_failed` for the `failed` branch. **Not** the bridge (v2 said so, wrongly: re-review L-1): the lemma covers every `UnknownReason`, the bridge only cited questions |
| lemma `risch_eq_risch'` | **replaced** | `rischN_eq_rischB` (H-B13) | `rischW`'s regular branch (the review's proof) |
| lemma `risch_eq_rischP11a` | **retired** | — | false after the switch (B1 decides questions P11a's heuristic leaves); used only by the local corollary's old proofs (`Switch.lean:159, :170`) |
| ADR 0006's H2 for `risch` (`invalidTower` exactly on irregular towers) | **missed by this table**; found at the switch (P3), stated as `rischW_invalidTower_iff` and signed off (lead, 2026-11-07) | `rischV_invalidTower_iff`'s text with `rischV` read as `rischW` | `checkTower_regular_iff`, `rischB_ne_invalidTower`, `checkTower_ne_failed` |

The P11b totality headline (`risch_ne_internal`) and the ADR 0006 statements on `rischV` are
untouched.

**The H2 gap (found at P3).** The table was built from `Switch.lean`'s signed-off statements, but
the README also claimed ADR 0006's H2 for `risch`, citing `rischV_invalidTower_iff`, a lemma about
`rischV`. After the switch that citation no longer covered `risch`, and no row said so. The lead
(2026-11-07): record the miss, and **check future fate tables against the README's claims as well as
against the signed-off statements**.

**Tests and kernel theorems whose expectation comes from `risch`** (M-2, rule 14).
- **The method:** each file was run with every `#guard` on `risch` followed by the same guard on
  `rischN`, the switched algorithm with the combined family (`~/scratch/adr7/fates/gen.py`; 40
  guards in 8 files). All 8 copies pass (exit 0, under `proclimit`).
- **Negative control:** a `rischN` guard with its expected answer flipped fails, in two files:
  `IrregularTower` (`invalidTower` → `notElementary`) and `P10cAccept` (`notElementary` →
  `integral`). Both exit 1.
- **Results:**

| file | what it asserts about `risch` | fate under the switch | evidence (v2) |
|---|---|---|---|
| `Test/Kernel/ExitExamples.lean` | three `decide +kernel` theorems (Gaussian, `eˣ/x`: `notElementary`; `eˣ(1+x)`: `integral`, `v = x·eˣ`), three consequences through `risch_sound` | kept: the same answers; the kernel reduces the combined family | the review's `KernelN.lean` (the file with `rischN` for `risch`; its `end` line fixed), rerun on
v2 (combined family): all three `decide +kernel` theorems check, exit 0, 86 s, peak 13.1 GB (the
file's recorded peak today: 13.0 GB; the review, on v1: 84 s, 12.3 GB) |
| `Test/LocalIffPositive.lean:554, :634` | `TM`: `integral` with `v = φ3·ψM` (relies on the shipped `cheapYes`); `TS`: `notElementary` | kept (automatic for `TM` now: the shipped oracle's answer is used where it decides) | the review's `LIPN.lean`, with its two `rischN` `#eval`s turned into `#guard`s, rerun on v2: exit 0,
1,267 s. `rischN TM fM` is `integral` with `v = φ3·ψM`, `rischN TS fS` is `notElementary`, and
the file's own guards pass |
| `Test/UnknownIffExample.lean:388` | `risch T4 ψ` is `unknown`, citing `qT4` | kept under the condition (neither oracle decides `qT4`); **flips at R2** to `notElementary` (rule 14 record then) | all guards pass, original and `rischN` (1 duplicated; 541 s) |
| `Test/P10bPath.lean` (16 guards) | exp-tower answers through P10b's path | kept | all guards pass, original and `rischN` (16 duplicated; 76 s) |
| `Test/P10cTotality.lean` (13) | P11b-switch totality guards (`integral` with certificates) | kept | all guards pass, original and `rischN` (13 duplicated; 81 s) |
| `Test/P10cProducer.lean` (5) | log tower `notElementary`; `invalidTower` on an irregular tower | kept | all guards pass, original and `rischN` (5 duplicated; 8 s) |
| `Test/P10cAccept.lean` (2) | `notElementary` / `integral` (accept and its control) | kept | all guards pass, original and `rischN` (2 duplicated; 22 s) |
| `Test/LogPartFast.lean` (1) | `integral` | kept | all guards pass, original and `rischN` (1 duplicated; 128 s) |
| `Test/IrregularTower.lean` (1), `Test/StructureCheck.lean` (1) | `invalidTower` | kept (`rischW` checks the tower first, as `rischV`) | all guards pass, original and `rischN` (1 duplicated; 5 s); all guards pass, original and `rischN` (1 duplicated; 551 s) |
| `Scripts/SlowTests.lean` | the same inputs as `P10cAccept` and `IrregularTower`, timed | kept (same inputs as above) | through those two files |
| `Scripts/ExpCorpus.lean` | the corpus runner (`risch T f`) | kept: corpus answers unchanged except the recorded flip | the corpus pass below |
| `Test/ExitStatements.lean` | statement copies of `risch_correct`, `risch_unknown_iff`, `risch_unknown_sound` | kept: texts unchanged (H-B6, H-B10, H-B3); re-pointed at the new `risch` when the switch lands | the fate rows above |
| `Test/Adr6Statements.lean` | ADR 0006's texts (H1–H6 on `rischV`, and the stage statements) and the local corollary's two texts (it does **not** hold `isRegularTower_of_risch_unknown`'s statement; v2 said so, wrongly: re-review L-1) | kept: the `rischV` texts are untouched; the local corollary's texts unchanged (H-B11, H-B12) | the fate rows above |

**Lemma-map rows** (M-2; `scripts/check_lemma_map.py` will force these when the switch lands):

| row | today | after the switch |
|---|---|---|
| RISCH-78 (P11-iff, global form) | cites `Risch.Exp.risch_cited_undecided` | the same name, with H-B9's changed text; note the text change and the combined family |
| RISCH-79 (the local corollary) | cites `risch_unknown_local_imp`/`_iff` and `isRegularTower_of_risch_unknown` | the same names: the local corollary re-proved through the bridge, `isRegularTower_of_risch_unknown` by case analysis on `checkTower` (`checkTower_ne_failed` for `failed`; v3, re-review L-1); status unchanged (`proved`) |
| RISCH-89 (P11b headlines for `risch'`) | says "`risch` now is [`risch'`] (`Risch.risch_eq_risch'`)" | **false after the switch**: reword to "`risch'` stays as stated; `risch` is now `rischW` (`risch_eq_rischB`, ADR 0007)" |
| new row | — | ADR 0007: `combFam`, S1–S7, R1, R2 (`proposed` until proved in `Risch/`; R2 proved from R1) |

## R1, R2: root extraction (a separate item)

- **R1 `NthRootComplete`** (statement for sign-off; no proof yet): if `c·u` is an `N`-th power for
  some `c ∈ ℚ*`, `nthRootC` finds an `N`-th root of some `c′·u`.
  - **Evidence:** the spike's fuzz (784 positive cases at levels 0–1, `N = 2, 3`, 0 failures;
    negative families 0 wrongly accepted). Also the review's fuzz on the draft's definitions: 400/400,
    including the `N > 1` root path.
  - **Proof route:** uniqueness of reduced fractions (monic denominator, coprime; `RatFn.IsReduced`);
    monic `N`-th roots in `Poly K` through `toPoly` and Mathlib's `Polynomial`; induction on the
    level for the leading coefficient.
- **R2 `noRoot_no`:** with R1, "no root found" is a correct `no`, at an `η` that is not a radical's
  log-derivative. **Proved from R1 in v3** (re-review I-1), so it depends only on R1.
  - **Attribution:** the proof is `~/scratch/review-adr7v2/mod/R2Proof.lean` (187 lines), adopted
    verbatim with its helpers (namespace `R2P`).
    - It was written by a forked agent of the re-review session
      (`bb247094…/subagents/agent-a13f6e8cc08408084.jsonl`).
    - The reviewer compiled it, read it, and checked its type, binders and axioms.
  - **The route** is the first review's sketch:
    - `b1_m_unique` (with `hηr`) forces `m′ = c 0`;
    - `N·(α − m·η) = Du/u`, from `den ∣ denList` and the log-derivative of a product of zpows;
    - `D(z^N/u) = 0`, so `z^N = q·u` with `q ∈ ℚ*` (regularity: the constants are rational);
    - `N > 0` and `u ≠ 0`, then R1.
  - **v2 adds `hηr : ¬ IsLogDerivRadical η`** (review H-1). Without it the statement is false: it
    implies `¬ NthRootComplete`.
    - The counterexample: `η = α = 1/(2x)` over `ℚ(x)`. Every hypothesis holds, yet `m = 1`, `z = 1`
      solves the question.
    - Kept as a negative control in `R2Refute.lean` (Appendix F), adopted from the review.
    - It proves that v1's text refutes R1, and that the counterexample's `η` is a radical's
      log-derivative (`2η = Dx/x`), so v2's `hηr` excludes exactly that case. Both use the standard
      axioms only.
  - **The upgrade itself changes D3's last branch** from `undecided` to `no`. **That is a
    definition change, for its own sign-off, gated on a proof of R1** (the lead's condition). It
    stays correct with `hηr`, because S3 already assumes it.
  - With R2, `H-unknown-T4` becomes `notElementary` (shown in the spike), and
    `Test/UnknownIffExample.lean:388` flips.
  - **Appendix F (v3):** `v1_text_implies_v2` links v1's text to v2's statement. They differ only
    by `hηr`, so `hηr` is exactly what separates the refutable text from the proved one.

## Deferred research item: `CC_9_3_1` (proved 2026-11-10: see "`CC_9_3_1` proved" below)

- **Statement:** the constant-coefficient structure theorem, in Rosenlicht's parametric form with
  Bronstein's rational coefficients. The Lean text is in the spike, `Spike/Statements.lean`.
  - Over constants `C ⊇ ℚ`: if `Dv = Σₖ γₖ·DUₖ/Uₖ` with `γₖ` ℚ-independent, every `DUₖ/Uₖ` is a
    ℚ-combination of the `wᵢ`, and `v` is the matching `C`-combination of the `θᵢ` plus a constant.
  - No source states it: Bronstein p.283 has its `s = 1` case, and Rosenlicht 1976 Thm 2 (p.490)
    its one-step version.
- **What it would close:** B1's root-sum case (A4). A certificate whose root sums leave an
  irrational residual would then answer `no`, proved.
- **Our reading, not proved** (v2: L-3): once R2 is in, root sums would be the main source of
  `undecided` left on regular towers. Two more cases remain:
  - `η` not integrated one level down. `η = Db` always has an elementary integral, but the run one
    level down may still answer `undecided`.
  - `α`'s integration one level down undecided. Reducing that to lower-level root sums needs an
    induction we have not stated.
- **Route:** extend the tracked cores (`exists_liouville_form_*_tracked`, which already allow
  constant coefficients) to Rosenlicht's parametric descent with the `uᵢ` tracked, plus a
  rationality step (Lemma 9.3.1-type).
- **Estimate:** 1,500–3,000 lines (guess), widened by the P10 yardstick (Estimates). Not scheduled.

## What changes for users

- **Answers.**
  - `unknown` now cites only questions both the shipped oracle and B1 left undecided (H-B9).
  - Every question either family decides becomes a decided answer of the oracle (S7). See A6 for
    what this does and does not say about the run.
  - **The existing corpus does not change** under the condition.
    - The 115 exp-corpus entries measured in v1 (`corpus/explog.json`: the ids `S-`, `H-`, `X-`,
      `B-`, `R-exp-`, `R-log-` that build exp or log towers) give the same answer in both modes.
    - That is 82 `integral`, 31 `notElementary`, 1 `unknown` (`H-unknown-T4`, as above), and 1
      timeout at 600 s in both modes (`S-issue23948`; at 1,800 s: the quiet pass below).
    - v2's combined family on the same entries: the same answers on all 115, in both modes (v2 pass, below).
    - No flip between `integral` and `notElementary` (rule 14), and no `unknown` decided.
  - **The corpus now has 116 exp entries** (L-7). The new one, `H-unknown-T4b` (T4b below; named
    `H-unknown-V1` in v1, renamed for L-6), was added as a constructed input (lead, 2026-11-07). It
    is the switch's **recorded flip**:

    | entry | expected | answer today (`risch`) | answer after the switch (`rischN`) | why |
    |---|---|---|---|---|
    | `H-unknown-T4b` | `notElementary` (presumed) | `unknown`, 1 question, at the degree-bound site, `q.j + 2 = n` (checked: path test, native `cite` mode) | `notElementary` | the shipped oracle leaves the cited question undecided; B1 answers it **no** by its `m ∉ ℤ` exit (`b1_no_of_m_not_int`); no root extraction, so under the condition |

    - It is an `unknown → notElementary` change, not an `integral`/`notElementary` flip, so rule
      14's stop does not apply. It is recorded here as rule 14 asks for changed answers.
    - **Its expected answer is `presumed`.** The steps are proved: `b1_no_of_m_not_int` in the
      draft, and the local corollary on `main`, whose site and level hypotheses are now checked for
      this input (L-7). But the argument for this input is not machine-checked end to end.
    - The review notes it can be upgraded once the switch lands, with S6 proved and H-B1 to follow.
    - **How it was added:** through `scripts/make_expcorpus.py` (hand-written entries). Only its
      record was spliced into `corpus/explog.json`, because a full regeneration is not
      byte-identical: some Rubi entries come out with a different but equivalent tower from
      SymPy, with the same expected answers.
      - **The drift varies by run.** The first comparison showed six entries (`R-exp-1079`,
        `-1116`, `-1128`, `-1162`, `R-log-403`, `-423`); a later one (v2) showed only
        `R-log-403` and `-423`.
      - The review could not reproduce it, because regeneration writes repo files.
    - **Lead's decision (2026-11-07):** pin those six towers so regeneration is reproducible, as
      a separate small task after this ADR's sign-off, with no answer changes. Because the drift
      varies, that task should check several regenerations, not one; other entries may drift
      too.
- **Gain example** (an `unknown` the switch decides): `H-unknown-T4`'s tower with `b₀` changed.
  - **T4b:** `ℚ(x)(eˣ)(e^{x²})(ψ = e^{b₀})`, `b₀ = −x²/2 − eˣ/((1 − 2x)·e^{x²})`, `∫ψ`.
    - The shipped algorithm answers `unknown`, citing one question at the degree-bound site, two
      levels below the top.
    - The switched one answers `notElementary`: the shipped oracle leaves the question undecided,
      and B1's `m ∉ ℤ` exit decides it, with no root extraction, so under the condition.
    - This is the path test (checklist item 5).
  - **The same holds for three variants**, with `−x²/2` replaced by `x²/4`, `x²/3` and `x³/6`:
    `unknown` shipped, `notElementary` switched. With `3x/2` both answer `unknown`: its question
    needs a root, so it waits for R2.
  - v1's native runs had B1 alone (`~/scratch/adr7/variants.json`). **The re-review reproduced
    them with the combined family** (v2's `b1run`, `~/scratch/review-adr7v2/variants/`):

    | variant | ship | combined |
    |---|---|---|
    | `x²/4` | `unknown (1)` | `notElementary` |
    | `x²/3` | `unknown (1)` | `notElementary` |
    | `3x/2` | `unknown (1)` | `unknown (1)` |
    | `x³/6` | `unknown (1)` | `notElementary` |
  - These are `unknown → notElementary` changes, not rule 14 flips. T4b is in the corpus; the other
    variants are not.
- **Cost:** two integrations one level down per question the shipped oracle leaves undecided,
  nested once per exp level by B1's recursion (measurements below).

## Performance of the recursion (measured)

Native runs (`~/scratch/adr7/b1run`), linked by hand against the objects of
`lake build expcorpus`; `lakefile.toml` is not changed.
- **The modes:**
  - `ship`: `runUW expFam`, today's `risch'`;
  - `b1`: `rischB`. In v1 that is the run with B1 alone; in v2, with the combined family.
- **Limits:** each run used `scripts/proclimit.py`, with 600 s per corpus entry, 1,800 s per P14
  input, and 12 GB.
- **Passes:** v1 ran two passes, with the same settings: 6 runs in parallel (4 for the slow
  entries) on the 32-core machine. Load is the 1-minute load average, sampled every 60 s
  (`~/scratch/adr7/meas/load.log`).

- **First pass (busy), v1**, 2026-11-06, 23:31–23:59. Mean load 8.0, minimum 0.95, maximum 13.9.
  - Most of it was this session's own work: the corpus pass and the P14 pass ran at the same time
    (12 runs).
  - Another session ran `Test/Kernel/ExitExamples.lean` at the start (`meas/load_start.txt`).
  - C03, C28 and the slow pass were stopped for local CI and not finished.
- **Second pass (quiet), v1**, as the lead asked, 2026-11-07, 02:22–03:48, after the I-1 local CI
  run.
  - Start load 0.5, with no other Lean or CI jobs (`meas/load_start_quiet.txt`).
  - Mean load 3.7, median 2.6, maximum 6.8: the pass's own runs (at most 6).
  - The P14, slow and corpus parts ran one after another.
- **v2 pass (combined family)**, 2026-11-07: 09:59–10:37, the same settings (6 runs in parallel). Start load 0.3, with no other Lean or CI
  jobs (`v2/load_start_native.txt`). During the pass the load was 2.2–4.5 (`uptime` between the
  parts; the minute logger was not running). That is this session's own work: the pass, plus up to
  three interpreted test runs at a time (the path test, the kernel examples, `LocalIffPositive`,
  and the test-file reruns), so the v2 timings are a little noisier than the v1 quiet pass.

**The corpus** (115 exp entries in v1, 600 s each). The answers are identical in both modes and in
both v1 passes (82 `integral`, 31 `notElementary`, 1 `unknown`, 1 timeout).

| pass | ship, total | b1, total | b1 / ship | entries with b1 > 10% slower (ship > 1 s) |
|---|---|---|---|---|
| v1 busy | 613.8 s | 618.3 s | +0.7% | 2: `H-log-over-exp` 2.73 → 3.03 s, `R-log-423` 3.61 → 3.98 s |
| v1 quiet | 594.3 s | 592.4 s | −0.3% | none |
| v2 (combined), 115 entries | 606.5 s | 605.6 s | −0.1% | none |

- Totals leave out the timeout `S-issue23948` (600 s in both modes).
- The two busy-pass entries are noise. `R-log-423` is a log tower, where the oracle is never
  consulted (H-B4), and neither entry is slower in the quiet pass.
- Slowest in the quiet pass, ship vs b1:
  - `S-hexp-logx2`: 216.6 vs 213.9 s;
  - `R-exp-1161`: 92.0 vs 92.8 s;
  - `H-nested-exp`: 79.7 vs 79.2 s;
  - `R-exp-1198`: 75.1 vs 74.7 s.
- **The slow entries at 1,800 s (v1 quiet pass):**
  - `S-hexp-logx2`: 211.9 s ship, 212.0 s b1, `notElementary` in both;
  - `S-issue23948`: times out in both modes (peak 93 MB, so it is time, not memory).
- **The 116th entry, `H-unknown-T4b`**, was measured separately (item 8). v1: ship 40.4 s, b1
  40.7 s. v2: ship 42.6 s (`unknown`, 1 question), combined 42.7 s (`notElementary`): the only answer that
  differs in the v2 corpus pass, as recorded.

**The P14 slow inputs** (`notes/p14-slow-inputs.md`; `~/scratch/adr7/p14.json`; 1,800 s each). The
answers are identical in both modes and all passes: M1, M3, M5 and M-C-int `integral`; M2, M4 and M6
`notElementary`.

| input | busy: ship | busy: b1 | quiet: ship | quiet: b1 | quiet b1 / ship | v2: ship | v2: combined |
|---|---|---|---|---|---|---|---|
| M1 | 94.8 s | 95.5 s | 93.2 s | 93.7 s | +0.5% | 94.7 s | 95.4 s |
| M2 | 52.4 s | 51.3 s | 51.2 s | 51.5 s | +0.6% | 51.4 s | 51.8 s |
| M3 | 219.5 s | 217.3 s | 213.8 s | 213.9 s | +0.0% | 217.2 s | 218.2 s |
| M4 | 182.1 s | 179.2 s | 176.5 s | 174.7 s | −1.0% | 178.2 s | 181.4 s |
| M5 | 334.6 s | 338.7 s | 329.0 s | 328.1 s | −0.3% | 333.9 s | 328.8 s |
| M6 | 294.3 s | 291.3 s | 286.3 s | 287.4 s | +0.4% | 292.0 s | 287.2 s |
| M-C-int | 869.4 s | 858.8 s | 853.7 s | 841.2 s | −1.5% | 853.5 s | 844.5 s |
| C03 | stopped | stopped | > 1,800 s | > 1,800 s | — | not run | not run |
| C28 | stopped | stopped | > 1,800 s | > 1,800 s | — | not run | not run |

**Reading.**
- On every input that finishes, B1 costs nothing measurable: −1.5% to +0.7% in v1, inside the
  run-to-run spread. With the combined family (v2): −1.6% to +1.8% on
  P14 and −0.1% on the corpus, the same picture under a busier machine.
- **The reason:** on these inputs the oracle is consulted rarely or never. The questions are cheap
  next to the run, and the recursion (A3) only nests where an exp level asks a question.
  - With the combined family, B1 runs only where the shipped oracle is undecided.
- C03 and C28 time out in both modes in v1, so they say nothing about B1. They stay P14's problem
  and were not rerun in v2.
- The cost of the recursion itself shows up only where questions nest. No corpus or P14 input
  makes B1 call itself.
  - Checklist item 8 measures it natively on T4b's recursion question: v1, 90.8 s recursive against 89.5 s without (+1.5%); v2, 92.6 s against 91.6 s
    (+1.1%).

## Pre-sign-off checklist (CLAUDE.md), run on draft v3

**What v3 changed, and what that means for the reruns.**
- **v3 changes no definition.** It adds three proofs: R2, `isRegularTower_of_rischN_unknown`, and
  Appendix F's link. It also adds the statement check's binder comparison.
- **The draft's generated C is byte-identical to v2's** (`cmp` of `Draft7.c`).
- So the native results (corpus, P14, the recursion test) and the interpreted path test carry over
  from v2 unchanged.
  - Two independent v2 runs of the path test passed: this session's, 36.8 min; the re-review's,
    2,146 s.
  - The re-review also reran the recursion test and the corpus on v2.
- **Rerun on v3:**
  - the compile (9 `sorry`s: H-B1–H-B8, H-B10);
  - the axioms (`~/scratch/adr7/Ax3.lean`: the 15 proved statements, the standard three only;
    controls `rischN_sound`, `rischN_unknown_iff`: `sorryAx`);
  - the draft's tests: 38 `#guard`s, 33 s;
  - the statement check with binders, and its negative control;
  - Appendix F;
  - the failure-site check, and its negative control.

The items below are as in v2, except where marked v3.

**1. Rule 9c table.** B1 takes no witnesses: everything is computed from the question.

| stage | input | kind |
|---|---|---|
| `combFam T η α` (v2) | `T`, `η`, `α` | problem data: the question the run asks (the run fixes it; `runUW_cited`); passed unchanged to `expFam` and, if it is undecided, to `b1Fam` |
| `b1At j T η α` | `T`, `η`, `α` | problem data, as above |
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
| `η = 0` or `η` a radical's log-derivative (irregular step) | excluded by `OracleCorrectAll`'s hypothesis; `rischW` refuses irregular towers first | S4's and S6's statements; the spike's filtered fuzz (`b = log(eˣ+1)` discarded); the review's `Adv.lean` (outside the hypotheses: `η = 0`, `η = 1/x`, each answer correct or `undecided`) |
| `η` a radical's log-derivative in **R2** | excluded by v2's `hηr` | `R2Refute.lean` (Appendix F): without `hηr`, R2 refutes R1 |
| `N = 0`, `u = 0` in root extraction | `none` | two `#guard`s |
| empty logs, no `θ` (level 0) | the system is `(v_η, 1)` | §10, §12 `#guard`s at level 0 |
| constant `u` (`N = 1`, `u = 1`) | root `1` | §12 `#guard` (`yes 1`, `z = 1`) |
| a zero witness `z` | refused by the final check | `b1Core`'s check; S3 |
| root sums in a certificate | B1: `undecided`; combined: the shipped answer where it decides | `#guard`s on `1/(x²+1)` (B1 `undecided`) and the D4c rows (combined `yes 1`, `yes 2`, `no`, `yes 1`) |
| both families undecided | `undecided` | `#guard ans (combFam T1 (2 * X) (-1 / 2)) == "undecided"` (`qT4`) |
| characteristic `p`, zero derivation | not applicable: `Lvl` has characteristic 0 and the tower's derivation | — |

**3. Honest-input controls**, one per "no" exit:

| exit | rejecting input | honest control (not rejected) |
|---|---|---|
| `m ∉ ℤ` | §10 `α = −1/2`: no | §12 `α = 1`: yes 1 |
| system has no solution | `α = 1/x²`: no | `α = 1/(x+1)`: yes 0 |
| `α` not elementary one level down | `α = e^{x²}` over `ℚ(x)(e^{x²})`: no | `α = 2x`: yes 0 |
| no root found | `qT4`, `½·log(x+1)`: B1 **`undecided`** (the condition) | `α = 1/(x+1)`: yes 0 |
| the combined family's `no` from the shipped oracle | `η = 1`, `α = 1/(x²+1)`: no | `η = α = 1/(x²+1)`: yes 1 |
| the combined family's `no` from B1 | `η = 2x`, `α = x` over `ℚ(x)(eˣ)`: no | `η = α = 2x`: yes 1 |

**4. No unstated signatures.** Every definition has a stated lemma:
- D1: R1;
- D2: S1;
- D3: S2, S3;
- D4: S4, S5;
- D4c: S6, S7;
- D5–D7: H-B1–H-B13.

**5. Path coverage.**
- `combFam`'s branches: the shipped oracle decides (S7's first part, `expFam_correct_all`), or it
  is undecided and B1 answers (S4).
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
- **End-to-end path test** (`~/scratch/adr7/DraftPathTest.lean`, `#guard`s, evaluated): T4b
  (above), the real target class: a question the shipped run leaves `unknown`.
  - `risch T4b ψ` (shipped) is `unknown` with 1 question, at the degree-bound site with
    `q.j + 2 = 3` (new in v2, L-7).
  - On that cited question the shipped oracle answers `undecided` and the combined family `no`
    (new in v2).
  - `rischN T4b ψ` (switched) is `notElementary`. Every stage is computed, and none is supplied:
    both integrations one level down, the `ℚ`-system, and the `m ∉ ℤ` exit.
  - **The recursion:** a question over T4b with `α = ψ` (`η = D(x³)`).
    - One level down, `∫ψ` needs B1 itself.
    - Recursive `b1At` answers **no**.
    - The same question with `expFam` one level down (no recursion) answers `undecided`.
  - All 6 `#guard`s pass on draft v2 (interpreted; exit 0, 36.8 min under the v2 pass's load; v1's 4
    took 27 min on a quiet machine).
- **The draft compiles** against `ea2eae0` (`lake env lean -o …/Draft7.olean`, exit 0). Its
  warnings are 9 `sorry`s (H-B1–H-B8, H-B10) and style-linter notes. Draft v1 had 17, v2 had 10.

**6. Stand-ins:** none. Every test computes every stage.

**7. Failure-site table.**

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| a `yes` with a wrong `(m, z)` | a false solution | `b1Core_correct` (the final check) |
| the not-elementary exit | a false no | `notElem_exit` |
| `b1Target = none` | a false no | `b1Target_none`, `b1_no_of_spanQ_none`, `b1_no_of_m_not_int` |
| a wrong answer one level down | a false no or yes by recursion | `b1Fam_correct` |
| no root found | (none: `undecided`) | `b1At_undecided` |
| the combined family's answer (v2) | a false no or yes from either family | `combFam_correct` (from `expFam_correct_all` and `b1Fam_correct`) |
| the combined family losing a shipped decision (v2) | a decided answer turning `undecided` | `combFam_decides` |
| R2 at a radical `η` (v2) | a false no after the upgrade | `noRoot_no` (its new hypothesis; negative control in Appendix F) |
| the run's certificate check | `internalError` | `rischN_ne_internal` |
| an irregular tower | wrong answers with a new constant | `rischN_sound` (through `rischW`'s check, `checkTower_regular_iff`) |

`python3 scripts/check_failure_sites.py notes/decisions/0007-partB-integration-oracle.md --section
"Pre-sign-off checklist (CLAUDE.md), run on draft v3" --draft ~/scratch/adr7/Draft.lean`:

```
ok   row a `yes` with a wrong `(m, z)`: b1Core_correct
ok   row the not-elementary exit: notElem_exit
ok   row `b1Target = none`: b1Target_none, b1_no_of_spanQ_none, b1_no_of_m_not_int
ok   row a wrong answer one level down: b1Fam_correct
ok   row no root found: b1At_undecided
ok   row the combined family's answer (v2): combFam_correct, expFam_correct_all, b1Fam_correct
ok   row the combined family losing a shipped decision (v2): combFam_decides
ok   row R2 at a radical `η` (v2): noRoot_no
ok   row the run's certificate check: rischN_ne_internal
ok   row an irregular tower: rischN_sound, rischW, checkTower_regular_iff
failure-site check passed (10 rows, draft /home/claude/scratch/adr7/Draft.lean)
```

- **Negative control:** the same ADR against a draft with `combFam_decides` renamed
  (`~/scratch/adr7/Draft_neg.lean`) fails, exit 1: `FAIL row the combined family losing a shipped
  decision (v2): names no theorem/lemma of the draft; undeclared: combFam_decides`.
- **Rerun on v3:** the same 10 rows pass (R2's row now cites a proved `noRoot_no`), and the
  negative control fails again, exit 1.
- **The check also caught a defect in this table's first v2 draft:** the R2 row cited a hypothesis
  name and a file in its cell, neither a declaration. The row was reworded.

**8. Native test of B1's recursion one level down** (added for this ADR, lead 2026-11-07; stays in
this ADR's checklist only, lead 2026-11-07).
- **Why:** the path test checks the recursion only interpreted, and no corpus or P14 input makes
  B1 call itself (see "Performance").
- **What:** `~/scratch/adr7/rec/rec_test.sh` (Appendix D) runs the native runner `b1run` on
  `corpus/explog.json`, 1,800 s and 12 GB per run, and compares each answer with a fixed
  expectation. Its modes ask the question `η = D(x³)`, `α = f` over the entry's tower:
  - `rec`: the recursive family, `b1At`, whose integrations one level down consult B1 itself;
  - `norec`: `b1Core` with `expFam` one level down, no recursion;
  - `cite` (new in v2, L-7): the shipped run's cited questions, with site and level.
- **Result** on `H-unknown-T4b`, built against `main` at `ea2eae0` with draft v2: start load 0.3 (the first part of the v2 native pass).

  ```
  ok   H-unknown-T4b rec: no (92.6 s)
  ok   H-unknown-T4b norec: undecided (91.6 s)
  ok   H-unknown-T4b ship: unknown (1) (41.2 s)
  ok   H-unknown-T4b b1: notElementary (40.6 s)
  ok   H-unknown-T4b cite: degreeBound j=1 n=3 (41.0 s)
  recursion test passed
  ```

  - The recursion decides a question that the non-recursive family leaves `undecided`.
  - Its cost here is +1.1% (v1: +1.5%).
  - `b1` is now the combined family (v2), and `cite` confirms the cited question's site and level.

- **Negative control:** the same script with the expectation `H-unknown-T4b rec undecided`:
  `FAIL H-unknown-T4b rec: got 'no', expected 'undecided' (93.0 s)`, exit 1.

## Estimates

The line counts are guesses, and estimates in this project have been low by up to an order of
magnitude (ADR 0006 "Calibration", the P10 yardstick: about 1,200 lines estimated, 7,200–12,250
actual). v1 skipped that calibration (L-4). The data point from this review cuts the other way: the
stage proofs (S1–S5) took about 210 lines, against row 1's 600–1,000.
- **Row 1 is a revision** (v2, from that data point; not a review finding): 600–1,000 lines in
  v1, now 400–800.
- R2's proof took 187 lines (re-review) against row 4's 50–150. Those were the upgrade's lines, so
  row 4 now covers only the D3-branch change and its tests.

| item | lines (guess) | widened (P10 yardstick, up to ×10) | weeks (guess) |
|---|---|---|---|
| D1–D7 into `Risch/B1/` with S1–S7 (all proved in the draft now) | 400–800 | up to 4,000–8,000 | 1–2 |
| the switch: H-B1–H-B13 on the generic run theorems, tests, flips (rule 14) | 300–800 | up to 3,000–8,000 | 1–2 |
| R1 (root extraction complete) | 500–1,200 | up to 5,000–12,000 | 1–4 (ADR 0006 had 2–4; the spike's main risk, medium) |
| R2's D3-branch change (R2 itself proved in v3), after R1 | 50–150 | up to 500–1,500 | — |
| **total without `CC_9_3_1`** | **1,250–2,950** | **up to 12,500–29,500** | **3–8** |

- The weeks are focused person-weeks, as in ADRs 0003–0006.
- Calendar pace has run far ahead of them (ADR 0006).

## Follow-ups (recorded, not done here)

- **A3, combining inside the recursion:** let B1's recursion one level down use the combined family
  too, so that B1 decides more. It changes D4 and S4's induction. Its own sign-off.
- **I-2, run-level monotonicity:** that the run with the combined family decides every integral the
  shipped run decides. Not claimed (A6).
  - The re-review's reading (`sdStage`, `bdStage`, `logDeriv3`, `Risch/P11b/Exec.lean:488–612`):
    a decided answer in place of `undecided` widens the special-denominator and degree bounds, or
    replaces a cited question by a checked solution.
  - That suggests it may be provable. Not attempted.
- **L-2, the binder check in `Test/Adr6Statements.lean`:** the same `#same_binders` comparison as
  this ADR's statement check.
  - Plus a binder-kind perturbation in `scripts/test_adr6_statements.py`.
  - A repo test change, so it goes through the local-CI gate, on its own branch.
- **L-3, the prose on `unknown`, fixed when the switch lands.** After the switch, `unknown` needs
  both the heuristic and B1 to leave a question undecided (H-B9). Fix:
  - `README.md:226–228` ("comes only from a failure of Bronstein's §7.3 … heuristic");
  - the module docstring of `Risch/Structure/Switch.lean` (lines 13–16);
  - `PLAN.md:424, :483, :498`;
  - `notes/paper-notes.md:132`.
- **The D3-branch change (R2's upgrade),** gated on a proof of R1: its own sign-off.
- **The corpus in the local-CI gate** (lead, 2026-11-07; after the switch lands): run
  `scripts/run_expcorpus.py` as part of `scripts/ci_local.sh`, so answer changes are caught at the
  gate and not by a manual run. It is a checker change (CLAUDE.md sign-off list), so it is proposed
  to the lead first.
- **Pin the corpus towers** (lead, 2026-11-07): after this ADR's sign-off, with no answer changes.
  The drift varies by run.
- **Merging under the gate lock and a pre-flight** (proposed 2026-11-08 after option 2's merge
  hit two problems; **both signed off by the lead, 2026-11-08**, then **reduced in scope** by the
  lead). **Being implemented now, by the main session:** merging after taking the lock
  (`gate_merge.sh`, without the docs-only re-merge) and pre-flight tier 0. **Deferred:** the
  docs-only re-merge, the §5.1 amendment, and pre-flight tier 1. Until the re-merge exists, any
  move of `main` during the gate means a re-run, as now. The signed-off design, in full:
  - **Why:**
    - local CI on `bf12fef` failed after 11 minutes at the lemma-map step. New signed-off
      statements had no `proved` row, because `check_lemma_map.py` had run before they were added.
    - while the gate ran on `1a7e4e4` and then `826371d`, `main` moved twice (ADR 0009 docs, then
      G0-Q S1 code). The merge had to be redone and gated a third time.
  - **`scripts/ci_local/gate_merge.sh BRANCH`:**
    - take `$CI_LOCAL_DIR/lock` (`RISCH_GATE_LOCK_HELD`, honoured by `ci_local.sh`);
    - fetch, merge in a fresh detached worktree, run pre-flight tier 0, run `ci_local.sh`;
    - on a pass, fetch again: push if `main` is unchanged; if it moved docs-only, re-merge and push
      (*deferred*); if it moved with code, refuse and report;
    - release the lock on every exit.
  - **§5.1 amendment** (*deferred*; `notes/ci-local.md`): a record also covers a merge whose tree differs from
    the recorded tree only in documentation (`docs_only.sh` prints `docs-only`).
  - **CLAUDE.md rule 12:** code merges go through `gate_merge.sh`; docs-only merges are unchanged.
  - **The wrapper's self-test** (`scripts/test_gate_merge.sh`), with a scratch bare `origin` and a
    stub gate. Negative controls:
    1. a second wrapper waits for the lock;
    2. a code move during the gate means no push, and the lock is released;
    3. a move touching only `notes/lemma-map.md` counts as code;
    4. a failing step means no push, and the record is kept;
    5. after SIGTERM the lock is free;
    6. a pre-flight failure means no container starts.

    Positive controls:
    7. a docs-only move is re-merged and pushed (*deferred*, with the re-merge);
    8. no move: one push;
    9. no deadlock inside the wrapper, while a plain `ci_local.sh` still waits;
    10. close-on-exec of the lock fd.
  - **`scripts/ci_local/preflight.sh`, two tiers:**
    - **tier 0, no build:** the `sorry`/`admit` check, `check_imports.py`, and the new
      `check_lemma_map.py --text-only` (signed-off statements have `proved` rows; headlines; IDs of
      superseded rows).
    - **tier 1** (*deferred*)**, an incremental build from the author's branch build:** the axiom audit, the full
      lemma-map check, and the `Test/*Statements.lean` files. Their control scripts stay in the gate.
  - **The pre-flight's controls:**
    - a `sorry`, a missing import, a statement without a `proved` row (bf12fef's error replayed), a
      removed headline row and a bad superseded ID each fail;
    - the honest repository passes;
    - `--text-only` skips the existence checks, shown by an unknown name passing.
  - **Estimate:** about 1.5 days. Afterwards `test_ci_local.sh`, `test_docs_only.sh` and both
    `make_negctl.sh` controls.

## Review

- **v1:** reviewed 2026-11-07 (rule 10). The report and its resolutions are in
  `notes/reviews/2026-11-07-adr7.md`.
  - One High finding (H-1, R2), two Medium (M-1, M-2), seven Low (L-1–L-7); all resolved in v2.
- **v2:** a targeted re-review, 2026-11-07, covering the combined family, R2, the fate table and the
  adopted proofs. The report and its resolutions are in `notes/reviews/2026-11-07-adr7-v2.md`.
  - **No High or Medium findings.** Four Low (L-1–L-4) and three informational (I-1–I-3).
  - Resolved in v3, or recorded as follow-ups (above).

## The B1 proof plan (approved by the lead, 2026-11-07)

**Approved, with P4 in parallel with P2–P3 in a second session, after P1.** The lead's additions:
- **Before P4 starts:** its stage statements (the intermediate lemmas of R1's proof) are written as
  Lean statements for the lead's sign-off, as for the 9.3.1 timebox.
- **P4's stop trigger:** if the proof shows root extraction is incomplete as defined, stop and
  report. Don't change the definition.
- **P3 carries the L-3 prose fixes** (README, PLAN, `Switch.lean`'s docstring, paper-notes) and the
  rest of the switch's to-do list.

The plan as proposed:

A timebox in four stages, each on its own branch in its own worktree, with each merge to `main` through
the local-CI gate (rule 12). **At each stage's limit, stop and report** whatever state it is in.

**What the evidence says about size.**
- The headlines H-B1–H-B8 and H-B10 are a mechanical port. `main` proves the same texts for
  `risch'` (`Risch/P11b/Spec/Headlines.lean:46–116`, about 80 lines) and `rischV`
  (`Risch/Structure/Statements.lean:388–451`).
  - Each is one generic run theorem (`runUW_sound`, `runUW_no`, `runUW_undecided`, `runUW_total`,
    `runUW_int_check`, `runUW_trueOracle_int_iff`) applied to `expFam` with `expFam_correct_all`.
  - For B1 the family is `combFam`, with S6 (proved).
- **R1 is the risk:** a new proof about `nthRootC`'s three layers (`monicRoot`, `rootFrac`, the
  recursion over levels), with no template in the repo.

| stage | content | exit criteria | timebox |
|---|---|---|---|
| **P1. Library port** (no behaviour change) | D1–D4c, S1–S7, R2 and the helpers into `Risch/B1/*.lean`, verbatim from Appendix A (rule 4: one definition or theorem per commit); `Test/B1Tests.lean` (Appendix B); `Test/Adr7Statements.lean` (Appendix E, with `#same_binders`) and its negative-control script; lemma-map rows | `lake build` green; `scripts/check_axioms.sh` clean (standard three); `check_imports.py`, `check_lemma_map.py` pass; the statement check and its negative control pass; the tests pass; **`risch` unchanged** (no corpus or test answer changes) | 1 working day |
| **P2. The headlines for `rischW`** (no switch yet) | `rischB`, `rischW` in the library; H-B1–H-B8 and H-B10 proved for `rischW` by the `risch'`/`rischV` route with `combFam`; H-B9, H-B11–H-B13 moved from the draft | every H-B statement proved, standard axioms; the statement check compares each to its signed-off text, with binders; no `sorry` | 1 working day |
| **P3. The switch** | `risch := rischW`; `Switch.lean`'s theorems re-pointed (H-B9's changed text); `risch_eq_risch'` replaced by `risch_eq_rischB`, `risch_eq_rischP11a` retired; `Test/ExitStatements.lean` and the `risch`-dependent tests (the fate table) run on the new `risch`; lemma-map RISCH-78, -79, -89; the prose (L-3); the corpus results with the recorded flip | local CI passes (kernel exit theorems within their memory cap; the full suite); corpus: only `H-unknown-T4b` changes (`unknown → notElementary`), no `integral`/`notElementary` flip (**rule 14: stop and report before committing any such flip**); `README`/`PLAN` updated | 1 working day, plus the CI run |
| **P4. R1, root extraction complete** | `NthRootComplete` for `nthRootC`: unique reduced form (`RatFn.IsReduced`), monic `N`-th roots in `Poly K` through `toPoly`/Mathlib `Polynomial` (uniqueness of monic roots in characteristic 0), induction on the level for the leading coefficient | R1 proved, standard axioms, in `Risch/B1/`; **or**, at the limit, a report: which layer is done, which lemma blocks, and a revised estimate | **3 working days, hard limit** |

**Stop-and-ask conditions, in every stage:**
- a signed-off definition or statement needs any change;
- a test's expected answer changes outside the recorded flip;
- an `integral`/`notElementary` flip (rule 14);
- a proof needs an axiom beyond the standard three;
- the kernel exit theorems exceed their memory cap after the switch.

**P1 status (2026-11-07; branch `b1-port`).** Done, before merging to `main`; the merge's local CI
record is in `notes/ci-runs/`.
- **The port:** D1–D4c, S1–S7, R2 and the helpers are in `Risch/B1/` (`Root`, `Integrate`,
  `System`, `Core`, `Recursion`, `Comb`, `NoRoot`), verbatim from Appendix A.
  - 39 declarations, one per commit (rule 4). Each commit builds its module, and each file's first
    commit adds its import to `Risch.lean`.
- **Tests and tooling:**
  - `Test/B1Tests.lean` (Appendix B against the library): 38 `#guard`s pass.
  - `Test/Adr7Statements.lean`: the 9 signed-off texts P1 covers (S1–S5 from v1; S6, S7,
    `combFam_undecided` and R2 from v3), each checked by type and `#same_binders`.
  - Its negative control `scripts/test_adr7_statements.py`, in the full suite: 7 perturbations
    fail and 3 honest copies pass, among them the binder-kind case that only `#same_binders`
    catches.
  - Lemma-map rows RISCH-99 to RISCH-105 (R1: `todo`, P4).
- **Checks run:**
  - `lake build`: green, 3,011 jobs.
  - `scripts/check_axioms.sh`: passed, 5,826 declarations, the standard three only.
  - `check_imports.py`: passed, 223 files.
  - `check_lemma_map.py`: passed. 161 proved rows; 82 signed-off statements, which includes check
    3b on `Test/Adr7Statements.lean`.
  - The `fullsuite.sh` self-test: passed.
- **`risch` is unchanged:** `Risch/B1/` is new code that nothing outside it uses yet.

**P2 status (2026-11-07; branch `b1-headlines`).** Done, before merging to `main`; the merge's
local CI record is in `notes/ci-runs/`.
- **Definitions:** D5 `rischB` and D6 `rischW` are in `Risch/B1/Run.lean`, verbatim from
  Appendix A. `risch` is unchanged: the switch (D7) is P3.
- **Headlines:** in `Risch/B1/Headlines.lean`, all proved, no `sorry`, the standard three axioms:
  - H-B1–H-B13, the bridge and `isRegularTower_of_rischN_unknown`, stated for `rischW` under the
    names `rischW_*` (the signed-off texts name `rischN`, which is `rischW` by D7's definition);
  - the route is the plan's. `rischB`'s lemmas on regular towers are `risch'`'s with `combFam` and
    S6. H-B4 (never `unknown` on log towers) goes through `runUW_of_logBelowExp` and
    `runUWith_logTower`, which are generic in the oracle. `rischW`'s are `rischV`'s;
  - H-B10 is proved by `runUW_trueOracle_int_iff` with `isRegularTower_of_rischW_unknown`;
  - 22 declarations, one per commit (rule 4).
- **The statement check:** `Test/Adr7Statements.lean` now covers 24 signed-off texts.
  - The 15 new copies keep the signed-off text with `rischN`; D7 is copied verbatim into the test.
  - Each is checked against its `rischW_*` lemma by type and `#same_binders`.
  - Its negative control gains 4 perturbations: 3 positive and 11 negative controls pass. The
    perturbations:
    - D7 pointed at `rischV`, a forgery that breaks every proof;
    - H-B1 with an extra hypothesis, caught only by `rfl`;
    - H-B9 as v1, caught only by `rfl`;
    - the bridge's `T` made explicit, caught only by `#same_binders`.
  - Each was checked to fail at the intended line.
- **`check_lemma_map.py` check 3b** gains `STATEMENT_RENAMED`: in `Adr7Statements.lean`, a
  `rischN_*` statement must cite `rischW_*`, and that lemma needs a `proved` row.
  - It has 4 new negative controls (one a forgery) and a positive control.
  - A stale rename is an error, so the entry must go when P3 renames the lemmas to `risch_*`.
- **Lemma map:** RISCH-106 (D5, D6, `rischB`'s lemmas) and RISCH-107 (the headlines), both `proved`.
- **Tests:**
  - `Test/B1RunTests.lean`: `rischW`'s branches, 8 `#guard`s, 2 s. They cover `invalidTower` on an
    irregular tower and the run's answers on regular ones. Two flipped guards fail.
  - `Test/B1PathTest.lean`: Appendix C's path test on the library. `risch T4b ψ` is `unknown 1`;
    `rischB` and `rischW` give `notElementary`. It takes 12m52s interpreted, so it is timed in
    `scripts/run_tests.py` with a 1,800 s limit.
- **Checks run:**
  - `lake build`: green, 3,013 jobs.
  - `scripts/check_axioms.sh`: passed, 5,862 declarations.
  - `check_imports.py`: passed, 225 files.
  - `check_lemma_map.py`: passed, 163 proved rows, 97 signed-off statements.
  - Its self-test: 3 positive and 24 negative controls.
  - `test_adr7_statements.py`: passed.
  - `Test/B1Tests.lean`: passed.

**Sign-offs on P2's checker changes (lead, 2026-11-07).** The lead added checker scripts to
CLAUDE.md's sign-off list (`4698a99`): changes to their logic are trust-base changes and need
sign-off before merging. For P2:
- **Accepted:** `STATEMENT_RENAMED` in `scripts/check_lemma_map.py` (check 3b), with its self-test
  controls.
- **Signed off:**
  1. the `Test/B1PathTest.lean` timed entry in `scripts/run_tests.py` (1,800 s);
  2. the four new negative controls in `scripts/test_adr7_statements.py`;
  3. the 15 texts in `Test/Adr7Statements.lean`, checked through the test-local copy of D7.
- **Pre-approved for P3:**
  - removing the `STATEMENT_RENAMED` entry;
  - replacing the test-local `rischN` with the library's once P3 defines it. The local copy must
    go.
- **Any other checker change in P3** goes to the lead first.

**Sign-offs on P3 (lead, 2026-11-07).**
1. **`rischW_invalidTower_iff`** (`Risch/B1/Headlines.lean`), ADR 0006's H2 for `rischW`: the
   statement the fate table missed (see "The H2 gap" under the headline fates). The README's H2
   now cites it for `risch`.
2. **The retargeted perturbations in `scripts/test_adr7_statements.py`**, with the new forgery:
   H-B1 restated for the pre-switch `rischV` and proved by `rischV_sound`. It is a true theorem
   about another algorithm, and only the `rfl` comparison catches it. It replaces P2's forgery
   (D7 pointed at `rischV`), which needs the test-local `rischN` that P3 removed.
3. **The full revert of `scripts/check_lemma_map.py` and `scripts/test_check_lemma_map.py` to
   `c479120`**, which removes the `STATEMENT_RENAMED` mechanism along with its entry and its 4
   negative controls and 1 positive control. The lead asked for a check first: P3's files are
   byte-identical to `c479120`'s; the only commit touching them since is P2's `a736c75`; and
   `git diff c479120 origin/main` equals `git diff HEAD origin/main` on both files, so the revert's
   diff is exactly the reverse of P2's.
4. **The rebase onto P4** (the resolution in the P3 status below): approved by the lead.
5. **Wording of `test_adr7_statements.py`'s descriptions** (wording only): "only rfl catches it"
   now says the proof still compiles, and where `#same_binders` also fires, that it does.

**P3 status (2026-11-07; branch `b1-switch`).** Done, before merging to `main`; the merge's local
CI record is in `notes/ci-runs/`.
- **The switch (D7):** `def risch … := rischW T f` in `Risch/Structure/Switch.lean`. Every
  `risch_*` theorem there is re-proved from its `rischW_*` lemma (P2). H-B9 has its changed text (the
  `b1At` conjunct). `risch_eq_risch'` is replaced by `risch_eq_rischB` (H-B13), and
  `risch_eq_rischP11a` is retired, as the fate table says. The bridge `Exp.risch_unknown_runUW` is
  new.
- **New statement:** `rischW_invalidTower_iff` (signed off above), and `rischB_ne_invalidTower`, the
  lemma it uses.
- **The statement check:** `Test/Adr7Statements.lean`'s copies now read the library's `risch` and
  cite `Risch.risch_*`, `Risch.Exp.risch_*` and `Risch.Exp.isRegularTower_of_risch_unknown`. The
  test-local `rischN` is gone (pre-approved). `test_adr7_statements.py`'s perturbations are
  retargeted (signed off above): 3 positive and 11 negative controls pass.
- **`check_lemma_map.py` and its self-test:** reverted to `c479120` (signed off above).
- **Lemma map:** RISCH-78, -79 (now `isRegularTower_of_risch_unknown` and `risch_unknown_runUW`),
  -89, -98, -106, -107.
- **Prose (L-3):** the README's `unknown` text needs both the heuristic and B1; its H2 cites
  `rischW_invalidTower_iff`. PLAN (3 sites) and the paper notes updated.
- **Changed test expectation** (rule 14: recorded, not a flip). `Test/B1PathTest.lean`:
  `risch T4b ψ` was `unknown 1` and is `notElementary`, because B1 answers T4b's cited question
  **no**. The `unknown 1` guard now names `rischV`, the pre-switch algorithm. The file runs in 17m33s
  (limit 1,800 s). Negative control: the old guard `risch T4b ψ == "unknown 1"` alone fails
  (`did not evaluate to true`, line 37, exit 1).
- **Corpus** (`run_expcorpus.py` at 120 s, then `--retry-timeouts 600`; `expcorpus` rebuilt on the
  switch). 173 entries: 122 `integral`, 49 `notElementary`, 1 `unknown`, 1 `timeout`. Exit criterion
  met.
  - `H-unknown-T4b`: `notElementary`, in 42.2 s. This row is new to the results file: the entry was
    added with the draft and the results not regenerated. Before the switch it was `unknown`, with
    one question (this ADR, "What changes for users").
  - No other outcome changed. `H-unknown-T4` is still `unknown` (one question; the D3-branch change
    would decide it). `S-issue23948` still times out at 600 s. `S-hexp-logx2` is again answered only
    in the slow-case pass (214.9 s; before, 207.0 s).
  - **No `integral`/`notElementary` flip.**
- **Checks run** (on `b1-switch` before the rebase onto P4):
  - `lake build`: green, 3,013 jobs.
  - `scripts/check_axioms.sh`: passed, 5,867 declarations.
  - `check_imports.py`: passed, 225 files.
  - `check_lemma_map.py`: passed, 163 proved rows, 97 signed-off statements. Its self-test: 2 positive
    and 20 negative controls.
  - `test_adr7_statements.py`: passed.
  - The `risch`-dependent tests, each with `lake env lean`, all passing: `ExitStatements`,
    `Adr7Statements`, `Adr6Statements`, `P10cProducer`, `P10cAccept`, `P10cTotality`, `P10bPath`,
    `IrregularTower`, `B1RunTests`, `B1Tests`, `LogPartFast`, `UnknownIffExample`, `StructureCheck`,
    `LocalIffPositive`. `Test/Kernel/ExitExamples.lean` runs in the gate, under its memory cap.
- **Rebased onto P4** (`main` at `0f9d965`). Conflicts in three files, resolved as follows:
  - `Test/Adr7Statements.lean`: P4's section stays before the headlines', since the headlines'
    file-wide `variable {C L …}` would otherwise capture R1d's `C c` (`CompPoly.CPolynomial.C`).
    The headlines keep P3's text (`risch`, no local `rischN`). The module docstring combines both.
  - `scripts/test_adr7_statements.py`: only the docstring conflicted. The perturbation list is P1's
    7, then P3's retargeted 4, then P4's 6.
  - `notes/lemma-map.md`: RISCH-105 is `main`'s (P4, proved); RISCH-106 and -107 are P3's.
  - **Checks after the rebase:** `lake build` green, 3,014 jobs. `check_axioms.sh` passed, 5,890
    declarations. `check_imports.py` passed, 226 files. `check_lemma_map.py` passed, 164 proved rows
    and 110 signed-off statements; its self-test passed. `B1Tests` and `B1RunTests` pass.
    `test_adr7_statements.py`: 3 positive and 17 negative controls pass.
  - **Where each control fails** (`~/scratch/p3/where.py`, which compiles each perturbed copy and
    lists its error lines). Each fails at its intended line:
    - only the `rfl` line: S4 weakened, H-B1 restated for `rischV` (the forgery), H-B9 as v1, R1e
      without `A c`;
    - only the `#same_binders` line: the binder-kind cases for `b1Target_none`, the bridge, and R1c;
    - the `rfl` line, and `#same_binders` too, because the binder telescope changes (the proof still
      compiles): S3 and H-B1 with an extra hypothesis, S1 with its binders swapped, R2's v1 text, S7
      with a conjunct dropped, R1 weakened to level 0, R1b without monicity (proved with `sorry`);
    - the proof as well as `rfl`, because the statement is false or different: S6 for `b1Fam`, R1b
      without `CharZero`, R1d unscaled.

**Not in the timebox:**
- **The D3-branch change** (R2's upgrade to `no`), a separate sign-off after P4.
  - With it, `H-unknown-T4` and `Test/UnknownIffExample.lean:388` flip to `notElementary`, to be
    recorded under rule 14.
- **The follow-ups:** A3, I-2, L-2 for `Adr6Statements` (could join P1, since it shares the statement
  check's tooling), and pinning the corpus towers.
- **`CC_9_3_1`.**

**Order:**
- P1, P2, P3 in sequence.
- P4 depends only on P1, so it can run after P1 in parallel with P2–P3 if the lead prefers. That
  needs a second session.
- Total: about 6 working days, plus CI runs. A calendar guess, not a commitment (ADR 0006
  "Calibration").

## P4: the stage statements of R1's proof (signed off, lead, 2026-11-07)

**Signed off (lead, 2026-11-07):** P4's stage statements as on `p4-stages` at `9640d44`: R1a–R1g
and R1, with R1g as the level-0 base. Before signing, the lead asked where completeness of `N`-th
roots in `ℚ` is covered. The answer: it is not needed, since `NthRootComplete` is up to a rational
constant ("Level 0, and roots in `ℚ`", below). R1g was added and the lead's suggested guards were
dropped as inapplicable. The lead accepted this. **P4 may start** (second session); its stop trigger
and exit criteria are below.

The lead's addition to the plan: before P4 starts, its stage statements (the intermediate lemmas of
R1's proof) go to the lead for sign-off as Lean statements, as was done for the 9.3.1 timebox.
- **The Lean file:** `~/scratch/p4/P4Stages.lean`, Appendix G, verbatim.
- **Its status:** compiles against `main` (the library is the same as at `e2e64e5`, as checked
  with `git diff`).
  - 0 errors.
  - Exactly 6 `sorry`s: R1a–R1e and R1.
  - All 24 `#guard`s pass.
- **R1 itself:** `NthRootComplete` (`Risch/B1/Root.lean:54`) is already signed off and does not
  change. P4 proves it as `Risch.B1.nthRootC_complete`, the name planned in RISCH-105.

**The stages** follow the three layers of `nthRootC` (`Risch/B1/Root.lean:25–51`).

| stage | statement (Appendix G) | what it says | timebox (inside P4's 3-day hard limit) |
|---|---|---|---|
| R1a | `monicRoot_spec` | `monicRoot`'s answer is an `N`-th root. It checks `r^N = p`, so the proof unfolds the final `if`. | 0.25 day |
| R1b | `monicRoot_complete` | In characteristic 0, with `0 < N` and `r` monic, `monicRoot N (r^N) = some r`. The proof is by induction on the fold: after step `i`, the top `i+1` coefficients agree with `r`'s. This goes through `toPoly`, Mathlib's `Polynomial`, natDegree/coeff of powers, and the coefficient of `X^(Nd−i−1)` in `p − rᵢ^N` being `N·a_{d−i−1}`. | **1.25 days. The main risk.** |
| R1c | `Frac.pow_num_den` | The reduced form of `z^N` is `num^N/den^N`: `gcd(a,b) = 1 ⇒ gcd(a^N,b^N) = 1`, a monic den stays monic, and reduced representatives are unique (`Frac.toRF_injective`). | 0.25 day |
| R1d | `Frac.cst_mul_num_den` | For `c ≠ 0`, the reduced form of `c·u` is `(c·num)/den`, by the same uniqueness. | 0.25 day (with R1c) |
| R1e | `rootFrac_complete` | `rootFrac` is complete **relative to its `base`**, for allowed constants given by a predicate `A`. Write `z = a/b` reduced. Then R1c and R1d give `c·num(u) = a^N` and `den(u) = b^N`. So `base` handles `lc(num u)`, and R1b handles `C lc⁻¹ · num u = (a/lc a)^N` and `den u = b^N`. | 0.5 day |
| R1f | `ofL_*'`, `ofL0_*'` | The level step: `ofL` and `ofL0` are the identity. **Already proved by `rfl`**, so these are not placeholders. | done |
| R1g | `base0_hbase` | Level 0's `base` (`fun _ => some 1`) discharges R1e's `hbase`, with `y = 1` and `c = a⁻¹`. **Proved** (standard axioms). | done |
| R1 | `nthRootC_complete : NthRootComplete` | Induction on the level, using R1e and R1f. Level 0 takes `base = fun _ => some 1` and `A = True`, with `c := a⁻¹`. Level `k+1` takes `base = nthRootC k N` and `A c := ∃ q : ℚ, q ≠ 0 ∧ (q : Lvl k) = c`; the induction hypothesis is exactly `hbase`. | 0.5 day |

Total: 3.0 days, which is the hard limit with no slack. **If R1b is not done by the end of day 2,
stop and report**: what is proved, which lemma blocks, and a revised estimate. This is the plan's
exit at the limit, brought forward.

**R1e's statement is true as written.** I checked it against `rootFrac`'s body:
- **The answer:** it is `Frac.cst s · ofP rn / ofP rd`, so its `N`-th power is
  `cst (s^N) · (C lc⁻¹·num)/den = cst (c′·lc) · (num/lc)/den = cst c′ · u`.
- **The constant:** `c′` is `base`'s constant, so `A c′` comes straight from `hbase`. `A` needs no
  closure property, and the statement asks for none.
- **The level step:** at level `k+1`, an `A`-constant is the cast of a nonzero rational. R1f's
  `ofL_ratCast'` turns `Frac.cst (q : Lvl k)` into `(q : Lvl (k+1))`, which is exactly
  `NthRootComplete`'s form.

**Level 0, and roots in `ℚ` (the lead's question before signing, 2026-11-07).** No stage proves
that `N`-th roots in `ℚ` are complete, because R1 never needs them:
- **What R1 asks:** `NthRootComplete` asks for a root of `c·u` for **some** `c ∈ ℚ*`.
- **Level 0:** the field is `ℚ`. The leading coefficient `a ∈ ℚ*` of `u`'s numerator is absorbed
  by the constant: `y = 1` and `c = a⁻¹` satisfy `y^N = c·a`. So level 0's `base` is
  `fun _ => some 1`, and R1g (proved, added in answer to the question) is exactly R1e's `hbase` for
  it, with `A = True`.
- **Level `k+1`:** `base` is `nthRootC k N`. Its `hbase` is the induction hypothesis (R1 at level
  `k`), where the allowed constants are again arbitrary nonzero rationals.
- **So no `q` with `q^N = c` is computed, at any level.** The guards show it: `nthRootC 0 2` gives
  `some 1` for `2` (not a square in `ℚ`), for `−1` (negative, even `N`) and for `4` (a perfect
  square) alike. The negative control `2x` gives `none`.
- **The guards the lead suggested don't fit this definition.** "2 with `N = 2` not found" and
  "negative `c` with even `N` not found" would fail by design. They would test root extraction in
  `ℚ` itself, which the signed-off definition deliberately avoids.

**Exit criteria for P4** (unchanged from the plan, made specific):
- **The proofs:** R1a–R1e and R1 are proved in `Risch/B1/` with these texts.
  - R1f and R1g move over as they are.
  - One theorem per commit (rule 4).
- **Axioms:** `scripts/check_axioms.sh` reports the standard three only.
- **The statement check:** each signed-off text is added to `Test/Adr7Statements.lean`, checked by
  type and `#same_binders`.
- **The lemma map:** RISCH-105 goes to `proved`.
- **The sanity guards:** Appendix G's guards move into `Test/B1Tests.lean`.
- **The merge:** through the local-CI gate (rule 12).
- **What P4 does not do:** R2's upgrade (D3's last branch to `no`) is not part of P4. It stays a
  separate sign-off.

**The stop trigger (lead):**
- **When it fires:** the proof shows that root extraction is incomplete as defined, for example a
  counterexample to R1b or R1e.
- **What to do:** stop and report. Do not change `nthRootC`, `rootFrac`, `monicRoot` or
  `NthRootComplete`.
- **What else counts as a definition change:** changing a stage statement. That too needs the
  lead's sign-off.

**Checklist items that apply to the stage statements:**
- **Degenerate settings (item 2), each backed by a `#guard`.** Each hypothesis is shown to be
  needed:
  - `N = 0` gives `none` (R1b's `0 < N`).
  - A non-monic power gives `none` (R1b's `hr`).
  - Over `𝔽₂`, `monicRoot 2 ((X+1)^2) = none`, because `(X+1)^2 = X^2+1` there and the top-down step
    divides by `N = 0`. This shows R1b's `CharZero` is needed.
  - `u = 0` gives `none` (R1e's `hu`).
  - A `base` that finds nothing makes `rootFrac` give `none` on `4z²` (R1e's `hbase`).
  - Repeated factors: `monicRoot 2 (((X+1)^2(X−3))^2)` finds the root.
- **Honest-input controls (item 3).** Each of these is found:
  - the monic squares and cubes;
  - `4z²` at level 0;
  - `3·t²·(x+1)²` and `2·t²` at level 1, through the recursion.
- **Negative controls.** None of these is found:
  - `X²+1`;
  - `z` itself at level 0;
  - `x·t²` at level 1, since `x` is not a rational multiple of a square.
- **R1c and R1d** each have a positive guard and a negative one, which checks a wrong exponent or a
  wrong numerator.
- **The harness is checked too.** Flipping the `𝔽₂` guard to expect `some (X+1)` makes the file
  fail ("did not evaluate to `true`").
- **The other checklist items** (the rule 9c table, path coverage, the failure-site table) concern
  the algorithm's stages. They were run on draft v3 and are unaffected: P4 adds proofs about
  existing definitions and no new stage.

**P4 status (2026-11-07; branch `p4-proof`).** Done on day 1 of the 3-day timebox, before
merging to `main`; the merge's local CI record is in `notes/ci-runs/`.
- **No stop trigger fired:** root extraction is complete as defined. `monicRoot`, `rootFrac`,
  `nthRootC`, `NthRootComplete` and every stage statement are unchanged; no new axiom.
- **The proofs** are in `Risch/B1/RootComplete.lean` (one theorem per commit, rule 4):
  - R1a `monicRoot_spec`; R1b `monicRoot_complete` (the checkpoint stage, proved first);
  - R1c `Frac.pow_num_den`, R1d `Frac.cst_mul_num_den`; R1e `rootFrac_complete`;
  - R1f and R1g moved over as they were; R1 `nthRootC_complete : NthRootComplete`.
  - Helpers, not signed-off statements: `pow_sub_pow_coeff` (the coefficient of `X^(m+(N−1)d)` in
    `r^N − t^N` is `N·(r − t)_m`, via `geom_sum₂_mul`), `mrStep` (the fold's step, named so that
    `monicRoot_eq` restates the body by `rfl`), `monicRoot_fold_inv`, `monicRoot_fold`,
    `Frac.eq_of_toRF`. `mrStep` is a definition that no statement depends on.
- **Checks run:**
  - `lake build`: green, 3,012 jobs.
  - `scripts/check_axioms.sh`: passed, 5,849 declarations, the standard three only.
  - `check_imports.py`: passed, 224 files.
  - `check_lemma_map.py`: passed. 162 proved rows; 95 signed-off statements (82 + P4's 13).
    RISCH-105 is `proved`.
  - `Test/Adr7Statements.lean`: P4's 13 texts from Appendix G, each by `rfl` and `#same_binders`,
    plus `NthRootComplete` unfolding to its signed-off text.
  - Its negative control `scripts/test_adr7_statements.py`: passed, 3 positive and 13 negative (6
    new for P4: R1b without monicity, R1b without `CharZero`, R1d's unscaled numerator, R1e without
    `A c`, R1 weakened to level 0, R1c's `z` made implicit). Each was checked to fail at the
    intended line; the binder-kind case only at `#same_binders`.
  - `Test/B1Tests.lean`: Appendix G's 24 guards added (64 in all), all pass; flipping the `𝔽₂`
    guard makes the file fail.
- **Checker additions, signed off (lead, 2026-11-07):** the checker scripts joined the sign-off
  list during P4 (`4698a99`). P4 touches two: it adds P4's 13 texts to `Test/Adr7Statements.lean`
  (required by the exit criteria) and 6 `PERTURB` entries to `scripts/test_adr7_statements.py`. No
  logic changes. The lead signed off both, on the condition that any conflict with P2 in these files
  is resolved, the negative-control script re-run, and every control (P2's and P4's) confirmed to
  fail at its intended line before the push.
- **The merge with P2 (`eac9480`).** Conflicts in `Risch.lean`, the lemma map,
  `Test/Adr7Statements.lean` and `scripts/test_adr7_statements.py`, resolved by keeping both sides
  (details in the merge commit). In the statement file, P4's section comes **before** P2's: P2's
  file-level `variable {C L …}` shadows `CompPoly.CPolynomial.C` in R1d's text, which broke the
  first resolution (P2's section first).
  - **The reorder was made by this session, in a turn the lead rewound.** A prompt meant for the
    main session was sent here and then rewound. The rewound turn's tool call (transcript line 597,
    20:35:14Z) reordered the sections and added the docstring's reason, and the session then lost
    sight of it. At first it reported the edit as not its own. The lead asked for a transcript
    check, which found the call.
  - **The content was verified** before the merge was committed: both sections are verbatim from
    their branches, and only the order and the docstring changed.
  - **Checks after resolving:** the negative-control script passed (3 positive, 17 negative). Each
    of the 17 controls (P1's 7, P2's 4, P4's 6) fails at its intended line, and the binder-kind
    cases only at `#same_binders`.
- **What P4 did not do:** R2's upgrade (D3's last branch to `no`) stays a separate sign-off. With
  R1 proved, R2's hypothesis `hR` can now be discharged by `nthRootC_complete`.

## D3: no root found answers no (the D3-branch change; signed off 2026-11-07)

**Status (2026-11-07):** **signed off by the lead** (item 9 below) on branch `d3-noroot` (from
`main` at `cc9fd06`), with three additions before the merge (item 9). Proposed as a change to a
signed-off definition, D3; the condition in "Sign-off" item 4 made this a separate, gated
sign-off. The gate, a proof of R1, is met: `nthRootC_complete`
(P4, RISCH-105). The Lean starting point was the main session's draft `~/scratch/d3/Draft.lean`
(`b1CoreR`, `b1CoreR_correct`); the library text below is that draft's, renamed to `b1Core`.

**1. The definition change.** One branch of `b1Core` (`Risch/B1/Core.lean`), and its docstring:

```diff
 /-- **D3. B1 at one exp step**, given the integrations of `η` and `α` one level down.
-**No root found answers `undecided`** (the lead's condition; R2 would make it `no`). -/
+**No root found answers `no`** (ADR 0007, the D3-branch change: R2 `noRoot_no`, with R1
+`nthRootC_complete` proved in P4; until then the lead's condition made it `undecided`). -/
 ...
         match nthRootC j N u with
         | some z => if z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z then .yes m z else .undecided
-        | none => .undecided
+        | none => .no
```

- **Nothing else in any definition changes.** In particular a root that is found but fails the
  final check still answers `undecided`.
  - **Our reading, not machine-checked:** that branch is unreachable. `noRoot_no`'s proof derives
    `N·(α − m·η) = Du/u` (`hkey`, `hDu`) without using the assumed solution. So any `z` with
    `z^N = c·u`, `c ∈ ℚ*`, passes the check.
  - Proving that and dropping the branch would be a further definition change. It is not proposed
    here (a possible follow-up).

**2. The module restructuring.** S3's proof (`b1Core_correct`, in `Core.lean`) now uses R2
(`noRoot_no`, `NoRoot.lean`) and R1 (`nthRootC_complete`, `RootComplete.lean`). So `Core.lean`'s
import changes:

```diff
-import Risch.B1.System
+import Risch.B1.NoRoot
+import Risch.B1.RootComplete
```

- **No cycle, and nothing moves.** `NoRoot.lean` imports `System`, and `RootComplete.lean`
  imports `Root`; neither imports `Core` or anything above it. "RootComplete comes after Core" held
  only in `Risch.lean`'s listing order, not in the import graph.
- **No other file changes,** and `Risch.lean` is unchanged (it already imports all ten B1 modules).
- `lake build`: green, 3,014 jobs, the same count as before the change.

**3. The proof change and the statements it relies on.** In S3's proof, the `none` case was
`trivial` (the `.undecided => True` arm). It is now:

```lean
        | none =>
          exact noRoot_no nthRootC_complete T hreg η α hηr cη cα (integrateWith_int hiη)
            (integrateWith_int hiα) hrη hrα m N u ht hz
```

- **Relies on (all signed off, texts unchanged):**
  - R2 `noRoot_no` (RISCH-104), including its `hηr`;
  - R1 `NthRootComplete`, proved as `nthRootC_complete` (RISCH-105);
  - S3's own hypotheses `hreg` and `hηr`, which it already had.
- **The spec already excludes the one input where the new `no` would be wrong:**
  - at a radical's log-derivative `η`, the new branch can give a false `no` (review H-1,
    Appendix F; now also a `#guard` in `Test/B1Tests.lean`, below);
  - but `OracleCorrectAt`/`OracleCorrectAll` and S3 constrain answers only at
    `¬ IsLogDerivRadical η`, so no statement changes.
- **Statements with unchanged text and unchanged proofs,** re-checked by the build:
  - S4 `b1Fam_correct` and S6 `combFam_correct` (through S3);
  - S5 `b1At_undecided`: its proof unfolds `b1Core` and still compiles. Its last disjunct (`∀ z,
    nthRootC … = some z → ¬ check`) now holds only through a found root failing the check.
    Strengthening it to `∃ z` would be a statement change, not proposed.
  - S7 `combFam_decides`, `combFam_undecided`, and H-B1–H-B13.
- **The statement check** `Test/Adr7Statements.lean` passes: S3's text is checked by `rfl` and
  `#same_binders`, and its text names `b1Core`, not its body.
- **Axioms:** `#print axioms Risch.B1.b1Core_correct` and `Risch.risch_sound` give `propext`,
  `Classical.choice`, `Quot.sound`.

**4. Answer changes** (rule 14; **no `integral` ↔ `notElementary` flip**, so the rule's stop did
not fire). Every change is `unknown`/`undecided` → decided.

*The exp/log corpus* (`run_expcorpus.py --secs 120`, then `--retry-timeouts 600`; `expcorpus`
rebuilt on `d3-noroot`). 173 entries: **122 `integral`, 50 `notElementary`, 0 `unknown`, 1
`timeout`** (before: 122, 49, 1, 1). Criterion met (no wrong definite answer, no `internalError`).

| entry | expected | before (`main`, P3) | after (`d3-noroot`) | why |
|---|---|---|---|---|
| `H-unknown-T4` | `notElementary` (`source`) | `unknown`, 1 question (`qT4`), 42.1 s | `notElementary`, 44.5 s | the shipped oracle leaves `qT4` undecided; B1's ℚ-system gives `m = 0`, `N = 2`, `u = c·e^{−x}`, and `nthRootC` finds no root, now a `no` |

- **No other outcome changed:**
  - `H-unknown-T4b` is `notElementary` (44.2 s; it was decided at the switch, by the `m ∉ ℤ` exit);
  - `S-issue23948` still times out at 600 s;
  - `S-hexp-logx2` is again answered only in the slow-case pass (213.3 s; before 214.9 s).
- **Load:** the 120 s pass ran while this session's Lean tests (and another session's CI work)
  were running; the times are not quiet-machine times.
- **The `expected` answer agrees**, and is machine-checked independently: `cited_unsolvable` and
  `int_not_elementary` in `Test/UnknownIffExample.lean`.
- **The rational corpus** (`corpus/rational.json`) is not affected and was not re-run: it runs
  `integrateRational`, which does not import `Risch.B1`.

*T4b's variants* (not in the corpus; `~/scratch/adr7/variants.json`, run natively with the new
`expcorpus`, 600 s limit):

| variant | combined family at the switch (re-review) | after |
|---|---|---|
| `x²/4` (V3) | `notElementary` | `notElementary` (44.1 s) |
| `x²/3` (V4) | `notElementary` | `notElementary` (46.1 s) |
| `3x/2` (V5) | `unknown (1)`: its question needed a root | **`notElementary`** (48.8 s) |
| `x³/6` (V6) | `notElementary` | `notElementary` (44.9 s) |

V1 (T4b itself) is `notElementary` (44.6 s).

*The tests* (each run with `lake env lean`):
- **`Test/B1Tests.lean`** (`e3a3a81`). Three expectations change:

  | guard | before | after |
  |---|---|---|
  | `b1At 1 T1 (2X) (−1/2)` (`qT4`) | `undecided` | `no` |
  | `b1At 0 T0 1 (1/(2(x+1)))` (`½·log(x+1)`) | `undecided` | `no` |
  | `combFam T1 (2X) (−1/2)` (`qT4`) | `undecided` | `no` |

  - The unchanged file fails on exactly those three lines (64, 65, 100).
  - **New guards:**
    - a second no-root case (`η = 1 + 1/(2(x+1))`, `α = 1 + 1/(x+1)`, `N = 2`, `u = x + 1`): `no`;
    - **its honest control** (checklist item 3), `α = 1 + 3/(2(x+1))`: `u = (x+1)²`, root
      `x + 1`, `yes 1`, not `no`;
    - **the degenerate input outside the spec** (item 2), `η = α = 1/(2x)`: B1 alone answers `no`,
      a false `no` (`m = 1`, `z = 1` solves it), excluded by `hηr` (above); the combined family
      answers `yes 1`, because the shipped oracle decides first.
  - **The condition's `b1Core`, kept test-locally as `b1CoreCond`.** It is the same text with
    `none => .undecided`. Guards compare the two on the same integrations one level down: they
    differ exactly on the no-root inputs (`no` vs `undecided`, including `qT4` at level 1), and
    agree on the honest `yes 1` and on the other exits (`m ∉ ℤ`, `spanQ` none, root sums).
  - **Run:** exit 0, 35.8 s.
  - **Negative control:** a copy with two new guards flipped fails at exactly those lines (81, 152),
    exit 1.
- **`Test/UnknownIffExample.lean`** (`a9c08d0`). Its `#guard` expected `risch T4 ψ` to be
  `unknown` citing `qT4`; **`risch T4 ψ` is now `notElementary`** (new guard).
  - The P11-iff consistency theorems (`int_not_elementary`, `trueOracle_run_not_int`,
    `local_iff_consistent`) assumed `risch T4 ψ = unknown …`, which is now false: left as they
    were, they would hold vacuously.
  - They now read `rischV`, the pre-switch run, which still answers `unknown` citing `qT4` (guard
    kept on `rischV`). That is P3's treatment of `Test/B1PathTest.lean`.
  - The proofs use `rischV_unknown_sound`, `rischV_unknown_iff`, and `rischP11a_unknown_local_iff`
    through `rischV_eq_risch` and `risch'_eq_rischP11a`.
  - **Run:** exit 0, 538 s. The unchanged file fails only at its `risch` guard (line 388), exit 1.
- **Unchanged and passing on the new `b1Core`:**
  - `Test/B1RunTests.lean`, `Test/Adr7Statements.lean`, `Test/ExitStatements.lean`;
  - `Test/B1PathTest.lean` (exit 0, 1,062 s; T4b is decided by the `m ∉ ℤ` exit, not this branch);
  - the full suite: see 7.
- **No other test asserts this branch.** `grep` for `undecided`/`unknown` guards over `Test/` and
  `Scripts/` finds only the shipped oracle's (`Test/ElemOracle.lean`, `UnknownIff.lean`,
  `OracleNecessary.lean`, `ExpCancel.lean`) and `rischV`'s.

**5. Prose updated** (in this branch):
- **`README.md`:**
  - "unknown can occur (once in the 172-entry corpus)" now reads: not proved a decision procedure,
    `unknown` not excluded, and no entry of the 173-entry corpus answers it since this change;
  - the three-answers list: `unknown` means neither the heuristic nor B1 decided a question;
  - the `unknown` paragraph says B1 answers `no` when no root is found, and lists the cases where
    B1 stays undecided (`b1At_undecided`'s disjuncts);
  - the corpus summary: no `unknown`, and 173 integrands (it said 172).
- **`notes/paper-notes.md`:** the `unknown` paragraph says B1 now decides `H-unknown-T4`.
- **`PLAN.md`:** the exp/log corpus checkbox notes that the one `unknown` is now `notElementary`.
- **`notes/lemma-map.md`:** RISCH-104 and -105 say `b1Core_correct` now uses `noRoot_no` with
  `hR := nthRootC_complete`. `check_lemma_map.py` passes.
- **`corpus/explog_triage_notes.json`:** `H-unknown-T4`'s note is rewritten (it no longer has an
  issue row).

**6. Pre-sign-off checklist (CLAUDE.md), on this change:**
1. **Rule 9c:** no new input. `b1Core`'s inputs are unchanged: `η`, `α` and the two integrations
   one level down, all computed by the run.
2. **Degenerate settings:**
   - **Radical `η`:** the false `no` is real, and is excluded by `hηr` in the spec, S3 and R2;
     machine-checked by the guard above.
   - **`N = 0`, `u = 0`:** cannot reach the branch: `N > 0` (`R2P.denList_pos`) and `u ≠ 0`
     (`R2P.logProd_spec`), both used in R2's proof. `nthRootC` with `N = 0` or `u = 0` gives
     `none` (Appendix B's guards), which would be a false `no`, but `b1Target` never produces those
     inputs.
   - **`α = 0`:** `yes 0`, before the branch.
   - **Characteristic `p`, the zero derivation:** not settings of `b1Core`, which runs only on
     towers over `ℚ(x)`. R1b's `CharZero` is needed and is guarded (the `𝔽₂` guard, P4).
3. **Honest-input controls:** the `N = 2` root found (`yes 1`); Appendix B's `yes` controls
   unchanged.
4. **No unstated signatures:** no new stage or statement.
5. **Path coverage (end to end):**
   - `risch T4 ψ` reaches the new branch at level 1 (the cited `qT4`) and answers `notElementary`:
     the `#guard` in `UnknownIffExample`, and the corpus entry `H-unknown-T4`;
   - every stage is computed: both integrations one level down, the ℚ-system, `nthRootC`.
6. **Stand-ins:** none.
7. **Failure-site table:**

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| no root found (since this change) | a false no | `b1Core_correct` (its no-root case: `noRoot_no` with `nthRootC_complete`) |
| no root found at a radical `η` | a false no | `b1Core_correct` (its hypothesis ¬ IsLogDerivRadical η, as in `noRoot_no` and `OracleCorrectAt`) |
| a root found that fails the final check | (none: `undecided`) | `b1Core_correct` (its undecided arm), `b1At_undecided` |

`python3 scripts/check_failure_sites.py notes/decisions/0007-partB-integration-oracle.md --section
"D3: no root found answers no" --draft Risch/B1/Core.lean` (exit 0):

```
ok   row no root found (since this change): b1Core_correct, noRoot_no, nthRootC_complete
ok   row no root found at a radical `η`: b1Core_correct, noRoot_no, OracleCorrectAt
ok   row a root found that fails the final check: b1Core_correct, b1At_undecided
failure-site check passed (3 rows, draft Risch/B1/Core.lean)
```

- **Negative control:** the same check against a copy of `Core.lean` with `b1Core_correct` renamed
  (`~/scratch/d3/neg/CoreNeg.lean`) fails all three rows ("names no theorem/lemma of the draft"), exit 1.
- **The check caught defects in this table's first draft:** backticked `none`, `hηr` and `undecided`,
  which are not declarations, and a row citing no theorem of `Core.lean`. The cells were reworded.

**7. Checks run** (on `d3-noroot`):
- `lake build`: green, 3,014 jobs (before the change: the same count, 9m34s from a fresh
  worktree). `Core.lean`'s warnings are unchanged (9 before, 9 after; deprecations and style
  linters).
- `scripts/check_axioms.sh`: `axiom audit passed (5890 declarations, 25 CompPoly bridge
  declarations)`.
- `python3 scripts/check_imports.py`: `Import check passed (226 files under Risch/, all imported)`.
- `python3 scripts/check_lemma_map.py` (after the RISCH-104/-105 edits): `lemma-map check passed
  (164 proved rows, 24 superseded rows, 22 headlines checked, 110 signed-off statements checked
  (2 exempt), 0 warnings, 1 external names checked)`.
- `python3 scripts/test_adr7_statements.py`: `Adr7Statements negative control passed (3 positive,
  17 negative controls)`.
- `python3 scripts/run_tests.py` (all `Test/*.lean` and `Test/Kernel/*.lean`): `tests fail=0`,
  106 of 106 files ok, 63m43s.
  - Timed phase: `B1PathTest` 1,034 s, `LocalIffPositive` 798 s, `UnknownIffExample` 521 s,
    `Kernel/ExitExamples` 86 s and 13.1 GB peak.
  - The machine was shared with another session's CI work, so the times are not quiet-machine
    times.
- The corpus and variant runs, the single-file test runs and their negative controls: 4, above.
- **Not run: `scripts/ci_local.sh`.** Rule 12 runs it on the merge result, after sign-off.

**8. Not done here:**
- **The merge:** after sign-off, from a detached worktree, with `scripts/ci_local.sh` on the merge
  result and its record (rule 12).
- **Noticed, not changed:**
  - `corpus/explog.json`'s `source` field for `H-unknown-T4` (generated from
    `scripts/make_expcorpus.py:325`) still says "risch answers unknown citing one question". The
    expected answer `notElementary` is right.
  - Changing the text means regenerating or splicing the corpus. Regeneration is not
    byte-identical yet (the pinned-towers follow-up), so it is left for that task, or a splice like
    T4b's if the lead prefers.
  - The `3x/2` variant could join the corpus as a second root-extraction entry.
  - S5's last disjunct could be strengthened, and the failed-check branch proved unreachable (§1,
    §3).

**9. Sign-off (lead, 2026-11-07) and the additions before the merge.**
- **The lead first asked** for a constructed input on which `risch` still answers `unknown` (for
  example a root-sum case of `b1At_undecided`), so that H5/H6 (`risch_unknown_sound`,
  `risch_unknown_iff`) would have a tested instance on `risch`, not only on `rischV`.
  - **None was found.** 18 inputs built to make B1 meet a root sum were all decided by `risch`
    (17 `notElementary`, 1 `integral`), and `rischV` agreed on each. They are the probe below.
  - Why, as far as we can tell: the section "D3: open conjecture".
- **What is signed off:** the `b1Core` no-root branch change (1), the three changed expectations
  of `Test/B1Tests.lean`, and the retargeting of `Test/UnknownIffExample.lean` to `rischV` (4).
  H5/H6's tested instance stays `rischV T4 ψ`.
- **Addition 1: an oracle-level guard for B1's root-sum case** (`Test/B1Tests.lean`, "D4c").
  - **The lead's input does not give `undecided`.** Over `ℚ(x)` with `η = 1, α = 1/(x²−2)`, B1
    answers `undecided`, but the shipped oracle decides it (`no`), so `combFam` answers `no`.
  - The same `α` one level up, over `ℚ(x)(eˣ)` with `η = Dx = 1`, is left undecided by B1, by the
    shipped oracle and by `combFam`.
  - Both rows are guarded: five `#guard`s. The true answer is `no`: `∫α` has the irrational
    residues `±1/(2√2)`.
  - **Negative control:** a copy with the two `combFam` rows' expectations swapped fails at
    exactly those two lines (125, 128).
- **Addition 2: regression guards** (`Test/UnknownProbe.lean`, new): the fastest probe input of
  each tower shape, each guarded `risch = notElementary`.
  - exp over `ℚ(x)`: `∫ e^{1/(x²−2)}` (probe `a0`);
  - log over exp: `∫ 1/(log(x²−2)·(x²−2))` over `ℚ(x)(eˣ)(log(x²−2))` (`b8`);
  - exp over exp: `∫ e^{eˣ/(x²−2)}` (`c0`).
  - **Not guarded:** the fourth shape, an exp step over a log over an exp (`d0`, about 320 s), runs
    only in the probe script.
  - The file runs in 14 s. **Negative control:** a copy expecting `unknown` fails at all three
    `#guard`s (lines 25, 34, 38).
- **Addition 3: the full probe, outside CI** (`scripts/probe_unknown.py`, opt-in, like
  `scripts/fuzz_exp.py`).
  - It runs the 18 inputs through `risch` and `rischV`, compares both answers with the recorded
    labels, and fails on any `unknown` from `risch`.
  - Run: `python3 scripts/probe_unknown.py [--jobs N] [--only ID,...]`.
  - **Controls:**
    - live: `rischV T4 ψ` must answer `unknown`, which shows the harness sees an `unknown`;
    - parser: four forged outputs (a `risch` `unknown`, no result line, two mislabeled answers)
      must each be rejected.
  - Per-input times for `risch` alone, one file each: 2 s (each `a*`), 7–74 s (`b*`),
    8–9 s (`c*`, `f*`), 320 s (`d0`).
  - **The run on this branch** (`python3 scripts/probe_unknown.py --jobs 3`, 12m22s): `parser
    controls: all 4 forged outputs rejected`; every input `ok` (`d0` 637 s, the control 525 s, both
    answers per input); `OK: 18 inputs, no risch unknown; live control answered unknown`; exit 0.
- **Follow-ups** (recorded at the lead's request, not done here):
  - **"Found root fails the final check → `undecided`".** Prove the branch unreachable, then
    decide whether to drop it (a definition change), and strengthen S5's last disjunct (1, 3).
  - **The corpus `source` text of `H-unknown-T4`** (8): fix it with the pinned-towers task.

## D3: open conjecture: `risch` never answers `unknown` on regular towers

**Status:** **proved (2026-11-10)**: `risch_ne_unknown` ("K1-B and K1-H proved", below). Originally
**open, unproved.** Recorded at the lead's request (2026-11-07), after no constructed
input reached `unknown` (D3, item 9). Whether and how to attempt a proof is a separate decision: a
stage plan with a timebox follows the merge.

- **The conjecture.** On every regular exp/log tower, `risch T f` answers `integral`,
  `notElementary` or `invalidTower`, never `unknown`.
- **Its source.** It is the run-level form of Bronstein's unproved claim on p.255 (§7.3, the
  paragraph before the exercises; checked against the PDF, page 264). Bronstein supposes `f` has
  an elementary integral, "which turns out always to be the case in the parametric logarithmic
  problems that arise from the integration of elementary functions".
  - This is ADR 0005's **G1**, and component 7 ("provenance of `α`") of the scope note
    `notes/research/structure-theorems-scope.md`, which rates it high-risk: "unproved in the
    literature; may fail at some site".
- **The structural argument (our reading, not machine-checked).**
  - B1 is undecided only in the cases `b1At_undecided` lists. A root sum needs `∫η` or `∫α` one
    level down to have irrational residues.
  - `η = Db₀` always integrates to `b₀`.
  - Every `α` a question carries is built from the RDE's `f`, never from the integrand, which
    enters only through `g`. This holds at every question site traced:
    - the special denominator (`alphaSDX`, `ExpND.alphaSD`);
    - the degree bound (`−lc b/lc a`, `ExpBD.alphaDB`);
    - the cancellation coefficient (`cancelExpStageX`'s `β`);
    - `paramPrimX0`'s `r₁`, and `logDeriv3`'s degree-0 remainder (`ldAlpha0`).
  - At the top, `f = k·Db`. Weak normalization, the normal and special denominators, `SPDE` and the
    rescalings change `b/a` only by log-derivatives `Dh/h` with integer coefficients and by
    integer multiples of `η`.
    - At an exp step, `(t)` and `(1/t)` are differential ideals, so the value at `t = 0` and the
      value at `t = ∞` commute with `D`.
  - So every `α` is `Dc + Σ qᵢ·Dhᵢ/hᵢ` with `qᵢ ∈ ℚ`, since the tower's constants are ℚ.
    - `∫α` then has only rational residues, which the producer splits off (`restQ`), so it has no
      root sum.
      **Corrected by K1 (2026-11-08):** only when `fastRationalRoots` finds them; it may not ("Conjecture
      K1", the gap).
  - The integrations one level down are runs of the same kind, so the same argument applies by
    induction on the level. Their base, rational integration over `ℚ(x)`, is total.
  - **Gaps:**
    - the argument has not been checked site by site against `Risch/Exp/*`, `Risch/P11b/*` and
      their specs;
    - the "found root fails the final check" branch is believed unreachable, but not proved (D3,
      1);
    - a failed certificate check one level down (`IntOut.other`) is not excluded.
- **Evidence:**
  - no `unknown` from `risch` on the 173-entry corpus;
  - none on the 18 probe inputs built to reach B1's root-sum case (D3, item 9);
  - the corpus's one earlier `unknown` (`H-unknown-T4`) was the no-root case, which R2 now
    decides.
- **What a proof would give:**
  - **`risch` complete on exp/log towers:** a decision procedure on every regular tower, with no
    third answer.
  - **H5/H6 vacuous on `risch`:** `risch_unknown_sound` and `risch_unknown_iff` would hold
    trivially there. Their tested instance stays `rischV T4 ψ`.
  - **`CC_9_3_1` unnecessary for `risch`:** B1's root-sum case (A4) would never be reached by the
    run. Root sums would then matter only for the oracle used on its own (the guard in D3, item 9).
- **The README** claims none of this. It says only that no corpus or probe input answers
  `unknown`.

## Conjecture K1: the statements (proposed for sign-off, 2026-11-08)

**Status:** **provenance part signed off (lead, 2026-11-08):** `IsQLogForm`, `PLDQ.QLog`, L1–L7,
S1–S6 and the all-sites corollary `runUW_qlog`. **B1–B3 and the headline wait**: they are to be
restated on top of a complete, proved rational-root finder (option 2, merged as `2326a1a`);
**restated and proposed for sign-off 2026-11-09** ("B1–B3 and the headline restated on option 2",
below; Appendix I). K2 (the specialDenom spike) starts on the signed-off part; K0d (half a day,
scratch) tests whether the headline fails on the current library through towers with large
residues in `η` or `α`.

Originally proposed as K1 of the conjecture plan (`~/scratch/d3/conjecture_plan.md`,
approved by the lead 2026-11-08): the statements, with `sorry`, scratch only, no library change.
Lean text: Appendix H (`~/scratch/k1/Draft.lean`, verbatim). **K1 found that the route fails at
the B1 step on the current library** (below, "The gap"); the headline may still hold, but not by
this proof.

**Checks run** (in `~/scratch/wt-d3`, the library at D3's merge):
- `lake env lean ~/scratch/k1/Draft.lean`: no errors; every `#guard` passes. The `sorry`s are
  exactly the statements marked "to prove" below.
- Negative control (rule 9): `~/scratch/k1/NegCtl.lean`, the draft with the two `α_P` guards
  flipped (`some 0` roots, `yes 0`): both fail (`error` at its lines 281 and 282).

### The statements

| id | Lean name | says | status |
|---|---|---|---|
| D1 | `IsQLogForm` | `α = Dc + Σ qᵢ·Dhᵢ/hᵢ`, `qᵢ ∈ ℚ`, `hᵢ ≠ 0` | **new definition**, for sign-off |
| D2 | `PLDQ.QLog` | a question's `α` has ℚ-log form in its step's level | **new definition**, for sign-off |
| — | `qlog_deriv`, `qlog_logDeriv`, `qlog_zero_derivation` | sanity: `Dc` and `q·Dh/h` qualify; with the zero derivation only `0` does (not vacuous) | proved |
| — | `qlog_inv_x`, `not_qlog_irrational` | sanity: `1/x` qualifies in `ℚ(x)`; `1/(x² − 2)` does not | proved (K3, below; `Risch/QLog/Basic.lean`) |
| L1–L3 | `rdeExp_qlog_specialDenom`, `_degreeBound`, `_cancel` | P11a driver: its own questions (`q.j = n`) at the site have ℚ-log form when `f` does | proved, at once (`rdeExp_qlog_all`; K3, below; `Risch/QLog/Exp.lean`) |
| L4 | `alphaSD_qlog` | P11b `sdStage`: `ExpND.alphaSD` | proved (K4, below; `Risch/QLog/Param.lean`) |
| L5 | `alphaDB_qlog` | P11b `bdStage`: `ExpBD.alphaDB` (with `sdStage`'s integer `nS`) | proved (K4, below; `Risch/QLog/Param.lean`) |
| L6 | `ldAlpha0_qlog` | P11b `logDeriv3` at an exp level: `ldAlpha0` | proved (K4, below; `Risch/QLog/Param.lean`) |
| L7 | `ppR1_qlog` | `paramPrimX0`'s `r₁` (`ppR1`), the argument `logDeriv3` receives from a log level | proved (K4, below; `Risch/QLog/Param.lean`) |
| S1–S6 | `runUW_qlog_<site>` | for **any** oracle family on a regular tower, every cited question at the site has ℚ-log form, for every `f` | S1–S3 proved (K3, below; `Risch/QLog/Run.lean`); S4–S6 proved (below; `Risch/QLog/Drv.lean`) |
| S | `runUW_qlog` | all sites | proved from S1–S6 (`Risch/QLog/Drv.lean`, the signed-off proof) |
| B1 | `b1Core_ne_undecided` | `b1Core` decides on root-sum-free certificates (the "found root fails the final check" exit is unreachable) | to prove; **text signed off 2026-11-10** (restated on option 2, below) **proved 2026-11-10** |
| B2 | `integrateWith_qlog` | integration one level down of a ℚ-log-form element is decided and root-sum-free (given B3 below `j`) | **false** on the library before option 2 (below); **generalized and signed off 2026-11-10** (below); to prove **proved 2026-11-10** |
| B3 | `b1At_qlog` | B1 decides every question with `η = Db`, `α` of ℚ-log form | **false** before option 2 (below); text signed off 2026-11-10; proved from B1, B2 (Appendix I) **proved 2026-11-10** |
| — | `isRegularTower_prefix` | helper: a prefix of a regular tower is regular | **proved** (2026-11-10; `Risch/QLog/Headline.lean`) |
| H | `risch_ne_unknown` | `risch T f ≠ .unknown r`, on every tower | **proved from S, B3 and the helper**; **proved outright 2026-11-10** (`Risch/QLog/Headline.lean`) |

The run-level statements S1–S6 quantify over every oracle family, so the same lemma serves the
headline (`orc = combFam`) and B3's induction (`orc = b1Below j`). Their questions are the run's
own (rule 9c): `runUW_cited` and `Exp.risch_cited_undecided` already fix where each comes from.

### How H3 excludes the internal-error and failed-certificate paths

`rischW`/`rischB` answer `.unknown .internalError` or `.unknown .notYetImplemented` on exactly
these paths, and `risch_ne_internal` (H3; ADR 0007 H-B2, **proved**) excludes all of them on every
tower:
- `checkTower T = .failed` (`checkTower_ne_failed`);
- a failed certificate: `runUW` answers `int` but `checkTowerIntegral` fails (`runUW_int_check`,
  no hypotheses);
- `undecided []` (`runUW_undecided`: the list is nonempty);
- `runUW` answers `internalError` or `notYetImplemented` (`runUW_total`).

So the headline's proof takes those two reasons from H3 directly, and only
`.parametricLogDeriv qs` needs the conjecture's argument. One level down, a failed certificate
makes `integrateWith` answer `other` (the open gap in the structural argument); it is excluded the
same way, by `runUW_int_check`, inside B2's proof.

### The gap: B2 and B3 are false on the current library

The structural argument said `∫α` "has only rational residues, which the producer splits off
(`restQ`)". That is wrong as stated. The log part (`logPartT`, and `logPartX`/`B`/`F`) finds the
rational residues with `Poly.fastRationalRoots` alone, an unverified search that tries only primes
below 2000. When none is suitable (each divides the leading coefficient or the discriminant), it
returns no roots and the whole factor becomes a root sum. Unlike `integrateRational` at the base,
the log part has no fallback to the complete search `Poly.rationalRoots`.

Machine-checked (`GapCheck`, Appendix H): in `ℚ(x)(t = eˣ)`, with `P` the product of the primes
below 2000 (843 digits; corrected 2026-11-10 from "842", which Appendix I's verbatim draft
still says),
`α_P = D(t − 1)/(t − 1) + (1 + P)·D(t − 2)/(t − 2)` has ℚ-log form, and `α_P = 0·1 + Dz/z`
(`z = (t − 1)(t − 2)^(1+P)`), so the true answer to the question `(η = 1 = Dx, α_P)` is `yes 0`.
But `fastRationalRoots` finds neither residue, `∫α_P`'s certificate has a root sum, and
`b1At 1 T1 1 α_P`, `expFam` and `combFam` all answer `undecided`. Control: with `1 + P` replaced
by `7`, the certificate is root-free and B1 answers `yes 0`.

What this does and does not show:
- **B3 is refuted** (`η = 1 = D x`), and B2 with it (its hypothesis at `i = 0` is B1 at the base,
  where the integrator has the complete search as fallback).
- **The headline is not refuted.** That needs a run whose site computes such an `α` with `η` the
  step's `Db`, and K0/K0b/K0c never saw a site `α` with residues beyond small integers. Whether a
  tower can force a site's `α` to carry residues like `1` and `1 + P` is open. Its coefficients
  come from the tower (exponents and log arguments), so a tower with logs of large-coefficient
  arguments is the place to look.

Options (for the lead's decision; none is in K1's scope):
1. **Library change** (a definition change, for sign-off): give the log part the same fallback as
   `integrateRational` (the complete `rationalRoots` on what `fastRationalRoots` leaves). Then B2
   and B3 become plausible as stated. Cost: the complete search factors the constant terms, which
   is infeasible on residues like `1 + P`. The run would still terminate (totality is proved), but
   take impractically long instead of answering `unknown`.
2. **Library change, cheaper at run time:** make `fastRationalRoots` complete. Search primes past
   2000 until one is suitable (one exists below a bound computable from the discriminant). Then
   prove the Hensel and reconstruction steps correct, which the file's docstring says are not
   formalized (an estimated 3–5 days).
3. **Restate the conjecture's B-step** for the residues the sites can produce, if K2–K4 show
   they are bounded by tower data. That would be weaker and harder to state cleanly.
4. **Record the gap and stop** the proof attempt (the README claim is unaffected).

### Option 2 in detail: complete rational roots by lifting (proposed 2026-11-08; signed off with amendments, see below)

The lead's leaning (2026-11-08) is option 2, whatever K0d shows, with B1–B3 and the headline then
restated on top of it. This is the proposal.

**What changes (a definition change).** `Poly.fastRationalRoots` (`Risch/Rational/FastRoots.lean`)
keeps its name and type, and its two proved facts keep holding: every listed number is a root
(`mem_fastRationalRoots`), and the list has no duplicates (`nodup_fastRationalRoots`). Its body
becomes a **complete** method, proved complete. So every user gets completeness without a change
of its own text:
- the log parts: `logPartX`, `logPartB`, `logPartF`, `logPartT` and `restQ` in `Risch/Run/Run.lean`;
- `Risch/Exp/ExpStep.lean`;
- `Risch/Exp/PolyStages.lean`, which keeps its `rationalRoots` fallback;
- `Risch/Exp/ElemForm0.lean`;
- `integrateRational`.

The fallbacks to the slow complete search `rationalRoots` become dead code but stay, untouched.
Their removal would be a separate cleanup.

**The method.** It avoids rational reconstruction, the unformalized step today:
1. Strip the factor `z` (root `0`). Let `F ∈ ℤ[z]` be the primitive integer form of the
   squarefree part (as now, `primIntCoeffs`), with `d = deg F` and `ℓ = lc F`.
2. **Monic transform:** `G(y) = ℓ^(d−1)·F(y/ℓ) ∈ ℤ[y]` is monic. A rational root `a/b` of `F`
   (lowest terms) has `b ∣ ℓ`, so `y = ℓ·a/b` is an **integer** root of `G`, with `y ∣ G(0) ≠ 0`.
   So `|y| ≤ |G(0)|`.
3. **A good prime, with a witness:** from the extended gcd of `F` and `F′` over `ℚ` (existing
   `xgcd`), clear denominators to `u·F + v·F′ = D` with `u, v ∈ ℤ[z]` and `0 ≠ D ∈ ℤ`. This is
   checked by multiplication. Any prime `p ∤ D·ℓ` makes every root of `G` mod `p` simple. Search
   the primes in order: at most `log₂|D·ℓ| + 1` of them can divide `D·ℓ`, so the search is
   bounded by a computable count, and the fuel is that count.
4. Find the roots of `G` mod `p` by trying every residue (`p` is small: about the bit length of
   `D·ℓ`).
5. **Newton lifting** of each simple root to a modulus `m = p^(2^k) > 2·|G(0)|`.
6. **Symmetric residue:** the unique `y ≡ r (mod m)` with `|y| ≤ m/2`. The candidate is `y/ℓ`.
7. Keep the candidates `c` with `R(c) = 0` (exact evaluation, as now), without duplicates.

**Statements for sign-off** (new file `Risch/Rational/HenselRoots.lean`; these are the stage
statements, as P4 had):

| id | statement |
|---|---|
| O2-D | the new body of `fastRationalRoots`, with its helpers: `monicT`, `bezoutZ` (the witness `u·F + v·F′ = D`, checked), `goodPrime`, `liftRoot`, `symRes` |
| O2-1 (prime) | `p` prime, `p ∤ D`, `u·F + v·F′ = D` ⇒ no `x` with `F(x) ≡ F′(x) ≡ 0 (mod p)`; and `goodPrime` returns some `p` (the bound) |
| O2-2 (Newton step) | `F(r) ≡ 0 (mod m)`, `w·F′(r) ≡ 1 (mod m²)` ⇒ `F(r − w·F(r)) ≡ 0 (mod m²)` and `r − w·F(r) ≡ r (mod m)` |
| O2-3 (uniqueness of lifts) | `p ∤ F′(r₀)`, `r₁ ≡ r₂ ≡ r₀ (mod p)`, `F(r₁) ≡ F(r₂) ≡ 0 (mod pᵏ)` ⇒ `r₁ ≡ r₂ (mod pᵏ)` |
| O2-4 (monic transform) | `F(a/b) = 0` in lowest terms ⇒ `b ∣ ℓ`, `G(ℓa/b) = 0`, and `|ℓa/b| ≤ |G(0)|` when `G(0) ≠ 0` |
| O2-5 (symmetric residue) | `m > 2B`, `|y| ≤ B`, `y ≡ r (mod m)` ⇒ `y = symRes r m` |
| **O2-C (completeness)** | `R ≠ 0`, `R(c) = 0` ⇒ `c ∈ fastRationalRoots R` |
| O2-S (kept) | `mem_fastRationalRoots`, `nodup_fastRationalRoots`, `fastRationalRoots_one` (unchanged texts) |

Completeness from the stages: the root `c = a/b` gives the integer root `y` of `G` (O2-4). Its
residue mod `p` is one of the roots tried (step 4), and simple (O2-1). The lift of that residue
and `y` agree mod `m` (O2-2 and O2-3), so `y` is the symmetric residue (O2-5), and `c = y/ℓ`
passes the exact check.

**Then (restated later, on top of O2-C):** B2 needs one more statement, "a log part whose residues
are all rational has no root sum": `restQ` is constant when every root of `Rq` is rational, by
O2-C. B1–B3 and the headline are then restated with no other change.

**Checks:** all of `Test/` (the producers' outputs could change only by finding more roots); the
corpus (`lake exe expcorpus`), with the expected answers unchanged; `GapCheck` flipped to
root-free and `yes 0` (a changed test expectation, recorded under rule 14, but not an
integral↔notElementary flip); the axiom audit; local CI. Negative controls:
- `fastRationalRoots` on polynomials with no rational root returns `[]`;
- the old body is shown to miss `(z − 1)(z − 1 − P)` (kept as a test of the new one);
- forged witnesses (`D = 0`, a wrong `u`) are rejected.

**Estimate: 5 days**, with a stop trigger at 7:
- O2-1 with the integer witness: 1 day;
- O2-2 and O2-3: 1.5 days;
- O2-4 and O2-5: 0.5 day;
- O2-C and the replacement: 1 day;
- the suite, corpus, CI and timing: 0.5 day;
- buffer: 0.5 day.

**Risk:** the timing of the new method on the corpus. It adds a gcd with cofactors per call. That
should be cheap next to the resultant, but it gets measured before merging.

### Option 2: signed off and implemented (2026-11-08)

**Sign-off.** The lead approved the approach and then the statements (the full Lean text of the
draft `~/scratch/o2/Draft.lean`), with three amendments:
1. `newton_step` (O2-2): the draft's hypothesis `p ∣ m` was too weak. The inverse of `G′(r)` mod
   `m²` need not exist. Counterexample (the lead's, checked in Lean, `~/scratch/o2/NewtonCex.lean`):
   `G = 2z`, `y = 0`, `p = 3`, `m = r = 6`. Every hypothesis holds, and the step gives
   `30 ≢ 0 (mod 36)`. Now `m` is a positive power of `p` (`hm : ∃ k, 0 < k ∧ m = p^k`), which is
   how `henselLift` calls it.
2. `monicT_root` (O2-4): the redundant `h0'` was dropped.
3. `bezoutZ_spec` (O2-1): the unused `hp : p.Prime` was dropped (a stronger statement).

**What landed** (branch `o2-hensel`):
- the body of `fastRationalRoots` is `O2.roots` (`Risch/Rational/FastRoots.lean`);
  `mem_fastRationalRoots` and `nodup_fastRationalRoots` keep their texts;
- `Risch/Rational/HenselRoots.lean` proves the stages and completeness,
  `mem_fastRationalRoots_of_eval_eq_zero` (`R ≠ 0`). The axioms are `propext`, `Classical.choice`
  and `Quot.sound`.
- One departure from the proposal's proof plan: O2-2 and O2-3 (uniqueness of lifts) were replaced
  by one statement, "Newton tracks the integer root" (a Taylor expansion,
  `Polynomial.binomExpansion`). O2-3 is not needed. The monic transform is Mathlib's
  `integralNormalization` (`toZPoly_monicT`).
- If the Bézout check ever fails, the body falls back to the complete `rationalRoots`, so
  completeness never depends on `bezout`. The old helpers (`candidatesModP`, `ratRecon`,
  `smallPrimes`) are kept, unused by the body.
- **Statement check:** `Test/Adr7Statements.lean`, section `O2`, checks every signed-off
  statement against the repository (`rfl` and `#same_binders`).
  `scripts/test_adr7_statements.py` has five new negative controls:
  - the draft's false `newton_step`;
  - O2-C without `R ≠ 0`;
  - a forgery concluding about `rationalRoots`;
  - `hp` restored;
  - a binder-kind change.

  Output: "Adr7Statements negative control passed (3 positive, 22 negative controls, each failing
  at its intended lines; location check self-test)".

**Changed test expectations (rule 14).** Neither is an `integral`↔`notElementary` flip. Both
guards recorded the old body's gap, which option 2 closes:

| test | old | new | why |
|---|---|---|---|
| `Test/ElemForm0Cex.lean` | `fastRationalRoots rq = []` (residues `1`, `1 + P`) | `(fastRationalRoots rq).length = 2` | the finder is complete |
| `Test/SpdeFuel.lean` | `fastRationalRoots ((z − 1)(P·z − 1)) = []` | `… .length = 2` | the finder is complete |

**Corpus answers and timing** (`~/scratch/o2/timing/`): both arms back to back, sequential, 120 s
limit, minimum of 3 runs under 10 s.

| corpus | entries | before | after | ratio |
|---|---|---|---|---|
| `rational.json` | 50 | 1.78 s | 1.52 s | 0.85 |
| `explog.json` | 171 (2 time out in both) | 424.8 s | 420.8 s | 0.99 |

- 215 of 223 outputs are byte-identical.
- The other 8 list the same log terms in another order: B-2.5.2, H-mixed-mult, H-signs, H-big1,
  H-big2, R-exp-801, R-exp-844 and R-log-486. A multiset comparison finds no difference, and its
  control (a forged coefficient) is caught.
- No `Test/` guard pinned the order: the full suite fails only on the two rows above.

**The gap example is decided.** K1's `GapCheck` re-run on the new build
(`~/scratch/o2/GapCheckAfter.lean`): `∫α_P`'s certificate is root-free, and `b1At` and `combFam`
answer `yes 0` (both were `undecided`).

**Not changed, recorded for P14.** On `ElemForm0Cex`'s input, the full `elemForm0` run used to
hang (the complete fallback factoring the 843-digit `P`). It now reaches the root exit and
overflows the stack forming `z = x·(x−1)^(1+P)` by unary powering (`ElemForm0.lean:82`, the
same pattern as `stripG`; `notes/p14-slow-inputs.md`). Neither run gives an answer, and neither
is a test.

**Next:** B1–B3 and the headline, restated on top of O2-C (for sign-off), then K3.

### K3: L1–L3 and S1–S3 proved (2026-11-09; in the library since the K3 merge)

**In the library** (branch `k3-lib`, the K3 merge; the lead's instruction after approving K3,
2026-11-09). The draft's proofs moved to `Risch/QLog/`, namespace `Risch.QLog`, imported from
`Risch.lean`:
- `Basic.lean`: K1-D1 `IsQLogForm`, K1-D2 `PLDQ.QLog` (signed-off bodies, unchanged), their algebra, and
  the sanity tests `qlog_deriv`, `qlog_logDeriv`, `qlog_zero_derivation`, `qlog_inv_x`,
  `not_qlog_irrational` (the draft's Parts 1 and 11);
- `Exp.lean`: L1–L3 (Parts 2–10). `rdeExp_qlog_specialDenom`, `_degreeBound` and `_cancel` are now
  corollaries of `rdeExp_qlog_all`; the draft's separate L1 proof (Part 4's `PSD`) was dropped;
- `Run.lean`: S1–S3 (Part 12).

The signed-off texts (D1, D2 by `Iff.rfl` against their bodies; the five sanity tests; L1–L3;
S1–S3) are in `Test/Adr7Statements.lean`, section `K1`, each checked against the library by `rfl`
and `#same_binders`. `scripts/test_adr7_statements.py` has five new negative controls for them
(L1 without `hf`; a forgery of S1 concluding about degreeBound, proved by S2; L3 without
`q.j = n`; D1 with integer coefficients; `qlog_logDeriv`'s `h` implicit). Lemma map: RISCH-108
(D1, D2, the sanity tests), RISCH-109 (L1–L3), RISCH-110 (S1–S3).

The controls are tests:
- `Test/Kernel/QLogSemantic.lean`: `semantic_ctl` and its helpers, as in the draft, and
  `l1_needs_hf`: L1 **without** `hf` is false (at `T1`'s exp step `rdeXWith` is `rdeExp` with the
  run's own drivers below, so `semantic_ctl` refutes it). This replaces the syntactic `hf` control
  (`K3negctl.lean`), which only showed that the proof used `hf`. **The semantic control runs in the
  local gate only** (the kernel-examples step, and `scripts/fullsuite.sh`), as the other kernel
  examples do; GitHub's runner skips `Test/Kernel/`. Measured 2026-11-09: 58 s, 14.0 GB peak;
  `run_tests.py` gives it TIMED 300 s and RSS_MB 20000 (signed off by the lead).
- `Test/QLogControls.lean` (2 s, 3.3 GB): S1–S3 need `hreg`: the S-proofs with `hreg` found by
  `assumption` fail without it (`fail_if_success`), and compile with it (a positive twin for each).

**First gate attempt failed (2026-11-09, record `728a2169`, `Busy: no`).** The two controls were
first one file, `Test/QLogControls.lean`, in the parallel phase; the `decide +kernel` evaluation
(14.0 GB) went over its 6144 MB per-file cap: `FAIL Test/QLogControls.lean (memory)`, nothing
pushed. Only its time had been measured before the merge; a new test's peak memory is now measured
too (the lead, 2026-11-09). Fix (option 1, signed off): the semantic part moved to `Test/Kernel/`
as above, and the gate's kernel step (`scripts/ci_local/run_steps.py`) now runs **every**
`Test/Kernel/*.lean`, one at a time, each with its own `run_tests.py` limits (before: only
`ExitExamples.lean`, so a new kernel file would not have been gated). New control in
`scripts/test_ci_local.sh`: `kernel-file-failing` (a second kernel file with a false guard fails the
step) with its positive twin `kernel-file-passing`.

**Checks run for the move** (in `~/scratch/wt-k3lib`, on `main` 1b9b7db plus the branch):
- `lake build Risch`: green.
- `lake env lean Test/QLogControls.lean`: no errors (about a minute). A copy with `hreg` added to the
  three negative examples (`~/scratch/k3lib/QLogControlsNeg.lean`) fails at exactly those three
  `fail_if_success` lines; `#print axioms` of `semantic_ctl` and `l1_needs_hf`: the standard three.
- After the split: `/usr/bin/time -v lake env lean`: `Test/QLogControls.lean` 1.8 s, 3.3 GB;
  `Test/Kernel/QLogSemantic.lean` 57.9 s, 14.0 GB. `run_tests.py --only` both: `tests fail=0`;
  without the new RSS_MB entry: `FAIL Test/Kernel/QLogSemantic.lean (memory)`.
- Kernel step: `scripts/test_ci_local.sh`: all cases ok; with the old `run_steps.py`,
  `kernel-file-failing` FAILS (exit 0, wanted 1). The step's real command with a temporary
  `Test/Kernel/ZFalseGuard.lean`: `tests fail=1` (ExitExamples 85.9 s, 12.9 GB and QLogSemantic
  56.3 s, 14.5 GB passed). `scripts/test_docs_only.sh`, `scripts/test_run_tests.py`: passed.
- `lake env lean Test/Adr7Statements.lean`: no errors. `python3 scripts/test_adr7_statements.py`:
  "passed (3 positive, 27 negative controls, each failing at its intended lines; location check
  self-test)".
- `scripts/check_axioms.sh`: passed (6477 declarations, 104 in `Risch.QLog`, all within the standard
  three). `python3 scripts/check_lemma_map.py`: passed (167 proved rows). `python3
  scripts/check_imports.py`: passed.

**The scratch draft** (branch `k3-exp-sites`, `drafts/k3/`, not imported, not on `main`; kept as
the record of the proof as first checked):
- `K3.lean`: K2's file plus Parts 5–12;
- `K3ax.lean`: the same file with `#print axioms`;
- `K3negctl.lean`, `K3Snegctl.lean`: the controls;
- `K3descent.lean`: the signed-off descent statement, with `sorry`.

`K3.lean` has no `sorry`. Commits 5145853, b750c9f, ed09555.

**Proved** (each depends on `propext`, `Classical.choice` and `Quot.sound` only):
- **L1–L3 at once:** `rdeExp_qlog_all`.
  - degreeBound: transported to `t = 0` by `σ : t ↦ 1/t` (`sig_deriv`: `σ∘D_{η·t} = D_{−η·t}∘σ`); then `lc_ratio_qlog` and `qlog_alphaDB`.
  - cancel: SPDE carries "`b/a` has ℚ-log form" to its terminal call (`spdeLoop_inv`, `ratQ_step`, `polQ_term`); then `qlog_beta`.
- **K1's sanity tests:**
  - `not_qlog_irrational`, from the residue lemma `exists_const_residue` (`Risch/Monomial/ResidueCriterion.lean`). Over `ℚ` its constant `c₀` is rational, and `x² − 2 ∤ 1 − 2c₀x` by degree.
  - `qlog_inv_x`.
- **S1–S3:** `runUW_qlog_specialDenom`, `runUW_qlog_degreeBound`, `runUW_qlog_cancel`. Their texts (variables, `include`, statements) are identical to Appendix H's; a whitespace-normalized comparison was run. The proof chain:
  - `rdeExp_qlog_full`: every question of `rdeExp`, its own and the lifted ones, has ℚ-log form, given the same for the level below on coefficients of ℚ-log form. Its calls below are `i·η₀`, `β + k·η₀` and `(i + m)·η₀`, using restricted versions of the four generic cancel-stage lemmas.
  - `rdeDWith_qlog`: the induction over the driver.
  - `runUcoreWith_qlog`: P11a's run, whose coefficients are `i·Db0`.
  - `drvs_ps`: P11b's drivers ask only at `pSpecialDenom`, `pDegreeBound` and `logDeriv`.
  - `runUW_ga`: the induction over `runUW`.

**Correction to the K3 checkpoint report (2026-11-09).** S1–S3 do **not** need a log-level
descent:
- `rdeLog` never answers `undecided` (`rdeLog_NU`, `derivLog_NU`, `Risch/Run/UnknownIff.lean`, on `main`), so no question passes up through a log level of `rdeDWith`.
- The 4-day extension granted on the checkpoint's claim was withdrawn by the lead. S1–S3 were done within K3's original box.

**Negative controls (rule 9):**
- **Semantic:** `semantic_ctl`.
  - Setup: the regular tower `ℚ(x)(eˣ)` (`isRegularTower_T1`), `f = 1/(x² − 2)`, `g = 1`, and an oracle family answering `undecided` everywhere.
  - Result: `rdeXWith` cites a specialDenom question with `α = −1/(x² − 2)`, which has no ℚ-log form (`not_qlog_irrational`). The degreeBound question has the same `α` (`#eval`).
  - So `rdeExp_qlog_full`'s hypothesis on `f` cannot be dropped.
  - The evaluation is `decide +kernel` (`ctl_eval`, about a minute; no extra axiom). It runs the driver's gcds in the kernel. That is acceptable for a test, but it is not a certificate check (ADR 0003 §6).
- **Syntactic:**
  - `K3negctl.lean` (L1–L3 without `hf`): 6 errors.
  - `K3Snegctl.lean` (S1–S3 without `hreg`): 3 errors, at its three uses.

**Checks run** (in `~/scratch/wt-k3` at `main` 259539f, `lake build Risch` green):
- `lake env lean drafts/k3/K3ax.lean`: no errors. The axioms of the 14 printed theorems are the standard three; 2m17s.
- `lake env lean drafts/k3/K3Snegctl.lean`: 3 errors (`hreg`).

**Signed off (lead, 2026-11-09): `qlog_log_descent`** (`drafts/k3/K3descent.lean`, as drafted,
with `hreg`).
- Statement: over a regular `T.snoc (log u0)`, an element `β` of the level below with ℚ-log form in `Lvl n(t)` has it in `Lvl n`.
- Proof route: ADR 0006's tracked core `exists_liouville_form_log_tracked` with `A = β`. It gives `β = Σ qᵢ·lcᵢ′/lcᵢ + c₁·Du0/u0 + c₀′` with `c₁′ = 0`, so `c₁ ∈ ℚ` by regularity.
- To be proved at the start of S4–S6, not in K3.
- Where it is used: P11b's `coreG .prim` passes the terminal `β = fin.2.1.coeff 0` to `below` (`primRounds`), and the log level's `param` lifts those questions.

**Open item for S4–S6 (re-check there).** `paramPrimX0` sends `r₁ = −lc b/lc a` to `intLimFrom`
and `logDeriv3` one level down.
- Its ℚ-log form needs a value-at-∞ analogue for primitive monomials. This is K2/K3's `σ` argument, which is for exp levels.
- `qlog_log_descent` does not cover it.
- Not traced in detail. The earlier estimate of 2–3 days is unchecked.
- **Update (K4, below):** the value-at-∞ analogue is proved as L7's core (`vinf_qlog`), so the
  `logDeriv3` argument is covered; `intLimFrom`'s use of `r₁` is still to be traced in S4–S6.
- **Resolved (S4–S6, below):** `intLimFrom li r₁ η₀` calls LimitedIntegrate with `r₁` as the
  **integrand**, not as an RDE coefficient. LimitedIntegrate's questions come from the parametric
  driver with coefficient `0` (`liFromParam (param 0 2 ![f, −w])`; `paramExpLI` is `coreG` with
  `f = 0`), so they have ℚ-log form whatever its arguments; `r₁` needs ℚ-log form only for P9b
  (`ld r₁`), which is L7.

**Next:** K4 (L4–L7, local lemmas), then S4–S6 starting with `qlog_log_descent`.

### K4: L4–L7 proved (2026-11-09; branch `qlog-k4`, gated with K3)

**In the library:** `Risch/QLog/Param.lean` (namespace `Risch.QLog`, imported from `Risch.lean`).
Each statement is Appendix H's text, unchanged, checked against the library in
`Test/Adr7Statements.lean` (section `K1`, by `rfl` and `#same_binders`). Each depends on `propext`,
`Classical.choice` and `Quot.sound` only (`#print axioms`).
- **L4 `alphaSD_qlog`** (pSpecialDenom). `expND_ratio`: in the model `Lvl n(t)` (`φ = id`),
  `a(0) ≠ 0`, `h ≠ 0` and `b/a = f − Dh/h` for `b = bnum/tᵏ` (from `expND_facts`:
  `den f = tᵏ·dₙ`). With `ord_t b = 0`, `α = −b(0)/a(0)` (`alphaSD_qlog_model`), the value at
  `t = 0` of `−b/a`, of ℚ-log form by K2's `ev0_qlog`.
- **L5 `alphaDB_qlog`** (pDegreeBound). `B/A = b/a + n_s·η₀ = f − Dh/h + n_s·Db₀` (`pm_mulXz`
  for the shift `t^{N−k}`), of ℚ-log form for **any** integer `n_s`; with `deg B = deg A`,
  `−α = lc B/lc A` is its value at `∞` (K3's `lc_ratio_qlog`). `sdStage`'s `hsd` is therefore
  unused. **Amended 2026-11-09 (lead sign-off):** `hsd` dropped from the statement, together with
  `orc` and `qs₁`, which only `hsd` used; a strengthening (the conclusion now holds for every
  integer `nS`). Appendix H, `Test/Adr7Statements.lean` and the K1-L5 controls updated with
  milestone `qlog-s4`; new control: "K1-L5 with the unused hsd restored" (fails at rfl and
  #same_binders).
- **L6 `ldAlpha0_qlog`** (logDeriv at an exp level). `stripL` gives `α − Dz₁/z₁ = r` with `r = r₀`
  constant (`OracleSpec.stripG_some`), so `r₀` has ℚ-log form in `K(t)`; it is its own value at
  `t = 0` (`ev0_const`), of ℚ-log form in `K` by `ev0_qlog`.
- **L7 `ppR1_qlog`** (paramPrimX0's `r₁`; primitive `Dt = η₀`, the constants of `K(t)` are `ℚ`).
  In the model `B/A = f − Dh/h` (of ℚ-log form, regular at `∞` since `deg B = deg A`) and
  `−r₁ = lc B/lc A` is its value at `∞` (`vinf_div`). The core, `vinf_qlog`: a ℚ-log form regular
  at `∞` has a ℚ-log-form value there. Value at `∞` is read through `σ : t ↦ 1/t` (K3's `sig`;
  `sig_reflect`: `σ(p) = reflect_N p · t^{−N}`), but no conjugated derivation is needed:
  - (A) `vinf_logDeriv`: `V(Dh/h) = D(lc num)/lc num − D(lc den)/lc den` (the implicit derivative
    of a primitive monomial does not raise the degree and has top coefficient `D(lc)`).
  - (B) `vinf_deriv`: if `Dc` is regular at `∞`, write `c = P + R/Q` (`deg R < deg Q`). `D(R/Q)`
    vanishes at `∞`, so `DP` is a constant (`natDegree_eq_zero_of_vinf`). If `deg P = d ≥ 2`:
    `D(lc P) = 0`, so `lc P = q ∈ ℚ`, and the `t^{d−1}` coefficient gives
    `D(c_{d−1} + d·q·t) = 0`, so `t ∈ K`, impossible. So `P = c₁t + c₀` with `Dc₁ = 0`, `c₁ ∈ ℚ`,
    and `V(Dc) = Dc₀ + c₁·η₀`, of ℚ-log form as `η₀` is.
  - The constants hypothesis is used only for "constants of `K` are `ℚ`" and "`t ∉ K`" in (B).

**Statement check:** `Test/Adr7Statements.lean` gains L4–L7 (texts compared with Appendix H by
`diff`: identical up to `:= by`). `scripts/test_adr7_statements.py` gains four negative controls:
L4 without `hf` (rfl, binders); L5's `nS` implicit (binders only); L7 without `hreg` (rfl,
binders); and a forgery, L7 about `−r₁` proved by `(ppR1_qlog …).neg` with no `sorry` (rfl only).
The K1-L1 control's description now names `Test/Kernel/QLogSemantic.lean` (it moved in the K3
merge), as does lemma-map row RISCH-109. Lemma map: RISCH-111 (L4–L7).

**No new semantic control.** The lead's option 2 (a cheaper semantic control) was to be taken only
if K4's bridge lemmas made it cheap. K4's lemmas are local (stated on `expND`'s, `ldAlpha0`'s and
`ppB`'s outputs, not on a run), so they give no cheaper route to the run-level control; not
attempted.

**Checks run** (in `~/scratch/wt-qlog`, branch `qlog-k4` = `k3-lib` plus K4):
- `lake build Risch`: green. `#print axioms` of the four: the standard three.
- `lake env lean Test/Adr7Statements.lean`: no errors; `/usr/bin/time -v`: 2.2 s, 3.2 GB peak.
- `python3 scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive,
  31 negative controls, each failing at its intended lines; location check self-test)".
- `python3 scripts/check_lemma_map.py`: passed (168 proved rows). `scripts/check_axioms.sh`: passed
  (6498 declarations). `python3 scripts/check_imports.py`: passed (241 files).

### S4–S6: proved (2026-11-09; branch `qlog-s4`)

**In the library:** `Risch/QLog/Drv.lean` (namespace `Risch.QLog`, imported from `Risch.lean`).
K1-S4–S6 and K1-S (`runUW_qlog`) are proved with their Appendix H texts. K1-S's proof is the
signed-off one, from S1–S6. `qlog_log_descent` is proved with its signed-off text
(`drafts/k3/K3descent.lean`, branch `k3-exp-sites`, b750c9f).

All new declarations use only `propext`, `Classical.choice` and `Quot.sound`.

**Also in this milestone:**
- **The K1-L5 amendment** (signed off by the lead, 2026-11-09). `hsd` is dropped, with `orc`
  and `qs₁`, which only `hsd` used. This strengthens the statement.
- **A refactor of L5's proof** (statement unchanged). Its ratio part is now the lemma
  `expBD_ratio_qlog`, which S4–S6 reuse.

**The route.** S4–S6 are the site cases of one theorem. `runUW_qlog_all`: every question `runUW`
cites on a regular tower has ℚ-log form, for every `f` and every oracle family. It is proved by
the same tower induction as K3's `runUW_ga`, plus an invariant on P11b's drivers, `drvs_qlog`
(`DrvQ`):
- `param` cites only ℚ-log questions **when its coefficient has ℚ-log form**.
- LimitedIntegrate (`li`) cites only ℚ-log questions **whatever its arguments**: its parametric
  call has coefficient `0`.
- `logDeriv3` cites only ℚ-log questions **when `α` has ℚ-log form**.

`drvs_qlog` is proved by induction on the tower. The pieces:
- **The run's calls.** `stepLogW`'s questions are LimitedIntegrate's (`ippLoop3_qs`) or the level
  below's. `stepExpR` calls `param` with coefficient `i·Db₀ = D(i·b₀)`. The `isLogBelowExpB`
  branch is P11a's (`runUcoreWith_qlog`, K3).
- **`viaWeak`** passes `f − Dq/q` down (`viaWeak_qsQ`).
- **Exp level, `paramExpX0`** (`paramExpX0_qlog`): `sdStage` is L4; `bdStage` is L5. The core
  enters with `B/A` of ℚ-log form (`expBD_ratio_qlog`, carried back from the model by
  `qlog_of_toRF_X`).
- **Exp level, LimitedIntegrate:** `paramExpLI` is `coreG` with `b/a = −Dh_n/h_n − k·Db₀`
  (`liReduceExp_ratio`).
- **Exp level, P9b:** L6 (`logDeriv3_exp_questions`).
- **Log level, `paramPrimX0`** (`paramPrimX0_qsQ`):
  - LimitedIntegrate as above.
  - P9b's `r₁` by L7. Its hypothesis that the constants of `K(t)` are `ℚ` is the tower's
    regularity.
  - The core enters with `B/A = f − Dh/h` (`pp_ratio`).
- **Log level, P9b:** `stripL` leaves a constant `r₀` with `α − Dz₁/z₁ = r₀`, which has ℚ-log
  form in `K(t)`. `r₀` descends by `qlog_log_descent`, and the level below's P9b applies.
- **The core** (`coreG_qsQ`):
  - The rounds call the level below with `b₀ + j·η₀` (exp) or `b₀` (primitive). `b₀` is the
    constant left by the SPDE loop, which keeps `b/a` of ℚ-log form (`stepsEnd_ratio`):
    - a gcd step leaves the ratio unchanged;
    - an SPDE step adds `Da/a`.
  - When the rounds run, the loop ends with `a = 1` and `deg b = 0`, so `Frac.C b₀` has ℚ-log
    form in `K(t)` (`coreG_b0`).
  - At an exp level `b₀` descends by its value at `t = 0` (`ev0_qlog`; `qlog_const_exp`), and
    `j·Db₀ = D(j·b₀)`.
  - At a log level `b₀` descends by `qlog_log_descent`.
- **`qlog_log_descent`:** ADR 0006's tracked core `exists_liouville_form_log_tracked` with
  `A = β`, then `c₁ ∈ ℚ` by regularity. The proof follows the signed-off route.

**Statement check.** `Test/Adr7Statements.lean` now covers:
- K1-L5 as amended;
- K1-S4–S6 and K1-S;
- `qlog_log_descent`.

Each copy is compared to the library by `rfl` and `#same_binders`. The file takes 2.2 s, with a
3.3 GB peak.

**New negative controls** (`scripts/test_adr7_statements.py`). Each fails at its intended lines:
- K1-L5 with the unused `hsd` restored (the statement before the amendment): rfl and binders.
- K3-LD without `hreg`: rfl and binders.
- A forgery: K3-LD about `−β`, proved by negating `qlog_log_descent`. It compiles without
  `sorry`, so only rfl catches it.
- K1-S4 without `hreg`: rfl and binders.
- A forgery: K1-S5 claiming the logDeriv site, proved by `runUW_qlog_logDeriv`. Only rfl catches
  it.

The existing control "binder kind: K1-L5's `nS` implicit" was updated to L5's new binder line.

**No new semantic control**, as for K4. The run-level statements have no hypothesis besides
regularity, and S1–S3's semantic control (`Test/Kernel/QLogSemantic.lean`) already shows the
coefficient hypothesis is needed one level down.

**Checks run** (in `~/scratch/wt-qlog-s`, branch `qlog-s4` from `main` aa5a012):
- `lake build Risch`: green.
- `lake env lean Risch/QLog/Drv.lean`: no errors; `/usr/bin/time -v`: 1m10s, 3.4 GB peak.
- `#print axioms` of `qlog_log_descent`, `expBD_ratio_qlog`, `alphaDB_qlog`, `paramPrimX0_qsQ`,
  `paramExpX0_qlog`, `drvs_qlog`, `runUW_qlog_all`, K1-S4–S6 and `runUW_qlog`: the standard three.
- `python3 scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive,
  36 negative controls, each failing at its intended lines; location check self-test)".
- `python3 scripts/check_lemma_map.py`: passed (169 proved rows; new row RISCH-112).
- `scripts/check_axioms.sh`: passed (7460 declarations).
- `python3 scripts/check_imports.py`: passed (255 files).

**Next:** B1–B3 and the headline, which wait on the complete rational-root finder (status above).

### B1–B3 and the headline restated on option 2 (proposed for sign-off, 2026-11-09)

**Status:** **signed off (lead, 2026-11-10)**: B0, the generalized B2, and B1, B3, the helper and
the headline with their Appendix H texts (next subsection). Restated at the lead's request, on
`main` at `8eacc14`.
On that commit `fastRationalRoots` is complete (option 2, merged as `2326a1a`:
`mem_fastRationalRoots_of_eval_eq_zero`, O2-C), and K1's provenance part is proved. The Lean
text is in Appendix I (`~/scratch/k1b/Draft.lean`, verbatim). It is scratch only, with no
library change.

The ids are Appendix H's. In the lead's wording:
- K1-B1 is "the found-root-fails-check branch is unreachable";
- K1-B2 is "certificates one level down have no root sums";
- K1-B3 is "B1 decides every question of ℚ-log form".

| id | Lean name | change from Appendix H | uses |
|---|---|---|---|
| B0 | `restQ_sqfreeQ_of_rational_roots` | **new**: if every root of `R` over `ℚ̄` is rational, `restQ (sqfreeQ R)` is constant | **O2-C**, `mem_`/`nodup_fastRationalRoots` |
| B1 | `b1Core_ne_undecided` | text unchanged | neither (see below) |
| B2 | `integrateWith_qlog` | **generalized**: any correct family `orc` that decides the ℚ-log-form questions (`η = Db`) below level `j`, instead of `b1Below j` plus a hypothesis on `b1At` | **O2-C via B0**; S (`runUW_qlog`), `ev0_qlog`, `qlog_log_descent` |
| B3 | `b1At_qlog` | text unchanged; **proof given** from B1, B2 (with `orc = b1Below j`) and `qlog_deriv` | through B1, B2 |
| — | `b1Below_correct` | new helper, **proved** (as in `b1Fam_correct`'s proof) | — |
| — | `isRegularTower_prefix` | text unchanged | — |
| H | `risch_ne_unknown` | text and proof unchanged | S, B3, H3 (`risch_ne_internal`) |

What is left to prove is B0, B1, B2 and the prefix helper. B3 and H are proved from them, and
the file checks with exactly those four `sorry`s.

**How each uses option 2's completeness and the K-stage results.**
- **B0** is the one place O2-C enters. `sqfreeQ R` is squarefree and nonzero, and by
  hypothesis all its roots are rational. O2-C puts every one of them in
  `fastRationalRoots (sqfreeQ R)`, and the list has no duplicates. So `linQ` of the list has
  the same degree as `sqfreeQ R` and divides it, and `restQ` is the constant quotient. Every
  log part emits a root sum exactly when this `restQ` (or `logPartX`'s identical
  `divR Rq lin`) is non-constant. That covers `logPartX`, `logPartB`, `logPartF` and
  `logPartT`, on all three run paths: `runX` on log towers, P11a's `runUcoreWith`, and P11b's
  `stepLogW`/`stepExpR`. With the old body, B0 was false: `(z − 1)(z − 1 − P)`, Appendix H's
  `GapCheck`.
- **B1** uses neither. When `b1Target` returns `(m, N, u)`, the two root-free certificates give
  `N·(α − m·η) = Du/u` with `u ≠ 0`. When `nthRootC` returns `z`, then `z^N = u`. So
  `z ≠ 0` and `α = m·η + Dz/z`, and the final check passes. B1 is independent of option 2
  because it assumes root-free certificates. `hreg` may turn out unused; if so, the proof will
  drop it, which only strengthens the statement.
- **B2** uses both. The planned proof has two parts:
  - *Decided.* `α = Dc + Σ qᵢ·Dhᵢ/hᵢ` has an elementary integral, so `runUW orc T α ≠ .no`
    (`runUW_no`). It is not `.undecided qs`: every cited question has ℚ-log form
    (**`runUW_qlog`, K1-S**), so `hdec` decides it, contradicting `runUW_cited`. It is not an
    internal error (`runUW_total`). So it answers `.int`, and `runUW_int_check` passes the
    certificate.
  - *Root-free,* by induction along `runUW`'s recursion.
    - At each level, the residues of the Hermite simple part of a ℚ-log-form element are
      rational: each is `Σ qᵢ·ord(hᵢ)` at the place, and `Dc` contributes no residue at a
      normal place. That needs a new lemma built on `Risch/Monomial/ResidueCriterion.lean`
      (`eval_monoRTResultant`, `exists_const_residue`). So `Rq`'s roots are rational, and
      **B0** removes the root sum.
    - What the level passes `down` is again of ℚ-log form, one level down. At a log level it is
      `a₀` after the IPP loop: the IPP subtracts `D(·)` and `c·Du/u` with `c ∈ ℚ`, and
      **`qlog_log_descent`** descends the result. At an exp level it is the coefficient of `t⁰`
      (**`ev0_qlog`** and the value at `t = ∞`, as in K3).
    - Closure of ℚ-log form under subtracting `Dv₀` and rational log terms is a short local
      lemma.

  These stage statements (the residue lemma, the descent of `down`'s argument per path, the
  closure lemma) will be proposed for sign-off before B2's proof starts, as P4's were.
- **B3** is proved in the draft, by strong induction on `j`. `b1Below j` is correct
  (`b1Below_correct`) and decides ℚ-log-form questions below `j` (the induction hypothesis).
  So B2 gives root-free certificates for `η = Db` (ℚ-log form by `qlog_deriv`) and for `α`, and
  B1 finishes.
- **H** is Appendix H's proof, unchanged. `internalError` and `notYetImplemented` are excluded
  by H3. A cited `unknown` gives a question `q` that `combFam` and `b1At` leave undecided
  (`risch_cited_undecided`). `q.α` has ℚ-log form (**`runUW_qlog`** with `orc = combFam`), and
  B3 contradicts that.

**Risk in B2:** `readMonic`/`logPartX` read the monic resultant's coefficients with
`ToRat.toRat?`. They are rational, since the roots are, but B2 needs `toRat?` to succeed on
every rational constant of `Lvl n`. That has not been checked yet.

**A finding (not a gap in the statements).** B3 says `b1At 1 T1 1 α_P = yes 0`, but evaluating
it overflows the stack (exit 134, 7.6 s, 12.9 GB peak, `~/scratch/k1b/G5.lean`;
`combFam` likewise, `G6.lean`). `b1Target` builds `u = (t − 1)·(t − 2)^(1 + P)` by
`logProd`, a power with an 843-digit exponent. Before option 2 the same input answered
`undecided` at once. So on residues like `1 + P`, B1 cannot evaluate in practice where it used
to answer `undecided` at once. The headline concerns `risch`'s value, and is unaffected. A
remedy, such as keeping `u` as a product of powers and taking `N`-th roots factor by factor,
would change B1's definition and is not proposed here.

**Checks run** (in `~/scratch/wt-k1b`, `origin/main` `8eacc14`, library built):
- `lake env lean ~/scratch/k1b/Draft.lean`: no errors; `sorry` warnings exactly on B0, B1, B2
  and `isRegularTower_prefix`. 4.7 s, 3.3 GB peak.
- `GapCheck`, flipped by option 2:
  - `fastRationalRoots` finds both residues `1` and `1 + P`, and `restQ` is constant;
  - `integrateWith (b1Below 1) T1 α_P` is root-free (it had one root sum);
  - with residues `1` and `7`, `b1At` and `combFam` answer `yes 0`.
- Controls for the hypotheses:
  - B0 needs rational roots: `z² − 2` leaves `restQ` of degree 2.
  - B2 needs ℚ-log form: `1/(x² − 2)` gets a root sum.
  - B3 needs ℚ-log form: `b1At 0 base 1 (1/(x² + 1))` is `undecided`.
- Negative control (rule 9): `~/scratch/k1b/NegCtl.lean`, the draft with all 7 guards flipped.
  All 7 fail, at its lines 143, 146, 151, 152, 153, 155 and 157.
- Text comparison (whitespace-normalized) with Appendix H: B1, B3, the helper and H (with its
  proof) are identical; B2 differs, as intended.

**Next (done 2026-11-10, next subsection):** stop for the lead's sign-off. After it, the B2 stage statements, then the proofs (B0,
B1 and the helper first, since they are independent of B2).

### Signed off (2026-11-10); B2's open risk; the helper; B2's stage statements (proposed)

**Sign-off (lead, 2026-11-10).** Signed off:
- **B0** (`restQ_sqfreeQ_of_rational_roots`);
- the **generalized B2** (`integrateWith_qlog`);
- **B1, B3, the helper and the headline**, keeping their Appendix H texts.

The texts are Appendix I's. The lead also asked for four follow-ups, done below:
- check B2's open risk first;
- propose B2's stage statements (the residue lemma and the closure lemma);
- prove `isRegularTower_prefix`;
- record the B1 stack overflow on `α_P` in `notes/p14-slow-inputs.md`, as another case for the
  factored-witness follow-up. No definition change now.

**B2's open risk: closed.** The question was whether `ToRat.toRat?` succeeds on every rational
constant at every level the log parts use. It does:
- The log parts are generic in `K` with `[ToRat K]`. The run instantiates them at `K = ℚ` (the
  base, `baseRun`) and `K = Lvl n` (every other level).
- At `K = ℚ`, `toRat? = some`.
- At `K = Lvl n`, the instance is `lvlToRat n`, at every `n`. This is the same function the
  `Frac (Lvl n)` instance gives at `n + 1` (checked by `rfl`), so there is no second instance
  path. `lvlToRat_ratCast` (`Risch/Run/ToRatSpec.lean`, proved) gives
  `lvlToRat n (q : Lvl n) = some q`. So any `x = (q : Lvl n)` is read as `q`.
- `readMonic` (`logPartB`/`F`/`T`, `OracleCore`) succeeds whenever the monic coefficients are
  rational. This is proved in the check file, by the argument of `readMonic_toK_isSome`.
  `logPartX` reads the same coefficients inline.

Checked by `~/scratch/k1b/ToRatCheck.lean` (Appendix J) on `main` at `17dded8`, which includes
the P14 Frac change. It has no errors.

Negative control (rule 9): `ToRatNeg.lean` flips 3 checks, and all 3 fail:
- `x` read as a rational;
- `3/7` read as `3/8`;
- the cast lemma applied at `q + 1`.

**The helper: proved.** `Risch.QLog.isRegularTower_prefix` (`Risch/QLog/Headline.lean`) is
proved by induction on the tower, from `IsRegularTower.of_snoc`, `Tower.prefix_self` and
`Tower.prefix_snoc_of_le`. Its text is Appendix I's. It is checked in `Test/Adr7Statements.lean`
(`rfl` and `#same_binders`) with two new negative controls in
`scripts/test_adr7_statements.py`. That script change adds cases only, with no logic change:
- `hreg` dropped (`rfl` and binders catch it);
- a forgery concluding `IsRegularTower T` by `hreg` (only `rfl` catches it).

The lemma map gains row RISCH-117.

**B2's stage statements (proposed for sign-off).** The Lean text is in Appendix J
(`~/scratch/k1b/B2Stages.lean`, verbatim). It checks on `main` with `sorry` on exactly these 8
statements, in 2.2 s with a 3.4 GB peak.

B2's proof runs by induction along `runUW`'s recursion. Every level does one of two stages:
- `logStage`, at log levels and at the base (`K = ℚ`), then IPP;
- `expLogStage`, at exp levels, then the coefficient RDEs.

Then it calls `down` on one element of the level below. The statements cover each step:

| id | Lean name | says | refines / uses |
|---|---|---|---|
| B2-R1 | `exists_rat_residue` | `p₀ + a/d + h` of ℚ-log form, `p` normal irreducible, `p ∣ d` squarefree, `h` without pole at `p` ⇒ `p ∣ a − q·Dd` with **`q ∈ ℚ`** | the ℚ-refinement of `exists_const_residue` (Bronstein Lemmas 5.6.1–5.6.2, pp.147–148): `q = Σ qᵢ·ν_p(hᵢ)` |
| B2-R2 | `monoRTResultant_monic_rat` | rational residues at every root of the normal `d` ⇒ `r/lc r = ∏ (z − qᵢ)`, `qᵢ ∈ ℚ` | the ℚ-analogue of `monicConstCoeffs_of_roots`, via `map_monoRTResultant` |
| B2-R3 | `logStage_ok_roots_nil`, `expLogStage_ok_roots_nil` | the run's stage on a ℚ-log-form `f` emits **no root sum** (hypotheses: `ToRatLawful K`; no new constants in the model: `hnc_of_regular` at the run's steps) | R1, R2, **K1-B0 (O2-C)**, and the existing bridges `residueInputsX_spec`, `toPoly_rtResultantM`, `rtResultantF_eq`, `readMonic_spec`, `lvlToRat_lawful` |
| B2-C | `logStage_ok_qlog`, `expLogStage_ok_qlog`, `qlog_ippNextX` | without root sums, what the stage leaves (`p`, resp. `Σ aᵢ·tⁱ`) has ℚ-log form, and every IPP step (`p − Dq₀`, any `b, c`) keeps it | `logStage_ok_eq`, `expLogStage_ok_eq`, the closure lemmas of `Risch/QLog/Basic.lean` |
| B2-D | `qlog_laurent_coeff0` | at an exp level with `η₀` of ℚ-log form, the `t⁰` coefficient of a ℚ-log-form Laurent polynomial has ℚ-log form in `K` | new. This is what `stepExpR` and P11a's exp step pass `down`. |

**A correction to the plan above.** It said the exp level's `down` argument descends by
`ev0_qlog`. That is wrong: `ev0_qlog` is the value at `t = 0` of an element regular there,
while `down` receives the `t⁰` coefficient of a Laurent polynomial. B2-D is that statement, so
the list has three items, not the two (residue and closure) named in the request. The log
level's descent is `qlog_log_descent` (proved), applied to IPP's `a₀`.

How B2 assembles from the statements:
1. **Decided.** As planned above: `runUW_no`, `runUW_qlog` with `hdec` and `runUW_cited`,
   `runUW_total` and `runUW_int_check`.
2. **No root sums, level by level.**
   - B2-R3 removes the stage's own root sums.
   - B2-C carries ℚ-log form to what IPP receives (log) or to the Laurent part (exp), and
     through IPP.
   - `qlog_log_descent` (log, on `a₀`) or B2-D (exp, on `a 0`) carries it one level down, where
     the induction applies. The certificate's `roots` are the stage's `roots` plus `down`'s,
     lifted (`stepLogW`, `stepExpR`, and the P10/P11a paths alike).
   - The transport between `Lvl (n + 1)` and `Frac (Lvl n)` (`ofL`/`toL`, `IsQLogForm.map`) and
     the IPP loops' induction are proof plumbing, not stages.

**Pre-sign-off checklist** (CLAUDE.md), on `B2Stages.lean`:
1. **Rule 9c.** No statement takes problem data. B2-R3 and B2-C take `f` and `η₀` (the run's
   own: the integrand, and the step's `Du/u` or `Db₀`). Everything else is the stage's output
   computed from `f` (the hypothesis `h : logStage η₀ f = .ok …`). `qlog_ippNextX` holds for
   **any** `b, c` (the IPP's witnesses). R1 and R2 are Mathlib-level lemmas; in B2's proof their
   `a, d, h` are Hermite's outputs, computed from `f` (`residueInputsX_spec`).
2. **Degenerate settings.**
   - *Characteristic `p`:* every statement assumes `CharZero`, as `exists_const_residue` and
     the run's specs do.
   - *Zero derivation:* the log stage with `η₀ = 0` makes `t` a new constant, so
     `ModelNoNewConstants` fails and B2-R3 excludes it, as the run's regular towers do. B2-D at
     `η₀ = 0` holds as stated (`Dt = 0`, and the `t⁰` coefficient of `Dc` is `Dc₀`). That last
     point is argued, not machine-checked.
   - *Zero, polynomial and repeated-factor inputs:* `B2Controls.lean` (Appendix J) checks them
     on the base stage. For `0`, `−1/x²` (a repeated factor, a derivative) and `x³ + 1` (a
     polynomial), `baseRun` answers with no root sum.
   - *Inputs outside the call-site shape:* R1 and R2 are as general as the lemmas they refine.
3. **Honest-input controls.** The no-root-sum conclusion meets an input with large residues:
   - `1/(x − 1) + (1 + P)/(x − 2)` has no root sum (`P` = the product of the primes below 2000);
   - `integrateWith (b1Below 1) T1 α_P` is root-free (Appendix I).
4. **Hypotheses are needed** (machine-checked, `B2Controls.lean`):
   - B2-R3 without ℚ-log form fails: `1/(x² − 2)` gets one root sum.
   - B2-D without `hη` fails: `laurent_coeff0_needs_hη`, **proved**. With `η₀ = 1/(x² − 2)`,
     `η₀ = Dt/t` has ℚ-log form in `ℚ(x)(t)`, but its `t⁰` coefficient has not
     (`not_qlog_irrational`).
5. **Path coverage.** Every path of `runUW` passes through these statements:
   - `baseRun`: B2-R3 (log) and B2-C (log), with no `down`;
   - `runX`/`stepRunG` (P10 log towers) and `stepLogW`: B2-R3 (log), B2-C (log), IPP by
     `qlog_ippNextX`, then `qlog_log_descent`;
   - `runUcoreWith` (P11a) and `stepExpR`: B2-R3 (exp) and B2-C (exp); the RDE questions for
     `i ≠ 0` by K1-S; then B2-D.

   End-to-end on real inputs, on `main` (both modes, `~/scratch/k0r/`): the 12 B-ell inputs on
   two log-over-log-over-exp towers. Every answer that was `integral` had a root-free
   certificate (`roots=0` in the result line), and none was `unknown`. Exp level:
   `α_P` in `ℚ(x)(eˣ)`.
6. **Stand-ins:** none.
7. **Failure-site table:** not applicable. B2 is not an exit, and these statements add no
   failure site.

Negative control (rule 9) for `B2Controls.lean`: `B2ControlsNeg.lean`, with the 5 guards
flipped and the counterexample's `η₀` replaced by `1/x` (which has ℚ-log form). All 6 fail.

**Sign-off (lead, 2026-11-10):** B2-R1, B2-R2, B2-R3, B2-C and B2-D are signed off with their
Appendix J texts, B2-D with its `η₀` hypothesis (`hη`). The lead's next instruction: prove B0, B1,
the B2 stages and B2, then B3 and the headline, and merge `k1b-restate` as one milestone through
`gate_merge.sh` after `preflight.sh`. Stop triggers: any definition or signed-off statement
change, a new axiom, or a statement found false.

**Next (superseded by the sign-off above):** stop for the lead's sign-off of B2-R1–R3, B2-C and B2-D. B0 and B1 can be proved
meanwhile, since they depend on none of these statements. They are not started; the lead's
order was the risk check, the stage statements, then the helper.

### K1-B and K1-H proved: `risch` never answers `unknown` (2026-11-10; branch `k1b-restate`)

**Status: proved.** Every statement signed off on 2026-11-10 is proved with its signed-off text:
- Appendix I: K1-B0, K1-B1, K1-B2, K1-B3, the helper and K1-H;
- Appendix J: B2-R1, B2-R2, B2-R3, B2-C and B2-D.

So the headline **`risch_ne_unknown`** (`Risch/QLog/Headline.lean`) holds: `risch T f ≠ .unknown r`
for every tower `T`, every `f` and every reason `r`. Every new declaration depends only on
`propext`, `Classical.choice` and `Quot.sound` (`#print axioms`, below). No definition and no
signed-off statement changed.

| id | Lean name (all in `Risch.QLog`) | file | proof, in one line |
|---|---|---|---|
| K1-B0 | `restQ_sqfreeQ_of_rational_roots` | `Residue.lean` | O2-C finds every rational root, without duplicates; a rational root left in `rest` would make `(z − q)²` divide the squarefree part |
| B2-R1 | `exists_rat_residue` | `Residue.lean` | `exists_const_residue`'s proof, tracking the coefficients: the residue `Σ qᵢ·ν_p(hᵢ)` is rational |
| B2-R2 | `monoRTResultant_monic_rat` | `Residue.lean` | `monicConstCoeffs_of_roots`'s proof with rational residues; `r/lc r = ∏(z − q_β)` by injectivity of the map to the splitting field |
| — | `residue_criterion_rat` | `Residue.lean` | R2 over `SplittingField d`, R1 at each root's minimal polynomial (`residue_criterion`'s route, without its `hnc` and `hC`) |
| B2-R3 | `logStage_ok_roots_nil`, `expLogStage_ok_roots_nil` | `Residue.lean` | `hermiteReduceM_map` and `residueInputsX_spec` with `φ = id`; `residue_criterion_rat`; `readMonic_spec`; K1-B0; each log part (`logPartB`/`F`/`T`) returns `[]` roots when `restQ` is constant |
| K1-B1 | `b1Core_ne_undecided` | `B1.lean` | new `nthRootC_sound` (`z^N = c·u`, `c ∈ ℚ*`) and `b1Target_some_spec` (`Du/u = N·(α − m·η)`, from `noRoot_no`'s computation) |
| B2-C | `logStage_ok_qlog`, `expLogStage_ok_qlog`, `qlog_ippNextX` | `Stages.lean` | `logStage_ok_eq`/`expLogStage_ok_eq` and the closure lemmas; an IPP step subtracts a derivative (`ofP_polyDM''`) |
| B2-D | `qlog_laurent_coeff0` | `Stages.lean` | see the note below |
| K1-B2 | `integrateWith_qlog` | `Headline.lean` | below |
| K1-B3 | `b1At_qlog` | `Headline.lean` | Appendix I's proof, unchanged |
| H | `risch_ne_unknown` | `Headline.lean` | Appendix I's proof, unchanged |
| — | `isRegularTower_prefix`, `b1Below_correct` | `Headline.lean` | proved (the helper earlier) |

**K1-B2's proof.**
- **Decided.** The run's answer `runUW orc T α` is
  - not `no`: a ℚ-log form has an elementary integral (`qlog_hasElemAny`), which contradicts
    `runUW_no` in the model over `ℚ̄`;
  - not `undecided qs`: `runUW_undecided` gives `qs ≠ []`; K1-S (`runUW_qlog`) gives each cited
    question ℚ-log form, so `hdec` decides it, contradicting `runUW_cited`;
  - not an internal error: `runUW_total`.
  So it is `int`, and `runUW_int_check` passes the certificate.
- **No root sums** (`runUW_roots_nil`, for **any** oracle family). The induction follows
  `runUW`'s three recursions (`runX`, P11a's `runUcoreWith`, and `stepLogW`/`stepExpR`), using
  each step's existing decomposition lemma:
  - B2-R3 removes the stage's own root sums.
  - B2-C carries ℚ-log form to what IPP receives (log) or to the Laurent part (exp).
  - IPP keeps it (`ippLoop_qlog`, `ippLoop3_qlog`, from `qlog_ippNextX`).
  - `qlog_log_descent` (log) or B2-D (exp) takes it one level down, where the induction applies.
  - The base level is `baseRun` with B2-R3 at `K = ℚ`.

**Note on B2-D.** K3's `ev0_qlog` needs `η₀` not to be a radical's log-derivative. B2-D's signed-off
text does not have that hypothesis, and its proof does not need it:
- `pole_split` writes the antiderivative `c = c₀ + G/tᵇ`, with `c₀` regular at `0` and
  `deg G < b`.
- The derivative of `G/tᵇ` is `H/tᵇ` with no `tᵇ` term in `H` (`deriv_polar`, `coeff_polar`).
- Clearing denominators by `t^M`, the `t^M` coefficient is read off as `ev0` of the regular part
  (`coeff_of_mul_eq`).

So B2-D holds as signed off; no hypothesis was added.

**Hypotheses that turn out unused** (kept, because the texts are signed off; dropping any of them
only strengthens the statement and would need sign-off):
- K1-B1's `hreg` (as predicted in the restatement);
- B2-R3's `hnc`, in both lemmas: the residue argument needs no hypothesis on the constants;
- B2-D's `hs` (`0 ∉ s`);
- `qlog_ippNextX`'s section instances `[ToRat K] [FastResultant K]`.

Each shows as an unused-variable warning, not an error. (All four were dropped afterwards, signed
off 2026-11-10: see "The unused hypotheses dropped" below.)

**Checks run** (in `~/scratch/wt-k1b`, branch `k1b-restate` at the merge of `origin/main`
`5b0226a`):
- `lake build`: "Build completed successfully (3095 jobs)".
- `#print axioms` on all 14 signed-off declarations, `risch_ne_unknown` included:
  `[propext, Classical.choice, Quot.sound]`.
- **Statement check.** `Test/Adr7Statements.lean` gains the 13 new signed-off statements (`rfl`
  and `#same_binders`), and the helper was already there. It passes in 2.7 s with a 3.4 GB peak.
  A whitespace-normalized comparison of the library's signature texts with Appendices I and J
  finds all 15 identical.
- `python3 scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive,
  43 negative controls, each failing at its intended lines; location check self-test)". The 5 new
  controls (cases only, no logic change) are:
  - K1-H restricted to regular towers: `rfl` and binders catch it;
  - K1-B2 without `hdec`: `rfl` and binders;
  - B2-D without `hη`, a false statement: declaration, `rfl` and binders;
  - a forgery: B2-C's IPP step about `p` itself: only `rfl` catches it;
  - binder kind: K1-B3's `b` implicit: only binders catch it.
- **New test** `Test/QLogHeadline.lean` (4.1 s, 3.4 GB peak, below the 6144 MB parallel cap):
  - Appendix H's gap check, flipped by option 2: both residues are found, `restQ` is constant,
    and `α_P`'s certificate is root-free;
  - with residues `1` and `7`, B1 and `combFam` answer `yes 0`;
  - the hypothesis controls of Appendices I and J;
  - `laurent_coeff0_needs_hη` (proved);
  - the base stage's honest and degenerate inputs.

  Negative control: `~/scratch/k1b/QLogHeadlineNeg.lean` flips all 13 guards and replaces the
  counterexample's `η₀` by `1/x`; all 14 fail.
- `python3 scripts/check_lemma_map.py`: passed (178 proved rows, 155 signed-off statements
  checked). The lemma map gains rows RISCH-118 to RISCH-121.
- `python3 scripts/check_imports.py`: passed (273 files).
- `scripts/check_axioms.sh`: "axiom audit passed (8065 declarations, 25 CompPoly bridge
  declarations)".
- **Merge:** one milestone, through `scripts/ci_local/gate_merge.sh` after
  `scripts/ci_local/preflight.sh`. The record is `notes/ci-runs/<sha>.md`.

**What this settles.** The open conjecture (section "D3: open conjecture") is proved: on every
tower `risch` answers `integral`, `notElementary` or `invalidTower`, never `unknown`.
- `risch_unknown_sound` and `risch_unknown_iff` hold vacuously on `risch`. Their tested instance
  stays `rischV T4 ψ`.
- `CC_9_3_1` is unnecessary for `risch`, since B1's root-sum case is never reached by the run.
- The README states the decision procedure with its exact scope (`98c40c5`, merged in `ebca42b`,
  tag `v2.0`).
- **Practical limit, not a gap:** on residues like `1 + P`, B1 builds a power with an 843-digit
  exponent, and evaluation overflows the stack (`notes/p14-slow-inputs.md`, the factored-witness
  follow-up). The theorem concerns `risch`'s value.

### The unused hypotheses dropped (2026-11-10; branch `k1-drop-hyps`)

The lead signed off dropping the four unused hypotheses listed above (2026-11-10). Each drop only
strengthens the statement, and no proof needed more than deleting the argument. **These are now
the signed-off texts.** They supersede the corresponding lines of Appendices I and J, which stay
verbatim as signed. The other statements are unchanged.

| id | Lean name | Appendix I/J text | now |
|---|---|---|---|
| K1-B1 | `b1Core_ne_undecided` | `(T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)` | `(T : Tower j) (η α : Lvl j)` |
| B2-R3 (log) | `logStage_ok_roots_nil` | `(η₀ : K)` `(hnc : ModelNoNewConstants (toPoly (C η₀)))` `(f : Frac K)` | `(η₀ : K) (f : Frac K)` |
| B2-R3 (exp) | `expLogStage_ok_roots_nil` | `(η₀ : K)` `(hnc : ModelNoNewConstants (toPoly (C η₀ * X)))` `(f : Frac K)` | `(η₀ : K) (f : Frac K)` |
| B2-D | `qlog_laurent_coeff0` | `(s : Finset ℤ) (a : ℤ → K) (hs : (0 : ℤ) ∉ s)` | `(s : Finset ℤ) (a : ℤ → K)` |
| B2-C (IPP) | `qlog_ippNextX` | in the section with `[ToRat K] [FastResultant K]` | `omit [ToRat K] [FastResultant K] in` |

Each of these is a dropped binder only, with the rest of the text unchanged. In the full texts,
`toPoly`, `C` and `X` are `CompPoly.CPolynomial.`-qualified.

What else changed:
- **Callers** (`Risch/QLog/Headline.lean`): the `hnc_of_regular` calls that supplied `hnc` and the
  `expLogStage_ok_zero` call that supplied `hs` are gone. The base-level helper `hnc_base_toPoly`
  (unsigned, used only there) is deleted. B2-D's model lemma `qlog_laurent_coeff0_model` (an
  unsigned helper) loses `hs` too.
- **Still true without `hs`:** with `0 ∈ s`, `insert 0 s = s`, and the sum still has exactly one
  `t⁰` term.
- **Statement check:** `Test/Adr7Statements.lean` carries the new texts. The negative-control
  script gains 4 cases (cases only, with no change to the script's logic), each restoring a dropped
  hypothesis. `rfl` and `#same_binders` both catch each of them:
  - K1-B1 with `hreg`;
  - B2-R3 (log) with `hnc`;
  - B2-D with `hs`;
  - `qlog_ippNextX` with the instances.
  The control "B2-D without `hη`" is re-anchored on the new text.

**Checks run** (in `~/scratch/wt-k1drop`, branch `k1-drop-hyps` from `origin/main` `4b48ce3`):
- `lake build`: "Build completed successfully (3097 jobs)".
- `lake env lean Test/Adr7Statements.lean`: no errors (2.8 s, 3.5 GB peak).
- `Test/QLogHeadline.lean`: no errors (4.4 s, 3.4 GB peak).
- `python3 scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive,
  47 negative controls, each failing at its intended lines; location check self-test)".
- The remaining checks, and the merge through `gate_merge.sh` after `preflight.sh`, are recorded in
  the merge commit's CI record.

### `CC_9_3_1` proved (2026-11-10; branch `cc931`)

The lead approved the spike as M2's first risk spike (ADR 0012) and signed off its statements
(2026-11-10; drafts `~/scratch/cc931/Statements.lean`, kept on branch `cc931-spike`). CC-1's
unused `hγc` was dropped afterwards (signed off 2026-11-10). All four statements are proved, in
`Risch/Structure/CC/`, with only `propext`, `Classical.choice` and `Quot.sound`. No stop trigger
fired: no statement turned out false, no definition or signed-off statement changed, and no new
axiom was needed.

| id | Lean name | says |
|---|---|---|
| CC-1 (log) | `Risch.CC.cc_step_log` | on the model `K(t)`, `Dt = a`, no new constants: if `Dv = Σₖ γₖ·DUₖ/Uₖ` with `γₖ ∈ K` independent over `ℚ` (not necessarily constants), every `Uₖ = λₖ ∈ K*`, `v = c₁·t + v₀` with `c₁′ = 0`, and `v₀′ + c₁·a = Σ γₖ·λₖ′/λₖ` |
| CC-1 (exp) | `Risch.CC.cc_step_exp` | the same with `Dt = β·t`: `Uₖ = λₖ·tᵐᵏ`, `v = v₀ ∈ K`, `v₀′ = Σ γₖ·λₖ′/λₖ + (Σ γₖ·mₖ)·β` |
| CC-B | `Risch.CC.cc_base` | in `F(x)` (`DF = 0`, `Dx = 1`): every `Uₖ` and `v` are constants |
| CC | `Risch.CC.cc_tower` | a differential field `L` with constants exactly `C` (any field of characteristic 0; **not** assumed algebraically closed), generated by `x` and transcendental log/exp monomials `θᵢ`: each `DUₖ/Uₖ` is a `ℚ`-combination of the `wᵢ`, and `v` is the matching `C`-combination of the `ϑᵢ` plus a constant |

**How.**
- **CC-1.** The tracked cores' first step (`A = 0`, coefficients `−γ`) shows `v` has no pole at a
  normal `p`. The log part is then expanded with **explicit** coefficients
  `d p = Σₖ γₖ·ordₚ(Uₖ)` (`sum_logDeriv_explicit`). At a normal `p`, `d p = 0`, so ℚ-independence
  gives `ordₚ(Uₖ) = 0` (`ord_eq_zero_of_normal`, `int_eq_zero_of_indep`). The equation then descends
  by the tracked cores with an empty family.
- **CC-B** is CC-1 (log) at `K = F` with the zero derivation and `a = 1`.
- **The bridge** (`bridge_model`): a `D`-stable level `B` and a transcendental monomial `θ` over
  it give `B⟮θ⟯ ≅ MonomialExt B η` with no new constants (`Restrict.lean`, `adjoin_deriv_mem`,
  `exists_monomialExt_equiv`, `noNewConstants_iff_model`). `bridge_prim` and `bridge_exp` state
  CC's steps in `L`.
- **CC's induction** runs up the levels `lvl j = C(x, θ_{<j})` (`CCAt`, for every family size):
  - base `⊥⟮x⟯` (`ccAt_zero`);
  - a log level splits on whether `c₁` is a `ℚ`-combination of the `γₖ`:
    - if it is, rescale by each denominator and recurse on `λₖ^dₖ·aᵢ^(−numₖ)`;
    - if not, recurse on `cons (−c₁) γ`; then `θᵢ − Σ r·ϑ` is a constant, so `θᵢ` lies in the
      level below and **`htr` fails** (`ccAt_succ_log`; `htr` is used here and by the bridge);
  - an exp level folds `(Σ γₖ·mₖ)·aᵢ` into `v` (`ccAt_succ_exp`).

**Size and cost.**

| part | file | lines | time | estimate before |
|---|---|---|---|---|
| CC-1 and CC-B | `Risch/Structure/CC/Step.lean` | 341 | — | (spike, day 1) |
| the bridge | `Risch/Structure/CC/Bridge.lean` | 209 | — | 300 / 450 / 650 (then 340 / 400 / 520) |
| CC's induction and assembly | `Risch/Structure/CC/Tower.lean` | 402 | — | 610 / 800 / 1,150 (the rest) |
| **total** | | **952** | all on 2026-11-10 (spike, probe, CC, library move) | 1,500–3,000 (this ADR's original guess) |

**Checks run** (in `~/scratch/wt-cclib`, branch `cc931` from `origin/main` `88eb056`):
- `lake build`: "Build completed successfully (3100 jobs)".
- `python3 scripts/check_imports.py`: passed (278 files).
- `scripts/check_axioms.sh`: "axiom audit passed (8264 declarations, 25 CompPoly bridge
  declarations)".
- **Statement check.** `Test/Adr7Statements.lean` gains CC-1 (log, exp) without `hγc`, CC-B, CC, and
  `below`'s body (by `rfl`), each proved by the library lemma, with `rfl` and `#same_binders`. They
  sit in their own namespace, because the file's `variable {C L …}` shadows `Polynomial.C`. The file
  passes in 2.7 s with a 3.5 GB peak.
- `python3 scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive, 52
  negative controls, each failing at its intended lines; location check self-test)". The 5 new
  controls are cases only, with no logic change:
  - CC-1 (log) with `hγc` restored (`rfl`, binders);
  - CC without `htr` (`rfl`, binders);
  - a forgery, CC concluding only about `v`, proved from `cc_tower`: only `rfl` catches it;
  - CC-B's `γ` implicit: only binders;
  - `below` with `≤`: the definition check.

  The script split universe arguments on spaces, so the new `rfl` line first wrote `.{u,v}`. That
  workaround is gone (see "Follow-up: universe arguments and the CCStructure control" below).
- **New test** `Test/CCStructure.lean` (2.0 s, 3.4 GB peak, below the 6144 MB cap):
  - CC-B (so CC-1) needs `hγ`: `γ = (1, −1)`, `U = (x, x)`;
  - it needs `hU`;
  - an honest input, which the library's `cc_base` maps to its conclusion.

  Negative control (2026-11-10, on the spike's copy): three perturbed copies (a dependent `γ`, a
  non-constant `v`, a nonzero `U`), each failing.
- `python3 scripts/check_lemma_map.py`: passed (180 proved rows, 159 signed-off statements). New
  rows: RISCH-122 (CC-1, CC-B) and RISCH-123 (CC).
- **Merge:** one milestone through `scripts/ci_local/gate_merge.sh` after
  `scripts/ci_local/preflight.sh`; the record is `notes/ci-runs/<sha>.md`.

**What it gives.**
- **M2 (ADR 0012):**
  - the structure theorem over a number field `K` (CC's `s = 1` case, with `C = K`);
  - B1's decision over `K`, whose questions have `K`-coefficients (CC's general `s`).

  The corollary for today's `Realization` of a `ℚ`-tower is left to M2, as the lead allowed.
  It needs transcendence of each step in `L`, from `IsRegularTower`.
- **B1 over `ℚ`:** a certificate whose root sums leave an irrational residual could now answer
  `no`. Since `risch_ne_unknown`, the run never reaches that case; it matters for B1 used on its
  own.

### Follow-up: universe arguments and the CCStructure control (2026-11-10; branch `univ-split-fix`)

**The control script's universe splitting** (one-line logic fix, signed off by the lead
2026-11-10).
- **The bug:** `error_sites` took the name of an `rfl` line as `line.split("@", 1)[1].split()[0]` and
  only then stripped a trailing `.{…}`. A universe list with a space, such as `.{u, v}`, was cut at
  the space (`cc_tower.{u,`), so its errors were attributed to a misspelled name and the control
  failed.
- **The fix:** strip the first `.{…}` before splitting.
- **New self-test case:** an `rfl` line with `.{u, v}` must be attributed to its declaration.
  - Under the old code the self-test reports "an rfl line with spaced universe arguments not
    attributed to its declaration".
  - Under the new code it passes.
- `Test/Adr7Statements.lean`'s CC line is back to `.{u, v}`. The check passes (2.9 s, 3.5 GB peak).
- `python3 scripts/test_adr7_statements.py`: "Adr7Statements negative control passed (3 positive,
  52 negative controls, each failing at its intended lines; location check self-test)".

**`Test/CCStructure.lean`'s negative control, re-run on the final file**
(`~/scratch/cc931/negctl_ccstructure.sh`). Four perturbed copies, each caught:
- a dependent `γ = (1, 1)`;
- a non-constant `v` in the honest input;
- a nonzero `U` in the `hU` test;
- the `cc_base` example claiming `U = (x)`.

The honest file passes.

The script's first version reported every copy "not caught". That was a bug in the script, not
in the test: under `pipefail`, `grep -q` closed the pipe early, so the pipeline failed even when
it matched. The script now captures the output first; a perturbed copy compiled by hand showed
its error.

### Reach of each site (K0b, K0c), and unreachability

| site | K0b | unreachability cheaper than L/S? |
|---|---|---|
| specialDenom, degreeBound, cancel | reached (7, 11 and 8 unique questions) | n/a |
| pSpecialDenom | reached (5 unique questions) | n/a |
| pDegreeBound | **not reached**. All 98 `bdStage` entries had `alphaDB = none`, because `B = 0` (`bnum = 0` and `nS = 0`). | **No.** It is likely reachable: `stepExpR`'s `rdeFromParam` calls the parametric solver with `f = k·Db ≠ 0` when the level below the top is an exp level. Where `bnum = 0`, `α = −nS·Db₀` is an integer multiple of `η`, so L5 is easy there. |
| logDeriv (`logDeriv3`, exp branch) | **not reached** as a question by K0b; **reached by K0c** (22 inputs, 9 unique questions, all of ℚ-log form, none flagged; minimal input `t1 = exp x`, `t2 = log x`, `t3 = exp(t2/(t2 + 1) + x)`, integrand `t3`). The branch ran 32 times, but `stripL` never left a degree-0 remainder. | **No.** L6 is a short local lemma (the degree-0 remainder of a ℚ-log form is one level down), cheaper than proving that no `r₁` reaches it. |
| (`cancelZero`, the `b = 0` branch) | not reached | not an oracle site: it asks nothing at level `n` (its questions are lifts, `q.j < n`), so L3/S3 cover it with nothing to prove |

**K0c (2026-11-08; 4 h, 8 jobs, 120 s per input; scratch report `~/scratch/k0c/report.md`).**
- **Volume and outcomes:** 531 seeds and 4,063 mutants. No run answered `unknown`.
- **Differential check:** plain and rec never disagreed (runs that timed out were not compared).
- **Questions:** 440 unique, none flagged.
- **Newly reached:** the logDeriv site (row above).
- **Still unreached:** pDegreeBound and cancelZero.
- **Not reached by K0c:** `sdStage`, pSpecialDenom and `bdStage`. Their K0b seeds exceed 120 s, so
  K0b remains the only evidence for those steps.

**K0b's 12 timeouts re-run on `main` (2026-11-10).** These are the log-over-log-over-exp inputs
B-ell-0..7 and B-ell2-0..3, on two towers: `[exp x; log x; log t2]` and
`[exp x; log(t1 + 1); log x]`. Before the P14 tower-levels fix (`4f7001e`) they gave no answer in
600 s.
- **Run:** `main` at `17dded8`; both modes, 600 s; scratch only (`~/scratch/k0r/`).
- **Outcomes:** all 12 answer: 4 `integral` (every certificate without root sums) and 8
  `notElementary`. **None answers `unknown`.** Plain and rec agree on every input.
- **Known answers:** the two inputs built as `D(·)` (B-ell-6, B-ell2-2) answer `integral` with
  the expected `v`.
- **Reach:** every input reaches `sdStage` and `bdStage` (28 events each) and `paramPrimX0`
  (13 events). None asks an oracle question: no SITE event, and the analyser's attribution
  self-test passes. So these runs add evidence that the run decides without `unknown` on these
  towers, but no new questions. pDegreeBound and cancelZero stay unreached.
- **Details:** the per-input times are in `notes/p14-slow-inputs.md` ("K0b timeouts"). The 8
  `exp(t1 + t2)`-type K0b timeouts were not re-run.

## The test-file splits (approved by the lead, 2026-11-08)

The CI test step ran the slow files one at a time after the parallel phase, which set its floor
(~2,940 s of the 3,475 s step on `d334102`). The lead approved three things. Slow files with a
time limit now run in the parallel phase, longest first (`BUDGET` in `scripts/run_tests.py`); the
7 timing-sensitive files still run alone at the end (`TIMED`). Three files are split. And the
limits are about 2× each piece's time measured under parallel load.

- **Splits (no test expectation changed; fixtures copied verbatim):**
  - `Test/B1PathTest.lean` (P2's path test, timed at 1,800 s): `rischW T4b ψ` is `notElementary`,
    and `risch T4b ψ = rischW T4b ψ` by `rfl` (1.75 s; `risch := rischW`) instead of a second
    evaluation. `Test/B1PathTestV.lean` checks `rischV T4b ψ` is `unknown 1`, and
    `Test/B1PathTestB.lean` checks `rischB` gives `notElementary`.
  - `Test/LocalIffPositive.lean` keeps the theorems; its four run guards each have their own file
    (`…M`, `…MCore`, `…S`, `…SUndec`), and the theorems' comments point to them.
  - `Test/StructureCheck.lean`: its two slow guards (`relNotRat` on level-3 witnesses, ~220 s each)
    moved to `Test/StructureCheckLift.lean` and `Test/StructureCheckAbove.lean`.
- **Measurement** (`run_tests.py --jobs 14 --no-kernel` on `9306efb`, under the ci_local lock):
  106 parallel files in 526 s, 7 timed files in 155 s, no failures, max peak RSS 5,286 MB. The
  longest piece, `LocalIffPositiveM` (526 s), is now the floor.
- **Limits** (2× the measured time rounded up to 30 s, at least 60 s): `LocalIffPositiveM` 1,080
  (526 s), `…MCore` 600 (296 s), `…S` and `…SUndec` 60 (10 s), `B1PathTest` 600 (299 s),
  `B1PathTestV` 630 (302 s), `B1PathTestB` 570 (283 s), `StructureCheckLift` 510 (246 s),
  `StructureCheckAbove` 480 (236 s). The unsplit budget files keep their limits, each already at
  least 2×: `RunU` 240 (85 s), `RunULog` 240 (63 s),
  `P11bCheckpoint` 600 (177 s), `P11bMixed` 900 (419 s).
- **`UnknownIffExample` after D3** (PROPOSAL, pending the lead's sign-off): D3's retargeting to
  `rischV` made it slower, 300 s → 573 s under parallel load (re-measured on the combined merge
  `b7875ec`, on D3's main `0a9a8d3`: 107 parallel files in 572 s, 7 timed in 165 s, no
  failures), against its 600 s limit. Proposed: 1,170 s (2×, rounded up to 30 s).
- **Checks in `run_tests.py`:** a `TIMED` or `BUDGET` entry naming no file is an error, and a file
  cannot be in both. Its self-test has 3 positive and 6 negative run controls; 12 of 12 mutants
  were caught.

## Appendix A: the Lean draft (`~/scratch/adr7/Draft.lean`, verbatim; v3)

````lean
import Risch

/-!
# ADR 0007 draft v3: Part B, option B1 (the integration oracle), for sign-off

**Draft, not library code.** Definitions D1–D7 (with D4c, the combined family, new in v2) and
statements for sign-off. The stage lemmas proved in the spike (`partB-spike`, `Spike/B1Sound.lean`,
`Spike/NotElem.lean`) are included with their proofs. **S1–S5, H-B9 and H-B13 are proved, by
proofs adopted from the ADR 0007 review** (`~/scratch/review-adr7/mod/S1Port.lean` and
`Proofs.lean`, written by a forked agent of the review session and compiled by the reviewer;
copied here with the changes the combined family needs, marked). **R2 is proved from R1 by the
proof adopted from the re-review** (`~/scratch/review-adr7v2/mod/R2Proof.lean`, written by a forked
agent of the re-review session and checked by the reviewer; v3), and the regularity lemma for
`rischN` by the re-review's case analysis (`MainCopy.lean`, `c_isReg`; v3). H-B1–H-B8 and H-B10
still end in `sorry`. The library would put D1–D6 in `Risch/B1/*.lean` and make D7 the new `Risch.risch`.
Here the new top-level algorithm is called `rischN` so that it does not clash with today's
`Risch.risch` (= `rischV`).

**v2 changes** (review 2026-11-07): the combined family `combFam` (M-1) is the family the switch
uses; R2 (`noRoot_no`) gains `¬ IsLogDerivRadical η` (H-1); the adopted proofs (L-1).
**v3 changes** (re-review 2026-11-07): R2 proved (I-1); `isRegularTower_of_rischN_unknown` (L-1).
No definition changes.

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

/-- **D4c. The combined family** (new in v2; review M-1): the shipped oracle's answer when it
decides, B1's otherwise. This is the family the switch uses (D5), so the switch never loses a
question the shipped oracle decides. B1's own recursion one level down (`b1Below`) is unchanged. -/
def combFam : ElemOracleFam := fun {j} T η α =>
  match expFam T η α with
  | .undecided => b1Fam T η α
  | a => a

/-! ## D5–D7: the run with B1, the tower check, the switch -/

/-- **D5.** The run on every tower with the combined family (D4c; v1: the B1 family alone), its
certificate checked (as `risch'` with `expFam`). -/
def rischB {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runUW combFam T f with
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



/-! ## Helpers for the adopted proofs (from the ADR 0007 review, `Proofs.lean`, verbatim) -/

theorem hasElemAny_intMul {F : Type} [Field F] [Differential F] (m : ℤ) {f : F}
    (h : HasElementaryIntegralAnyConstants F f) :
    HasElementaryIntegralAnyConstants F ((m : F) * f) := by
  obtain ⟨L, i₁, i₂, i₃, i₄, hT, g, hg⟩ := h
  refine ⟨L, i₁, i₂, i₃, i₄, hT, (m : L) * g, ?_⟩
  have hm : ((m : ℤ) : L)′ = 0 := by
    rw [← zsmul_one, map_zsmul, Derivation.map_one_eq_zero, smul_zero]
  rw [Derivation.leibniz, hg, hm, smul_zero, add_zero, smul_eq_mul, map_mul, map_intCast]

theorem integrateWith_no {orc : ElemOracleFam} {n : ℕ} {T : Tower n} {f : Lvl n}
    (h : integrateWith orc T f = .no) : runUW orc T f = .no := by
  unfold integrateWith at h
  split at h
  · split at h <;> cases h
  · assumption
  · cases h

theorem integrateWith_int {orc : ElemOracleFam} {n : ℕ} {T : Tower n} {f : Lvl n}
    {c : TowerIntegralCert T f} (h : integrateWith orc T f = .int c) :
    checkTowerIntegral T f c = true := by
  unfold integrateWith at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h
  · cases h

theorem cert_eq {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    (h : checkTowerIntegral T f c = true) (hr : c.roots = []) :
    (∀ p ∈ c.logs, p.2 ≠ 0) ∧ f = T.D c.v + sumLogs T c.logs := by
  unfold checkTowerIntegral at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  refine ⟨fun p hp => ((h1 p hp)).2, ?_⟩
  rw [hr] at h3; simpa [sumLogs] using h3

theorem b1At_eq (j : ℕ) (T : Tower j) (η α : Lvl j) :
    b1At j T η α = if α = 0 then .yes 0 1 else
      b1Core T η α (integrateWith (b1Below j) T η) (integrateWith (b1Below j) T α) := by
  rw [b1At]
  simp only [dite_eq_ite]
  rfl

/-! ## Statements for sign-off -/

/-- **S1. The not-elementary exit**, for any correct oracle family one level down (generalizes the
spike's `notElemExit`, proved there for `expFam`). **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)
    (hη : integrateWith orc T η = .int cη) (hα : integrateWith orc T α = .no) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m, z, hz, hsol⟩
  letI : Differential (Lvl j) := ⟨T.D⟩
  let C := AlgebraicClosure ℚ
  letI : Differential (MO C j) := ⟨MD C T⟩
  have : CharZero (MO C j) := charZero_of_injective_algebraMap (algebraMap C (MO C j)).injective
  have hne := runUW_no C orc hc T hreg α (integrateWith_no hα)
  apply hne
  let ρ : Realization T C (MO C j) :=
    { ρ := emb C j
      deriv := emb_D C T
      const := MD_algC C T
      constants := fun y hy => MO_constants C T hreg y hy
      gen := emb_gen C j }
  have hη' : HasElementaryIntegralAnyConstants (MO C j) (emb C j η) :=
    (integral_holds cη (integrateWith_int hη) ρ).anyConstants
  have hαe : emb C j α = (m : MO C j) * emb C j η + 1 * Differential.logDeriv (emb C j z) := by
    rw [hsol, map_add, map_mul, map_div₀, map_intCast,
      show emb C j (z′) = MD C T (emb C j z) from emb_D C T z, one_mul]
    rfl
  rw [hαe, ← hasElemAny_sub_logDeriv' _ 1 (emb C j z) (by
    rw [show (1 : MO C j) = ((1 : ℚ) : MO C j) by norm_num]; exact Run.deriv_ratCast _), add_sub_cancel_right]
  exact hasElemAny_intMul m hη'

/-- **S2. `b1Target`'s `none` is a correct no** (from `b1_no_of_spanQ_none`, `b1_no_of_m_not_int`),
on root-sum-free certificates. **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1Target T cη cα = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  obtain ⟨hLη, hη⟩ := cert_eq hcη hrη
  obtain ⟨hLα, hα⟩ := cert_eq hcα hrα
  cases hs : spanQ (Fin.cons cη.v (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) cα.v with
  | none =>
    exact b1_no_of_spanQ_none T hreg η α cη.v cα.v cη.logs cα.logs hLη hLα hη hα hs
  | some c =>
    have hm : (c 0).den ≠ 1 := by
      intro hm
      simp only [b1Target, hs, hm, ne_eq, not_true_eq_false, if_false] at h
      exact absurd h (by simp)
    exact b1_no_of_m_not_int T hreg η α cη.v cα.v cη.logs cα.logs hLη hLα hη hα hηr c
      ((spanQ_spec _ _).1 c hs) hm

/-- **S3. `b1Core` is correct** given correct integrations one level down: a `yes` solves, a `no`
is correct (on a regular `T`, at a regular `η`). **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1Core_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    match b1Core T η α (integrateWith orc T η) (integrateWith orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  letI : Differential (Lvl j) := ⟨T.D⟩
  generalize hiη : integrateWith orc T η = iη
  generalize hiα : integrateWith orc T α = iα
  unfold b1Core
  by_cases h0 : α = 0
  · rw [if_pos h0]
    refine ⟨one_ne_zero, ?_⟩
    rw [h0, T.D.map_one_eq_zero]; simp
  rw [if_neg h0]
  cases iη with
  | no => trivial
  | other => trivial
  | int cη =>
    by_cases hrη : cη.roots = []
    swap
    · simp only [ne_eq, hrη, not_false_eq_true, if_true]
    simp only [hrη, ne_eq, not_true_eq_false, if_false]
    cases iα with
    | no => exact notElem_exit orc hc T hreg η α cη hiη hiα
    | other => trivial
    | int cα =>
      by_cases hrα : cα.roots = []
      swap
      · simp only [ne_eq, hrα, not_false_eq_true, if_true]
      simp only [hrα, ne_eq, not_true_eq_false, if_false]
      cases ht : b1Target T cη cα with
      | none =>
        exact b1Target_none T hreg η α hηr cη cα (integrateWith_int hiη) (integrateWith_int hiα)
          hrη hrα ht
      | some t =>
        obtain ⟨m, N, u⟩ := t
        simp only
        cases hz : nthRootC j N u with
        | none => trivial
        | some z =>
          simp only
          split_ifs with hchk
          · exact hchk
          · trivial

/-- **S4. The B1 family is correct on every regular tower** (strong induction on the level, from
S3 with `orc = b1Below j`). This is what every run-level theorem needs (`runUW_sound`,
`runUW_total`, `runUW_cited` take any `OracleCorrectAll` family). **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1Fam_correct : OracleCorrectAll b1Fam := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hbelow : OracleCorrectAll (b1Below j) := by
    intro i T' hreg' η' α' hη'
    dsimp only
    by_cases hij : i < j
    · rw [show b1Below j T' η' α' = b1At i T' η' α' from if_pos hij]
      exact IH i hij T' hreg' η' α' hη'
    · rw [show b1Below j T' η' α' = .undecided from if_neg hij]
      trivial
  intro T hreg η α hηr
  show (letI : Differential (Lvl j) := ⟨T.D⟩
    match b1At j T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True)
  rw [b1At_eq]
  split_ifs with h0
  · refine ⟨one_ne_zero, ?_⟩
    rw [h0, T.D.map_one_eq_zero]; simp
  · exact b1Core_correct (b1Below j) hbelow T hreg η α hηr

/-- **S5. Where B1 still leaves a question undecided** (one direction: `undecided` implies one of
these; v1 said "exactly", review L-2): `η` not integrated one level down, a certificate with root
sums, the integration of `α` one level down not decided, or no `N`-th root found / the final check
failing. **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem b1At_undecided {j : ℕ} (T : Tower j) (η α : Lvl j) (h : b1At j T η α = .undecided) :
    α ≠ 0 ∧
    ((∀ c, integrateWith (b1Below j) T η ≠ .int c) ∨
     (∃ c, integrateWith (b1Below j) T η = .int c ∧ c.roots ≠ []) ∨
     integrateWith (b1Below j) T α = .other ∨
     (∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots ≠ []) ∨
     (∃ cη cα m N u, integrateWith (b1Below j) T η = .int cη ∧
        integrateWith (b1Below j) T α = .int cα ∧ b1Target T cη cα = some (m, N, u) ∧
        ∀ z, nthRootC j N u = some z →
          ¬ (z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z))) := by
  rw [b1At_eq] at h
  split_ifs at h with h0
  refine ⟨h0, ?_⟩
  generalize hiη : integrateWith (b1Below j) T η = iη at h ⊢
  generalize hiα : integrateWith (b1Below j) T α = iα at h ⊢
  unfold b1Core at h
  rw [if_neg h0] at h
  cases iη with
  | no => exact Or.inl fun c hc => by cases hc
  | other => exact Or.inl fun c hc => by cases hc
  | int cη =>
    by_cases hrη : cη.roots = []
    swap
    · exact Or.inr (Or.inl ⟨cη, rfl, hrη⟩)
    simp only [hrη, ne_eq, not_true_eq_false, if_false] at h
    cases iα with
    | no => cases h
    | other => exact Or.inr (Or.inr (Or.inl rfl))
    | int cα =>
      by_cases hrα : cα.roots = []
      swap
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cα, rfl, hrα⟩)))
      simp only [hrα, ne_eq, not_true_eq_false, if_false] at h
      cases ht : b1Target T cη cα with
      | none => rw [ht] at h; cases h
      | some t =>
        obtain ⟨m, N, u⟩ := t
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨cη, cα, m, N, u, rfl, rfl, ht, ?_⟩)))
        intro z hz hchk
        rw [ht] at h
        simp only [hz] at h
        rw [if_pos hchk] at h
        cases h

/-- **S6 (new in v2; review M-1). The combined family is correct on every regular tower**, from
the shipped oracle's correctness (`expFam_correct_all`) and S4. -/
theorem combFam_correct : OracleCorrectAll combFam := by
  intro j T hreg η α hηr
  have he := expFam_correct_all T hreg η α hηr
  have hb := b1Fam_correct T hreg η α hηr
  dsimp only at he hb
  show (letI : Differential (Lvl j) := ⟨T.D⟩
    match combFam T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True)
  unfold combFam
  cases h : expFam T η α with
  | yes m z => rw [h] at he; exact he
  | no => rw [h] at he; exact he
  | undecided => exact hb

/-- **S7 (new in v2, for sign-off; review M-1). The combined family decides every question either
family decides**, and agrees with the shipped oracle wherever that one decides. -/
theorem combFam_decides {j : ℕ} (T : Tower j) (η α : Lvl j) :
    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧
    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) := by
  unfold combFam
  constructor
  · intro he
    cases h : expFam T η α with
    | yes m z => rfl
    | no => rfl
    | undecided => exact absurd h he
  · rintro (he | hb)
    · cases h : expFam T η α with
      | yes m z => exact fun h' => nomatch h'
      | no => exact fun h' => nomatch h'
      | undecided => exact absurd h he
    · cases h : expFam T η α with
      | yes m z => exact fun h' => nomatch h'
      | no => exact fun h' => nomatch h'
      | undecided => exact hb

/-- The combined family is `undecided` only where both families are. -/
theorem combFam_undecided {j : ℕ} {T : Tower j} {η α : Lvl j} (h : combFam T η α = .undecided) :
    expFam T η α = .undecided ∧ b1Fam T η α = .undecided := by
  unfold combFam at h
  cases he : expFam T η α with
  | yes m z => rw [he] at h; cases h
  | no => rw [he] at h; cases h
  | undecided => rw [he] at h; exact ⟨rfl, h⟩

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

/-- **The bridge for H-B11, H-B12** (resolves draft v1's "to check"): an `unknown` answer of the
switched algorithm comes from `rischW`'s regular branch, so the tower is regular
(`checkTower_regular_iff`, ADR 0006's S6) and the run with the combined family left exactly the
cited questions undecided. It must be stated **before** H-B9, which uses it (moved in v2). -/
theorem rischN_unknown_runUW {n : ℕ} {T : Tower n} {f : Lvl n} {qs : List (PLDQ T)} {hne : qs ≠ []}
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) :
    IsRegularTower T ∧ runUW combFam T f = .undecided qs := by
  unfold rischN rischW at h
  cases hc : checkTower T with
  | regular =>
    rw [hc] at h
    refine ⟨(checkTower_regular_iff T).mp hc, ?_⟩
    unfold rischB at h
    cases hr : runUW combFam T f with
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

/-- **`Exp.isRegularTower_of_risch_unknown`'s text for `rischN`** (I-1's helper; kept, v3: review
L-1): **any** `unknown` answer (not only a cited one, so not through the bridge) means a regular
tower. By case analysis on `checkTower`, with `checkTower_ne_failed` for the `failed` branch.
**Proof adopted from the ADR 0007 re-review** (`MainCopy.lean`, `c_isReg`, by the reviewer). -/
theorem isRegularTower_of_rischN_unknown {n : ℕ} {T : Tower n} {f : Lvl n} {r : UnknownReason T}
    (h : rischN T f = .unknown r) : IsRegularTower T := by
  unfold rischN rischW at h
  cases hc : checkTower T with
  | regular => exact (checkTower_regular_iff T).mp hc
  | relation w => rw [hc] at h; cases h
  | failed => exact absurd hc (checkTower_ne_failed T)

/-- **H-B9** (`Exp.risch_cited_undecided`, **text changed**: the run's oracle is now the combined
family, so every cited question is one **both** the shipped oracle and B1 left undecided; v1 named
`b1At` only). **Proof adopted from the ADR 0007 review** (`runUW_cited` plus the bridge), extended
to the combined family. -/
theorem rischN_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧
      b1At q.j (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := by
  intro q hq
  exact combFam_undecided (runUW_cited combFam T f qs (rischN_unknown_runUW h).2 q hq)

/-- **H-B10** (`Exp.risch_unknown_iff`, text unchanged: its right side is the true-oracle run,
independent of the run's oracle). -/
theorem rischN_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : rischN T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

/-- **H-B11** (`Exp.risch_unknown_local_imp`, text unchanged: as amended by ADR 0006's I-1, without
`hreg`). **Proved here from S6** (`combFam_correct`): `runUW_of_logBelowExp` is generic in the
oracle, so on P11a towers `runUW combFam` is `runUWith combFam`, and `runUWith_local_imp` takes
any `OracleCorrect` family. -/
theorem rischN_unknown_local_imp {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good := by
  obtain ⟨hreg, hr⟩ := rischN_unknown_runUW h
  exact runUWith_local_imp combFam combFam_correct.toOracleCorrect T hT hreg f qs
    (by rw [← runUW_of_logBelowExp combFam T hT f]; exact hr) ρ

/-- **H-B12** (`Exp.risch_unknown_local_iff`, text unchanged: as amended by I-1, without `hreg`).
**Proved here from S6**, as H-B11, with `runUWith_local_iff`. -/
theorem rischN_unknown_local_iff {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good := by
  obtain ⟨hreg, hr⟩ := rischN_unknown_runUW h
  exact runUWith_local_iff combFam combFam_correct.toOracleCorrect T hT hreg f q
    (by rw [← runUW_of_logBelowExp combFam T hT f]; exact hr) hs htop ρ

/-- **H-B13** (replaces the lemma `risch_eq_risch'`): on a regular tower the algorithm is the run
with the combined family. (`risch_eq_rischP11a` is **retired**: on P11a towers B1 decides
questions P11a's heuristic leaves undecided, so the two runs differ; the local corollary no longer
needs it.) **Proof adopted from the ADR 0007 review** (forked agent of the review session). -/
theorem rischN_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    rischN T f = rischB T f := by
  unfold rischN rischW
  rw [(checkTower_regular_iff T).mpr hreg]

/-! ## R1, R2: root extraction (a separate item) -/

/-- **R1. Root extraction is complete** (statement for sign-off; its proof is the gate for R2). -/
def NthRootComplete : Prop :=
  ∀ (k N : ℕ) (u : Lvl k), 0 < N → u ≠ 0 →
    (∃ (z : Lvl k) (c : ℚ), c ≠ 0 ∧ z ^ N = (c : Lvl k) * u) →
    ∃ z, nthRootC k N u = some z ∧ ∃ c : ℚ, c ≠ 0 ∧ z ^ N = (c : Lvl k) * u

namespace R2P

theorem den_dvd_denList : ∀ (qs : List ℚ) (q : ℚ), q ∈ qs → q.den ∣ denList qs
  | [], q, h => by cases h
  | a :: qs, q, h => by
    show q.den ∣ Nat.lcm a.den (denList qs)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (den_dvd_denList qs q h).trans (Nat.dvd_lcm_right _ _)

theorem denList_pos : ∀ (qs : List ℚ), 0 < denList qs
  | [] => Nat.one_pos
  | a :: qs => by
    show 0 < Nat.lcm a.den (denList qs)
    exact Nat.lcm_pos a.den_pos (denList_pos qs)

theorem e_cast {N : ℕ} {q : ℚ} (h : q.den ∣ N) : ((((N : ℚ) * q).num : ℤ) : ℚ) = (N : ℚ) * q := by
  obtain ⟨k, rfl⟩ := h
  have : ((q.den * k : ℕ) : ℚ) * q = ((k * q.num : ℤ) : ℚ) := by
    push_cast
    rw [← Rat.mul_den_eq_num]; ring
  rw [this, Rat.num_intCast]

theorem logD_zpow {n : ℕ} (T : Tower n) (a : Lvl n) (k : ℤ) (ha : a ≠ 0) :
    T.D (a ^ k) / a ^ k = (k : Lvl n) * (T.D a / a) := by
  letI : Differential (Lvl n) := ⟨T.D⟩
  show Differential.logDeriv (a ^ k) = (k : Lvl n) * Differential.logDeriv a
  rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, Differential.logDeriv_pow]; push_cast; ring
  · rw [zpow_neg, zpow_natCast, Risch.Exp.OracleSpec.logDeriv_inv', Differential.logDeriv_pow]
    push_cast; ring

theorem logProd_spec {n : ℕ} (T : Tower n) : ∀ ls : List (ℤ × Lvl n), (∀ p ∈ ls, p.2 ≠ 0) →
    logProd ls ≠ 0 ∧
      T.D (logProd ls) / logProd ls = (ls.map fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum
  | [], _ => by
    refine ⟨by simp [logProd], ?_⟩
    simp [logProd, show T.D (1 : Lvl n) = 0 from T.D.map_one_eq_zero]
  | p :: ls, h => by
    letI : Differential (Lvl n) := ⟨T.D⟩
    obtain ⟨h0, h1⟩ := logProd_spec T ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp : p.2 ≠ 0 := h p List.mem_cons_self
    have hpk : p.2 ^ p.1 ≠ 0 := zpow_ne_zero _ hp
    have he : logProd (p :: ls) = p.2 ^ p.1 * logProd ls := by
      simp [logProd]
    rw [he]
    refine ⟨mul_ne_zero hpk h0, ?_⟩
    have hmul : T.D (p.2 ^ p.1 * logProd ls) / (p.2 ^ p.1 * logProd ls) =
        T.D (p.2 ^ p.1) / p.2 ^ p.1 + T.D (logProd ls) / logProd ls :=
      Differential.logDeriv_mul _ _ hpk h0
    rw [hmul, h1, logD_zpow T _ _ hp]
    simp

theorem sum_e {n : ℕ} (T : Tower n) (N : ℕ) : ∀ (ls : List (ℚ × Lvl n)), (∀ p ∈ ls, p.1.den ∣ N) →
    ((ls.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)).map
      fun p => (p.1 : Lvl n) * (T.D p.2 / p.2)).sum = (N : Lvl n) * sumLogs T ls
  | [], _ => by simp [sumLogs]
  | p :: ls, h => by
    have ih := sum_e T N ls fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hc : (((((N : ℚ) * p.1).num : ℤ)) : Lvl n) = (((N : ℚ) * p.1 : ℚ) : Lvl n) := by
      rw [show ((((N : ℚ) * p.1).num : ℤ) : Lvl n) = (((((N : ℚ) * p.1).num : ℤ) : ℚ) : Lvl n) from
        (Rat.cast_intCast _).symm, e_cast (h p List.mem_cons_self)]
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hc]
    simp only [sumLogs, List.map_cons, List.sum_cons]
    push_cast; ring

end R2P

open R2P in
/-- **R2 (follow-up, gated on a proof of R1):** with R1, B1's "no root found" may answer `no`.
The statement the upgrade needs: if `b1Target` gives `(m, N, u)` and no root is found, the
question is unsolvable, **at an `η` that is not a radical's log-derivative** (`hηr`, added in v2:
review H-1; without it the statement implies `¬ NthRootComplete`, `R2Refute.lean`).
**Proved from R1 (v3), by the proof adopted from the ADR 0007 re-review** (forked agent of the
re-review session, `R2Proof.lean`, verbatim; helpers in `R2P` above). So R2 depends only on R1.
The definition change it enables (D3's last branch to `no`) is a separate sign-off. -/
theorem noRoot_no (hR : NthRootComplete) {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  letI : Differential (Lvl j) := ⟨T.D⟩
  rintro ⟨m', z, hz, hsol⟩
  obtain ⟨hLη, hη⟩ := cert_eq hcη hrη
  obtain ⟨hLα, hα⟩ := cert_eq hcα hrα
  cases hs : spanQ (Fin.cons cη.v (Fin.snoc T.theta 1) : Fin (j + 2) → Lvl j) cα.v with
  | none => simp [b1Target, hs] at ht
  | some c =>
    by_cases hm : (c 0).den = 1
    swap
    · simp [b1Target, hs, hm] at ht
    simp only [b1Target, hs, hm, ne_eq, not_true_eq_false, if_false, Option.some.injEq,
      Prod.mk.injEq] at ht
    obtain ⟨hm1, hN, hu⟩ := ht
    rw [hN] at hu
    have hc0 := (spanQ_spec _ _).1 c hs
    have hc := hc0
    rw [combQ_cons_snoc] at hc
    -- `m' = c 0`, by uniqueness (needs `hηr`)
    have h2 : cα.v - ((c 0 : ℚ) : Lvl j) * cη.v + combQ (fun i => -c i.castSucc.succ) T.theta =
        ((c (Fin.last _) : ℚ) : Lvl j) := by
      rw [← hc0, combQ_cons_snoc, show (fun i => -c i.castSucc.succ) =
        -(fun i : Fin j => c i.castSucc.succ) from rfl, combQ_neg]
      ring
    obtain ⟨r', q', hrq⟩ := b1_system T hreg η α cη.v cα.v cη.logs cα.logs hLη hLα hη hα m' z hz hsol
    have hmm := b1_m_unique T η cη.v cη.logs hLη hη hηr cα.v (m' : ℚ) (c 0) r' _ q' _
      (by push_cast; exact hrq) h2
    have hmc : ((m' : ℤ) : Lvl j) = ((c 0 : ℚ) : Lvl j) := by rw [← hmm, Rat.cast_intCast]
    -- `α − (c 0)·η` as a ℚ-combination of log-derivatives
    let A0 : List (ℚ × Lvl j) := List.ofFn fun i => (c i.castSucc.succ, T.rad i)
    let LL : List (ℚ × Lvl j) := A0 ++ cα.logs ++ cη.logs.map (fun p => (-(c 0 * p.1), p.2))
    have hDv : T.D cα.v = ((c 0 : ℚ) : Lvl j) * T.D cη.v + sumLogs T A0 := by
      rw [← hc, map_add, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show T.D ((c 0 : ℚ) : Lvl j) = 0 from Run.deriv_ratCast (L := Lvl j) _,
        show T.D ((c (Fin.last _) : ℚ) : Lvl j) = 0 from Run.deriv_ratCast (L := Lvl j) _,
        D_combQ_theta_eq_sumLogs]
      ring
    have hkey : α - ((c 0 : ℚ) : Lvl j) * η = sumLogs T LL := by
      have hs' : cη.logs.map (fun p => (-(c 0 * p.1), p.2)) =
          cη.logs.map (fun p => ((-(c 0)) * p.1, p.2)) := by simp [neg_mul]
      simp only [LL, sumLogs_append]
      rw [hs', sumLogs_scale]
      push_cast
      linear_combination hα - ((c 0 : ℚ) : Lvl j) * hη + hDv
    have hdiv : ∀ p ∈ LL, p.1.den ∣ N := by
      intro p hp
      rw [← hN]
      simp only [LL, A0, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact den_dvd_denList _ _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
      · exact den_dvd_denList _ _
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        show (-(c 0 * q.1)).den ∣ _
        rw [Rat.neg_den]
        exact den_dvd_denList _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hLL : ∀ p ∈ LL, p.2 ≠ 0 := by
      intro p hp
      simp only [LL, A0, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact (Tower.rad_spec T i).1
      · exact hLα p hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hLη q hq
    have hulist : logProd (LL.map fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)) = u := by
      rw [← hu]
      simp only [LL, A0, List.map_append, List.map_ofFn, List.map_map]
      rfl
    have hE : ∀ p ∈ LL.map (fun p => ((((N : ℚ) * p.1).num : ℤ), p.2)), p.2 ≠ 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hLL q hq
    obtain ⟨hu0, hDu⟩ := logProd_spec T _ hE
    rw [hulist, sum_e T N LL hdiv, ← hkey] at hDu
    rw [hulist] at hu0
    have hzD : T.D z / z = α - ((c 0 : ℚ) : Lvl j) * η := by
      rw [hsol, hmc]; ring
    -- `z^N / u` is a constant, hence rational
    have hw0 : z ^ N / u ≠ 0 := div_ne_zero (pow_ne_zero _ hz) hu0
    have hl : Differential.logDeriv (z ^ N / u) = 0 := by
      rw [Differential.logDeriv_div _ _ (pow_ne_zero _ hz) hu0, Differential.logDeriv_pow]
      change (N : Lvl j) * (T.D z / z) - T.D u / u = 0
      rw [hDu, hzD]; ring
    have hw : T.D (z ^ N / u) = 0 := by
      unfold Differential.logDeriv at hl
      exact (div_eq_zero_iff.mp hl).resolve_right hw0
    obtain ⟨q, hq⟩ := hreg _ hw
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hw0 (by rw [hq]; simp)
    have hzq : z ^ N = (q : Lvl j) * u := by
      rw [← hq]; field_simp
    have hNpos : 0 < N := hN ▸ denList_pos _
    obtain ⟨z', hz', -⟩ := hR j N u hNpos hu0 ⟨z, q, hq0, hzq⟩
    rw [hn] at hz'
    cases hz'

end Risch.B1
````

## Appendix B: the draft's tests (`~/scratch/adr7/DraftTests.lean`, verbatim)

````lean
import Draft7

/-!
# ADR 0007 draft v2: sanity tests and checklist controls (evaluated, `#guard`)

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

/-! ## Recursion (D4) over P2 (v2: `#guard`s, review L-5)
One level down, `∫ φ` is decided either way: the shipped run already answers it (`notElementary`),
so the recursive and the non-recursive B1 both answer **no**. (v1's comment said the non-recursive
one leaves it undecided; its recorded output was `no` twice, so that claim was wrong.) A question
whose answer **needs** the recursion is T4b's (the path test, Appendix C, and the native test,
checklist item 8): recursive `no`, non-recursive `undecided`. -/
#guard ans (b1At 2 P2 (P2.D (X2 ^ 3)) φ) == "no"
#guard ans (b1Core P2 (P2.D (X2 ^ 3)) φ (integrateWith expFam P2 (P2.D (X2 ^ 3)))
  (integrateWith expFam P2 φ)) == "no"

/-! ## D4c, the combined family (v2; review M-1) -/
-- the shipped oracle decides, B1 does not (root sums; the condition): the combined family gives
-- the shipped answer (the review's Mono.lean rows, plus the condition's ½·log(x+1))
#guard ans (b1At 0 T0 (1 / (x ^ 2 + 1)) (1 / (x ^ 2 + 1))) == "undecided"
#guard ans (combFam T0 (1 / (x ^ 2 + 1)) (1 / (x ^ 2 + 1))) == "yes 1"
#guard ans (b1At 0 T0 (1 / (x ^ 2 + 1)) (2 / (x ^ 2 + 1))) == "undecided"
#guard ans (combFam T0 (1 / (x ^ 2 + 1)) (2 / (x ^ 2 + 1))) == "yes 2"
#guard ans (b1At 0 T0 1 (1 / (x ^ 2 + 1))) == "undecided"
#guard ans (combFam T0 1 (1 / (x ^ 2 + 1))) == "no"
#guard ans (b1At 0 T0 (1 + 1 / (x ^ 2 - 2)) (1 + 1 / (x ^ 2 - 2))) == "undecided"
#guard ans (combFam T0 (1 + 1 / (x ^ 2 - 2)) (1 + 1 / (x ^ 2 - 2))) == "yes 1"
#guard ans (combFam T0 1 (1 / (2 * (x + 1)))) == "no"
-- B1 decides, the shipped oracle does not (M-1's variant, m = 1/2): the combined family gives B1's
#guard ans (expFam T1 (2 * X) X) == "undecided"
#guard ans (combFam T1 (2 * X) X) == "no"
-- neither decides (qT4): undecided
#guard ans (expFam T1 (2 * X) (-1 / 2)) == "undecided"
#guard ans (combFam T1 (2 * X) (-1 / 2)) == "undecided"
-- both decide and agree
#guard ans (combFam T0 1 (-1 / 2)) == "no"
#guard ans (combFam T1 (2 * X) (2 * X)) == "yes 1"

end Risch.B1.DraftTests
````

## Appendix C: the path test (`~/scratch/adr7/DraftPathTest.lean`, verbatim)

`Draft7` is `Draft.lean` compiled as a module (`lake env lean -o .lake/build/lib/lean/Draft7.olean`,
from a temporary copy in the worktree root, which `lean -o` requires).

````lean
import Draft7

/-!
# ADR 0007 draft v2: the end-to-end path test and the recursion test (evaluated, `#guard`)

`T4b` (v1's "V1", renamed in v2: review L-6, the name was taken in `Test/LocalIffPositive.lean`):
the tower `ℚ(x)(eˣ)(e^{x²})(ψ = e^{b₀})`, `b₀ = −x²/2 − eˣ/((1 − 2x)·e^{x²})` (a variant of
`H-unknown-T4`'s `b₀`). The shipped run answers `unknown` on `∫ψ` (one cited question at the
degree-bound site, two levels below the top, decided by no shipped stage); B1 decides it by its
`m ∉ ℤ` exit, with no root extraction, so the switched algorithm (v2: the combined family, D4c)
answers `notElementary` under the lead's condition. v2 adds the check of the cited question's site
and level (review L-7), which the local-corollary argument for the corpus entry needs.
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
def T4b : Tower 3 := T3.snoc (.exp b0)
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

-- the shipped algorithm: unknown, one question, at the degree-bound site with q.j + 2 = 3 (v2)
#guard res (risch T4b ψ) == "unknown 1"
#guard (match risch T4b ψ with
  | .unknown (.parametricLogDeriv [q] _) => decide (q.site = .degreeBound) && q.j + 2 == 3
  | _ => false)
-- the switched algorithm (path test: every stage computed; the shipped oracle leaves the question
-- undecided, then B1 decides it): notElementary
#guard res (rischN T4b ψ) == "notElementary"
-- the combined family on the cited question itself: the shipped oracle undecided, B1 no (v2)
#guard (match risch T4b ψ with
  | .unknown (.parametricLogDeriv [q] _) =>
    let P := T4b.prefix q.j (by have := q.hj; omega)
    ans (expFam P (P.D q.b) q.α) == "undecided" && ans (combFam P (P.D q.b) q.α) == "no"
  | _ => false)
-- recursion: a question over T4b whose α = ψ; one level down ∫ψ needs B1 itself
#guard ans (b1At 3 T4b (T4b.D (X4 ^ 3)) ψ) == "no"
#guard ans (b1Core T4b (T4b.D (X4 ^ 3)) ψ (integrateWith expFam T4b (T4b.D (X4 ^ 3)))
  (integrateWith expFam T4b ψ)) == "undecided"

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
H-unknown-T4b rec no
H-unknown-T4b norec undecided
H-unknown-T4b ship unknown (1)
H-unknown-T4b b1 notElementary
H-unknown-T4b cite degreeBound j=1 n=3
```

Negative control (`expect_neg.txt`):

```
H-unknown-T4b rec undecided
```

The runner's modes `rec`, `norec` and `cite` (`~/scratch/adr7/B1Run.lean`, in its `main` function;
the rest of the runner is the measurement runner described under "Performance"):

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
          if mode == "cite" then
            -- the shipped run's cited questions: site and level (ADR 0007 v2, review L-7)
            match rischWith expFam T f with
            | .unknown (.parametricLogDeriv qs _) =>
              IO.println s!"{id} {mode} {", ".intercalate (qs.map fun q => s!"{showSite q.site} j={q.j} n={n}")}"
            | r => IO.println s!"{id} {mode} {outcome r}"
            return 0
````

## Appendix E: the statement check (`~/scratch/adr7/stmt/`)

`DraftStmtCheck.lean` (generated by `gen.py`, below):

````lean
import Draft7

/-!
# ADR 0007 draft v2: the statement check

Each statement copied verbatim and proved by the draft lemma of the same name, plus
`type_of% copy = type_of% draft := rfl`, as `Test/Adr6Statements.lean` does for ADR 0006.
Statements v2 left unchanged are copied from **draft v1** (`Draft_v1.lean`), so this checks that the
adopted proofs (review L-1) prove the v1 texts exactly. Statements v2 or v3 changed or added (H-B9,
R2, S6, S7, the bridge, `combFam_undecided`, `isRegularTower_of_rischN_unknown`) are copied from the
current draft. Negative control: `stmt/neg.py`. Generated by `stmt/gen.py`.

**Binder kinds (v3, re-review L-2).** `rfl` ignores binder kinds, so an explicit binder made
implicit would pass it. `#same_binders copy draft` compares the two declarations' leading binders:
their number, each kind (explicit, implicit, strict implicit, instance) and, except for instance
binders (whose names are generated), each name. It fails on any difference.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:
  {a}: {sa}
  {b}: {sb}"

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1
open scoped Differential

namespace Risch.B1.StmtCheck

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- notElem_exit: v1 text (unchanged in v2)
theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j) (cη : TowerIntegralCert T η)
    (hη : integrateWith orc T η = .int cη) (hα : integrateWith orc T α = .no) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.notElem_exit orc hc T hreg η α cη hη hα)

example : type_of% @notElem_exit = type_of% @_root_.Risch.B1.notElem_exit := rfl
#same_binders notElem_exit _root_.Risch.B1.notElem_exit

-- b1Target_none: v1 text (unchanged in v2)
theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1Target T cη cα = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.b1Target_none T hreg η α hηr cη cα hcη hcα hrη hrα h)

example : type_of% @b1Target_none = type_of% @_root_.Risch.B1.b1Target_none := rfl
#same_binders b1Target_none _root_.Risch.B1.b1Target_none

-- b1Core_correct: v1 text (unchanged in v2)
theorem b1Core_correct (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)
    (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    match b1Core T η α (integrateWith orc T η) (integrateWith orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True :=
  (_root_.Risch.B1.b1Core_correct orc hc T hreg η α hηr)

example : type_of% @b1Core_correct = type_of% @_root_.Risch.B1.b1Core_correct := rfl
#same_binders b1Core_correct _root_.Risch.B1.b1Core_correct

-- b1Fam_correct: v1 text (unchanged in v2)
theorem b1Fam_correct : OracleCorrectAll b1Fam :=
  (_root_.Risch.B1.b1Fam_correct )

example : type_of% @b1Fam_correct = type_of% @_root_.Risch.B1.b1Fam_correct := rfl
#same_binders b1Fam_correct _root_.Risch.B1.b1Fam_correct

-- b1At_undecided: v1 text (unchanged in v2)
theorem b1At_undecided {j : ℕ} (T : Tower j) (η α : Lvl j) (h : b1At j T η α = .undecided) :
    α ≠ 0 ∧
    ((∀ c, integrateWith (b1Below j) T η ≠ .int c) ∨
     (∃ c, integrateWith (b1Below j) T η = .int c ∧ c.roots ≠ []) ∨
     integrateWith (b1Below j) T α = .other ∨
     (∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots ≠ []) ∨
     (∃ cη cα m N u, integrateWith (b1Below j) T η = .int cη ∧
        integrateWith (b1Below j) T α = .int cα ∧ b1Target T cη cα = some (m, N, u) ∧
        ∀ z, nthRootC j N u = some z →
          ¬ (z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z))) :=
  (_root_.Risch.B1.b1At_undecided T η α h)

example : type_of% @b1At_undecided = type_of% @_root_.Risch.B1.b1At_undecided := rfl
#same_binders b1At_undecided _root_.Risch.B1.b1At_undecided

-- rischN_sound: v1 text (unchanged in v2)
theorem rischN_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischN T f).Holds ρ :=
  (_root_.Risch.B1.rischN_sound T f ρ)

example : type_of% @rischN_sound.{u} = type_of% @_root_.Risch.B1.rischN_sound.{u} := rfl
#same_binders rischN_sound _root_.Risch.B1.rischN_sound

-- rischN_ne_internal: v1 text (unchanged in v2)
theorem rischN_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischN T f ≠ .unknown .notYetImplemented ∧ rischN T f ≠ .unknown .internalError :=
  (_root_.Risch.B1.rischN_ne_internal T f)

example : type_of% @rischN_ne_internal = type_of% @_root_.Risch.B1.rischN_ne_internal := rfl
#same_binders rischN_ne_internal _root_.Risch.B1.rischN_ne_internal

-- rischN_unknown_sound: v1 text (unchanged in v2)
theorem rischN_unknown_sound {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  (_root_.Risch.B1.rischN_unknown_sound T f qs hne h hno ρ)

example : type_of% @rischN_unknown_sound.{u} = type_of% @_root_.Risch.B1.rischN_unknown_sound.{u} := rfl
#same_binders rischN_unknown_sound _root_.Risch.B1.rischN_unknown_sound

-- rischN_ne_unknown_of_logTower: v1 text (unchanged in v2)
theorem rischN_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) (r : UnknownReason T) :
    rischN T f ≠ .unknown r :=
  (_root_.Risch.B1.rischN_ne_unknown_of_logTower T hT f r)

example : type_of% @rischN_ne_unknown_of_logTower = type_of% @_root_.Risch.B1.rischN_ne_unknown_of_logTower := rfl
#same_binders rischN_ne_unknown_of_logTower _root_.Risch.B1.rischN_ne_unknown_of_logTower

-- rischN_correct_logTower: v1 text (unchanged in v2)
theorem rischN_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ) ∧
    ∀ r, rischN T f ≠ .unknown r :=
  (_root_.Risch.B1.rischN_correct_logTower T hT hreg f C)

example : type_of% @rischN_correct_logTower.{u} = type_of% @_root_.Risch.B1.rischN_correct_logTower.{u} := rfl
#same_binders rischN_correct_logTower _root_.Risch.B1.rischN_correct_logTower

-- rischN_correct: v1 text (unchanged in v2)
theorem rischN_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ :=
  (_root_.Risch.B1.rischN_correct T hreg f C)

example : type_of% @rischN_correct.{u} = type_of% @_root_.Risch.B1.rischN_correct.{u} := rfl
#same_binders rischN_correct _root_.Risch.B1.rischN_correct

-- rischN_correct_of_check: v1 text (unchanged in v2)
theorem rischN_correct_of_check {n : ℕ} (T : Tower n) (hc : checkTower T = .regular) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ :=
  (_root_.Risch.B1.rischN_correct_of_check T hc f C)

example : type_of% @rischN_correct_of_check.{u} = type_of% @_root_.Risch.B1.rischN_correct_of_check.{u} := rfl
#same_binders rischN_correct_of_check _root_.Risch.B1.rischN_correct_of_check

-- rischN_correct_logTower_of_check: v1 text (unchanged in v2)
theorem rischN_correct_logTower_of_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hc : checkTower T = .regular) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (rischN T f).Holds ρ) ∧
    ∀ r, rischN T f ≠ .unknown r :=
  (_root_.Risch.B1.rischN_correct_logTower_of_check T hT hc f C)

example : type_of% @rischN_correct_logTower_of_check.{u} = type_of% @_root_.Risch.B1.rischN_correct_logTower_of_check.{u} := rfl
#same_binders rischN_correct_logTower_of_check _root_.Risch.B1.rischN_correct_logTower_of_check

-- rischN_unknown_iff: v1 text (unchanged in v2)
theorem rischN_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (_h : rischN T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots :=
  (_root_.Risch.B1.rischN_unknown_iff T f qs hne _h ρ)

example : type_of% @rischN_unknown_iff.{u} = type_of% @_root_.Risch.B1.rischN_unknown_iff.{u} := rfl
#same_binders rischN_unknown_iff _root_.Risch.B1.rischN_unknown_iff

-- rischN_unknown_local_imp: v1 text (unchanged in v2)
theorem rischN_unknown_local_imp {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good :=
  (_root_.Risch.B1.rischN_unknown_local_imp T hT f qs hne h ρ)

example : type_of% @rischN_unknown_local_imp.{u} = type_of% @_root_.Risch.B1.rischN_unknown_local_imp.{u} := rfl
#same_binders rischN_unknown_local_imp _root_.Risch.B1.rischN_unknown_local_imp

-- rischN_unknown_local_iff: v1 text (unchanged in v2)
theorem rischN_unknown_local_iff {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : rischN T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good :=
  (_root_.Risch.B1.rischN_unknown_local_iff T hT f q hne h hs htop ρ)

example : type_of% @rischN_unknown_local_iff.{u} = type_of% @_root_.Risch.B1.rischN_unknown_local_iff.{u} := rfl
#same_binders rischN_unknown_local_iff _root_.Risch.B1.rischN_unknown_local_iff

-- rischN_eq_rischB: v1 text (unchanged in v2)
theorem rischN_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    rischN T f = rischB T f :=
  (_root_.Risch.B1.rischN_eq_rischB T hreg f)

example : type_of% @rischN_eq_rischB = type_of% @_root_.Risch.B1.rischN_eq_rischB := rfl
#same_binders rischN_eq_rischB _root_.Risch.B1.rischN_eq_rischB

-- rischN_cited_undecided: v2 text (changed or new in v2)
theorem rischN_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧
      b1At q.j (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided :=
  (_root_.Risch.B1.rischN_cited_undecided T f qs hne h)

example : type_of% @rischN_cited_undecided = type_of% @_root_.Risch.B1.rischN_cited_undecided := rfl
#same_binders rischN_cited_undecided _root_.Risch.B1.rischN_cited_undecided

-- noRoot_no: v2 text (changed or new in v2)
theorem noRoot_no (hR : NthRootComplete) {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α :=
  (_root_.Risch.B1.noRoot_no hR T hreg η α hηr cη cα hcη hcα hrη hrα m N u ht hn)

example : type_of% @noRoot_no = type_of% @_root_.Risch.B1.noRoot_no := rfl
#same_binders noRoot_no _root_.Risch.B1.noRoot_no

-- combFam_correct: v2 text (changed or new in v2)
theorem combFam_correct : OracleCorrectAll combFam :=
  (_root_.Risch.B1.combFam_correct )

example : type_of% @combFam_correct = type_of% @_root_.Risch.B1.combFam_correct := rfl
#same_binders combFam_correct _root_.Risch.B1.combFam_correct

-- combFam_decides: v2 text (changed or new in v2)
theorem combFam_decides {j : ℕ} (T : Tower j) (η α : Lvl j) :
    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧
    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) :=
  (_root_.Risch.B1.combFam_decides T η α)

example : type_of% @combFam_decides = type_of% @_root_.Risch.B1.combFam_decides := rfl
#same_binders combFam_decides _root_.Risch.B1.combFam_decides

-- combFam_undecided: v2 text (changed or new in v2)
theorem combFam_undecided {j : ℕ} {T : Tower j} {η α : Lvl j} (h : combFam T η α = .undecided) :
    expFam T η α = .undecided ∧ b1Fam T η α = .undecided :=
  (_root_.Risch.B1.combFam_undecided h)

example : type_of% @combFam_undecided = type_of% @_root_.Risch.B1.combFam_undecided := rfl
#same_binders combFam_undecided _root_.Risch.B1.combFam_undecided

-- rischN_unknown_runUW: v2 text (changed or new in v2)
theorem rischN_unknown_runUW {n : ℕ} {T : Tower n} {f : Lvl n} {qs : List (PLDQ T)} {hne : qs ≠ []}
    (h : rischN T f = .unknown (.parametricLogDeriv qs hne)) :
    IsRegularTower T ∧ runUW combFam T f = .undecided qs :=
  (_root_.Risch.B1.rischN_unknown_runUW h)

example : type_of% @rischN_unknown_runUW = type_of% @_root_.Risch.B1.rischN_unknown_runUW := rfl
#same_binders rischN_unknown_runUW _root_.Risch.B1.rischN_unknown_runUW

-- isRegularTower_of_rischN_unknown: v2 text (changed or new in v2)
theorem isRegularTower_of_rischN_unknown {n : ℕ} {T : Tower n} {f : Lvl n} {r : UnknownReason T}
    (h : rischN T f = .unknown r) : IsRegularTower T :=
  (_root_.Risch.B1.isRegularTower_of_rischN_unknown h)

example : type_of% @isRegularTower_of_rischN_unknown = type_of% @_root_.Risch.B1.isRegularTower_of_rischN_unknown := rfl
#same_binders isRegularTower_of_rischN_unknown _root_.Risch.B1.isRegularTower_of_rischN_unknown

end Risch.B1.StmtCheck
````

`gen.py`:

````python
"""Generate DraftStmtCheck.lean: each statement's text copied verbatim (v1 text where unchanged,
v2 text where v2 changed it), proved by the draft lemma of the same name, plus a `type_of%` rfl
comparison."""
import re,sys
D='/home/claude/scratch/adr7/'
V1=open(D+'Draft_v1.lean').read(); V2=open(D+'Draft.lean').read()  # V2: the current draft (v3)
UNCHANGED=['notElem_exit','b1Target_none','b1Core_correct','b1Fam_correct','b1At_undecided',
  'rischN_sound','rischN_ne_internal','rischN_unknown_sound','rischN_ne_unknown_of_logTower',
  'rischN_correct_logTower','rischN_correct','rischN_correct_of_check','rischN_correct_logTower_of_check',
  'rischN_unknown_iff','rischN_unknown_local_imp','rischN_unknown_local_iff','rischN_eq_rischB']
CHANGED=['rischN_cited_undecided','noRoot_no','combFam_correct','combFam_decides','combFam_undecided',
  'rischN_unknown_runUW','isRegularTower_of_rischN_unknown']
def stmt(src,name):
    m=re.search(r'^theorem '+re.escape(name)+r'\b',src,re.M); assert m,name
    i=m.end(); depth=0; k=i
    while True:
        c=src[k]
        if c in '([{⟨': depth+=1
        elif c in ')]}⟩': depth-=1
        elif depth==0 and src.startswith(' :=',k) and (src.startswith(' := sorry',k) or src.startswith(' := by',k) or src.startswith(' :=\n',k)): break
        elif depth==0 and src.startswith('\n    rischN T f = rischB T f :=',k): pass
        k+=1
    return src[i:k]
def explicit_names(sig):
    names=[];depth=0;k=0;cur=None
    while k<len(sig):
        c=sig[k]
        if depth==0 and c==':' : break
        if c in '([{':
            if depth==0: start=k; kind=c
            depth+=1
        elif c in ')]}':
            depth-=1
            if depth==0 and kind=='(':
                grp=sig[start+1:k]; nm=grp.split(' : ',1)[0].split()
                names+=nm
        k+=1
    return names
out=['''import Draft7

/-!
# ADR 0007 draft v2: the statement check

Each statement copied verbatim and proved by the draft lemma of the same name, plus
`type_of% copy = type_of% draft := rfl`, as `Test/Adr6Statements.lean` does for ADR 0006.
Statements v2 left unchanged are copied from **draft v1** (`Draft_v1.lean`), so this checks that the
adopted proofs (review L-1) prove the v1 texts exactly. Statements v2 or v3 changed or added (H-B9,
R2, S6, S7, the bridge, `combFam_undecided`, `isRegularTower_of_rischN_unknown`) are copied from the
current draft. Negative control: `stmt/neg.py`. Generated by `stmt/gen.py`.

**Binder kinds (v3, re-review L-2).** `rfl` ignores binder kinds, so an explicit binder made
implicit would pass it. `#same_binders copy draft` compares the two declarations' leading binders:
their number, each kind (explicit, implicit, strict implicit, instance) and, except for instance
binders (whose names are generated), each name. It fails on any difference.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1
open scoped Differential

namespace Risch.B1.StmtCheck

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
''']
for src,names,tag in ((V1,UNCHANGED,'v1 text (unchanged in v2)'),(V2,CHANGED,'v2 text (changed or new in v2)')):
    for n in names:
        sig=stmt(src,n); args=' '.join(explicit_names(sig))
        uv='.{u}' if ('Realization' in sig or 'Type u' in sig) else ''
        out.append(f'-- {n}: {tag}\ntheorem {n}{sig} :=\n  (_root_.Risch.B1.{n} {args})\n\nexample : type_of% @{n}{uv} = type_of% @_root_.Risch.B1.{n}{uv} := rfl\n#same_binders {n} _root_.Risch.B1.{n}\n')
out.append('end Risch.B1.StmtCheck\n')
open(D+'stmt/DraftStmtCheck.lean','w').write('\n'.join(out))
print(len(UNCHANGED)+len(CHANGED),'statements')
````

The negative control, `neg.py`:

````python
"""Negative control for DraftStmtCheck.lean: each perturbed copy must fail; the unmodified copy
and a whitespace-only change must pass. Run from anywhere; compiles in ~/scratch/wt-partBadr."""
import subprocess,sys,tempfile,os,shutil
D='/home/claude/scratch/adr7/stmt/'; WT='/home/claude/scratch/wt-partBadr'
SRC=open(D+'DraftStmtCheck.lean').read()
P=[
 ("S3: extra hypothesis (weaker; only rfl catches it)",
  "    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    match b1Core",
  "    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) (hX : (1 : ℕ) = 1) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    match b1Core"),
 ("S4: OracleCorrectAll weakened to OracleCorrect (only rfl catches it)",
  "theorem b1Fam_correct : OracleCorrectAll b1Fam :=\n  (_root_.Risch.B1.b1Fam_correct )",
  "theorem b1Fam_correct : OracleCorrect b1Fam :=\n  (_root_.Risch.B1.b1Fam_correct.toOracleCorrect)"),
 ("S1: η and α swapped in the binder",
  "theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)\n    (hreg : IsRegularTower T) (η α : Lvl j)",
  "theorem notElem_exit (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ} (T : Tower j)\n    (hreg : IsRegularTower T) (α η : Lvl j)"),
 ("H-B9: v1 text (b1At only) in place of v2's",
  "    ∀ q ∈ qs,\n      expLogDerivX (T.prefix q.j (by have := q.hj; omega))\n        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided ∧\n      b1At",
  "    ∀ q ∈ qs,\n      b1At"),
 ("R2: v1 text (no hηr, the H-1 defect)",
  "    (η α : Lvl j) (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)\n    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    ¬ IsExpLogDerivElt η α :=\n  (_root_.Risch.B1.noRoot_no hR T hreg η α hηr",
  "    (η α : Lvl j)\n    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)\n    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)\n    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)\n    (ht : b1Target T cη cα = some (m, N, u)) (hn : nthRootC j N u = none) :\n    letI : Differential (Lvl j) := ⟨T.D⟩\n    ¬ IsExpLogDerivElt η α :=\n  (_root_.Risch.B1.noRoot_no hR T hreg η α sorry"),
 ("S7: second conjunct dropped (weaker; only rfl catches it)",
  "    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) ∧\n    (expFam T η α ≠ .undecided ∨ b1Fam T η α ≠ .undecided → combFam T η α ≠ .undecided) :=\n  (_root_.Risch.B1.combFam_decides T η α)",
  "    (expFam T η α ≠ .undecided → combFam T η α = expFam T η α) :=\n  (_root_.Risch.B1.combFam_decides T η α).1"),
 ("H-B13: hypothesis changed to log towers",
  "theorem rischN_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :",
  "theorem rischN_eq_rischB {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (hT : T.IsLogTower) (f : Lvl n) :"),
]
def run(txt, want):
    # the copy is kept for inspection only when the outcome is unexpected
    d=tempfile.mkdtemp(prefix='adr7stmt-',dir=os.path.expanduser('~/scratch')); f=os.path.join(d,'C.lean')
    open(f,'w').write(txt)
    r=subprocess.run(['lake','env','lean',f],cwd=WT,capture_output=True,text=True)
    ok=r.returncode==0 and 'error' not in r.stdout
    if ok==want: shutil.rmtree(d)
    return ok,d
# v3 (re-review L-2): a binder-kind change, which `rfl` cannot see
KIND_A="theorem b1Target_none {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)"
KIND_B="theorem b1Target_none {j : ℕ} {T : Tower j} (hreg : IsRegularTower T)"
assert SRC.count(KIND_A)==1
P.append(("b1Target_none: explicit T made implicit (only #same_binders catches it)",KIND_A,KIND_B))
NO_BINDERS="\n".join(l for l in SRC.replace(KIND_A,KIND_B).split("\n") if not l.startswith("#same_binders "))
bad=0
for name,txt,want in (("unmodified",SRC,True),("whitespace only",SRC.replace("\n\nexample","\n\n\nexample",1),True),
                      ("the binder-kind change with every #same_binders removed (rfl alone is blind)",NO_BINDERS,True)):
    ok,_=run(txt,want); print(("ok  " if ok==want else "BAD ")+f"{name}: {'passes' if ok else 'fails'}"); bad+=ok!=want
for name,a,b in P:
    assert SRC.count(a)==1,(name,SRC.count(a))
    ok,d=run(SRC.replace(a,b),False)
    print(("ok  " if not ok else "BAD ")+f"{name}: {'fails' if not ok else 'PASSES'}"+("" if not ok else f" ({d})")); bad+= ok
print("negative control passed" if bad==0 else f"negative control FAILED ({bad})"); sys.exit(1 if bad else 0)
````

## Appendix F: H-1's negative control (`~/scratch/adr7/R2Refute.lean`, verbatim)

````lean
import Draft7
/-! ADR 0007 draft v2, H-1's negative control. Adopted from the review (`~/scratch/review-adr7/mod/
R2Refute.lean`, by the reviewer), with two changes, marked:
* `NoRootNoStmt` is **draft v1's** `noRoot_no` text; the review's `example : NoRootNoStmt :=
  @noRoot_no` is dropped, because v2's `noRoot_no` has the extra `hηr` (the statement check,
  `stmt/neg.py`, shows the v1 text no longer matches);
* new: the counterexample's `η` **is** a radical's log-derivative, so v2's `hηr` excludes it.
So the unfixed statement is refutable (it implies `¬ NthRootComplete`), and the fix removes exactly
the counterexample's case. v3: `v1_text_implies_v2` links v1's text to v2's statement (the review's
`example : NoRootNoStmt := @noRoot_no`, dropped in v2, restored as an implication); v2's
`noRoot_no` is proved from R1 in the draft (adopted from the re-review). -/
namespace Risch.B1.R2Refute
open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1
open scoped Differential
def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def η : Lvl 0 := 1 / (2 * x)
def c : TowerIntegralCert T0 η := ⟨0, [((1 : ℚ) / 2, x)], []⟩
set_option maxRecDepth 100000
theorem hc : checkTowerIntegral T0 η c = true := by decide +kernel
theorem ht : b1Target T0 c c = some (0, 2, x) := by decide +kernel
theorem hn : nthRootC 0 2 x = none := by decide +kernel

/-- Draft **v1**'s `noRoot_no` text, verbatim, as a hypothesis. -/
def NoRootNoStmt : Prop :=
  ∀ (_hR : NthRootComplete) {j : ℕ} (T : Tower j) (_hreg : IsRegularTower T)
    (η α : Lvl j) (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (_hcη : checkTowerIntegral T η cη = true) (_hcα : checkTowerIntegral T α cα = true)
    (_hrη : cη.roots = []) (_hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : Lvl j)
    (_ht : b1Target T cη cα = some (m, N, u)) (_hn : nthRootC j N u = none),
    letI : Differential (Lvl j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α


theorem noRoot_no_stmt_refutes_R1 (H : NoRootNoStmt) : ¬ NthRootComplete := by
  intro hR
  apply H hR T0 IsRegularTower.base η η c c hc hc rfl rfl 0 2 x ht hn
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  refine ⟨1, 1, one_ne_zero, ?_⟩
  show η = ((1 : ℤ) : Lvl 0) * η + T0.D 1 / 1
  rw [T0.D.map_one_eq_zero]; simp

#print axioms noRoot_no_stmt_refutes_R1

/-- (v2, new) The counterexample's `η = 1/(2x)` is a radical's log-derivative: `2η = Dx/x`. So
v2's `noRoot_no`, with `hηr : ¬ IsLogDerivRadical η`, does not apply to it. -/
theorem hx : x ≠ 0 := by decide +kernel
theorem h2η : (2 : Lvl 0) * η = T0.D x / x := by decide +kernel
theorem eta_radical : letI : Differential (Lvl 0) := ⟨T0.D⟩; IsLogDerivRadical η :=
  ⟨2, x, two_ne_zero, hx, by exact_mod_cast h2η⟩

#print axioms eta_radical

/-- (v3, re-review: the link v2 dropped, restored without a placeholder) v1's text implies v2's
`noRoot_no`: the two differ only by v2's extra hypothesis `hηr`. Together with
`noRoot_no_stmt_refutes_R1`, and v2's `noRoot_no` proved from R1 in the draft, this shows the
hypothesis is exactly what separates a refutable statement from a true one. -/
theorem v1_text_implies_v2 (H : NoRootNoStmt) : type_of% @noRoot_no := by
  intro hR j T hreg η α _ cη cα hcη hcα hrη hrα m N u ht hn
  exact H hR T hreg η α cη cα hcη hcα hrη hrα m N u ht hn

#print axioms v1_text_implies_v2
end Risch.B1.R2Refute
````

## Appendix G: P4's stage statements (`~/scratch/p4/P4Stages.lean`, verbatim)

Compiled against `main`'s library with `lake env lean`: no errors, 6 `sorry` warnings (R1a–R1e, R1); R1f and R1g proved; every `#guard` passes.

````lean
import Risch

/-!
# ADR 0007, P4: the stage statements of R1's proof (for sign-off before P4 starts)

R1 (`NthRootComplete`, signed off): if `c·u` is an `N`-th power in `Lvl k` for some `c ∈ ℚ*`,
`nthRootC` finds an `N`-th root of some `c′·u`. The proof follows `nthRootC`'s three layers:

* **monic roots in `Poly K`** (R1a, R1b): `monicRoot` computes the coefficients top-down
  (the coefficient of `X^(Nd−i−1)` in `p − rᵢ^N` is `N·a_{d−i−1}` once the top `i+1` coefficients
  are right), so it finds the monic root whenever one exists, in characteristic 0;
* **reduced forms in `Frac K`** (R1c, R1d): the reduced form of `z^N` is `num^N/den^N`, and that of
  `c·u` is `(c·num)/den`, since reduced representatives are unique (`Frac.toRF_injective`);
* **`rootFrac`** (R1e): complete **relative to its `base`**. If `base` finds an `N`-th root of
  `c′·lc` whenever some allowed `c·lc` is an `N`-th power, then `rootFrac` finds one of `c′·u`
  whenever some allowed `c·u` is an `N`-th power. The allowed constants are a predicate `A`;
  `rootFrac`'s answer uses `base`'s constant directly, so `A` needs no closure property;
* **the level step** (R1f): `ofL`/`ofL0` are the identity, so products, powers and rational casts
  transfer by `rfl` (proved below, not placeholders);
* **R1** by induction on the level: level 0 with `base = fun _ => some 1` and `A = fun _ => True`;
  level `k+1` with `base = nthRootC k N` and `A c := ∃ q : ℚ, q ≠ 0 ∧ (q : Lvl k) = c`, where the
  induction hypothesis gives `hbase`.

**P4's stop trigger (lead):** if the proof shows root extraction is incomplete as defined, stop and
report; the definition does not change.
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

section Stages

variable {K : Type} [Field K] [DecidableEq K]

/-- **R1a. `monicRoot` is sound**: its answer is an `N`-th root (it is checked, `r^N = p`). -/
theorem monicRoot_spec {N : ℕ} {p r : Poly K} (h : monicRoot N p = some r) : r ^ N = p := sorry

/-- **R1b. `monicRoot` is complete** in characteristic 0: the `N`-th power of a monic polynomial
gives back that polynomial. (`0 < N` and monicity are needed: `monicRoot 0 _ = none`, and a
non-monic power is refused; both are `#guard`ed below.) -/
theorem monicRoot_complete [CharZero K] (N : ℕ) (hN : 0 < N) (r : Poly K) (hr : r.monic = true) :
    monicRoot N (r ^ N) = some r := sorry

/-- **R1c. The reduced form of a power** is the power of the reduced form. -/
theorem Frac.pow_num_den (z : Frac K) (N : ℕ) :
    (z ^ N).1.num = z.1.num ^ N ∧ (z ^ N).1.den = z.1.den ^ N := sorry

/-- **R1d. The reduced form of a nonzero constant multiple** scales the numerator only. -/
theorem Frac.cst_mul_num_den {c : K} (hc : c ≠ 0) (u : Frac K) :
    (Frac.cst c * u).1.num = C c * u.1.num ∧ (Frac.cst c * u).1.den = u.1.den := sorry

/-- **R1e. `rootFrac` is complete relative to its `base`**, for allowed constants `A`. -/
theorem rootFrac_complete [CharZero K] (N : ℕ) (hN : 0 < N) (base : K → Option K) (A : K → Prop)
    (hbase : ∀ a : K, a ≠ 0 → (∃ y c, A c ∧ c ≠ 0 ∧ y ^ N = c * a) →
      ∃ y, base a = some y ∧ ∃ c, A c ∧ c ≠ 0 ∧ y ^ N = c * a)
    (u : Frac K) (hu : u ≠ 0)
    (h : ∃ (z : Frac K) (c : K), A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u) :
    ∃ z, rootFrac N base u = some z ∧ ∃ c, A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u := sorry

end Stages

/-- **R1f. The level step** (proved: `ofL`, `ofL0` are the identity). -/
theorem ofL_mul' {k : ℕ} (a b : Lvl (k + 1)) : ofL (a * b) = ofL a * ofL b := rfl
theorem ofL_pow' {k : ℕ} (a : Lvl (k + 1)) (N : ℕ) : ofL (a ^ N) = ofL a ^ N := rfl
theorem ofL_ratCast' {k : ℕ} (q : ℚ) : ofL ((q : Lvl (k + 1))) = Frac.cst (q : Lvl k) := rfl
theorem ofL0_mul' (a b : Lvl 0) : ofL0 (a * b) = ofL0 a * ofL0 b := rfl
theorem ofL0_pow' (a : Lvl 0) (N : ℕ) : ofL0 (a ^ N) = ofL0 a ^ N := rfl
theorem ofL0_ratCast' (q : ℚ) : ofL0 ((q : Lvl 0)) = Frac.cst q := rfl

/-- **R1g. Level 0's `base` discharges R1e's `hbase`** (proved). `NthRootComplete` asks for a root
of `c·u` for **some** `c ∈ ℚ*`, so at level 0 (`K = ℚ`) the leading coefficient `a` is absorbed by
the constant: `y = 1`, `c = a⁻¹`. No `N`-th root in `ℚ` is ever extracted, at any level: at level
`k+1` the constants are again arbitrary nonzero rationals, handled by the level-`k` call. -/
theorem base0_hbase (N : ℕ) : ∀ a : ℚ, a ≠ 0 →
    (∃ (y c : ℚ), (fun _ => True) c ∧ c ≠ 0 ∧ y ^ N = c * a) →
    ∃ y, (fun _ => some 1 : ℚ → Option ℚ) a = some y ∧
      ∃ c : ℚ, (fun _ => True) c ∧ c ≠ 0 ∧ y ^ N = c * a := by
  intro a ha _
  exact ⟨1, rfl, a⁻¹, trivial, inv_ne_zero ha, by simp [inv_mul_cancel₀ ha]⟩

/-- **R1. Root extraction is complete** (the signed-off statement), from R1e by induction on the
level, with R1f for the transfer. -/
theorem nthRootC_complete : NthRootComplete := sorry

end Risch.B1

/-! ## Sanity instances (each with a negative control) -/

namespace Risch.B1.P4Sanity

open Risch Risch.Exp Risch.Run Risch.B1 CompPoly.CPolynomial

def x : Lvl 0 := Lvl.x 0
def z : Lvl 0 := (x + 1) / (x + 2)

-- R1b: monic roots found (N = 2, 3, a repeated factor); a non-power refused
#guard monicRoot 2 ((X + C 1) ^ 2 : Poly ℚ) == some (X + C 1)
#guard monicRoot 3 ((X ^ 2 + X + C 1) ^ 3 : Poly ℚ) == some (X ^ 2 + X + C 1)
#guard monicRoot 2 (((X + C 1) ^ 2 * (X - C 3)) ^ 2 : Poly ℚ) == some ((X + C 1) ^ 2 * (X - C 3))
#guard monicRoot 2 (X ^ 2 + C 1 : Poly ℚ) == none
-- R1b's hypotheses are needed: N = 0, and a non-monic power
#guard monicRoot 0 (C 1 : Poly ℚ) == none
#guard monicRoot 2 ((C 2 * X) ^ 2 : Poly ℚ) == none
-- R1c: (z³) = (x+1)³/(x+2)³ in reduced form; negative control: not (x+2)²
#guard (ofL0 (z ^ 3)).1.num == (X + C 1) ^ 3 && (ofL0 (z ^ 3)).1.den == (X + C 2) ^ 3
#guard !((ofL0 (z ^ 3)).1.den == (X + C 2) ^ 2)
-- R1d: 3·z = 3(x+1)/(x+2); negative control: the numerator is not x+1
#guard (Frac.cst (3 : ℚ) * ofL0 z).1.num == C 3 * (X + C 1) &&
  (Frac.cst (3 : ℚ) * ofL0 z).1.den == X + C 2
#guard !((Frac.cst (3 : ℚ) * ofL0 z).1.num == X + C 1)
-- R1e at level 0: 4·z² has a root (up to a constant); z itself (not a square) has none
#guard (rootFrac 2 (fun _ => some 1) (ofL0 (4 * z ^ 2))).isSome
#guard (rootFrac 2 (fun _ => some 1) (ofL0 z)).isNone
-- R1e's u ≠ 0 is needed: rootFrac refuses 0
#guard (rootFrac 2 (fun _ => some 1) (ofL0 0)).isNone
-- R1e's hbase is needed: with a base that finds nothing, rootFrac finds nothing on 4·z²
#guard (rootFrac 2 (fun _ => none) (ofL0 (4 * z ^ 2))).isNone
-- R1b's CharZero is needed: over 𝔽₂, (X+1)² = X²+1 and the top-down step divides by N = 2 = 0
#guard monicRoot 2 ((X + C 1) ^ 2 : Poly (ZMod 2)) == none
-- R1 at level 1, through the recursion (B1Tests has more): a square up to a rational constant
#guard (nthRootC 1 2 (((3 : ℚ) : Lvl 1) * (Lvl.t 0) ^ 2 * (Lvl.up x + 1) ^ 2)).isSome
#guard (nthRootC 1 2 (((2 : ℚ) : Lvl 1) * (Lvl.t 0) ^ 2)).isSome
-- negative control: x·t² is not a rational multiple of a square in ℚ(x)(eˣ) (x is not a square)
#guard (nthRootC 1 2 (Lvl.up x * (Lvl.t 0) ^ 2)).isNone
-- R1g: constants at level 0. Every nonzero rational is `c·1²` for some `c ∈ ℚ*`, so the answer is
-- `some 1`: for a non-square (2), a negative rational with even N (−1), and a perfect power (4)
-- alike; no root in ℚ is extracted. Negative control: 2x is not a rational multiple of a square
#guard nthRootC 0 2 (2 : Lvl 0) == some 1
#guard nthRootC 0 2 (-1 : Lvl 0) == some 1
#guard nthRootC 0 2 (4 : Lvl 0) == some 1
#guard nthRootC 0 3 (4 : Lvl 0) == some 1
#guard (nthRootC 0 2 (-(x + 1) ^ 2)).isSome
#guard (nthRootC 0 2 (2 * x)).isNone

end Risch.B1.P4Sanity
````

## Appendix H: the K1 statements (`~/scratch/k1/Draft.lean`, verbatim)

```lean
import Risch

/-!
# K1 (ADR 0007 open conjecture): the statements, for sign-off (draft; `sorry` = to be proved)

The conjecture: `risch` never answers `unknown`. Route (structural argument, ADR 0007 D3 section;
Bronstein p.255):
1. every question the run leaves undecided has `α` of **ℚ-log form** `Dc + Σ qᵢ·Dhᵢ/hᵢ`
   (`IsQLogForm`), site by site (K1-S*), stage by stage (K1-L*);
2. B1 decides every question with `η = Db` and `α` of ℚ-log form (K1-B3), from
   (K1-B1) `b1Core` decides on root-sum-free certificates, and
   (K1-B2) integration one level down of a ℚ-log-form element gives a root-sum-free certificate;
3. the headline (K1-H) follows: `internalError`/`notYetImplemented` by H3 (`risch_ne_internal`,
   proved), a cited `unknown` by 1–2. Its proof from the components is given (no `sorry` there).

**K1-B2 and K1-B3 are false on the current library** (machine-checked below, `GapCheck`): the
log part's rational-root finder (`Poly.fastRationalRoots`, unverified search) finds no root when
no prime below 2000 is suitable, so a ℚ-log-form `α` with residues `1` and `1 + P`
(`P` = the product of the primes below 2000) gets a certificate with a root sum, and B1 (and the
shipped oracle, so `combFam`) leaves `α = m·1 + Dz/z` undecided in `ℚ(x)(eˣ)`.
-/

namespace Risch.Conj

open Risch Risch.Run Risch.Exp Risch.P11b Risch.B1
open CompPoly (CPolynomial)
open scoped Differential

/-! ## Definitions -/

/-- **K1-D1. ℚ-log form**: `α = Dc + Σ qᵢ·Dhᵢ/hᵢ` with `qᵢ ∈ ℚ`, `hᵢ ≠ 0`. -/
def IsQLogForm {k : Type*} [Field k] [Differential k] (α : k) : Prop :=
  ∃ (c : k) (hs : List (ℚ × k)), (∀ p ∈ hs, p.2 ≠ 0) ∧
    α = c′ + (hs.map fun p => (p.1 : k) * (p.2′ / p.2)).sum

/-- **K1-D2.** A question's `α` is of ℚ-log form in the level of its step. -/
def _root_.Risch.PLDQ.QLog {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsQLogForm q.α

/-! ### Sanity tests for K1-D1 (proved) -/

theorem qlog_deriv {k : Type*} [Field k] [Differential k] (c : k) : IsQLogForm c′ :=
  ⟨c, [], by simp, by simp⟩

theorem qlog_logDeriv {k : Type*} [Field k] [Differential k] (q : ℚ) (h : k) (hh : h ≠ 0) :
    IsQLogForm ((q : k) * (h′ / h)) :=
  ⟨0, [(q, h)], by simpa using hh, by simp⟩

/-- Not vacuous: with the zero derivation only `0` has ℚ-log form. -/
theorem qlog_zero_derivation (a : ℚ) (ha : a ≠ 0) :
    letI : Differential ℚ := ⟨0⟩
    ¬ IsQLogForm a := by
  letI : Differential ℚ := ⟨0⟩
  rintro ⟨c, hs, -, h⟩
  have hz : ∀ y : ℚ, (0 : Derivation ℤ ℚ ℚ) y = 0 := fun _ => rfl
  simp only [hz, zero_div, mul_zero, zero_add, List.map_const', List.sum_replicate,
    smul_zero] at h
  exact ha h

/-- `1/x` in `ℚ(x)` has ℚ-log form (`h = x`). -/
theorem qlog_inv_x :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    IsQLogForm (1 / Lvl.x 0) := by
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨0, [(1, Lvl.x 0)], by simpa using Lvl.x_ne_zero 0, ?_⟩
  sorry -- sanity (to prove): `D x = 1` in `ℚ(x)` (`Tower.base`)

/-- Not trivially true at a real level: `1/(x² − 2)` (residues `±1/(2√2)`) has no ℚ-log form. -/
theorem not_qlog_irrational :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ IsQLogForm (1 / (Lvl.x 0 ^ 2 - 2)) := by
  sorry -- sanity (to prove): residues of a ℚ-log form are rational

/-! ## K1-L: the stage-local statements (one per site; the step each proof needs)

Each says: if the stage's coefficient has ℚ-log form, the `α` it asks about has ℚ-log form one
level down. `T'.snoc (.exp b0)` is the exp step, `n` the level of `α`. -/

section Local

variable {n : ℕ} (T' : Tower n) (b0 : Lvl n)

/-- **K1-L1. specialDenom** (P11a driver `rdeExp`, p.190): its own questions (`q.j = n`) at the
special-denominator site. -/
theorem rdeExp_qlog_specialDenom (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .specialDenom → q.QLog := by
  sorry

/-- **K1-L2. degreeBound** (`rdeExp`, p.200). -/
theorem rdeExp_qlog_degreeBound (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .degreeBound → q.QLog := by
  sorry

/-- **K1-L3. cancel** (`rdeExp`, p.213; covers the `b = 0` branch `cancelExpZeroX`, which asks
no question at level `n` itself: its questions are lifts, `q.j < n`). -/
theorem rdeExp_qlog_cancel (hreg : IsRegularTower (T'.snoc (.exp b0)))
    (orc : ElemOracleFam) (rdeBelow : Lvl n → Lvl n → RdeOutX T')
    (derivBelow : Lvl n → Ans3 (Lvl n) (PLDQ T')) (f g : Lvl (n + 1))
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : rdeExp T' b0 (orc T') rdeBelow derivBelow f g = .undecided qs) :
    ∀ q ∈ qs, q.j = n → q.site = .cancel → q.QLog := by
  sorry

/-- **K1-L4. pSpecialDenom** (P11b `sdStage`, p.221): `ExpND.alphaSD` from `f` through `expND`. -/
theorem alphaSD_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ} (f : Lvl (n + 1))
    (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (α : Lvl n) (hα : F.alphaSD = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α := by
  sorry

/-- **K1-L5. pDegreeBound** (P11b `bdStage`, p.229): `ExpBD.alphaDB` from `f` and the special
denominator's bound `nS` (any integer; P11b passes `n0` or a checked `yes`). Amended
2026-11-09 (lead): `hsd : sdStage orc T' b0 F = some (nS, qs₁)` dropped, with `orc` and `qs₁`,
which only it used. -/
theorem alphaDB_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) {m : ℕ}
    (f : Lvl (n + 1)) (g : Fin m → Lvl (n + 1)) (F : ExpND n m) (hF : expND T' b0 f g = some F)
    (hf : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm f)
    (nS : ℤ) (α : Lvl n) (hα : (expBD T' b0 F nS).alphaDB = some α) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α := by
  sorry

/-- **K1-L6. logDeriv** (P11b `logDeriv3` at an exp level, S8c): `ldAlpha0`. -/
theorem ldAlpha0_qlog (hreg : IsRegularTower (T'.snoc (.exp b0))) (α : Lvl (n + 1))
    (hα : letI : Differential (Lvl (n + 1)) := ⟨(T'.snoc (.exp b0)).D⟩; IsQLogForm α)
    (α₀ : Lvl n) (h : ldAlpha0 T' b0 α = some α₀) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    IsQLogForm α₀ := by
  sorry

end Local

/-- **K1-L7. `paramPrimX0`'s `r₁`** (the argument `logDeriv3` receives from a log level, p.227):
`ppR1` has ℚ-log form when `f` does, over `K(t)` with `Dt = η₀` primitive (`η₀` of ℚ-log form)
and no new constants. -/
theorem ppR1_qlog {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] (η₀ : K)
    (hη : IsQLogForm η₀) {m : ℕ} (f : Frac K) (g : Fin m → Frac K)
    (hreg : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
      ∀ a : Frac K, a′ = 0 → ∃ q : ℚ, a = (q : Frac K))
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩; IsQLogForm f)
    (hb : ppB η₀ f g ≠ 0 ∧ (ppB η₀ f g).natDegree = (ppA f g).natDegree) :
    IsQLogForm (ppR1 η₀ f g) := by
  sorry

/-! ## K1-S: the run-level per-site statements (for any oracle family, on regular towers)

Each cited question at the site has ℚ-log form, whatever `f` is (the `α`s come from the tower's
RDE coefficients, never from `f`). Proof: induction on the tower with the K1-L lemmas and the
invariant "every (parametric) RDE the run solves has a coefficient of ℚ-log form". -/

section Run

variable (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
  (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs)

include hreg h

/-- **K1-S1.** -/
theorem runUW_qlog_specialDenom : ∀ q ∈ qs, q.site = .specialDenom → q.QLog := by sorry
/-- **K1-S2.** -/
theorem runUW_qlog_degreeBound : ∀ q ∈ qs, q.site = .degreeBound → q.QLog := by sorry
/-- **K1-S3.** -/
theorem runUW_qlog_cancel : ∀ q ∈ qs, q.site = .cancel → q.QLog := by sorry
/-- **K1-S4.** -/
theorem runUW_qlog_pSpecialDenom : ∀ q ∈ qs, q.site = .pSpecialDenom → q.QLog := by sorry
/-- **K1-S5.** -/
theorem runUW_qlog_pDegreeBound : ∀ q ∈ qs, q.site = .pDegreeBound → q.QLog := by sorry
/-- **K1-S6.** -/
theorem runUW_qlog_logDeriv : ∀ q ∈ qs, q.site = .logDeriv → q.QLog := by sorry

/-- **K1-S.** All sites (proved from K1-S1..S6: `Site` has exactly these six constructors). -/
theorem runUW_qlog : ∀ q ∈ qs, q.QLog := by
  intro q hq
  cases hs : q.site
  · exact runUW_qlog_specialDenom orc T hreg f qs h q hq hs
  · exact runUW_qlog_degreeBound orc T hreg f qs h q hq hs
  · exact runUW_qlog_cancel orc T hreg f qs h q hq hs
  · exact runUW_qlog_pSpecialDenom orc T hreg f qs h q hq hs
  · exact runUW_qlog_pDegreeBound orc T hreg f qs h q hq hs
  · exact runUW_qlog_logDeriv orc T hreg f qs h q hq hs

end Run

/-! ## K1-B: B1 decides ℚ-log-form questions -/

/-- **K1-B1. `b1Core` decides on root-sum-free certificates** (both "undecided" exits for
root-free data are excluded: `no` when no root is found (D3), and the final check of a found
root always passes, since `z^N = u` and `N·(α − m·η) = Du/u`). -/
theorem b1Core_ne_undecided {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (cη : TowerIntegralCert T η) (hcη : checkTowerIntegral T η cη = true) (hrη : cη.roots = [])
    (iα : IntOut T α)
    (hα : iα = .no ∨ ∃ cα, iα = .int cα ∧ checkTowerIntegral T α cα = true ∧ cα.roots = []) :
    b1Core T η α (.int cη) iα ≠ .undecided := by
  sorry

/-- **K1-B2. Integration one level down of a ℚ-log-form element is decided and root-sum-free**,
given that B1 decides ℚ-log-form questions below level `j`.
**False on the current library** (`GapCheck.b2_fails`: `j = 1`, `α_P`; the base level's B1 has
the complete root search as fallback, so the hypothesis at `i = 0` is not what fails). -/
theorem integrateWith_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T)
    (hIH : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b α' : Lvl i),
      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') → b1At i T' (T'.D b) α' ≠ .undecided)
    (α : Lvl j) (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    ∃ c, integrateWith (b1Below j) T α = .int c ∧ c.roots = [] := by
  sorry

/-- **K1-B3. B1 decides every question with `η = Db` and `α` of ℚ-log form** (strong induction
on `j` from K1-B1, K1-B2 and K1-S with `orc = b1Below j`).
**False on the current library** (`GapCheck.b3_fails`: `b1At 1 T1 (D x) α_P = undecided`). -/
theorem b1At_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)
    (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    b1At j T (T.D b) α ≠ .undecided := by
  sorry

/-- Helper: a prefix of a regular tower is regular (by `IsRegularTower.of_snoc`). -/
theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (j : ℕ)
    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) := by
  sorry

/-! ## K1-H: the headline -/

/-- **K1-H. `risch` never answers `unknown`**, on every tower. `internalError` and
`notYetImplemented` (every failed-certificate, empty-citation, failed-tower-check and run-failure
path of `rischW`/`rischB`) are excluded by H3 (`risch_ne_internal`, proved); a cited `unknown`
by the bridge, H-B9 and K1-S/K1-B3. -/
theorem risch_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := by
  intro h
  cases r with
  | internalError => exact (risch_ne_internal T f).2 h
  | notYetImplemented => exact (risch_ne_internal T f).1 h
  | parametricLogDeriv qs hne =>
    obtain ⟨hreg, hrun⟩ := Exp.risch_unknown_runUW h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    have hb := (Exp.risch_cited_undecided T f qs hne h q hq).2
    exact b1At_qlog _ (isRegularTower_prefix T hreg q.j (by have := q.hj; omega)) q.b q.α
      (runUW_qlog combFam T hreg f qs hrun q hq) hb

end Risch.Conj

/-! ## The counterexample to K1-B2/K1-B3 on the current library (machine-checked) -/

namespace Risch.Conj.GapCheck

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1 CompPoly.CPolynomial

/-- The product of the primes below 2000 (842 digits). -/
def P : ℤ := ((List.range 2000).filter Nat.Prime).foldl (fun a p => a * (p : ℤ)) 1
def T1 : Tower 1 := Tower.base.snoc (.exp (Lvl.x 0))
def t : Lvl 1 := Lvl.t 0
/-- `α_g = D(t − 1)/(t − 1) + (1 + g)·D(t − 2)/(t − 2)` (`Dt = t`): ℚ-log form, and
`α_g = 0·1 + Dz/z` with `z = (t − 1)(t − 2)^(1 + g)`, so the true answer is `yes 0`. -/
def α (g : ℤ) : Lvl 1 := t / (t - 1) + ((1 + g : ℤ) : Lvl 1) * t / (t - 2)

def ans {j : ℕ} : ExpLogDerivAns (Lvl j) → String
  | .yes m _ => s!"yes {m}" | .no => "no" | .undecided => "undecided"
def roots {j : ℕ} {T : Tower j} {f : Lvl j} : IntOut T f → Option ℕ
  | .int c => some c.roots.length | _ => none

-- the finder: both roots for a gap of 6 (control), none for the gap `P`
#guard Poly.fastRationalRoots ((X - C 1) * (X - C 7)) == [1, 7]
#guard Poly.fastRationalRoots ((X - C 1) * (X - C ((1 + P : ℤ) : ℚ))) == []
-- control: residues 1 and 7: root-free certificate, B1 decides (`yes 0`)
#guard roots (integrateWith (b1Below 1) T1 (α 6)) == some 0
#guard ans (b1At 1 T1 1 (α 6)) == "yes 0"
-- K1-B2 fails: a root sum; K1-B3 fails: B1 undecided (`1 = D x`); the shipped oracle too, so
-- the combined family leaves this ℚ-log-form question undecided
#guard roots (integrateWith (b1Below 1) T1 (α P)) == some 1
#guard ans (b1At 1 T1 1 (α P)) == "undecided"
#guard ans (combFam T1 1 (α P)) == "undecided"

end Risch.Conj.GapCheck
```

## Appendix I: K1-B and K1-H restated on option 2 (`~/scratch/k1b/Draft.lean`, verbatim)

K1-B1's `hreg` was later dropped (signed off 2026-11-10; "The unused hypotheses dropped").

```lean
import Risch

/-!
# K1-B and K1-H restated on option 2 (ADR 0007 open conjecture; for sign-off; `sorry` = to prove)

Restated on the library at `origin/main` 8eacc14, where `fastRationalRoots` is complete
(option 2, merged as 2326a1a: `mem_fastRationalRoots_of_eval_eq_zero`, O2-C) and K1's
provenance part is proved (`Risch/QLog/*`: L1–L7, S1–S6, `runUW_qlog`, the descent lemmas).

Changes from Appendix H (`~/scratch/k1/Draft.lean`):
* **K1-B0 (new):** the bridge from O2-C to "no root sum": a squarefree part whose roots are all
  rational leaves a constant `restQ`. Every log part (`logPartX/B/F/T`) emits a root sum exactly
  when `restQ` of its `Rq` is non-constant.
* **K1-B2 (generalized):** over any correct oracle family that decides the ℚ-log-form questions
  below level `j`, instead of `b1Below j` with a hypothesis about `b1At`. Reason: the run's own
  recursion (`down`) calls `runUW orc` on prefixes with the *same* `orc`, so B2's induction needs
  this form anyway; `b1Below j` is the instance B3 uses.
* **K1-B1, K1-B3, the helper and K1-H:** Appendix H's texts, unchanged. K1-B3's proof from
  B1, B2 and K1-D1's sanity lemma is now given (no `sorry` there), as K1-H's already was.
-/

namespace Risch.Conj

open Risch Risch.Run Risch.Exp Risch.P11b Risch.B1 Risch.QLog
open CompPoly (CPolynomial)
open scoped Differential

/-! ## K1-B0: the bridge from option 2's completeness -/

/-- **K1-B0. A squarefree part with only rational roots leaves no rest.** If every root of `R`
over `ℚ̄` is rational, then `restQ (sqfreeQ R)` is constant, so the log parts emit no root sum.
Uses O2-C (`mem_fastRationalRoots_of_eval_eq_zero`: every rational root is found) with
`nodup_fastRationalRoots` and `mem_fastRationalRoots`. False for the old body
(`GapCheck`: `R = (z − 1)(z − 1 − P)`). -/
theorem restQ_sqfreeQ_of_rational_roots (R : Poly ℚ) (hR : CPolynomial.toPoly R ≠ 0)
    (hrat : ∀ c ∈ ((CPolynomial.toPoly R).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots,
      ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = c) :
    (restQ (sqfreeQ R)).natDegree = 0 := by
  sorry

/-! ## K1-B: B1 decides ℚ-log-form questions -/

/-- **K1-B1. `b1Core` decides on root-sum-free certificates** (both "undecided" exits for
root-free data are excluded: `no` when no root is found (D3), and the final check of a found
root always passes, since `z^N = u` and `N·(α − m·η) = Du/u`). -/
theorem b1Core_ne_undecided {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (cη : TowerIntegralCert T η) (hcη : checkTowerIntegral T η cη = true) (hrη : cη.roots = [])
    (iα : IntOut T α)
    (hα : iα = .no ∨ ∃ cα, iα = .int cα ∧ checkTowerIntegral T α cα = true ∧ cα.roots = []) :
    b1Core T η α (.int cη) iα ≠ .undecided := by
  sorry

/-- **K1-B2. Integration of a ℚ-log-form element is decided and root-sum-free**, for any correct
oracle family that decides every ℚ-log-form question (`η = Db`) below level `j`.
Uses O2-C through K1-B0 (each log part's residues are rational, so it emits no root sum), and
K1's provenance part: `runUW_qlog` (the run's own questions have ℚ-log form, so `hdec` decides
them and `runUW_cited` excludes `undecided`), and the descent lemmas (`ev0_qlog`,
`qlog_log_descent`: what the run passes `down` is again of ℚ-log form, one level down). -/
theorem integrateWith_qlog (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {j : ℕ}
    (T : Tower j) (hreg : IsRegularTower T)
    (hdec : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b α' : Lvl i),
      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') → orc T' (T'.D b) α' ≠ .undecided)
    (α : Lvl j) (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    ∃ c, integrateWith orc T α = .int c ∧ c.roots = [] := by
  sorry

/-- `b1Below j` is correct (as in `b1Fam_correct`'s proof). -/
theorem b1Below_correct (j : ℕ) : OracleCorrectAll (b1Below j) := by
  intro i T' hreg' η' α' hη'
  dsimp only
  by_cases hij : i < j
  · rw [show b1Below j T' η' α' = b1At i T' η' α' from if_pos hij]
    exact b1Fam_correct T' hreg' η' α' hη'
  · rw [show b1Below j T' η' α' = .undecided from if_neg hij]
    trivial

/-- **K1-B3. B1 decides every question with `η = Db` and `α` of ℚ-log form** (strong induction
on `j`, from K1-B1 and K1-B2 with `orc = b1Below j`). -/
theorem b1At_qlog {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (b α : Lvl j)
    (hα : letI : Differential (Lvl j) := ⟨T.D⟩; IsQLogForm α) :
    b1At j T (T.D b) α ≠ .undecided := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hdec : ∀ i < j, ∀ (T' : Tower i), IsRegularTower T' → ∀ (b' α' : Lvl i),
      (letI : Differential (Lvl i) := ⟨T'.D⟩; IsQLogForm α') →
        b1Below j T' (T'.D b') α' ≠ .undecided := by
    intro i hi T' hreg' b' α' hα'
    rw [show b1Below j T' (T'.D b') α' = b1At i T' (T'.D b') α' from if_pos hi]
    exact IH i hi T' hreg' b' α' hα'
  rw [b1At_eq]
  split_ifs with h0
  · exact fun h => by cases h
  obtain ⟨cη, hiη, hrη⟩ := integrateWith_qlog (b1Below j) (b1Below_correct j) T hreg hdec
    (T.D b) (by letI : Differential (Lvl j) := ⟨T.D⟩; exact qlog_deriv b)
  obtain ⟨cα, hiα, hrα⟩ := integrateWith_qlog (b1Below j) (b1Below_correct j) T hreg hdec α hα
  rw [hiη, hiα]
  exact b1Core_ne_undecided T hreg (T.D b) α cη (integrateWith_int hiη) hrη (.int cα)
    (Or.inr ⟨cα, rfl, integrateWith_int hiα, hrα⟩)

/-- Helper: a prefix of a regular tower is regular (by `IsRegularTower.of_snoc`). -/
theorem isRegularTower_prefix {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (j : ℕ)
    (hj : j ≤ n) : IsRegularTower (T.prefix j hj) := by
  sorry

/-! ## K1-H: the headline -/

/-- **K1-H. `risch` never answers `unknown`**, on every tower. `internalError` and
`notYetImplemented` (every failed-certificate, empty-citation, failed-tower-check and run-failure
path of `rischW`/`rischB`) are excluded by H3 (`risch_ne_internal`, proved); a cited `unknown`
by the bridge, H-B9 and K1-S/K1-B3. -/
theorem risch_ne_unknown {n : ℕ} (T : Tower n) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := by
  intro h
  cases r with
  | internalError => exact (risch_ne_internal T f).2 h
  | notYetImplemented => exact (risch_ne_internal T f).1 h
  | parametricLogDeriv qs hne =>
    obtain ⟨hreg, hrun⟩ := Exp.risch_unknown_runUW h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
    have hb := (Exp.risch_cited_undecided T f qs hne h q hq).2
    exact b1At_qlog _ (isRegularTower_prefix T hreg q.j (by have := q.hj; omega)) q.b q.α
      (runUW_qlog combFam T hreg f qs hrun q hq) hb

end Risch.Conj

/-! ## Checks: the gap closed by option 2 (machine-checked; Appendix H's `GapCheck`, flipped) -/

namespace Risch.Conj.GapCheck

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1 CompPoly.CPolynomial

def P : ℤ := ((List.range 2000).filter Nat.Prime).foldl (fun a p => a * (p : ℤ)) 1
def T1 : Tower 1 := Tower.base.snoc (.exp (Lvl.x 0))
def t : Lvl 1 := Lvl.t 0
def α (g : ℤ) : Lvl 1 := t / (t - 1) + ((1 + g : ℤ) : Lvl 1) * t / (t - 2)

def ans {j : ℕ} : ExpLogDerivAns (Lvl j) → String
  | .yes m _ => s!"yes {m}" | .no => "no" | .undecided => "undecided"
def roots {j : ℕ} {T : Tower j} {f : Lvl j} : IntOut T f → Option ℕ
  | .int c => some c.roots.length | _ => none

-- K1-B0's instance: both residues found, `restQ` constant
#guard Poly.fastRationalRoots ((X - C 1) * (X - C ((1 + P : ℤ) : ℚ))) == [1, ((1 + P : ℤ) : ℚ)]
#guard (Run.restQ (Run.sqfreeQ ((X - C 1) * (X - C ((1 + P : ℤ) : ℚ))))).natDegree == 0
-- K1-B0 needs its hypothesis: an irrational residue pair leaves a non-constant rest
#guard (Run.restQ (Run.sqfreeQ (X ^ 2 - C 2 : Poly ℚ))).natDegree == 2
-- K1-B2's instance (`j = 1`, `α_P`): the certificate is root-free now (it had a root sum before
-- option 2). K1-B3's instance `b1At 1 T1 1 (α P)` is `yes 0` by K1-B3, but not evaluable: B1
-- builds `u = (t − 1)·(t − 2)^(1 + P)` (`logProd`), and the evaluation overflows the stack
-- (`~/scratch/k1b/G5.lean`, `G6.lean`). The same question with residues 1 and 7 instead:
#guard roots (integrateWith (b1Below 1) T1 (α P)) == some 0
#guard ans (b1At 1 T1 1 (α 6)) == "yes 0"
#guard ans (combFam T1 1 (α 6)) == "yes 0"
-- control: K1-B3 needs ℚ-log form: `1/(x² + 1)` (residues ±i/2) stays undecided
#guard ans (b1At 0 Tower.base 1 (1 / (Lvl.x 0 ^ 2 + 1))) == "undecided"
-- control: K1-B2 needs ℚ-log form: `1/(x² − 2)` (residues ±1/(2√2)) still gets a root sum
#guard roots (integrateWith (b1Below 0) Tower.base (1 / (Lvl.x 0 ^ 2 - 2))) == some 1

end Risch.Conj.GapCheck
```

## Appendix J: K1-B2's stage statements, their controls, and the ToRat check (`~/scratch/k1b/`, verbatim)

B2-R3's `hnc`, B2-D's `hs` and `qlog_ippNextX`'s `[ToRat K] [FastResultant K]` were later dropped
(signed off 2026-11-10; "The unused hypotheses dropped").

### The stage statements (`~/scratch/k1b/B2Stages.lean`)

```lean
import Risch

/-!
# K1-B2's stage statements (ADR 0007; for sign-off; `sorry` = to prove)

K1-B2 (`integrateWith_qlog`, signed off 2026-11-10): for a correct oracle family deciding the
ℚ-log-form questions below level `j`, integrating a ℚ-log-form `α` at level `j` answers `int`
with a certificate without root sums. Its proof (plan, ADR 0007) is by induction along `runUW`'s
recursion; at each level the run does `logStage` (log levels, and the base with `K = ℚ`) or
`expLogStage` (exp levels), then IPP (log) or the coefficient RDEs (exp), then `down` on one
element of the level below. These are the statements that proof cites.

* **B2-R1, B2-R2 (the residue lemma)**, on Mathlib's `k[X]`/`RatFunc k`: a ℚ-log form has a
  rational residue at every normal place (R1, the ℚ-refinement of `exists_const_residue`), so the
  monic Rothstein–Trager resultant splits into rational linear factors (R2, the ℚ-analogue of
  `monicConstCoeffs_of_roots`).
* **B2-R3 (the residue lemma at the run's stages)**: with R1–R2, K1-B0 (O2-C) and the existing
  bridges (`residueInputsX_spec`, `toPoly_rtResultantM`, `rtResultantF_eq`, `readMonic_spec`),
  `logStage`/`expLogStage` on a ℚ-log-form `f` emit no root sum.
* **B2-C (the closure lemma)**: what the stages leave (the polynomial `p`, the Laurent part) and
  each IPP step keep ℚ-log form.
* **B2-D (descent at an exp level)**: the `t⁰` coefficient of a ℚ-log-form Laurent polynomial is
  of ℚ-log form one level down (what `stepExpR` passes `down`). The log level's descent is
  `qlog_log_descent` (K3, proved).
-/

namespace Risch.Conj.B2

open Risch Risch.Run Risch.Exp Risch.QLog Polynomial
open scoped Differential
open IsDedekindDomain WithZero

/-! ## B2-R1, B2-R2: the residue lemma -/

section Residue

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- **B2-R1. A rational residue from a ℚ-log form** (the ℚ-refinement of `exists_const_residue`,
Bronstein Lemmas 5.6.1–5.6.2, pp.147–148): if `p₀ + a/d + h` has ℚ-log form, `p` is normal
irreducible dividing the squarefree `d`, and `h` has no pole at `p`, then `p ∣ a − q·Dd` for a
**rational** `q` (`q = Σ qᵢ·ν_p(hᵢ)`). -/
theorem exists_rat_residue [CharZero k] {p : k[X]} (hp : Irreducible p) (η a d p₀ : k[X])
    (h : RatFunc k)
    (hf : letI : Differential (RatFunc k) := ⟨Δ η⟩; IsQLogForm (ι p₀ + ι a / ι d + h))
    (hn : ¬ p ∣ (𝒟 η) p) (hpd : p ∣ d) (hsq : Squarefree d) (hh : valuationAt hp h ≤ 1) :
    ∃ q : ℚ, p ∣ a - C (q : k) * (𝒟 η) d := by
  sorry

/-- **B2-R2. Rational residues make the monic resultant split over `ℚ`** (the ℚ-analogue of
`monicConstCoeffs_of_roots`): if every root `β` of the normal `d` (in a splitting field `K'`) has
`a(β) = q·(Dd)(β)` with `q ∈ ℚ`, then `r/lc r = ∏ (z − qᵢ)` with `qᵢ ∈ ℚ`. -/
theorem monoRTResultant_monic_rat [CharZero k] {K' : Type*} [Field K'] [Algebra k K']
    {η a d : k[X]} (hd : IsNormalPoly η d) (hs : (d.map (algebraMap k K')).Splits)
    (hc : ∀ β ∈ (d.map (algebraMap k K')).roots, ∃ q : ℚ,
      aeval β a = (q : K') * aeval β ((𝒟 η) d)) :
    ∃ rs : List ℚ, C (monoRTResultant η a d).leadingCoeff⁻¹ * monoRTResultant η a d =
      (rs.map fun q : ℚ => (X - C ((q : ℚ) : k) : k[X])).prod := by
  sorry

end Residue

/-! ## B2-R3, B2-C: the run's stages on a ℚ-log-form element -/

section Stages

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K] [ToRat K]
  [FastResultant K]

/-- **B2-R3 (log).** `logStage` on a ℚ-log-form `f` emits no root sum (`Dt = η₀`, no new
constants in the model: the run's log steps, by `hnc_of_regular`, and the base `ℚ(x)`). -/
theorem logStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K)
    (hnc : ModelNoNewConstants (CompPoly.CPolynomial.toPoly (CompPoly.CPolynomial.C η₀)))
    (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs roots p) : roots = [] := by
  sorry

/-- **B2-R3 (exp).** `expLogStage` on a ℚ-log-form `f` emits no root sum (`Dt = η₀·t`). -/
theorem expLogStage_ok_roots_nil (hL : OracleSpec.ToRatLawful K) (η₀ : K)
    (hnc : ModelNoNewConstants (CompPoly.CPolynomial.toPoly
      (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)))
    (f : Frac K)
    (hf : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {roots : List (RootSumG (Frac K))} {s : Finset ℤ}
    {a : ℤ → K} (h : expLogStage η₀ (fun R => [R]) f = .ok v₀ logs roots s a) : roots = [] := by
  sorry

/-- **B2-C (log).** Without root sums, what `logStage` leaves of a ℚ-log-form `f` (the
polynomial `p` that IPP receives) has ℚ-log form. -/
theorem logStage_ok_qlog (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {p : Poly K}
    (h : logStage η₀ f = .ok v₀ logs [] p) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    IsQLogForm (Frac.mk (RatFn.ofPoly p)) := by
  sorry

/-- **B2-C (exp).** Without root sums, the Laurent part `Σ aᵢ·tⁱ` that `expLogStage` leaves of a
ℚ-log-form `f` has ℚ-log form. -/
theorem expLogStage_ok_qlog (η₀ : K) (f : Frac K)
    (hf : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm f)
    {v₀ : Frac K} {logs : List (ℚ × Frac K)} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ (fun R => [R]) f = .ok v₀ logs [] s a) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i) := by
  sorry

/-- **B2-C (IPP step).** An IPP step (`p − D q₀`, `ippNextX`) keeps ℚ-log form, for any `b, c`
(the step subtracts a derivative; `ippLoop` and `ippLoop3` take only such steps). -/
theorem qlog_ippNextX (η₀ : K) (p : Poly K) (b c : K)
    (hp : letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
      IsQLogForm (Frac.mk (RatFn.ofPoly p))) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CompPoly.CPolynomial.C η₀)⟩
    IsQLogForm (Frac.mk (RatFn.ofPoly (ippNextX η₀ p b c))) := by
  sorry

end Stages

/-! ## B2-D: descent at an exp level -/

/-- **B2-D.** At an exp level (`Dt = η₀·t`, `η₀` of ℚ-log form: the run's `η₀ = D b₀`), the `t⁰`
coefficient of a ℚ-log-form Laurent polynomial has ℚ-log form in `K` (what `stepExpR` and P11a's
exp step pass `down`). The `t⁰` coefficient of `Dc` is `D c₀`; that of `Dh/h` is
`m·η₀ + Dλ/λ + Σ eⱼ·deg pⱼ·η₀` for `h = λ·tᵐ·∏ pⱼ^eⱼ`. -/
theorem qlog_laurent_coeff0 {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (η₀ : K) (hη : IsQLogForm η₀) (s : Finset ℤ) (a : ℤ → K) (hs : (0 : ℤ) ∉ s)
    (h : letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
      IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i)) :
    IsQLogForm (a 0) := by
  sorry

end Risch.Conj.B2
```

### The controls (`~/scratch/k1b/B2Controls.lean`)

```lean
import Risch
/-! Controls for K1-B2's stage statements (`~/scratch/k1b/B2Stages.lean`; checklist items 2–3). -/
namespace Risch.Conj.B2Controls
open Risch Risch.Run Risch.Exp Risch.QLog CompPoly.CPolynomial
open scoped Differential

/-- **B2-D needs `hη`** (machine-checked): over `ℚ(x)` with `η₀ = 1/(x² − 2)` (not of ℚ-log
form), the Laurent polynomial `η₀ = Dt/t` has ℚ-log form in `ℚ(x)(t)`, but its `t⁰`
coefficient `η₀` has not (`not_qlog_irrational`). -/
theorem laurent_coeff0_needs_hη :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    ¬ ∀ (η₀ : Lvl 0) (s : Finset ℤ) (a : ℤ → Lvl 0), (0 : ℤ) ∉ s →
      (letI : Differential (Frac (Lvl 0)) := ⟨Frac.derivation (C η₀ * X)⟩;
        IsQLogForm (∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i)) → IsQLogForm (a 0) := by
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  intro H
  set η₀ : Lvl 0 := 1 / (Lvl.x 0 ^ 2 - 2)
  apply not_qlog_irrational
  refine H η₀ ∅ (fun _ => η₀) (by simp) ?_
  letI : Differential (Frac (Lvl 0)) := ⟨Frac.derivation (C η₀ * X)⟩
  refine ⟨0, [(1, Frac.X)], by simpa using Frac.X_ne_zero, ?_⟩
  show _ = Frac.derivation (C η₀ * X) 0 + _
  simp only [insert_empty_eq, Finset.sum_singleton, zpow_zero, mul_one, map_zero, zero_add,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Rat.cast_one, one_mul]
  rw [Frac.derivation_X_of_C_mul_X, mul_div_assoc, div_self Frac.X_ne_zero, mul_one]

/-! Honest-input and hypothesis controls on the run's base level (`baseRun`: `logStage` with
`K = ℚ`, `Dx = 1`). -/
def P : ℤ := ((List.range 2000).filter Nat.Prime).foldl (fun a p => a * (p : ℤ)) 1
def nRoots (f : Frac ℚ) : Option ℕ :=
  match baseRun f with
  | .int _ _ roots => some roots.length
  | _ => none
def x : Frac ℚ := Frac.X
-- B2-R3's instance: residues 1 and 1 + P (ℚ-log form): no root sum (option 2)
#guard nRoots (1 / (x - 1) + ((1 + P : ℤ) : Frac ℚ) / (x - 2)) == some 0
-- B2-R3 needs ℚ-log form: `1/(x² − 2)` (residues ±1/(2√2)): one root sum
#guard nRoots (1 / (x ^ 2 - 2)) == some 1
-- degenerate inputs: `0`, a derivative, a polynomial
#guard nRoots 0 == some 0
#guard nRoots (-1 / x ^ 2) == some 0
#guard nRoots (x ^ 3 + 1) == some 0

end Risch.Conj.B2Controls
```

### The ToRat check (B2's open risk) (`~/scratch/k1b/ToRatCheck.lean`)

```lean
import Risch
/-! The B2 open risk: `ToRat.toRat?` reads every rational constant, at every level the log parts
use (`K = ℚ` at the base, `K = Lvl n` above). -/
open Risch Risch.Run

-- K = Lvl n, every n: a constant equal to a rational is read as it
example (n : ℕ) (x : Lvl n) (q : ℚ) (h : x = (q : Lvl n)) : ToRat.toRat? x = some q := by
  subst h; exact lvlToRat_ratCast n q
-- K = ℚ (the base's log part)
example (x : ℚ) : ToRat.toRat? x = some x := rfl
-- readMonic (logPartB/F/T, OracleCore) succeeds whenever the monic coefficients are rational
example (n : ℕ) (R : Poly (Lvl n)) (hR : ∀ i, ∃ q : ℚ, R.coeff i / R.leadingCoeff = (q : Lvl n)) :
    (readMonic R).isSome := by
  unfold readMonic
  simp only
  rw [if_neg]
  · rfl
  · rw [Bool.not_eq_true, List.any_eq_false]
    intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨q, hq⟩ := hR i
    rw [hq]
    show (lvlToRat n (q : Lvl n)).isNone ≠ true
    rw [lvlToRat_ratCast]; simp
-- the instances the log parts elaborate to are `lvlToRat` (no second instance path)
example (n : ℕ) : (inferInstance : ToRat (Lvl n)).toRat? = lvlToRat n := rfl
example (n : ℕ) : (inferInstance : ToRat (Lvl (n + 1))).toRat? =
    (inferInstance : ToRat (Frac (Lvl n))).toRat? := rfl
-- negative control (rule 9): an irrational-looking constant is NOT read — `x` at level 0
#guard (ToRat.toRat? (Lvl.x 0 : Lvl 0)).isNone
#guard ToRat.toRat? ((3/7 : ℚ) : Lvl 2) == some (3/7)
```
