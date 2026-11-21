# ADR 0006: the structure theorems (Bronstein Ch. 9): the tower check, then the `unknown` gap

**Date:** 2026-11-05
**Status:** **Part A done (2026-11-06, branch `structure-descent`): every signed-off definition
and statement is proved, the switch is made (`risch` is `rischV`, with D4 and H7 as amended at the
switch), and the gating review found nothing High or Medium ("Review").** **Landed on `main`**
(merge `bc84cd1`, 2026-11-07, through the local-CI gate, CLAUDE.md rule 12; record
`notes/ci-runs/bc84cd1c831170d6bc08b0d10b64dc3ffc517d84.md`), followed by I-1 ("After Part A
lands", item 4). Not tagged: GitHub CI is dispatched by the lead before a release tag. Part A's
definitions and statements were signed off on v4, the stage statements (Appendix C) on v5, and the
9.3.1 timebox with amendments (lead, 2026-11-06; "Sign-off", "The 9.3.1 timebox"). **Part B: B1
decided (lead, 2026-11-07), with a condition; definitions and statements in ADR 0007, signed off 2026-11-07** (draft v3, on branch `partB-adr`; the spike: `notes/research/partB-spike.md` on branch `partB-spike`).
History: v1 and v3
were reviewed ("Review"); v2 and v4 have those reviews' resolutions. The Lean drafts
(`~/scratch/adr6/Draft.lean`, `Draft_v4.lean`; their statements end in `sorry`) are reproduced in
Appendices A and C; the proved versions are in `Risch/Structure/`. Inputs:
- the scoping note `notes/research/structure-theorems-scope.md`, and the raw research-agent report
  it was edited from (`notes/research/structure-theorems-scope-raw.md`, unreviewed);
- the reviewed descent sketch (`notes/reviews/2026-11-05-structure-descent.md`).

Reviews: of v1 (sub-agent) and of v3 (top-level session); see "Review".

## Changes in v4 (lead, 2026-11-06, after the v3 review)

Review: `notes/reviews/2026-11-06-adr0006-v3.md` (verbatim, with resolutions).
- **M-1:** C1/C2's hypothesis is discharged by **`decide +kernel`**, measured to work on 1- and
  2-level towers (2–21 s, up to 7.1 GB) and to fail at 3 levels; plain `decide` never works. Two
  follow-ups, **neither part of Part A**: (1) a kernel-cheap certificate for `regular`, e.g. the
  infeasibility (inconsistency vector) of the span system; (2) whitelisting `native_decide`, which
  needs its own decision under rule 3.
- **L-1:** the reason for keeping `hreg` in `risch_correct`/`_logTower` is corrected (A3, Q2): over
  `ℚ̄` an irregular tower has no realization; over `ℂ` it can. On irregular towers H1 adds nothing
  beyond H2.
- **L-2:** the risk section is rewritten ("Estimates", "Risks"). The one-step transfer is
  prototyped (the reviewer's `proto/Transfer.lean`, kept with attribution: Appendix B). The open
  risks are the tracked T7/T8, the θ bookkeeping across levels, and the exp step.
- **L-3:** the p.285 description (Part B) is fixed. The descent review's Ch. 5 offset (+9) has an
  erratum in that review note. `Valuation.lean`'s citation (Cor. 4.4.2, p.122) is fixed on `main`
  in its own commit (`5fb3ac3`).
- **Info:** `hu` dropped from S1 and S2 (I-1). The guard count is 83 throughout (I-2). The D2 row is
  fixed (I-3).

## Changes in v3 (lead, 2026-11-06)

From the comparison of the scoping note with the raw research-agent report (items numbered as in
that comparison), and from the lead's review of the draft:
1. **Transfer claim marked unverified** (A1, "Estimates"): that the oracle proofs already exercise
   the model-to-`Lvl` transfer rests on files the research agent read by declaration name only.
   Left for the reviewer; not checked here.
2. **S6 supersedes ADR 0005's signed-off `checkTower_eq_none_iff`**: new section A5, a sign-off
   item. The old statement is kept, verbatim up to `toOption`, as S6b, proved from S6 and S7.
3. **Estimates**: the raw report's uncertainty ratings and the P10 yardstick restored; both
   component-3 estimates shown with their sources.
4. **Part B**: comparison items 4, 5, 6, 7 and 10 added ("What the raw report adds").
5. **Controls**: every relation control checks its exact witness, `D a = 0` and `a ∉ ℚ`; the last
   negative control now tests what its comment says; rule 9b forgeries of the span result.
   For the forgeries, D3's step logic is split out as `stepFrom` (a definition change).
6. **S0e** `expWitness_not_rat`: `stepCheck`'s exp-branch `not_rat` obligation, named.
7. **C1, C2**: `risch_correct` and `risch_correct_logTower` with `checkTower T = .regular`.
8. **`hz` dropped from S0c and S0d.** Both statements are true at `z = 0`, so their proofs do not
   need it (they will case-split). Evidence: at `z = 0` the witness is `0` and so is `tᴺ/0`
   (`#guard`ed at levels 0 and 1). The proofs are not written; a proof that turns out to need
   `hz` would restore it, with a note here. S0e keeps `hz`: at `z = 0` the witness is `0 ∈ ℚ`.
**Deciders:** project lead

## Context

v1 (ADR 0005; the Phase 3 release, tag `v1.0` at merge `2887824`, CI run 42149563326 green)
proves `risch` correct on **regular** towers and assumes regularity. On
an irregular tower it can answer wrongly. Example: on `ℚ(x)(log x)(log x²)`, where
`κ = t₂ − 2t₁` is a new constant, it answers `notElementary` for `κ/(x+1)`, whose integral
`κ·log(x+1)` is elementary (`Test/IrregularTower.lean`).

The structure theorems (Bronstein Ch. 9: Thm 9.3.1, p.283; Cor. 9.3.1, p.284) are the next
milestone, before v2 (lead, 2026-11-05), for three reasons:
- **(a)** they give the regularity check. With it, `risch` answers `invalidTower` instead of
  assuming regularity, the hypothesis leaves the headlines, and the wrong-answer case goes away;
- **(b)** they may close the exp-tower `unknown` gap through the p.255 route;
- **(c)** Bronstein 1990's algebraic algorithm assumes this outside test: "testing whether a given
  logarithm or exponential … is a monomial" (p.171;
  `notes/research/algebraic-case-bronstein-1990.md`).

This ADR has two parts, decided separately:
- **Part A, the tower check.** It is for sign-off now.
- **Part B, the `unknown` gap.** It is a separate decision, made after a one-site spike.

## Scope

- **In (Part A):**
  - Thm 9.3.1 in radical form on regular towers of log/exp steps over `ℚ(x)`, with constants
    `ℚ`, proved by tower descent (the reviewed sketch);
  - Cor. 9.3.1 (i)/(ii) on towers;
  - an executable `checkTower` with its specs;
  - `risch` returning `invalidTower`, and every v1 headline without `IsRegularTower`.
- **Out:**
  - constants larger than `ℚ` (descent review I-2);
  - algebraic or primitive (`li`, `erf`) steps, and Thm 9.4.1;
  - Bronstein's general route (Rosenlicht 1976 via Kähler differentials, traces and residues;
    scoping note §3, component 9);
  - Lemma 9.3.1, which this route does not need (descent review I-3).
- **Part B, decided later:** how to answer the cited `unknown` questions. See "Part B".

## Decisions proposed (Part A)

**A1. Thm 9.3.1 by tower descent, constants ℚ.** This is Rosenlicht's Liouville descent (1972,
pp.969–970) with `a = 0`, keeping track of `v`, by induction on the top step. The reviewed sketch
(scoping note §3) runs:
- **no normal poles of `v`** (Thm 4.4.2(i), p.120);
- **no normal factors of `u`** (Cor. 4.4.2(ii), p.122);
- **log step:** `v = c·t + v₀`, with `c ∈ ℚ` by regularity below;
- **exp step:** `v ∈ k`, then `v′ = v − (e/N)·b`;
- **base `ℚ(x)`:** the generic primitive lemmas with `hnc_base`.

The route refactors T7/T8 (`exists_liouville_form_log`, `_exp`) into tracked lemmas. **No source
has this proof** (descent review I-4). It is the agent's sketch, reviewed, and not yet run in
Lean.

**The transfer claim, checked by the v3 review (item 7, L-2).** The scoping note (§3) said the cost
is mainly the model-to-`Lvl` transfer, "which the oracle proofs already exercise"; v3 marked this
unverified, because the research agent read those files by declaration name only. The v3 review
found it **partly true**:
- **exercised:** the one-step map `Lvl (k+1)` → `RatFunc (Lvl k)` and back (`Frac.toRF`,
  `toRF_derivation`, `toRF_injective`), `hnc_of_regular`, the `u`-side polynomial lemmas, and S1's
  induction shape (`expLogDerivCore_no`);
- **not exercised:** the `v`-side lemmas on `Lvl` (`valuation_le_one_of_eq` with
  `not_dvd_implicitDeriv_of_*`, `eq_C_mul_X_add_C_of_implicitDeriv_eq_C`,
  `mem_range_of_deriv_mem_range_of_hyperexp`, used only on models), tracked T7/T8 (they do not
  exist: T7/T8 forget `v`), and the θ bookkeeping across levels.
- The reviewer **prototyped the log step's one-step transfer** into T7's hypothesis shape, in about
  40 lines with the standard axioms only (Appendix B). The exp step was not prototyped.

**A2. The check is exact linear algebra over ℚ, with witnesses (rule 9c).** At step `k + 1`,
over a level `k` already found regular:
- **`log u`** is irregular iff `u′/u ∈ span_ℚ{w₁…w_k}` (Cor. 9.3.1 (i) with Thm 5.1.1).
  - Then `v = Σ rᵢθᵢ` has `Dv = u′/u`.
  - So `t − v` is the new constant.
- **`exp b`** is irregular iff `b′ ∈ span_ℚ{wᵢ}` (Cor. 9.3.1 (ii) with Thm 5.1.2).
  - With `N` the common denominator of `r`, `z = ∏ ρᵢ^{N rᵢ}` has `N·b′ = z′/z`.
  - So `t^N/z` is the new constant.
  - *v2 (review L-2): the exp branch is faster.* On the review's 3-level control
    (`exp x, exp x², exp(−x/3 + 2x²/5)`, `N = 15`), v1's `checkTower` took 304 s. Profiling found
    two causes, and v2 removes both. `checkTower` there now takes **10.5 s**, and the review's own
    check that the witness is a constant (`D a = 0`, `a ≠ 0`, decided at the top) passes:
    - **Deciding `D(t^N/z) = 0` at the top level.** v2 decides `N·b′ = z′/z` one level down;
      S0c turns that into `D a = 0`.
    - **Building `t^N` with `Frac` powers** (229 s alone at level 3: each product re-normalizes).
      v2 builds the witness directly as the polynomial `z⁻¹·X^N` over denominator 1
      (`expWitness`), which is reduced by construction (obligation `RatFn.ofPoly_isReduced`), and
      S0d states that it equals `t^N/z`.

**v3: the step logic takes the span answer as an argument.** `stepFrom T s r?` is the step logic;
`stepCheck T s = stepFrom T s (spanQ T.w (stepTarget T s))`. A `some r` is re-checked before any
`relation` is built, so a forged `r` gives `failed` (S6c, and the rule 9b controls). The exp
branch's `not_rat` obligation is now the named statement S0e.

Span membership (`spanQ`) uses no derivation:
- clear denominators level by level (P11b's `coeffRows`);
- flatten to ℚ-rows (`flatQ`);
- solve exactly over ℚ (`Linear.solveArr`, with a solution or an inconsistency vector).

The two directions rest on different things:
- **The "irregular" answer** is sound by arithmetic alone. Its defining identity is decided:
  `D v = u′/u` (log), or `N·b′ = z′/z` with `z ≠ 0` (exp, then S0c; v2). Its irrationality
  follows from the transcendence of `t`.
- **The "regular" answer** needs Cor. 9.3.1 (S2, S3), i.e. Thm 9.3.1.

This replaces ADR 0005 D4's plan (Lemma 7.1.2 then linear algebra) with a simpler exact system.
D4's stub `checkTower_eq_none_iff` becomes S6 here, with a three-way answer (`regular`, a
witnessed `relation`, `failed`; S7 says `failed` never happens).

**A3. `risch` gains the check; the headlines lose `IsRegularTower`.**
- `rischV T f` answers `invalidTower w` from `checkTower`, and otherwise `risch T f`.
- On regular towers it **is** `risch` (H7), so every v1 theorem carries over.
- At the switch (as `risch := risch'` in P11b), `risch` becomes `rischV`. **Every** headline and
  helper on `risch` in `Risch/P11b/Switch.lean` then gets the fate below (review M-1). The fates
  need sign-off, because these are headline statements.

  | declaration (on `main` at `2887824`) | fate at the switch |
  |---|---|
  | `risch_sound` | **restated without `hreg`** (H1) |
  | `risch_ne_internal` | **restated without `hreg`** (H3) |
  | `risch_ne_unknown_of_logTower` | **restated without `hreg`** (H4) |
  | `risch_unknown_sound` | **restated without `hreg`** (H5) |
  | `Exp.risch_unknown_iff` | **restated without `hreg`** (H6). `Test/ExitStatements.lean`'s copy changes with it |
  | `risch_correct` | **kept** with `hreg` (signed off, Q2): its first conjunct asserts realizations over **every** algebraically closed `C`, and over `ℚ̄` an irregular tower has none (a new constant would map into `ℚ̄`, hence be algebraic over `ℚ` in the purely transcendental `Lvl n`, hence rational). Over `ℂ` an irregular tower can have one (v3 review L-1: `log x, log x²` with `t₂ ↦ 2T + π`). Re-proved from H1 and `exists_realization` |
  | `risch_correct_logTower` | **kept** with `hreg`, for the same reason (signed off, Q2). Re-proved from H1, H4 and `exists_realization` |
  | `Exp.risch_cited_undecided` | **kept** unchanged (it has no `hreg`). Re-proved: `invalidTower ≠ unknown`, then the old proof |
  | `Exp.risch_unknown_local_imp`, `_local_iff` | **kept** unchanged (they already take `hT` and `hreg`). Re-proved through `risch_eq_rischP11a`, which gains `hreg` |
  | `risch_eq_rischP11a` (a lemma) | **gains `hreg`**. Without it, it is false after the switch: on `log x, log x²` (`IsLogBelowExp`), `rischP11a` answers `notElementary` and `risch` answers `invalidTower` |
  | `risch_eq_risch'` (a lemma, `rfl`) | **becomes** H7 (`= risch'` on regular towers); no longer `rfl` |
  | the new H2 (`invalidTower` iff not regular) | new |

  **On irregular towers H1 adds nothing beyond H2** (v3 review L-1): `Holds` of `invalidTower` is
  `¬ IsRegularTower T`, independent of the realization, so there H1's content is H2's. Over a
  countable `C` (for example `ℚ̄`), where no such realization exists, H1 is vacuous on them.

  Tests that evaluate `risch` now also run `checkTower`. On the kernel examples' 1-level towers,
  `decide +kernel` of `checkTower` took 0.28 s and 0.37 s (review M-1, measured). The exit
  examples are re-measured at the switch.

**A4. Order.**
1. This sign-off.
2. The specs of D2 (S4, S5), which are pure algebra.
3. S1 by descent.
4. S2/S3.
5. S6/S6a/S7.
6. The switch and H1–H7.
7. Flip `Test/IrregularTower.lean` and `Scripts/SlowTests.lean` (below). Run `checkTower` over
   every tower of `corpus/explog.json`: all 172 are expected regular (review I-3, by
   inspection), so there should be no flips.
8. Tag the regularity milestone.

Part B starts with its spike (below) and can run after step 1, in parallel.

**Changed test expectations (rule 14), when the switch lands.** Two, on the same input. The first is
`Test/IrregularTower.lean`'s last `#guard`; the second is the `irregular` entry of the opt-in tool
`Scripts/SlowTests.lean` (line 140; review L-1). Both evaluate `risch T2 (κ/(x+1))`:
- old: `"notElementary"`, a wrong answer on an irregular tower, documented as such;
- new: `"invalidTower"`, with the witness `t₂ − 2t₁`;
- why: this is the test's own stated acceptance criterion for P7.

This is not an `integral` ↔ `notElementary` flip.

**A5. S6 supersedes ADR 0005's signed-off `checkTower_eq_none_iff` (v3; a sign-off item).**

*The old statements*, signed off with ADR 0005's P0 (S13 and the headline statements; ADR 0005
lines 478, 577–578; the P0 file, lines 8553 and 8756–8757; called "signed-off" at line 7778):

```lean
/-- P7 (separate milestone, Q3): the Cor. 9.3.1 check. -/
def checkTower {n : ℕ} (T : Tower n) : Option (TowerRelation T) := sorry

/-- P7: the tower check is sound and complete (Cor. 9.3.1). -/
theorem checkTower_eq_none_iff {n : ℕ} (T : Tower n) :
    checkTower T = none ↔ IsRegularTower T := sorry
```

*The new statements* (Appendix A): `checkTower : (T : Tower n) → TowerCheck T`, with three answers
(`regular`, `relation w`, `failed`), and

- **S6** `checkTower_regular_iff : checkTower T = .regular ↔ IsRegularTower T`;
- **S7** `checkTower_ne_failed : checkTower T ≠ .failed`;
- **S6b** `checkTower_eq_none_iff : (checkTower T).toOption = none ↔ IsRegularTower T`, where
  `toOption` maps `relation w ↦ some w` and the other two answers to `none`.

*Why the change is safe.*
- **The old content is kept.** S6b is the old statement verbatim, with `checkTower T` read through
  `toOption`. It is **proved** in the draft from S6 and S7 (no `sorry` of its own). The old
  `some w` answer is the new `relation w`, with the same `TowerRelation` (unchanged, `Risch/Tower/
  Level.lean`).
- **What is new is only the third answer.** `failed` exists so that the run re-checks the span
  witness and never trusts it (rule 9c). S7 says it never happens; without S7, S6b would fail,
  since `failed` maps to `none`. So S7 is part of what replaces the old statement.
- **Nothing depends on the old signature.** It was a `sorry` stub in ADR 0005 only. No Lean
  code in `Risch/`, `Test/`, `Scripts/` or `Examples/`, and no script, uses `checkTower` or
  `checkTower_eq_none_iff`; the one hit is a docstring, listed below (`grep -rnw`, 2026-11-06;
  `checkTowerIntegral`, the S14 checker, is unrelated).
- **The name `checkTower` keeps its meaning but changes its type**, from `Option (TowerRelation T)`
  to `TowerCheck T`. That is the only incompatibility, and S6b bridges it.

*What refers to the stub* (to update when Part A lands; none is Lean code):
- ADR 0005 D4 (lines 310–336). It also says a passing check "returns a proof object
  `IsRegular`"; in the new design `regular` carries no object, and the proof is S6.
- ADR 0005's S13 row (line 478), the P7 plan (lines 678–679, 702), "P7 status" (lines 7734–7778),
  and the P0 file (lines 8553, 8756).
- `notes/lemma-map.md` RISCH-24, which names `Risch.checkTower` and
  `Risch.checkTower_eq_none_iff` (status `todo`).
- The docstring of `Risch/Tower/RegularIff.lean` (line 17: "`checkTower`, S13").

**Sign-off asked:** replace the old pair with S6, S7 and S6b, and the old `checkTower` signature
with D3's.

## Definitions for sign-off (Lean text: Appendix A)

| id | definition | meaning | sanity tests (draft, `#guard`) |
|---|---|---|---|
| D1 | `Tower.theta`, `Tower.rad`, `Tower.w` | per step `i`, lifted to the top: `θᵢ` (`tᵢ` for `log u`, `b` for `exp b`), `ρᵢ` (`u` / `tᵢ`), `wᵢ` (`u′/u` / `b′`); Bronstein (9.6)–(9.7), p.282 | `TL.w 0 = 1/x`, `TE.w 0 = 1`, `θ` values; `D θ₀ = w₀`, `D ρ₀ = w₀ ρ₀` |
| D2 | `flatQ`, `spanQ`, `combQ` | exact ℚ-span membership in `Lvl k` | `2/x ∈ span{1/x}` (`r = 2`); `1/(x+1)` and `1` not in it; `2x ∉ span{1}` (`TE.w`); `0 ∈ span{1/x}` (`r = 0`); the empty family (v4: the `2x` entry fixed, v3 review I-3) |
| D3 | `TowerCheck`, `TowerRelation.up`, `denL`, `radProd`, `expWitness`, `stepTarget`, `stepFrom`, `stepCheck`, `checkTower`, `TowerCheck.toOption`, the instance `TowerCheck.decEqRegular` | the bottom-up check with witnesses. v2: the exp case decides `N·b′ = z′/z` one level down, and builds `t^N/z` as a polynomial (L-2). v3: the step logic `stepFrom` takes the span answer as an argument; `toOption` is ADR 0005's view (A5); the `Decidable (c = .regular)` instance lets C1/C2's hypothesis be discharged by `decide +kernel` on towers of up to 2 levels (v4, review M-1; not a `Differential` instance) | §"Checklist" item 2; the rule 9b forgeries |
| D4 | `rischV` | `invalidTower` from the check, else `risch` | the path test |

## Statements for sign-off (Appendix A)

| id | statement | source |
|---|---|---|
| S0a, S0b | `T.D (θᵢ) = wᵢ`; `ρᵢ ≠ 0`, `D ρᵢ = wᵢ ρᵢ` | (9.6)–(9.7) |
| S0c `D_expWitness_eq_zero` | `N·b′ = z′/z` ⇒ `D(expWitness N z) = 0` in `T.snoc (exp b)` (v2; v3: no `z ≠ 0`) | — |
| S0d `expWitness_eq` | `expWitness N z = t^N/up z` (v2; v3: no `z ≠ 0`) | — |
| S0e `expWitness_not_rat` | `N ≠ 0`, `z ≠ 0` ⇒ `expWitness N z ≠ q` for every `q ∈ ℚ` (v3; was the unnamed `not_rat` obligation in `stepCheck`) | transcendence of `t` |
| **S1** `structure_radical` | regular `T`, `N ≠ 0`, `N·Dv = Du/u` ⇒ `∃ r q, v + Σ rᵢθᵢ = q` (v4: no `u ≠ 0`; at `u = 0`, `Du/u = 0`) | Thm 9.3.1, p.283, with `C = ℚ` |
| S2 `logDeriv_isDeriv_iff` | regular `T`: `(∃ v, Dv = u′/u) ↔ ∃ r, u′/u = Σ rᵢwᵢ` (v4: no `u ≠ 0`; at `u = 0` both sides hold) | Cor. 9.3.1 (i), p.284 |
| S3 `deriv_isLogDerivRadical_iff` | regular `T`: `IsLogDerivRadical (D b) ↔ ∃ r, D b = Σ rᵢwᵢ` | Cor. 9.3.1 (ii), p.284 |
| S4 `flatQ_spec` | `Σ rⱼvⱼ = 0 ↔` every row is orthogonal to `r` | — |
| S5 `spanQ_spec` | `some r ⇒ Σ rⱼgⱼ = f`; `none ⇒ ∀ r, Σ rⱼgⱼ ≠ f` | — |
| S6a `stepCheck_spec` | regular `T`: `regular ↔ IsRegularTower (T.snoc s)`, and never `failed` | Thms 5.1.1–5.1.2 with S2/S3 |
| S6 `checkTower_regular_iff` | `checkTower T = .regular ↔ IsRegularTower T` (supersedes ADR 0005's signed-off stub: A5) | — |
| S6b `checkTower_eq_none_iff` | ADR 0005's statement, verbatim up to `toOption`; **proved** from S6, S7 (v3, A5) | — |
| S6c `stepFrom_relation_iff` | on **any** tower: `stepFrom T s (some r)` is `relation` iff `Σ rᵢwᵢ = stepTarget T s` (v3; a forged `r` gives `failed`) | — |
| S7 `checkTower_ne_failed` | never `failed` | — |
| H1 `rischV_sound` | every answer holds in every realization, **any tower** | was `risch_sound` (+`hreg`). For the other headlines on `risch`, see A3's table |
| H2 `rischV_invalidTower_iff` | `invalidTower` iff not regular | new |
| H3 `rischV_ne_internal` | never `notYetImplemented`/`internalError`, any tower | was `risch_ne_internal` (+`hreg`) |
| H4 `rischV_ne_unknown_of_logTower` | never `unknown` on log towers | was (+`hreg`) |
| H5, H6 | `risch_unknown_sound`, `risch_unknown_iff` without `hreg` | were (+`hreg`) |
| H7 `rischV_eq_risch` | on regular towers `rischV = risch` | new |
| C1 `risch_correct_of_check` | `risch_correct` with `checkTower T = .regular` in place of `IsRegularTower T`; one-line proof from S6 (v3) | `risch_correct` |
| C2 `risch_correct_logTower_of_check` | the same for `risch_correct_logTower` (v3) | `risch_correct_logTower` |

C1 and C2 are stated on `risch`. At the switch `risch` becomes `rischV`, which equals it under
their hypothesis (H7), so they carry over unchanged (their statements; C1's docstring was updated at
the switch, see "Docstrings that differ from the signed-off text"). Their hypothesis is decidable
(`TowerCheck.decEqRegular`). **v4 (review M-1): it is discharged by `decide +kernel`, measured to
work on 1- and 2-level towers (2–21 s, up to 7.1 GB peak) and to fail on 3-level towers (both tried:
about 155 s and 31 GB, then "failed to reduce", also under a 60 GB limit, so not a memory cap).
Plain `decide` never works.** So on deeper towers a user must still prove regularity, or use
`native_decide` outside `Risch/`. Two follow-ups, **neither part of Part A**:
1. **A kernel-cheap certificate for `regular`**, e.g. the inconsistency vector of each step's span
   system (rule 9c table, `spanQ = none` row; v3 review I-5), so the kernel only multiplies and
   compares (CLAUDE.md, "Kernel-side checks … must not compute gcds").
2. **Whitelisting `native_decide`** for this hypothesis. It adds the
   `<decl>._native.native_decide.ax_…` axiom, so it needs its own decision under rule 3.

**Proof obligations inside definitions** (`sorry` in the draft):
- `stepFrom`'s exp case proves `not_rat` by **S0e** (v3: named, for sign-off). Its proof is
  `t_zpow_ne_up`, now `private` in `Risch/Tower/RegularIff.lean` (to be made public), with S0d.
- `expWitness` needs `RatFn.ofPoly_isReduced` (a polynomial over `1` is reduced; `#guard`ed on
  the polynomials `expWitness` builds, including the zero one).

## Pre-sign-off checklist (CLAUDE.md), run on draft v1, re-run on drafts v3 and v4

**1. Rule 9c table.** No problem data is supplied anywhere. The witnesses are computed by the run
and checked. v3 adds `stepFrom`'s span argument and `stepTarget`.

| stage / checker | input | class |
|---|---|---|
| `checkTower` | `T` | problem data |
| `stepCheck` | `T`, `s` (from `T`) | problem data |
| `stepTarget` | `T`, `s` | problem data; computes `u′/u` or `b′` from them (v3) |
| `stepFrom` | `T`, `s`, and the span answer `r?` | `T`, `s`: problem data. `r?`: a **witness**, `spanQ`'s answer in `stepCheck`. Any `some r` is re-checked against `stepTarget` (S6c holds for **every** `r`), so a forged one gives `failed` (`#guard`ed). A forged `none` gives `regular`: that answer has no run-time certificate, as below, and is excluded only by the proved S5 (v3) |
| `spanQ` | `g = T.w`, `f = u′/u` or `b′` | computed from `T` by the run |
| `flatQ` | the family `Fin.snoc g f` | computed |
| span witness `r` | from `solveArr` | witness: re-checked (log: `D v = u′/u` decided; exp: `N·b′ = z′/z` decided, v2) |
| `N`, `z`, `a` | from `r`, `T.rad` | computed from the witness; `z ≠ 0` and `N·b′ = z′/z` decided |
| inconsistency vector (`spanQ = none`) | from `solveArr` | **discarded at run time** (review I-1). A `regular` answer has no run-time certificate: it rests on the proved `solve_spec` (S5) and on S1–S3. Nothing is supplied, so rule 9c holds. Keeping `y` and checking `y·A = 0 ∧ y·b ≠ 0` is an option for the implementation |
| `rischV` | `T`, `f` | problem data |
| `TowerRelation` (output) | `a` with proofs | witness |

**2. Degenerate settings.** Every row with a test is machine-checked (`#guard`, draft).

| setting | row | how |
|---|---|---|
| characteristic `p` | n/a: `Lvl n` is over `ℚ`, `CharZero` by construction | — |
| zero derivation | n/a: the derivation is fixed by the tower (`x′ = 1`) | — |
| zero / constant steps | `exp 0`, `log 1`, `exp 3` → `relation`, `a = t` (v3: exact `a`, `D a = 0`, `a ∉ ℚ`) | `#guard` |
| repeated steps | `log x, log x` → `relation`, `a = t₂ − t₁`; `log x, log x²` → `relation`, `a = t₂ − 2t₁` | `#guard` |
| radical relations | `exp x, exp(x/2)` → `a = t₂²/t₁`; `log x, exp(log x/2)` → `a = t₂²/x` (the descent review's example) | `#guard` |
| mixed relations | `log x, exp(log x)` → `t₂/x`; `exp x, log(eˣ)` → `t₂ − x` | `#guard` |
| degenerate witnesses | `r = 0` (`exp 0`: `N = 1`, empty product `z = 1`); a negative exponent (`exp x, exp(−x)` → `t₂·t₁`); `spanQ` on the zero target (`r = 0`) and on the empty family (target `0` yes, `1` no) | `#guard` |
| a lower irregular step | `log x, log x², exp x` → `relation`, `a = up(t₂ − 2t₁)` (lifted witness), `D a = 0` decided at level 3 | `#guard` |
| every relation control (v3) | each of the 16 (12 `checkTower` controls, including the outside-call-site one, and 4 honest `stepFrom` cases) checks its exact `a`, `D a = 0` (`decide`, at `a`'s level) and `a ∉ ℚ` (`spanQ ![1] a = none`, by S5) | `#guard`; the two helpers have their own controls (a non-constant and rational elements are rejected) |
| degenerate witnesses for S0c/S0d (v3, `hz` dropped) | `z = 0`: `expWitness N 0 = 0 = tᴺ/0` at levels 0 and 1; `N = 0`: `1/z`; `ofPoly_isReduced` on the zero polynomial | `#guard` |
| forged span results (rule 9b, v3) | fed to `stepFrom`: a wrong value (`3` for `2`; `1` for `1/2`), zero, the wrong sign, a "yes" on a regular step (`log(x+1)`, `exp(x²)`), the empty `r` with a nonzero target → all `failed`; the honest `r` (`2`, `1/2`, empty for `exp 0`/`log 1`) → `relation` | `#guard` |
| outside the call-site shape | `stepCheck` above an irregular level: `stepCheck T_logx2 (exp x)` says `regular` while the tower is not. So S6a needs `IsRegularTower T`, and `checkTower` never asks | `#guard` (both) |
| non-rational coefficients | `1 = x·(1/x)` is **not** in `span_ℚ{1/x}` | `#guard` |

**3. Honest-input controls** (each reject exit has a regular input that passes):
- the base `ℚ(x)`, `log x`, `eˣ` → `regular`;
- `log x, log(x+1)`; `eˣ, e^{x²}`; `eˣ, log(eˣ+1)` (log over exp); `log x, e^{x·log x}` (`xˣ`)
  → `regular`;
- `spanQ` answers yes on `2/x`.

All are `#guard`ed.

**4. No unstated signatures.** Each stage has its stated lemma:

| stage | lemma |
|---|---|
| `flatQ` | S4 |
| `spanQ` | S5 |
| `stepCheck` | S6a |
| `stepFrom` | S6c (v3) |
| `expWitness` | S0c, S0d, S0e (v3) |
| `TowerCheck.toOption` | S6b (proved) |
| `checkTower` | S6, S7 |
| `rischV` | H1–H7; C1, C2 for `risch` under `checkTower T = .regular` |
| D1 | S0a, S0b |
| `TowerRelation.up` | proved in the draft (no `sorry`) |

**5. Path coverage.** `rischV` on a tower takes one of three branches, and every branch lands in a
stated stage:
- `checkTower` says `relation`: H1/H2;
- it says `failed`: excluded by S7;
- it says `regular`: `risch` (v1's theorems, H7).

End-to-end path tests (`#guard`, through the actual run):
- `rischV` on `Test/IrregularTower.lean`'s input answers **`invalidTower`** (v1's `risch` answers
  `notElementary` there, also `#guard`ed);
- `∫ log x` → `integral`;
- `∫ eˣ/x` → `notElementary`.

**6. Stand-ins.** None: every path test computes its stages. (The rule 9b controls feed `stepFrom`
a span answer by hand on purpose; they are forgeries, not stand-ins for a path test.)

**7. Failure-site table** (`scripts/check_failure_sites.py`, output below):

| failure site | excluded by |
|---|---|
| log step: `spanQ = some r` but `D(Σ rᵢθᵢ) ≠ u′/u` (`failed`) | `spanQ_spec`, `Tower.D_theta`, `stepFrom_relation_iff`, `stepCheck_spec` |
| exp step: `z = 0` (`failed`) | `Tower.rad_spec`, `stepCheck_spec` |
| exp step: `N·b′ ≠ z′/z` (`failed`; v2) | `spanQ_spec`, `Tower.rad_spec`, `stepFrom_relation_iff`, `stepCheck_spec`, `D_expWitness_eq_zero` |
| a forged span witness yields `relation` (rule 9b; v3) | `stepFrom_relation_iff` |
| exp step: the witness is rational (`not_rat`; v3) | `expWitness_not_rat`, `denL_pos` |
| a `failed` below propagates up | `checkTower_ne_failed` |
| `rischV` answers `internalError` from the check | `checkTower_ne_failed`, `rischV_ne_internal` |
| `regular` on an irregular step (completeness of the check) | `spanQ_spec` (its none half), `logDeriv_isDeriv_iff`, `deriv_isLogDerivRadical_iff`, `structure_radical`, `IsRegularTower.snoc_log_iff`, `IsRegularTower.snoc_exp_iff` (review L-4) |
| `relation` on a regular tower | `checkTower_regular_iff` |

Checker output: see "Checklist outputs".

## Part B: the `unknown` gap (a separate decision)

**Decided (lead, 2026-11-07): B1**, on one condition: until root extraction is proved complete,
"no root found" answers `undecided`, not `no`. The spike report is `notes/research/partB-spike.md`
(branch `partB-spike`). The definitions, statements and headline fates are in **ADR 0007**
(`notes/decisions/0007-partB-integration-oracle.md`), signed off 2026-11-07 (draft v3). The text below is the decision's
background, unchanged.

**Why it is separate.** Part A is a theorem plus a check on the tower alone. Part B changes how the
cited parametric-logarithmic-derivative questions `α = m·η + Dz/z` (element form) are answered.
Ch. 9 decides such a question only when `α` is known to be `Dg` plus log-derivative terms. That
holds for questions arising from integration, as Bronstein asserts on p.255 without proof (ADR
0005's G1).

**Options** (scoping note §2, §6; `notes/research/r1-parametric-logderiv.md`):
- **B1. Integrate `u` one level down, then apply the structure theorems** (p.255 route; scoping
  note §6). It needs no provenance:
  - `notElementary` one level down means **no** (`risch_sound`);
  - `integral` gives a Liouville form;
  - Thm 9.3.1 in a constant-coefficient form then gives one ℚ-system in `m` and the `rᵢ`;
  - then root extraction for the element form.
  - Open points:
    - the constant-coefficient theorem with root sums: Thm 9.3.1 is over `C`, and the root sums
      bring constants beyond `ℚ`; deciding the resulting system needs the projection onto a
      ℚ-basis of `C` (p.285), whose footnote warns that this "may cause undecidability problems in
      general" and needs an explicitly computable constant field (v4: description fixed, v3
      review L-3);
    - whether form (3) suffices at the degree-bound site;
    - the cost: one integration per question, nested per exp level.
- **B2. Provenance plus Ch. 9.** Prove that every cited `α` is `Dg + Dq/q` with `g`, `q`
  computed by the run (component 7). This is in no source, and is the high-risk component (6–14
  weeks).
- **B3. Raab 2012, Thm 4.21** (radical form; needs factorization in `K[t]`, plus root
  extraction).
- **B4. Keep `unknown`** (v1).

**The one-site spike (proposed, not run).** It is for the high-risk component: the provenance of
`α`, against B1's way of avoiding it.
- **Site:** the top exp step's degree-bound site, i.e. the single-question case of the local iff
  (`risch_unknown_local_iff`). The cited RDE is carried there (`PLDQ.inst`), so a decided answer
  can be checked against the iff.
- **Work, in scratch:**
  1. State the constant-coefficient Thm 9.3.1 that B1 needs (with logs and root sums), and check it
     against pp.283–285.
  2. Hand-run B1 on three inputs: §10's `exp(x/2 + e^{−x})` (must answer **no**), §12's input,
     and the P11a-review M-1 input `k = ℚ(x)(eˣ)`, `θ = e^{x²}`, `α = 2x` (must answer **yes**,
     `m = 1`), all from `Test/UnknownIffControl.lean`.
  3. Settle form (3) vs form (1) at this site: a proof or a counterexample.
  4. Prototype the oracle at this site as `risch` one level down plus `spanQ`, decide the
     corpus's `H-unknown-T4` (whose question is proved unsolvable), and check soundness on the
     three inputs.
- **The recursion has an undecided exit** (review I-5). One level down, `risch` may itself answer
  `unknown`. The spike must say how B1 handles it: strong recursion on the level, as in scoping
  note §6, or leaving that question `undecided`.
- **Root sums bring constants beyond `ℚ`**, which Part A's descent does not cover (descent review
  I-2, this review I-5). Item 1 below must handle them.
- **Exit criteria.**
  - **B1 goes ahead** if (1)–(4) all hold: the theorem is stated and source-checked, the three
    inputs answer as required, form (3) is settled, and the prototype decides `H-unknown-T4` as
    **no**, soundly.
  - **Otherwise** report the obstruction. B2 is then estimated from it, or B4 stays.
- **Estimate:** 1–2 weeks (guess).

**What the raw report adds** (v3; `notes/research/structure-theorems-scope-raw.md`, unreviewed
research-agent output, cited by its sections; items 4–7 and 10 of the 2026-11-06 comparison with
the scoping note, which dropped or shortened them):
- **Lemma 9.3.1 has a second use, on this side** (item 4). Part A leaves Lemma 9.3.1 out (descent
  review I-3), but I-3 is about the *proof of Thm 9.3.1* only. The raw report (§1, "PLD") uses
  Lemma 9.3.1 on the regular `Lvl (j+1)` to make `Db` and the `wᵢ` ℚ-independent. That is what
  makes the coefficient `m*` on `Db` **unique**, and then the question is whether it is an
  **integer**. B1 and B2 both decide through this system, so Part B may need Lemma 9.3.1 after
  all. The spike should say whether it does.
- **Why Ch. 9 alone cannot decide an arbitrary question** (item 5). Without the premise
  `α = Dg + (log-derivative terms)` with `g` in the tower, Ch. 9 says nothing: adjoining `∫α` as a
  new log step makes Thm 9.3.1 trivially true (raw §1). Under the premise, the decision has two
  conditions (raw §1): the unique coefficient `m*` on `Db` is an integer, and the remaining part
  `Σ sᵢwᵢ` is the log-derivative of an **element** of `Lvl j`, not only of a radical. The second
  is root extraction.
- **The provenance argument, in full** (item 6; B2). The raw report's plausibility argument
  (§2(c) item 7, *unverified*) has four steps, of which the scoping note keeps two:
  - at the top, `b/a = k·Dη`;
  - the substitutions `y = z/q` and the rescalings change `b/a` only by log-derivatives;
  - for a hyperexponential `t`, `(t)` and `(1/t)` are differential ideals, so the value at
    `t = 0` and the Laurent `t⁰`-coefficient commute with `D`; the special-denominator and
    degree-bound `α`s stay of the form `D(·) + LD + ℤ·Db₀`;
  - the cancellation site's `b` is `D(g + mη)`.

  It adds: "All of this has to be threaded through `Risch/Exp/*` and their specs." That threading
  is B2's cost, not a side remark.
- **Mixed towers** (item 7). P11a's oracle covers `IsLogBelowExp` towers only. The raw report says
  the descent works in any step order, so P11b's recognitions could use it too, but it did **not**
  read what P11b needs (*unverified*). Whichever option is chosen must say what it does on P11b's
  towers (log steps over exp steps), not only on P11a's.
- **B1's replacement oracle is more than "headlines"** (item 10). The raw report's component 8
  (§4) lists: replace `undecided` with the route-R oracle; **re-prove `expLogDerivX_correct`**;
  a totality headline on regular P11a towers; and **revise the `unknown` iff**, which is signed
  off. Its uncertainty is "medium–high". The B1 estimate below covers this work.

**Decision requested later:** B1, B2, B3 or B4, after the spike, as its own sign-off.

**Design notes from the review (I-4).**
- `rischV` refuses the whole input when any level is irregular, even when `f` lies in a regular
  prefix. This is intended: the descriptor is invalid.
- B1's recursive integration one level down should call `risch`, not `rischV`, so as not to
  re-run the check.

## Estimates

The executable check (D1–D4, about 250 lines with v3's `stepFrom`) already exists in the draft.
The rows follow the scoping note's components (§4). Uncertainty is the raw research-agent report's
rating (raw §4) where it has one (v3).

| # | component | lines | weeks | uncertainty (raw report) |
|---|---|---|---|---|
| 1 | this sign-off draft (done; v3 pending review) | ~520 | — | low |
| 3 | S1 by descent: tracked T7/T8, the single-`u` lemma, the θ bookkeeping, the exp step, the one-step transfer | **two estimates**, below | | **medium** (raw: "the transfer is the unknown"; v4: the unknowns are the tracked T7/T8, θ bookkeeping and the exp step, see "Risks") |
| 4 | S2, S3 | 200–500 | 1–2 | low |
| 5 | S4–S7 (specs of the existing check), the switch, H1–H7, C1/C2, the flips | 400–1,200 | 2–4 | **medium** ("cost of the constant system at depth"; the raw report's 800–1,800 lines included writing the check, now done) |
| | **Part A: the regularity milestone** | **1,000–2,900** (lowered) / **1,400–3,700** (raw) | **5–11** / **6–13** | |
| B0 | Part B spike | scratch | 1–2 | — |
| B1 | if chosen: route-R oracle, root extraction, headlines (raw components 6 and 8) | 2,000–5,000 | 6–14 | **medium–high** (component 8); medium (component 6, root extraction) |
| B2 | if chosen instead: provenance (raw component 7) | 1,500–4,000 | 6–14 | **high**: "unproved in the literature; may fail at some site" |

**Component 3, two estimates:**
- **Raw report (research agent, §4): 800–2,000 lines, 3–7 weeks**, uncertainty medium, "the
  transfer is the unknown".
- **Lowered: 400–1,200 lines, 2–5 weeks. This number is the main session's** (ADR 0006 drafts
  v1–v2, and the scoping note's §4 after the descent review). The review's I-1 says only that the
  raw figure is "likely high", because T7/T8 already do every model step; it gives no figure. The
  lowered figure also rested on the claim that the oracle proofs already exercise the transfer.
  **v4:** the v3 review found that claim only partly true (A1). It judged the lowered figure
  "plausible for the transfer plus the induction, but the tracked refactor is unmeasured". The
  timebox below measures it before either figure is relied on.
- The Part A subtotals above use each in turn (rows 3–5; row 1 is done).

**Calibration.**
- **The P10 yardstick** (raw report §4; checked against ADR 0005, 2026-11-06): P10 was estimated
  at about 1,200 lines and grew to 7,200–12,250 lines and 24–39 weeks (ADR 0005 task table, line
  706). The same table budgeted P7 at about 2,000 lines and 8–14 weeks, by Thm 9.2.1/Kähler or a
  direct route (line 702; the raw report says line 695 and "assuming the Rosenlicht route"). Estimates in this project have been low by up to an order of
  magnitude; widen the line counts above accordingly.
- The weeks are focused person-weeks, as in ADRs 0003–0005.
- Phase 3, estimated at 9–18 months, took about a week of AI-assisted calendar time. So the
  ratio is unstable, as ADR 0005 already noted.
- A calendar guess for Part A: 1–3 weeks. This is a guess, not a commitment.

**Risks** (rewritten in v4, after the v3 review's L-2):
- **Not the main risk any more: the one-step transfer.** The log step's transfer from `Lvl (n+1)` to
  `RatFunc (Lvl n)`, into exactly T7's hypothesis shape, is prototyped: the v3 reviewer's
  `proto/Transfer.lean`, about 40 lines, standard axioms only (Appendix B, with attribution). It is
  the starting point for component 3.
- **Open risk 1: the tracked T7/T8.** T7/T8 (`exists_liouville_form_log`, `_exp`) return only a
  Liouville form and forget `v`. S1 needs versions that also say what `v` is (`v = c·t + v₀` at a
  log step, `v ∈ k` at an exp step). Their proofs compute these values, but on the `MO C m` models
  over an algebraically closed `C` (`Down.lean`), not on `Lvl`; the `v`-side lemmas have never been
  applied on `Lvl` through `toRF` (review item 7).
- **Open risk 2: the θ bookkeeping across levels.** `Tower.theta` under `up`, the reindexed
  `combQ`, and pulling `v = c·t + v₀` back up a level, so that the induction hypothesis's
  `Σ rᵢθᵢ` at level `n` becomes part of the sum at level `n+1`.
- **Open risk 3: the exp step**, not prototyped. Its descent is the corrected one (descent review
  M-1): `v ∈ k`, `u = w·tᵉ`, and the descended equation `N·D(v − (e/N)·b) = Dw/w`, with the
  rational `e/N` folded into an element of `k`. It needs the single-`u` lemma (no normal factors of
  `u`), which is new work.
- The proposed timebox (next section) is built around these three, exp step first.

## Sign-off (lead, 2026-11-06, on v4)

The questions put to the lead in v3, and the answers:
- **Q1. Signed off: the definitions and statements as in v4.** D1–D4 (including v3's `stepFrom`
  split of D3, `TowerCheck.toOption` and the `decEqRegular` instance), S0a–S0e, S1–S7, S6b, S6c,
  and H1–H7 restating the v1 headlines without `hreg` at the switch, with A3's fates. **Including
  A5:** S6 supersedes ADR 0005's signed-off `checkTower_eq_none_iff` and `checkTower` signature,
  with S6b kept (the old statement verbatim up to `toOption`, proved from S6 and S7).
- **Q2. `risch_correct` and `risch_correct_logTower` keep the regularity hypothesis** (reason as
  corrected in v4: over `ℚ̄` an irregular tower has no realization). **C1 and C2 are signed off**,
  with v4's text on discharging their hypothesis (`decide +kernel`, up to 2 levels).
- **Q3. The Part B spike is approved**, to run **after the 9.3.1 descent** (component 3), with the
  ch9 Part B items ("What the raw report adds") as inputs.

The signed-off text is Appendix A (draft v4). Per CLAUDE.md, any change to these definitions or
statements needs a new sign-off.

**Part A landing checklist** (lead, 2026-11-06; to do when Part A merges to `main`):
- **ADR 0005's references to the old stub** (A5's list), each pointed to A5 / S6, S7, S6b:
  - D4 (lines 310–336), including its "returns a proof object `IsRegular`";
  - the S13 row (line 478);
  - the P7 plan (lines 678–679, 702);
  - "P7 status" (lines 7734–7778);
  - the P0 file (lines 8553, 8756–8757).
- **`notes/lemma-map.md` row RISCH-24**: from `Risch.checkTower`, `Risch.checkTower_eq_none_iff`
  (`todo`) to the landed names (S6, S7, S6b and S1–S3), with status.
- The docstring of `Risch/Tower/RegularIff.lean` (line 17).
- A4 steps 6–7: the switch (A3's fates), the two rule 14 flips, and the corpus `checkTower` run.
- **README update** (lead, 2026-11-06): regularity is no longer assumed; `risch` answers
  `invalidTower` (with the new constant) on an irregular tower; performance as measured at the
  switch (corpus runtimes before and after, kernel examples). **What `invalidTower` means for
  users:** the whole input is refused on an irregular tower, even when the integrand does not use
  the faulty step (e.g. `∫ 1/x` over `ℚ(x)(log 1)`). **How to fix it:** the witness (a new constant
  `a`, with `a′ = 0` and `a ∉ ℚ`) identifies the faulty step, the first one at which the check
  found a relation; remove that step or rewrite it (e.g. `log x²` as `2·log x`, `exp(x/2)` as a
  new generator `e^{x/2}` with `eˣ` expressed through it).
- **Refactor T8** (`exists_liouville_form_exp`, `Risch/Monomial/Liouville.lean`) onto
  `mem_range_of_liouville_eq_exp` (`Risch/Structure/ExpModel.lean`, T0), removing the duplicated
  ~60 lines of its proof (lead, 2026-11-06, after T0).
- **Refactor T7** (`exists_liouville_form_log`, `Risch/Monomial/Liouville.lean`) onto
  `exists_eq_mul_X_add_of_liouville_eq_log` (`Risch/Structure/ExpModel.lean`, T1), removing the
  duplicated ~40 lines of its proof (lead, 2026-11-06, after T1).

## Errata after sign-off (2026-11-06; Rosenlicht 1976 read)

`notes/research/rosenlicht-1976-read.md` (unreviewed research output) read Rosenlicht 1976, now
local (`~/sources-local/rosenlicht-1976.pdf`). It found **no contradiction** with the stage statements or
the descent: `exp_step_descent` and `log_step_descent` are special cases (`n = 1`) of Rosenlicht's
Thm 2 (p.490). The signed-off text above is **not** rewritten; these errata apply to it.
- **R-2 (Scope, "Out", "Rosenlicht 1976 via Kähler differentials, traces and residues"):**
  imprecise attribution. The trace on differentials and the residue argument are **Bronstein's**
  proof of Lemma 9.2.2 (Lemmas 9.2.1–9.2.2). Rosenlicht's Prop. 4 (p.487) uses a normal closure, a
  sum over `Aut` and partial fractions instead. The Galois machinery is needed either way, so
  component 9's scale estimate stands.
- **R-4 (A1, "No source has this proof"):** still true for Thm 9.3.1 by descent, and for the
  valuation proof of the per-step statements. Refined: the **stage statements** are Rosenlicht 1976
  Thm 2 (p.490) with `n = 1`, and Thm 3's proof (pp.490–492) is a per-step induction with the same
  bookkeeping, for Liouville's theorem (some `v`), not the given `v`. So the statement risk of
  T0/T1 is lower; the proof risk was unchanged (and T0 is now proved).
- **R-5 (Scope, "Out", "Lemma 9.3.1, which this route does not need"):** true for constants `ℚ`.
  If constants beyond `ℚ` are ever in scope, Lemma 9.3.1 (or an equivalent) appears to be needed to
  make the coefficients rational (*unverified*). Together with Part B's possible use of it ("What the
  raw report adds"), Lemma 9.3.1 is out of Part A only.
- **v2:** the descent does not extend to algebraic steps, constants beyond `ℚ` likely need Lemma
  9.3.1, and the general route may be cheaper for v2: `notes/research/v2-structure-theorems.md`.
- **For T1 onward:** the read's §2 sketches a `∂ = d/dt` proof of the stage statements (Rosenlicht's
  argument at transcendence degree 1, no Kähler differentials; hand-checked only). The timebox stays
  on the valuation route; if T1 hits a stop trigger, the report assesses that route first (lead,
  2026-11-06).

## The 9.3.1 timebox (signed off 2026-11-06, with amendments)

**Signed off by the lead on 2026-11-06, with these amendments** (they override the text below
where they differ):
0. ~~Wait for CI run 42250302203 to pass before starting.~~ *Changed by the lead the same day:*
   do not wait for CI before starting. Check run 42250302203 at each report; **nothing new merges
   to `main` until it has passed**; if it fails, report that before anything else.
1. **The three stage statements** (`exp_step_descent`, `log_step_descent`, `combQ_snoc_theta`) are
   written in Lean, ending in `sorry`, in this ADR and in the draft, **for sign-off before T0
   starts**. Below, "Stage statements"; Lean text in Appendix C. **Not yet signed off.**
2. **Work on a branch `structure-descent`**, not only in scratch, in its own worktree (rule 13);
   commit at least daily.
3. **Report at the end of T0, whether or not it overruns**: what is proved, the line count, and
   surprises. **Wait for the lead's go-ahead before T1.**
4. **At day 10, or at any stop trigger, report** what is proved, the line count, and a re-estimate
   for the rest of Part A. **Do not continue without the lead's decision.**

**What it covers:** component 3, S1 (`structure_radical`) by tower descent. It is built around the
three open risks ("Risks"), the least known first, with a stop-and-report point after each stage.
S2–S7 and the switch come after it (A4).

**Budget.** The two estimates for component 3 are 2–5 focused weeks (lowered) and 3–7 (raw), and
the project's calendar pace has run far ahead of its focused-week estimates (Calibration).
**10 working days of calendar time in total**, split by stage below. At each stage's limit, stop and
report whatever state it is in.

**Stage statements (for sign-off before T0; amendment 1).** Each takes S1's hypothesis
`N·Dv = Du/u` at level `n+1`, over a regular `T.snoc s`, and returns what the induction needs one
level down. The descended equation is in S1's own shape, so S1's induction hypothesis applies to it
directly.

| statement | form of `v` one level down | form of `u` one level down | does `N` change? | S1's `r_n` |
|---|---|---|---|---|
| `exp_step_descent` (T0) | **yes:** `v = up v₀` (`v` lies in the level below) | **yes, when `u ≠ 0`:** `u = up w · tᵉ`, `w ≠ 0`, `e ∈ ℤ` | **no:** the same `N`, for `v₀ − (e/N)·b` and `u₀ = w` | `−e/N` |
| `log_step_descent` (T1) | **yes:** `v = c·t + up v₀`, `c ∈ ℚ` | **yes, when `u ≠ 0`:** `u = up u₁`, `u₁ ≠ 0` | **yes:** `M = c.den · N`, for `v₀` and `u₀ = u₁^{c.den} · u0^{−N·c.num}` | `−c` |
| `combQ_snoc_theta` (T2) | — (bookkeeping: `Σ_{i≤n} rᵢθᵢ = up(Σ_{i<n} rᵢθᵢ) + r_n·θ_n`) | — | — | — |

Notes on the statements:
- **`u = 0` is allowed**, as in S1 (v4): then `Du/u = 0`, `v` is rational, and the witnesses are
  `w = 1`, `e = 0` (exp) or `c = 0`, `u₁ = 1` (log). So the form of `u` is stated only for `u ≠ 0`.
- **The descended `u₀`, and `M`, are explicit**, not existential. So the induction cannot be fed a
  chosen `u₀` (the rule 9c spirit), and the statements say exactly how `N` changes.
- **The exp step keeps `N` but moves a rational multiple of `b` into `v`**: `v₀ − (e/N)·b`. The log
  step keeps `v₀` but clears `c`'s denominator into `N`.
- **Sanity instances** (`#guard`, Appendix C; each with a wrong-sign negative control):
  - exp: `eˣ` with `N = 2`, `v = x/2`, `u = eˣ` (`e = 1`, `w = 1`); and `log x, eˣ` with
    `v = log x + x`, `u = x·eˣ` (`w = x`, `e = 1`, `v₀ = t₁ + x`);
  - log: `log x` with `N = 2`, `v = t/2`, `u = x` (`c = 1/2`, `M = 4`, `u₀ = 1`); and `eˣ, log x`
    with `v = 2·log x + x`, `u = x²·eˣ` (`c = 2`, `v₀ = x`, `M = 1`, `u₀ = eˣ`);
  - `combQ_snoc_theta` on `log x, log x²` and on `eˣ, exp(x/2)`.

| stage | what | days | exit criterion (on branch `structure-descent`, no `sorry` in the stage's lemmas, `#print axioms` the standard three) |
|---|---|---|---|
| T0 | **Exp-step prototype** (open risk 3): from S1's hypothesis at an exp step, transfer to `RatFunc (Lvl n)` (as in Appendix B); no normal poles of `v`; no normal factors of `u` (the single-`u` lemma); `v ∈ k` by `mem_range_of_deriv_mem_range_of_hyperexp`; `u = w·tᵉ`; pull back to `Lvl n` | 3 | `exp_step_descent` as signed off (Appendix C) proved. **Then report and wait for the go-ahead** (amendment 3) |
| T1 | **Tracked log step** (open risk 1): extend Appendix B through `eq_C_mul_X_add_C_of_implicitDeriv_eq_C`, with `c ∈ ℚ` from regularity below | 2 | `log_step_descent` as signed off proved |
| T2 | **θ bookkeeping** (open risk 2): `Tower.theta`/`Tower.w` under `snoc` and `up`; S0a, S0b | 2 | `combQ_snoc_theta`, S0a and S0b proved |
| T3 | **Base case and the induction**: the base `ℚ(x)` (descent review L-2), then S1 from T0–T2 | 3 | **S1 proved**, standard axioms; S1 instances checked as tests (`TL` with `v = t`, `u = x`; an exp-step instance; `N = 2`), and `hT` shown to be needed: on the irregular `T_logx2`, `v = κ²` (`κ = t₂ − 2t₁`), `u = 1`, `N = 1` satisfies the hypothesis, but `κ² ∉ span_ℚ{t₁, t₂, 1}` (`spanQ` answers `none`; already checked, "Checklist outputs") |

**Where the work goes:** branch `structure-descent`, worktree `~/scratch/wt-descent`. The
signed-off definitions it needs (D1–D3, `combQ`) go onto the branch first, under `Risch/Structure/`
(imported from `Risch.lean`); statements not yet proved stay `sorry` there, which is allowed on a
branch and never on `main` (rule 2).

**Exit criteria for the whole timebox:**
- **Success:** S1 is proved from T0–T3 with no `sorry` and only `propext`, `Classical.choice` and
  `Quot.sound`. Report the line count against both estimates, and wait for the lead's decision
  (amendment 4) before continuing with A4's order.
- **Stop and report early** if: T0 is not done in 3 days (the exp step is then the obstruction; the
  report names the failing step and whether the route via `Model.lean` or the general Rosenlicht
  route, scoping note §3, would avoid it); any stage needs a **new definition or a changed
  signed-off statement** (sign-off first); or the line count passes 1,200 (the lowered estimate's
  top) before T3.
- **What the report gives either way:** per stage, done or the obstruction; lines; days used;
  and a revised estimate for the rest of Part A.

**After it:** the Part B spike (approved, Q3), with the ch9 Part B items as inputs.

**T0 status (2026-11-06): done, within budget; waiting for the lead's go-ahead before T1.**
- **Branch** `structure-descent` (worktree `~/scratch/wt-descent`): `e803085` moved the signed-off
  definitions and statements to `Risch/Structure/` (`Check.lean`, `Descent.lean`,
  `Statements.lean`) and the controls to `Test/StructureCheck.lean` (all 98 guards pass there,
  exit 0); `e4a4bc5` proved `exp_step_descent`.
- **Proved, no `sorry`:** `exp_step_descent` and a new model lemma `mem_range_of_liouville_eq_exp`
  (`Risch/Structure/ExpModel.lean`). `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`
  for both.
- **Lines:** 81 (`ExpModel.lean`) plus about 100 lines of proof for `exp_step_descent`.
- **Surprises:**
  - **The single-`u` lemma was not needed.** Once `v = up v₀`, `u′/u = N·v₀′` lies in the level
    below, and P11a's `polyLogDeriv_exp` gives `N·v₀′ = e·b′ + c′/c` directly. The form of `u`
    then follows from regularity: `u/(c·tᵉ)` is a constant, hence a rational `q`, so `w = q·c`.
  - **T8 had to be duplicated, not called:** its conclusion forgets `v`. The model lemma is T8's
    argument (about 60 lines) stopped once `v ∈ K`. Refactoring T8 to call it is possible later.
  - The transfer followed `IsRegularTower.snoc_exp` and `hnc_of_regular` exactly; nothing new.
  - No new definition and no change to a signed-off statement was needed.

**T1 status (2026-11-06): done, within budget; waiting for the lead's go-ahead before T2.**
- **Commit** `3ae84a7` on `structure-descent`.
- **Proved, no `sorry`:** `log_step_descent` and a new model lemma
  `exists_eq_mul_X_add_of_liouville_eq_log` (T7's argument stopped once `v = c₁·t + c₀`,
  `c₁′ = 0`; it does not need the logand). `#print axioms`: the standard three for both;
  `combQ_snoc_theta` (still `sorry`) shows `sorryAx`, as a control.
- **Lines:** 46 (model lemma) plus about 120 lines of proof.
- **Route:** the valuation route, as signed off. The `∂ = d/dt` route (Rosenlicht 1976 read, §2)
  was not needed.
- **Surprises:** none of substance. The proof mirrors T0: transfer as in the reviewer's prototype
  (Appendix B); `c₁ ∈ ℚ` from regularity of the level below (`IsRegularTower.of_snoc`); P11a's
  `polyLogDeriv_prim` gives `N·(c·a + v₀′) = c′/c`, and `u/c′` is a rational constant; the
  denominator of `c` is then cleared into `M = c.den·N`. Again T7 is duplicated (about 40 lines)
  rather than called, since it forgets `v`; the landing checklist's T8 refactor should cover T7 too.

**T2 and T3 status (2026-11-06): S1 is proved. Timebox done on day 1 of 10; no stop trigger hit.**
- **Commits** on `structure-descent`: `d87b0e5` (T2), `47197f8` (T3).
- **Proved, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only:**
  - **S1 `structure_radical`** (Thm 9.3.1, radical form, constants `ℚ`), by induction on the top
    step: `exp_step_descent` (T0) or `log_step_descent` (T1), the induction hypothesis one level
    down, then `combQ_snoc_theta` with `r_n = −e/N` or `−c`;
  - `base_descent` (the base `ℚ(x)`, descent review L-2): the tracked T7 with `a = 1`, then
    `polyLogDeriv_prim` over `ℚ` forces `c₁ = 0`;
  - T2: `combQ_snoc_theta`, **S0a** `Tower.D_theta`, **S0b** `Tower.rad_spec`, and two `simp`
    lemmas `Tower.theta_last_log`/`_exp`.
  - Control: S2 (still `sorry`) shows `sorryAx` in `#print axioms`.
- **Tests:** `Test/StructureS1.lean` (12 guards, 32 s): S1 instances (`log x` with `v = t`; `eˣ`
  with `N = 2`, `v = x/2`; a nonzero `q`), each with a wrong-witness control, and `hT` needed
  (`κ²` on `log x, log x²` satisfies the hypothesis, `κ² ∉ span_ℚ{t₁, t₂, 1}`; control: `κ` is in
  it).
- **Lines:** 534 added since the setup commit (`e803085..47197f8`): 487 in `Risch/Structure/`
  (model lemmas 130, stage lemmas, base and T2 306, S1 and S0a/S0b 57) and 47 of tests. Component 3
  was estimated at 400–1,200 (lowered) and 800–2,000 (raw): the actual is at the bottom of the
  lowered range.
- **No new definition, no change to a signed-off statement.** The `∂ = d/dt` route was not needed.
- **Surprises:** `simp [Tower.theta]` times out (it unfolds the `Lvl` levels); `simp only` with
  the equation lemmas works. Otherwise none: every step reused existing Phase 2/P11a lemmas.

**Re-estimate for the rest of Part A** (after S1; main session's figures, rough):

| what | lines | notes |
|---|---|---|
| S2, S3 (Cor. 9.3.1, both directions) | 150–300 | forward: S1 with `N = 1` (S2) or `N = n` (S3); converse: S0a, S0b and the log-derivative of a product |
| S4, S5 (`flatQ_spec`, `spanQ_spec`) | 300–800 | **the main remaining risk**: executable `coeffRows`/`ofL` recursion and `solveArr` against `combQ`; depends on how much of P11b's `coeffRows` spec exists |
| S0c, S0d, S0e, `RatFn.ofPoly_isReduced`, S6c | 100–300 | `expWitness` as a `CPolynomial` monomial; `t_zpow_ne_up` made public |
| S6a, S6, S7, S6b (done) | 100–250 | induction over `checkTower`, from S2/S3, S5, S6c and Thms 5.1.1–5.1.2 |
| H1–H7, the switch (A3's fates), the rule 14 flips, the corpus `checkTower` run | 300–800 | re-proving the v1 headlines through H7; kernel examples re-measured |
| landing checklist (T7/T8 refactors, ADR 0005 and lemma-map updates) | 50–150 | |
| **rest of Part A** | **1,000–2,600** | the original Part A total was 1,000–2,900 including S1 |

Calendar: T0–T3 took one afternoon against a 10-day box, so a guess for the rest is 2–6 working
days; the focused-week calibration is no longer informative at this pace. The main risk has moved
from the descent to S4/S5.

**Part A status after S4–S7 (2026-11-06; branch `structure-descent`, stopped before H1–H7 and the
switch, as instructed).**
- **Statement check first** (`c42d2bc`): `Test/Adr6Statements.lean` copies all 29 signed-off
  statements of Appendices A and C verbatim (a script checked each against the draft text), each
  proved by the same-named repository lemma **and** a `type_of% … = type_of% … := rfl` comparison,
  so a copy must match exactly, binder order included. `scripts/test_adr6_statements.py` (full
  suite): 10 perturbed copies all fail, among them three that only the `rfl` comparison catches (an
  added hypothesis, swapped binders, an added hypothesis on a universe-polymorphic statement); 2
  honest copies pass. Not caught by design: a binder's kind (`{n}` vs `(n)`), and docstrings.
  `check_lemma_map.py` (3b) now requires a `proved` row for each: the gate for landing.
- **Proved, standard axioms only:** S4 `flatQ_spec`, S5 `spanQ_spec` (`8c7ba2e`, about 190 lines:
  a combination of fractions vanishes iff every coefficient row is orthogonal to it, from P11b's
  `coeffRows_sum`; S5 from S4 and `solve_spec`); S2, S3 (`f4f0664`); S0c, S0d, S0e,
  `RatFn.ofPoly_isReduced`, S6c, S6a, S6, S7 (`b19dcf9`). With the obligations proved, `stepFrom`,
  `stepCheck` and `checkTower` themselves, and S6b, C1, C2, depend on the standard axioms only.
- **Remaining `sorry`: H1–H7** (`rischV_*`), the switch's statements. `check_lemma_map.py` lists
  exactly these seven.
- **Changes outside `Risch/Structure/`:** `t_zpow_ne_up` made public in
  `Risch/Tower/RegularIff.lean` (as A2 said; visibility only). In `Statements.lean`, S6c's block
  moved above S6a (order only; the text is unchanged, as the statement check confirms).
- **Lines:** Part A has added 923 lines to `Risch/` (`e803085..b19dcf9`): about 490 for S1 and
  its stages, about 430 for S2–S7 and the obligations; plus the statement test (285) and its control
  (104). S4/S5 stayed far below the 1,600-line trigger.
- **No stop trigger hit:** no new definition, no change to a signed-off statement. New lemmas
  (`coeffRows_comb_eq_zero_iff`, `combQ_snoc`, `D_combQ`, `combQ_neg`, `dvd_denL`, `denL_mul_num`,
  `D_zpow_div`, `logDeriv_radProd`, `radProd_denL_spec`, `TowerRelation.not_isRegularTower`) are
  helpers, not definitions.
- **Next (not started):** H1–H7 and the switch (A3's fates, the rule 14 flips, the corpus run),
  then the landing checklist; landing Part A gets a gating top-level review (rule 10) before
  anything merges to `main` (lead, 2026-11-06).

**The statement check's two known gaps** (lead, 2026-11-06). `Test/Adr6Statements.lean` with
`scripts/test_adr6_statements.py` does **not** detect:
1. **a change of binder kind** (`{n : ℕ}` vs `(n : ℕ)`, or `[inst]` vs `(inst)`): `rfl` on the two
   types ignores binder info, and the applied proof still elaborates;
2. **docstring changes**: only statement texts are copied and compared (the stage statements'
   docstrings already differ, by the lead's optional `hN`/`hreg` remarks).

**Docstrings that differ from the signed-off text** (complete list, compared by hand in the gating
review, L-5; binder kinds were compared too and match everywhere). No statement text changed:
- `exp_step_descent`, `log_step_descent`: the lead's optional `hN`/`hreg` remarks;
- `RatFn.ofPoly_isReduced`, `checkTower_eq_none_iff` (S6b): the word "sorry" removed for the sorry
  scan (`6685b85`);
- `rischV_eq_risch` (H7): follows the text change signed off at the switch;
- `risch_correct_of_check` (C1), changed at the switch and **not recorded until the gating
  review**: "Stated on `risch`; at the switch `risch` becomes `rischV`, which equals it here (H7)"
  became "Stated on `risch`, which since the switch is `rischV`". C1's statement is unchanged.

**H1–H7 proved before the switch** (2026-11-06, `a1c1ca0`): all seven, from S6, S7 and the v1
headlines, with one helper, `risch_ne_invalidTower` (no branch of `risch'` produces
`invalidTower`). **All 29 statements of Appendices A and C are now proved**: 28 depend on
`propext`, `Classical.choice`, `Quot.sound` only, `denL_pos` on `propext`, `Quot.sound`;
`check_lemma_map.py` passes (71 signed-off statements checked).

### The switch needs two signed-off texts changed (stop trigger; for sign-off)

**Signed off by the lead, 2026-11-06 — text changes at the switch:**
- **D4:** `rischV`'s regular branch calls **`risch' T f`** (was `risch T f`; text change, value
  unchanged, since `risch` was `risch'` by `rfl`).
- **H7:** **`rischV_eq_risch (T) (hT : IsRegularTower T) (f) : rischV T f = risch' T f`** (was
  `= risch T f`). `Test/Adr6Statements.lean` matches (and the negative control's H7 perturbation
  follows it).

A3 says that at the switch `risch` becomes `rischV`. Two signed-off texts cannot survive that
literally:
1. **D4, `rischV`'s regular branch is `risch T f`.** With `risch := rischV` this is circular. It
   must call the unchecked run: **`| .regular => risch' T f`**. Before the switch `risch` is
   `risch'` by `rfl` (`Risch/P11b/Switch.lean`), so the definition's *value* is unchanged; only
   its text names the run directly.
2. **H7, `rischV T f = risch T f`** would become `rischV T f = rischV T f`, true and empty. A3's own
   fate table says `risch_eq_risch'` "becomes H7 (`= risch'` on regular towers)". Proposed text:
   **`theorem rischV_eq_risch {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (f : Lvl n) :
   rischV T f = risch' T f`**.

**What else the switch does, all as A3 signed off** (no further text decisions, listed so the
sign-off covers the exact form):
- `def risch` moves out of `Risch/P11b/Switch.lean` into a new module after `Risch/Structure/`
  (it needs `checkTower`): `def risch {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  rischV T f`.
- **Restated without `hreg`** (the v1 text with `(hreg : IsRegularTower T)` deleted, nothing
  else): `risch_sound` (from H1), `risch_ne_internal` (H3), `risch_ne_unknown_of_logTower` (H4),
  `risch_unknown_sound` (H5), `Exp.risch_unknown_iff` (H6). `Test/ExitStatements.lean`'s copies of
  `risch_unknown_iff` **and** `risch_unknown_sound` change with them (A3 names only the first; the
  file holds both).
- **Kept with their texts:** `risch_correct`, `risch_correct_logTower` (with `hreg`; Q2),
  `Exp.risch_cited_undecided`, `Exp.risch_unknown_local_imp`, `Exp.risch_unknown_local_iff`.
- **Lemmas:** `risch_eq_rischP11a` gains `hreg`; `risch_eq_risch'` becomes
  `(hreg : IsRegularTower T) → risch T f = risch' T f` (no longer `rfl`).
- **Callers whose proofs pass `hreg`** to the restated headlines lose that argument (proofs only):
  `Test/IrregularTower.lean`, `Test/Kernel/ExitExamples.lean`, `Test/LocalIffPositive.lean`,
  `Test/P10cAccept.lean`, `Test/P10cProducer.lean`, `Test/P10cTotality.lean`, `Test/Realization.lean`,
  `Test/UnknownIffExample.lean` (to be checked file by file).
- **The two recorded flips** (`Test/IrregularTower.lean`'s last `#guard`, `Scripts/SlowTests.lean`
  line 140): `notElementary` to `invalidTower`.

**Baselines before the switch** (2026-11-06, `structure-descent` at `a1c1ca0`, where `risch` is
still `risch'`; machine load about 0.9):
- **Corpus** (`~/scratch/adr6/corpus/before.json`; script `~/scratch/adr6/corpus/time_corpus.py`:
  the compiled runner per entry under `proclimit`, 120 s, 4 GB, sequential; the full JSON answer of
  each entry is kept for an exact comparison): 170 answered, 2 at the 120 s limit (S-issue23948,
  S-hexp-logx2, both in `notes/p14-slow-inputs.md`); 612 s in total. Slowest answered: R-exp-1161
  91 s, H-nested-exp 76 s, R-exp-1198 72 s, R-exp-1128 44 s, H-unknown-T4 40 s.
- **Kernel examples** (`Test/Kernel/ExitExamples.lean`, `lake env lean` under `proclimit`, 20 GB):
  exit 0, **84 s, 12.6 GB peak** (the suite's figure is about 85 s and 13 GB). Its towers have one
  level, where the v3 review measured `decide +kernel` of `checkTower` at about 2 s.

### The switch (2026-11-06, `structure-descent` at `da9beb8`, `d31088b`)

**Inventory before the switch** (lead's check 2): every signed-off statement naming `risch` and its
fate. All are covered by A3: the five A3 headlines (restated without `hreg`); `risch_correct`,
`risch_correct_logTower` (kept, Q2) and C1/C2; `Exp.risch_cited_undecided` and the local corollary
(kept, re-proved); `Test/ExitStatements.lean`'s copies of `risch_correct` (kept),
`risch_unknown_iff` and `risch_unknown_sound` (follow their originals; A3 names only the first);
`Test/Adr6Statements.lean`'s C1/C2 and H7; the kernel examples (texts unchanged, still true on their
regular towers). ADR 0005's Appendix L.4 and `Risch/Examples/` name only `risch'` or not `risch`.

**Done:** `risch := rischV` in the new `Risch/Structure/Switch.lean`; D4 and H7 with the signed-off
text changes; the headlines with A3's fates (every one depends on `propext`, `Classical.choice`,
`Quot.sound` only); `Risch/P11b/Switch.lean` keeps `risch'_eq_rischP11a` and
`risch'_ne_unknown_of_logTower`; the two recorded flips; callers lose `hreg` (proofs only:
`Test/Kernel/ExitExamples.lean`, `Test/LocalIffPositive.lean`, `Test/UnknownIffExample.lean`);
`Test/StructureCheck.lean`'s guard documenting v1's wrong answer now names the unchecked run
`risch'` (its answer unchanged), with a new guard that `risch` answers `invalidTower` there.
`check_lemma_map.py` passes; the statement negative control passes.

**Checks after the switch:**
- **Kernel examples: pass, 85 s, 12.6 GB** (before: 84 s, 12.6 GB). No slowdown.
- **Corpus: no answer changed** (all 172 entries, full JSON answers compared); total runtime
  612.5 s → 618.6 s (**+1.0%**); **no entry slower by more than 10%**.
- **Full test suite** (`run_tests.py`, before the last fixes): three files failed. Two were fixed
  (the kernel examples' `hreg` arity, the `StructureCheck` guard); **`Test/P10cProducer.lean` is
  left failing (below)**.

**Stopped: four unrecorded changed test expectations (rule 14; lead's stop trigger).**
`Test/P10cProducer.lean`, "The run-level face (v0.5 review L-4): `hreg` is needed for
`risch_ne_unknown_of_logTower`", runs `risch` on the **irregular** log tower `Tc = ℚ(x)(log 1)`:

| line | input | before | after |
|---|---|---|---|
| 221 | `1/t` | `internalError` | `invalidTower` |
| 222 | `1/(t² − 2)` | `internalError` | `invalidTower` |
| 224 | `t` (control) | `integral` | `invalidTower` |
| 225 | `1/x` (control) | `integral` | `invalidTower` |

`invalidTower` is what H2 requires on an irregular tower, and none of the four is an `integral` ↔
`notElementary` flip. But they are not among the two recorded flips, and two of them replace a
correct `integral` (the run refuses an invalid descriptor, design note I-4). The file's purpose (to
show that `hreg` was needed for `risch_ne_unknown_of_logTower`) is also obsolete after the switch,
since H4 drops `hreg`. **For the lead:** record these four as changed expectations and flip them
(proposed: keep the file's run-level demonstration by running `risch'` on `Tc`, which still answers
`internalError`/`integral`, and add guards that `risch` answers `invalidTower`), or decide otherwise.

**Decided by the lead (2026-11-06), done in `a1243ae`:** the file's demonstration moves to the
unchecked run `risch'` (its old answers kept), and new guards check that `risch` answers
`invalidTower` on `Tc` for all four inputs.

**Changed test expectations at the switch (rule 14), complete list.** None is an `integral` ↔
`notElementary` flip.

| test | input | old answer (`risch`) | new answer (`risch`) | note |
|---|---|---|---|---|
| `Test/IrregularTower.lean`, last `#guard` | `κ/(x+1)` on `log x, log x²` | `notElementary` (wrong) | `invalidTower` | recorded before the switch (A4) |
| `Scripts/SlowTests.lean`, `irregular` | the same | `notElementary` (wrong) | `invalidTower` | recorded before the switch (A4) |
| `Test/P10cProducer.lean` | `1/t` on `ℚ(x)(log 1)` | `internalError` | `invalidTower` | **H3's improvement:** `risch_ne_internal` now holds on every tower |
| `Test/P10cProducer.lean` | `1/(t² − 2)` on `ℚ(x)(log 1)` | `internalError` | `invalidTower` | **H3's improvement**, likewise |
| `Test/P10cProducer.lean` | `t` on `ℚ(x)(log 1)` (control) | `integral` | `invalidTower` | a correct answer replaced: the whole input is refused on an irregular tower (I-4) |
| `Test/P10cProducer.lean` | `1/x` on `ℚ(x)(log 1)` (control) | `integral` | `invalidTower` | likewise, although `1/x` does not use the faulty step |

The unchecked run `risch'` keeps all six old answers (the guards on it remain). `StructureCheck`'s
guard documenting v1's wrong answer moved to `risch'` the same way (no answer changed).

### Landing checklist: done (2026-11-06, `structure-descent`); ready for the gating review

- **ADR 0005's stub references** (D4, the S13 row, the P7 plan and row, "P7 status", the P0 file):
  notes beside the signed-off text point to A5 (`cf42d46`).
- **Lemma map:** RISCH-24 is `proved`, naming the landed check and S1–S3; RISCH-90..98 cover Part A;
  `check_lemma_map.py`: 155 proved rows, 71 signed-off statements, **0 warnings**.
- **`RegularIff.lean`'s docstring** points to `Risch/Structure/Check.lean`.
- **A4 steps 6–7:** the switch, the recorded flips and the corpus run (above).
- **T7/T8 refactor** (`5e7f52b`): two tracked cores in `Risch/Monomial/Liouville.lean`
  (`exists_liouville_form_log_tracked`, `_exp_tracked`); T7, T8 and the two tracked lemmas are
  corollaries; `Risch/Structure/ExpModel.lean` (the duplicate) is gone. T7/T8's statements are
  byte-identical.
- **README** (`5ec1e12`): regularity checked, not assumed; `invalidTower`, what it means for users and
  how to fix it; the headlines without `hreg`; the measured cost of the check.
- **Full local suite** on `5ec1e12`: every step passed except the `sorry` scan, which matched the
  word in five docstrings (no placeholder proof). Reworded (`6685b85`); the scan is
  clean, `lake build Risch` passes, and the statement check and its control pass. Tests: 102 files,
  **fail=0** (kernel examples included); axiom audit 5,735 declarations; mutation checks pass.

**Branches:** `adr0006-structure` was merged into `structure-descent` (`f1191f6`), so Part A lands as
one branch. Nothing has merged to `main`. **Next: the gating top-level review (rule 10).**

**After Part A lands (lead, 2026-11-06; proposals for sign-off, no change before):**
1. **Profile the full suite and CI:** wall time, peak memory, CPU use and dependencies per step; a
   parallel plan locally (this machine, 128 GB, budget about 90 GB, leave cores free) and in CI as
   parallel jobs, building once and running independent test steps against that build.
2. **CI changes:** check the plan's monthly CI minutes and usage; propose build caching,
   `cancel-in-progress` off for `main`, optionally CI on a branch before merging; compare (a)
   caching plus parallel jobs on GitHub's machines with (b) a self-hosted runner here (fresh checkout
   per run, ideally in a container, resource limits, possibly the kernel examples), with expected
   run times and monthly minutes. Background: `~/scratch/ci-explainer/REPORT.md`.
3. **The corpus runner prints the `invalidTower` witness and its step index** (gating review L-3;
   a later improvement). `Scripts/ExpCorpus.lean` prints only `{"outcome": "invalidTower"}`; the
   step is the highest generator occurring in the witness (README).
4. **For the lead's sign-off (gating review I-1): drop the redundant `hreg`** from
   `Exp.risch_unknown_local_imp` and `Exp.risch_unknown_local_iff`. Since the switch, `risch`
   never answers `unknown` on an irregular tower (H2), so their hypothesis `h` cannot hold there;
   dropping `hreg` would match the other five headlines. Their statements are signed off, so no
   change before sign-off.
   **Signed off (lead, 2026-11-07) and done** (branch `i1-local-hreg`, merged after Part A): both
   texts lose `(hreg : IsRegularTower T)`, and nothing else changes. The new helper
   `Exp.isRegularTower_of_risch_unknown` (an `unknown` answer implies regularity, from H2) supplies
   it in the proofs. `Test/Adr6Statements.lean` checks both new texts, and
   `scripts/test_adr6_statements.py` adds the negative control "`hreg` put back" (it must fail).
   `Test/UnknownIffExample.lean` drops the argument. ADR 0005's signed-off text has a note beside
   it.

## Review

**Gating review of Part A (2026-11-06, `structure-descent` at `d5ac179`):** a fresh-context
**top-level** review session (`notes/reviews/2026-11-06-partA.md`, verbatim with resolutions) found
**no High and no Medium finding**: every signed-off statement matches its declaration, binder kinds
included; the switch has exactly A3's fates; the corpus answers are unchanged; `checkTower` agreed
with an independent numerical new-constant test on 106 towers. Six Low (L-1 to L-6: stale or
overstated documentation, a test-harness race), four Info. All Low fixed, and I-3; L-3's runner
improvement and I-1 are post-landing items ("After Part A lands", 3 and 4).

**v3 (2026-11-06):** a fresh-context **top-level** review session
(`notes/reviews/2026-11-06-adr0006-v3.md`, verbatim with resolutions and a provenance check) found
no High finding and no counterexample to any S/H/C statement. One Medium (M-1, the `decide` claim
for C1/C2), three Low (L-1 the realization reason, L-2 the risk placement with a transfer
prototype, L-3 page descriptions), five Info. Its verdict: D1–D4, S0a–S7, S6b/S6c, H1–H7 and A5
are right to sign off once M-1's claim is corrected. All resolved in v4.

**v1 (2026-11-05):** a fresh-context review of draft v1 (`notes/reviews/2026-11-05-adr0006.md`, verbatim with
resolutions) found no High finding. It found **one Medium**: M-1, the switch's full list of
headlines, now in A3. It also found four Low (L-1 to L-4, all fixed; L-2 by a definition change in
v2) and five Info. Its verdict: D1–D4 and S0–S7 are right to sign off. It found no counterexample,
and 33 of its 35 adversarial `#guard`s ran and passed; 2 were not run for cost.

## Checklist outputs

**Run 2026-11-06 on draft v5** (v4 plus Appendix C; built against `main` at `5fb3ac3`):
- `lake env lean ~/scratch/adr6/Draft.lean`: exit 0, 0 errors, 8 min 49 s. **All 98 `#guard`s
  pass** (v4's 83 and Appendix C's 15, of which 3 are wrong-sign or wrong-witness negative
  controls). 25 `sorry` declarations: v4's 22 and the three stage statements.
- The failure-site check is unchanged (the stage statements are not failure sites).

**Run 2026-11-06 on draft v4** (built against `main` at `5fb3ac3`):
- `lake env lean ~/scratch/adr6/Draft.lean`: exit 0, 0 errors, 8 min 46 s. All 83 `#guard`s pass;
  22 `sorry` declarations, as in v3. v4 changes no definition or control: only S1's and S2's `hu`
  and docstrings.
- The reviewer's prototype, kept as `~/scratch/adr6/proto/Transfer.lean` (Appendix B):
  `lake env lean`: exit 0; `log_step_transfer` and `log_step_T7` depend on `propext`,
  `Classical.choice` and `Quot.sound` only.
- `~/scratch/adr6/descent/HTNeeded.lean` (for the timebox's T3 criterion): exit 0, 41 s. On the
  irregular `log x, log x²`, `D(κ²) = 0` and `κ² ∉ span_ℚ{t₁, t₂, 1}`; the control `κ` is in the
  span with `r = (−2, 1, 0)`. So S1's `hT` is needed.
- `python3 scripts/check_failure_sites.py notes/decisions/0006-structure-theorems.md --section
  "Pre-sign-off checklist" --draft ~/scratch/adr6/Draft.lean`: `failure-site check passed (9 rows,
  draft /home/claude/scratch/adr6/Draft.lean)`.

**Run 2026-11-06 on draft v3** (built against `main` at `8291991`, in `~/scratch/wt-provenance`):
- `lake env lean ~/scratch/adr6/Draft.lean`: exit 0, 0 errors, 8 min 46 s. **All 83 `#guard`s
  pass** (v2: 40), including every relation control's exact witness, `D a = 0` and `a ∉ ℚ`, the
  rule 9b forgeries, and the `z = 0` cases. The warnings are the 22 `sorry` declarations: the
  statements S0a–S0e, S1–S7 (not S6b, which is proved from S6 and S7), S6c, H1–H7, and
  `RatFn.ofPoly_isReduced`. C1 and C2 have no `sorry` of their own (one line each, from S6).
- Mutation control for the new forgery guards (`~/scratch/adr6/MutantNoRecheck.lean`: `stepFrom`
  without its identity re-check, in both branches, `deriv_eq := sorry`): exit 1. It fails
  **exactly the 10 forgery guards** (the wrong value, zero and wrong sign for `log x²` and
  `exp(x/2)`, the forged "yes" on `log(x+1)` and `exp(x²)`, and the empty `r` with a nonzero
  target), and every other guard still passes. So the forgery guards are what catch a step logic
  that trusts its span answer.
- `python3 scripts/check_failure_sites.py notes/decisions/0006-structure-theorems.md --section
  "Pre-sign-off checklist" --draft ~/scratch/adr6/Draft.lean`:

  ```
  failure-site check passed (9 rows, draft /home/claude/scratch/adr6/Draft.lean)
  ```

**Run 2026-11-05 on draft v2** (v1: 18 `sorry` declarations, the same 40 guards passing):
- `lake env lean ~/scratch/adr6/Draft.lean`: exit 0, 0 errors. All 40 `#guard`s pass. 21 `sorry`
  declarations.
- The review's slow control on v2 (`~/scratch/adr6/l2/SlowV2.lean`): `checkTower` 10.5 s
  (v1: 304 s); the review's `isConst` check passes in 37.6 s. Not re-run on v3: the exp branch's
  computation is unchanged by the `stepFrom` split.
- failure-site check: passed (7 rows).

## Appendix A: the Lean draft v4 (`~/scratch/adr6/Draft_v4.lean`, verbatim; signed off 2026-11-06)

Earlier versions: `~/scratch/adr6/Draft_v1.lean` (reviewed 2026-11-05), `Draft_v2.lean`,
`Draft_v3.lean` (reviewed 2026-11-06). v4 differs from v3 only in S1's and S2's `hu` (dropped) and
in the docstrings of S1, S2, C1 and `TowerCheck.decEqRegular`.

```lean
import Risch

/-!
# ADR 0006 draft v4: the tower-regularity check (Bronstein Ch. 9 by tower descent)

Scratch draft for sign-off. Definitions are executable and tested below. Statements end in
`sorry`. Nothing here is on `main`.

* **D1** `Tower.theta`, `Tower.rad`, `Tower.w`: per step `i`, `θᵢ` (`tᵢ` for `log u`, `b` for
  `exp b`), `ρᵢ` (`u` for `log u`, `tᵢ` for `exp b`) and `wᵢ = Dθᵢ = Dρᵢ/ρᵢ`, all lifted to the
  top level (Bronstein (9.6)–(9.7), p.282).
* **D2** `flatQ`, `spanQ`: exact ℚ-span membership in `Lvl k` (no derivation; any tower).
* **D3** `TowerCheck`, `stepTarget`, `stepFrom`, `stepCheck`, `checkTower`: bottom-up; at the
  first step where `u′/u` (log) or `b′` (exp) lies in the ℚ-span of the `wᵢ` below, a new constant
  built from the span witness. v3: the step logic `stepFrom` takes the span result as an argument,
  so a forged span witness can be fed to it (rule 9b); `stepCheck` feeds it `spanQ`'s answer.
* **D4** `rischV`: `invalidTower` from `checkTower`, else `risch`.
* **S1** `structure_radical` (Thm 9.3.1, constants ℚ, radical form); **S2/S3** Cor. 9.3.1 (i)/(ii)
  on towers; **S4–S7** the specs of D2–D3; **H1–H7** the headlines without `IsRegularTower`;
  **C1/C2** `risch_correct`/`risch_correct_logTower` with `checkTower T = .regular` (v3).
-/

open Risch Risch.Run Risch.Exp Risch.P11b
open scoped Differential

universe u

namespace Risch

/-! ## D1: the step data -/

/-- **D1.** `θᵢ` at the top level: `tᵢ` for a log step, `b` for an exp step `exp b`. -/
def Tower.theta : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log _ _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.theta i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up b) fun i => Lvl.up (T.theta i)

/-- **D1.** `ρᵢ` at the top level: `u` for a log step `log u`, `tᵢ` for an exp step. Then
`wᵢ = Dρᵢ/ρᵢ`. -/
def Tower.rad : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up u) fun i => Lvl.up (T.rad i)
  | _, .snoc T (.exp _) => Fin.lastCases (Lvl.t _) fun i => Lvl.up (T.rad i)

/-- **D1.** `wᵢ` at the top level: `u′/u` for `log u`, `b′` for `exp b` (each computed at its own
level, then lifted). -/
def Tower.w : {n : ℕ} → Tower n → Fin n → Lvl n
  | 0, .base => Fin.elim0
  | _, .snoc T (.log u _) => Fin.lastCases (Lvl.up (T.D u / u)) fun i => Lvl.up (T.w i)
  | _, .snoc T (.exp b) => Fin.lastCases (Lvl.up (T.D b)) fun i => Lvl.up (T.w i)

/-! ## D2: ℚ-span membership -/

/-- **D2.** ℚ-rows of a family: `Σ rⱼ vⱼ = 0` iff `r` is orthogonal to every row (S4). Level 0
clears denominators in `ℚ(x)`; level `k+1` clears them in `Lvl k` and recurses on the rows. -/
def flatQ : (k : ℕ) → {m : ℕ} → (Fin m → Lvl k) → List (Fin m → ℚ)
  | 0, _, v => (coeffRows fun j => (ofL0 (v j)).1).2
  | k + 1, _, v => ((coeffRows fun j => (ofL (v j)).1).2).flatMap (flatQ k)

/-- **D2.** Is `f` in the ℚ-span of `g`? `some r` with `Σ rⱼ gⱼ = f`, or `none` (an inconsistency
of the ℚ-system, S5). Exact on every level; no derivation is used. -/
def spanQ {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) : Option (Fin m → ℚ) :=
  let rows := flatQ k (Fin.snoc g f)
  let A : Array (Array ℚ) := (rows.map fun row => Array.ofFn fun j : Fin m => row j.castSucc).toArray
  let b : Array ℚ := (rows.map fun row => row (Fin.last m)).toArray
  match Linear.solveArr rows.length m A b with
  | .inl x => some (Linear.Arr.toVec m x)
  | .inr _ => none

/-- `Σ rⱼ gⱼ` with rational coefficients. -/
def combQ {k m : ℕ} (r : Fin m → ℚ) (g : Fin m → Lvl k) : Lvl k := ∑ j, (r j : Lvl k) * g j

/-! ## D3: the tower check -/

/-- **D3.** The tower check's answer: regular, a witnessed new constant, or a failed internal
check (proved impossible, S7). -/
inductive TowerCheck {n : ℕ} (T : Tower n) where
  | regular
  | relation (w : TowerRelation T)
  | failed

/-- A new constant stays a new constant one level up. -/
def TowerRelation.up {n : ℕ} {T : Tower n} (s : Step n) (w : TowerRelation T) :
    TowerRelation (T.snoc s) where
  a := Lvl.up w.a
  deriv_eq := by rw [Tower.D_up, w.deriv_eq, map_zero]
  not_rat q h := w.not_rat q (Lvl.up_injective (by rw [h, map_ratCast]))

/-- The common denominator of a rational vector. -/
def denL {m : ℕ} (r : Fin m → ℚ) : ℕ := (List.finRange m).foldr (fun j acc => Nat.lcm (r j).den acc) 1

theorem denL_pos {m : ℕ} (r : Fin m → ℚ) : 0 < denL r := by
  unfold denL
  induction (List.finRange m) with
  | nil => exact Nat.one_pos
  | cons j l ih => exact Nat.lcm_pos (r j).den_pos ih

/-- `∏ ρⱼ^{eⱼ}` with integer exponents. -/
def radProd {k m : ℕ} (e : Fin m → ℤ) (ρ : Fin m → Lvl k) : Lvl k := ∏ j, ρ j ^ e j

/-- A polynomial over denominator `1` is reduced (obligation; `sorry` in the draft). -/
theorem RatFn.ofPoly_isReduced {K : Type} [Field K] [DecidableEq K] (p : Poly K) :
    (RatFn.ofPoly p).IsReduced := sorry

/-- **The exp witness `tᴺ/z`, built as the polynomial `z⁻¹·Xᴺ`** (review L-2: `Frac` powers
normalize at every product; building `t¹⁵` at level 3 that way took 229 s, this takes about 6 s). -/
def expWitness {k : ℕ} (N : ℕ) (z : Lvl k) : Lvl (k + 1) :=
  toL (⟨RatFn.ofPoly (CompPoly.CPolynomial.monomial N z⁻¹), RatFn.ofPoly_isReduced _⟩ :
    Frac (Lvl k))

/-- **S0d.** The witness is `tᴺ/z`. (v3: no `z ≠ 0`. At `z = 0` both sides are `0`: `0⁻¹ = 0`,
`monomial N 0 = 0`, and `tᴺ/0 = 0`; `#guard`ed below.) -/
theorem expWitness_eq {k : ℕ} (N : ℕ) (z : Lvl k) :
    expWitness N z = Lvl.t k ^ N / Lvl.up z := sorry

/-- **S0c.** If `N·b′ = z′/z` one level down, then `tᴺ/z` is a constant of `T.snoc (exp b)`.
(Used inside `stepFrom`; review L-2. v3: no `z ≠ 0`; at `z = 0` the witness is `0` by S0d.) -/
theorem D_expWitness_eq_zero {k : ℕ} (T : Tower k) (b : Lvl k) (N : ℕ) (z : Lvl k)
    (h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitness N z) = 0 := sorry

/-- **S0e.** The exp witness is not rational: `tᴺ = up(q·z)` is impossible for `N ≠ 0`
(transcendence of `t`; `t_zpow_ne_up`, now `private` in `Risch/Tower/RegularIff.lean`, made
public), and `tᴺ/z ≠ 0` for `z ≠ 0`. This is `stepFrom`'s exp-branch `not_rat` obligation (v3). -/
theorem expWitness_not_rat {k : ℕ} (N : ℕ) (hN : N ≠ 0) (z : Lvl k) (hz : z ≠ 0) (q : ℚ) :
    expWitness N z ≠ (q : Lvl (k + 1)) := sorry

/-- **D3.** What a step asks the span: `u′/u` for `log u`, `b′` for `exp b`. -/
def stepTarget {k : ℕ} (T : Tower k) : Step k → Lvl k
  | .log u _ => T.D u / u
  | .exp b => T.D b

/-- **D3, the step logic**, given the span result `r?` for `stepTarget T s` (v3: an argument, so a
forged span answer can be fed in, rule 9b). `none` means "not in the span": `regular`. A `some r`
is re-checked: the identity is decided before any `relation` is built, and a wrong `r` gives
`failed` (S6c). -/
def stepFrom {k : ℕ} (T : Tower k) : (s : Step k) → Option (Fin k → ℚ) → TowerCheck (T.snoc s)
  | _, none => .regular
  | .log u _, some r =>
      let v := combQ r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := Lvl.t k - Lvl.up v
            deriv_eq := by rw [map_sub, Tower.D_log_t, Tower.D_up, h, sub_self]
            not_rat := fun q hq => Lvl.t_ne_up (v + (q : Lvl k))
              (by rw [map_add, map_ratCast, ← hq]; ring) }
      else .failed
  | .exp b, some r =>
      let N : ℕ := denL r
      let z := radProd (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        -- the identity `N·b′ = z′/z` is decided one level down (review L-2: deciding
        -- `D(tᴺ/z) = 0` at the top level took 304 s on a 3-level control); S0c turns it into
        -- `D(tᴺ/z) = 0`
        if h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z then
          .relation
            { a := expWitness N z
              deriv_eq := D_expWitness_eq_zero T b N z h
              not_rat := expWitness_not_rat N (denL_pos r).ne' z hz }
        else .failed
      else .failed

/-- **D3, one step**, on a tower already known to be regular: is `T.snoc s` regular? -/
def stepCheck {k : ℕ} (T : Tower k) (s : Step k) : TowerCheck (T.snoc s) :=
  stepFrom T s (spanQ T.w (stepTarget T s))

/-- **D3.** The tower check, bottom-up: the first irregular step gives the witness. -/
def checkTower : {n : ℕ} → (T : Tower n) → TowerCheck T
  | 0, .base => .regular
  | _, .snoc T s =>
    match checkTower T with
    | .relation w => .relation (w.up s)
    | .failed => .failed
    | .regular => stepCheck T s

/-- **D4.** `risch` with the tower check: `invalidTower` on an irregular tower, else the P11b run. -/
def rischV {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match checkTower T with
  | .relation w => .invalidTower w
  | .failed => .unknown .internalError
  | .regular => risch T f

/-! ## Statements for sign-off -/

section Headlines

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S0a.** `wᵢ` is the derivative of `θᵢ`. -/
theorem Tower.D_theta {n : ℕ} (T : Tower n) (i : Fin n) : T.D (T.theta i) = T.w i := sorry

/-- **S0b.** `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0`. -/
theorem Tower.rad_spec {n : ℕ} (T : Tower n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i := sorry

/-- **S1 (Thm 9.3.1, p.283, radical form, constants ℚ; by tower descent).** On a regular tower,
if `N·Dv = Du/u` with `N ≠ 0`, then `v + Σ rᵢθᵢ ∈ ℚ` for some `r ∈ ℚⁿ`. (v4: no `u ≠ 0`; at
`u = 0`, `Du/u = 0`, so `v ∈ ℚ` by regularity and `r = 0` works; v3 review I-1.) -/
theorem structure_radical {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (N : ℤ) (hN : N ≠ 0)
    (v u : Lvl n) (h : (N : Lvl n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta = (q : Lvl n) := sorry

/-- **S2 (Cor. 9.3.1 (i), p.284, on towers).** On a regular tower, `u′/u` is a derivative iff it is
a ℚ-combination of the `wᵢ`. (v4: no `u ≠ 0`; at `u = 0` both sides hold, with `v = 0` and
`r = 0`; v3 review I-1.) -/
theorem logDeriv_isDeriv_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (u : Lvl n) :
    (∃ v : Lvl n, T.D v = T.D u / u) ↔ ∃ r : Fin n → ℚ, T.D u / u = combQ r T.w := sorry

/-- **S3 (Cor. 9.3.1 (ii), p.284, on towers).** On a regular tower, `b′` is the logarithmic
derivative of a radical iff it is a ℚ-combination of the `wᵢ`. -/
theorem deriv_isLogDerivRadical_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (b : Lvl n) :
    (letI : Differential (Lvl n) := ⟨T.D⟩; IsLogDerivRadical (T.D b)) ↔
      ∃ r : Fin n → ℚ, T.D b = combQ r T.w := sorry

/-- **S4.** The rows of `flatQ` are exactly the ℚ-relations of the family. -/
theorem flatQ_spec (k : ℕ) {m : ℕ} (v : Fin m → Lvl k) (r : Fin m → ℚ) :
    combQ r v = 0 ↔ ∀ row ∈ flatQ k v, ∑ j, r j * row j = 0 := sorry

/-- **S5.** `spanQ` is exact, on every level. -/
theorem spanQ_spec {k m : ℕ} (g : Fin m → Lvl k) (f : Lvl k) :
    (∀ r, spanQ g f = some r → combQ r g = f) ∧
    (spanQ g f = none → ∀ r : Fin m → ℚ, combQ r g ≠ f) := sorry

/-- **S6a.** One step, over a regular tower: `regular` iff the extended tower is regular, and never
`failed`. (Over an irregular tower the answer says nothing; `checkTower` never asks then.) -/
theorem stepCheck_spec {k : ℕ} (T : Tower k) (hT : IsRegularTower T) (s : Step k) :
    (stepCheck T s = .regular ↔ IsRegularTower (T.snoc s)) ∧ stepCheck T s ≠ .failed := sorry

/-- **S6.** The check answers `regular` exactly on regular towers. -/
theorem checkTower_regular_iff {n : ℕ} (T : Tower n) :
    checkTower T = .regular ↔ IsRegularTower T := sorry

/-- **S7.** The check never fails. -/
theorem checkTower_ne_failed {n : ℕ} (T : Tower n) : checkTower T ≠ .failed := sorry

/-- **S6c (v3).** The step logic accepts exactly correct span witnesses, on **any** tower: it
answers `relation` on `some r` iff `Σ rᵢwᵢ` is the step's target. So a forged `r` gives `failed`
(rule 9b), never `relation`. -/
theorem stepFrom_relation_iff {k : ℕ} (T : Tower k) (s : Step k) (r : Fin k → ℚ) :
    (∃ w, stepFrom T s (some r) = .relation w) ↔ combQ r T.w = stepTarget T s := sorry

/-- ADR 0005's `Option`-valued view of the check (S13's signed-off signature). -/
def TowerCheck.toOption {n : ℕ} {T : Tower n} : TowerCheck T → Option (TowerRelation T)
  | .relation w => some w
  | _ => none

/-- **S6b (v3).** ADR 0005's signed-off `checkTower_eq_none_iff`, verbatim up to `toOption`. It
follows from S6 and S7 (proved here from them, no `sorry` of its own). -/
theorem checkTower_eq_none_iff {n : ℕ} (T : Tower n) :
    (checkTower T).toOption = none ↔ IsRegularTower T := by
  rw [← checkTower_regular_iff]
  have hf := checkTower_ne_failed T
  cases h : checkTower T with
  | regular => simp [TowerCheck.toOption]
  | relation w => simp [TowerCheck.toOption]
  | failed => exact absurd h hf

/-- `checkTower T = .regular` is decidable. C1/C2's hypothesis can be discharged by
`decide +kernel` on towers of up to 2 levels (measured: 2–21 s, up to 7.1 GB); it fails on 3-level
towers, and plain `decide` never works (v3 review M-1). -/
instance TowerCheck.decEqRegular {n : ℕ} {T : Tower n} (c : TowerCheck T) :
    Decidable (c = .regular) :=
  match c with
  | .regular => isTrue rfl
  | .relation _ => isFalse (fun h => by cases h)
  | .failed => isFalse (fun h => by cases h)

/-- **H1 (`risch_sound` without `IsRegularTower`).** Every answer holds in every realization. -/
theorem rischV_sound {n : ℕ} (T : Tower n) (f : Lvl n) (ρ : Realization T C L) :
    (rischV T f).Holds ρ := sorry

/-- **H2.** `invalidTower` exactly on irregular towers. -/
theorem rischV_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischV T f = .invalidTower w) ↔ ¬ IsRegularTower T := sorry

/-- **H3 (`risch_ne_internal` without `IsRegularTower`).** -/
theorem rischV_ne_internal {n : ℕ} (T : Tower n) (f : Lvl n) :
    rischV T f ≠ .unknown .notYetImplemented ∧ rischV T f ≠ .unknown .internalError := sorry

/-- **H4 (`risch_ne_unknown_of_logTower` without `IsRegularTower`).** -/
theorem rischV_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (f : Lvl n)
    (r : UnknownReason T) : rischV T f ≠ .unknown r := sorry

/-- **H5 (`risch_unknown_sound` without `IsRegularTower`).** -/
theorem rischV_unknown_sound {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (hno : ∀ q ∈ qs, ¬ q.Holds) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- **H6 (`risch_unknown_iff` without `IsRegularTower`).** -/
theorem rischV_unknown_iff {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : rischV T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

/-- **H7.** On a regular tower `rischV` is `risch` (so every v1 headline carries over). -/
theorem rischV_eq_risch {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (f : Lvl n) :
    rischV T f = risch T f := sorry

end Headlines

/-- **C1 (v3).** `risch_correct` with the hypothesis `checkTower T = .regular` in place of
`IsRegularTower T` (by S6). Stated on `risch`; at the switch `risch` becomes `rischV`, which equals
it here (H7). The hypothesis is decided by `decide +kernel` on towers of up to 2 levels only (v4,
review M-1). -/
theorem risch_correct_of_check {n : ℕ} (T : Tower n) (hc : checkTower T = .regular) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  risch_correct T ((checkTower_regular_iff T).mp hc) f C

/-- **C2 (v3).** `risch_correct_logTower` with `checkTower T = .regular` in place of
`IsRegularTower T`. -/
theorem risch_correct_logTower_of_check {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hc : checkTower T = .regular) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  risch_correct_logTower T hT ((checkTower_regular_iff T).mp hc) f C

end Risch

/-! ## Controls (pre-sign-off checklist items 2–3, 5) -/

namespace Risch.Adr6Test

open Risch

def kindC {n : ℕ} {T : Tower n} : TowerCheck T → String
  | .regular => "regular"
  | .relation _ => "relation"
  | .failed => "failed"

/-- The witness, as the new constant itself. -/
def relA {n : ℕ} {T : Tower n} : TowerCheck T → Option (Lvl n)
  | .relation w => some w.a
  | _ => none

/-- Is the witness a constant? Decides `T.D a = 0` at the witness's own level. -/
def relConst {n : ℕ} {T : Tower n} : TowerCheck T → Bool
  | .relation w => decide (T.D w.a = 0)
  | _ => false

/-- Is `a` outside `ℚ`? `a ∈ ℚ` iff `a ∈ span_ℚ{1}` (S5). -/
def notRat {n : ℕ} (a : Lvl n) : Bool := (spanQ ![(1 : Lvl n)] a).isNone

/-- Is the witness not rational? -/
def relNotRat {n : ℕ} {T : Tower n} : TowerCheck T → Bool
  | .relation w => notRat w.a
  | _ => false

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def B : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
theorem hx : x ≠ 0 := Lvl.x_ne_zero 0
def X : Lvl 1 := Lvl.up x
def t1 : Lvl 1 := Lvl.t 0
theorem X_ne : X ≠ 0 := (map_ne_zero _).mpr hx

/-! ### D1 and D2 on small cases -/

def TL : Tower 1 := B.snoc (.log x hx)          -- ℚ(x)(log x)
def TE : Tower 1 := B.snoc (.exp x)             -- ℚ(x)(eˣ)
#guard TL.w 0 == 1 / X
#guard TE.w 0 == 1
#guard TL.theta 0 == t1
#guard TE.theta 0 == X
#guard decide (TL.D (TL.theta 0) = TL.w 0)
#guard decide (TE.D (TE.rad 0) = TE.w 0 * TE.rad 0)
-- spanQ: honest yes, honest no, zero target, empty family
#guard (spanQ TL.w (2 / X)).map (fun r => r 0) == some 2
#guard (spanQ TL.w (1 / (X + 1))) == none
#guard (spanQ TE.w (2 * X)).isNone
#guard (spanQ TL.w 0).map (fun r => r 0) == some 0
#guard (spanQ (k := 0) (Fin.elim0) (0 : Lvl 0)).isSome
#guard (spanQ (k := 0) (Fin.elim0) (1 : Lvl 0)).isNone
-- negative control: 1 = x·(1/x), a non-rational multiple of w₀
#guard (spanQ TL.w (1 : Lvl 1)).isNone

/-! ### The control helpers have their own controls -/

#guard notRat t1                                  -- log x is not rational
#guard !notRat (3 : Lvl 1)                        -- 3 is
#guard !notRat (0 : Lvl 1)                        -- 0 is
#guard !notRat (Lvl.up (Lvl.up (1 / 2 : Lvl 0)) : Lvl 2)   -- 1/2, lifted twice, is
#guard !(decide (TL.D t1 = 0))                    -- `relConst`'s test rejects a non-constant
#guard !(relConst (checkTower TL)) && !(relNotRat (checkTower TL))   -- `regular` gives false

/-! ### D3: negative controls (irregular). Each checks the exact witness `a`, that `D a = 0`
(decided at its level), and that `a ∉ ℚ` (v3, review of the controls) -/

-- exp 0: t′ = 0; r is empty, so N = 1, z = 1, a = t
def T_exp0 : Tower 1 := B.snoc (.exp 0)
#guard relA (checkTower T_exp0) == some (Lvl.t 0 ^ 1 / Lvl.up 1)
#guard relConst (checkTower T_exp0) && relNotRat (checkTower T_exp0)
-- log 1: t′ = 0; r is empty, so v = 0, a = t
def T_log1 : Tower 1 := B.snoc (.log 1 one_ne_zero)
#guard relA (checkTower T_log1) == some (Lvl.t 0 - Lvl.up 0)
#guard relConst (checkTower T_log1) && relNotRat (checkTower T_log1)
-- exp c, c ∈ ℚ: t′ = 0; a = t
def T_expc : Tower 1 := B.snoc (.exp 3)
#guard relA (checkTower T_expc) == some (Lvl.t 0 ^ 1 / Lvl.up 1)
#guard relConst (checkTower T_expc) && relNotRat (checkTower T_expc)
-- log x, log x²: κ = t₂ − 2t₁ (Test/IrregularTower.lean)
def T_logx2 : Tower 2 := TL.snoc (.log (X ^ 2) (pow_ne_zero _ X_ne))
#guard relA (checkTower T_logx2) == some (Lvl.t 1 - Lvl.up (2 * t1))
#guard relConst (checkTower T_logx2) && relNotRat (checkTower T_logx2)
-- log x, log x (a repeated step): t₂ − t₁
def T_logxx : Tower 2 := TL.snoc (.log X X_ne)
#guard relA (checkTower T_logxx) == some (Lvl.t 1 - Lvl.up t1)
#guard relConst (checkTower T_logxx) && relNotRat (checkTower T_logxx)
-- exp x, exp(x/2): t₂²/t₁
def T_exphalf : Tower 2 := TE.snoc (.exp (X / 2))
#guard relA (checkTower T_exphalf) == some (Lvl.t 1 ^ 2 / Lvl.up t1)
#guard relConst (checkTower T_exphalf) && relNotRat (checkTower T_exphalf)
-- exp x, exp(−x): t₂·t₁ (a negative exponent)
def T_expneg : Tower 2 := TE.snoc (.exp (-X))
#guard relA (checkTower T_expneg) == some (Lvl.t 1 ^ 1 / Lvl.up (t1 ^ (-1 : ℤ)))
#guard relConst (checkTower T_expneg) && relNotRat (checkTower T_expneg)
-- log x, exp(log x): t₂/x
def T_explog : Tower 2 := TL.snoc (.exp t1)
#guard relA (checkTower T_explog) == some (Lvl.t 1 / Lvl.up X)
#guard relConst (checkTower T_explog) && relNotRat (checkTower T_explog)
-- log x, exp(log(x)/2): t₂²/x (the review's example)
def T_explog2 : Tower 2 := TL.snoc (.exp (t1 / 2))
#guard relA (checkTower T_explog2) == some (Lvl.t 1 ^ 2 / Lvl.up X)
#guard relConst (checkTower T_explog2) && relNotRat (checkTower T_explog2)
-- exp x, log(eˣ): t₂ − x
def T_logexp : Tower 2 := TE.snoc (.log t1 (Lvl.t_ne_zero 0))
#guard relA (checkTower T_logexp) == some (Lvl.t 1 - Lvl.up X)
#guard relConst (checkTower T_logexp) && relNotRat (checkTower T_logexp)
-- an irregular step below a regular one: the witness is lifted
def T_lift : Tower 3 := T_logx2.snoc (.exp (Lvl.up (Lvl.up x)))
#guard relA (checkTower T_lift) == some (Lvl.up (Lvl.t 1 - Lvl.up (2 * t1)))
#guard relConst (checkTower T_lift) && relNotRat (checkTower T_lift)

/-! ### Rule 9b: forged span results fed to the step logic give `failed`, never `relation` (v3)

`stepFrom` is the step logic with the span answer as an argument. The honest `r` is shown first in
each group, then the forgeries: wrong value, zero, wrong sign, and a forged "yes" on a regular
step. -/

-- log x², over log x: honest r = 2
#guard relA (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![2])) == some (Lvl.t 1 - Lvl.up (2 * t1))
#guard relConst (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![2]))
#guard relNotRat (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![2]))
#guard kindC (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![3])) == "failed"
#guard kindC (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![0])) == "failed"
#guard kindC (stepFrom TL (.log (X ^ 2) (pow_ne_zero _ X_ne)) (some ![-2])) == "failed"
-- exp(x/2), over eˣ: honest r = 1/2
#guard relA (stepFrom TE (.exp (X / 2)) (some ![1 / 2])) == some (Lvl.t 1 ^ 2 / Lvl.up t1)
#guard relConst (stepFrom TE (.exp (X / 2)) (some ![1 / 2]))
#guard relNotRat (stepFrom TE (.exp (X / 2)) (some ![1 / 2]))
#guard kindC (stepFrom TE (.exp (X / 2)) (some ![1])) == "failed"
#guard kindC (stepFrom TE (.exp (X / 2)) (some ![0])) == "failed"
#guard kindC (stepFrom TE (.exp (X / 2)) (some ![-1 / 2])) == "failed"
-- forged "yes" on regular steps
#guard kindC (stepFrom TL (.log (X + 1) (by decide +kernel)) (some ![1])) == "failed"
#guard kindC (stepFrom TE (.exp (X ^ 2)) (some ![2])) == "failed"
#guard kindC (stepFrom B (.exp x) (some Fin.elim0)) == "failed"       -- empty r, target 1
#guard kindC (stepFrom B (.log x hx) (some Fin.elim0)) == "failed"    -- empty r, target 1/x
-- the honest empty-r case still gives `relation` (exp 0, log 1)
#guard relA (stepFrom B (.exp 0) (some Fin.elim0)) == some (Lvl.t 0 ^ 1 / Lvl.up 1)
#guard relConst (stepFrom B (.exp 0) (some Fin.elim0)) && relNotRat (stepFrom B (.exp 0) (some Fin.elim0))
#guard relA (stepFrom B (.log 1 one_ne_zero) (some Fin.elim0)) == some (Lvl.t 0 - Lvl.up 0)
#guard relConst (stepFrom B (.log 1 one_ne_zero) (some Fin.elim0)) &&
  relNotRat (stepFrom B (.log 1 one_ne_zero) (some Fin.elim0))

/-! ### S0c/S0d at `z = 0` (v3: `hz` dropped): the witness is `0`, and so is `tᴺ/0` -/

#guard expWitness 3 (0 : Lvl 0) == 0
#guard expWitness 3 (0 : Lvl 0) == Lvl.t 0 ^ 3 / Lvl.up 0
#guard expWitness 2 (0 : Lvl 1) == Lvl.t 1 ^ 2 / Lvl.up 0
#guard expWitness 2 (X + 1) == Lvl.t 1 ^ 2 / Lvl.up (X + 1)   -- an honest z
#guard expWitness 0 (X + 1) == 1 / Lvl.up (X + 1)             -- N = 0
-- `RatFn.ofPoly_isReduced` on the polynomials `expWitness` builds, including the zero one
#guard decide (RatFn.ofPoly (CompPoly.CPolynomial.monomial 3 (0 : Lvl 0))).IsReduced
#guard decide (RatFn.ofPoly (CompPoly.CPolynomial.monomial 2 ((X + 1)⁻¹ : Lvl 1))).IsReduced

/-! ### D3: honest controls (regular) -/

#guard kindC (checkTower B) == "regular"
#guard kindC (checkTower TL) == "regular"
#guard kindC (checkTower TE) == "regular"
-- log x, log(x+1)
def T_logx1 : Tower 2 := TL.snoc (.log (X + 1) (by decide +kernel))
#guard kindC (checkTower T_logx1) == "regular"
-- exp x, exp(x²)
def T_expx2 : Tower 2 := TE.snoc (.exp (X ^ 2))
#guard kindC (checkTower T_expx2) == "regular"
-- exp x, log(eˣ + 1) (log over exp)
def T_logexp1 : Tower 2 := TE.snoc (.log (t1 + 1) (by decide +kernel))
#guard kindC (checkTower T_logexp1) == "regular"
-- log x, xˣ = exp(x·log x)
def T_xx : Tower 2 := TL.snoc (.exp (X * t1))
#guard kindC (checkTower T_xx) == "regular"

/-! ### Item 2, outside the call-site shape: `stepCheck` over an irregular tower

`stepCheck_spec` assumes the tower below is regular. Over `T_logx2` (irregular) the step
`exp x` alone looks regular, although the extended tower is not: the hypothesis is needed, and
`checkTower` never asks `stepCheck` above an irregular level. -/
#guard kindC (stepCheck T_logx2 (.exp (Lvl.up X))) == "regular"
#guard relA (checkTower (T_logx2.snoc (.exp (Lvl.up X)))) == some (Lvl.up (Lvl.t 1 - Lvl.up (2 * t1)))
#guard relConst (checkTower (T_logx2.snoc (.exp (Lvl.up X))))
#guard relNotRat (checkTower (T_logx2.snoc (.exp (Lvl.up X))))

/-! ### Path test (checklist item 5): `rischV` on the irregular tower of `Test/IrregularTower.lean`
answers `invalidTower`; on a regular tower it is `risch`. -/

def κ : Lvl 2 := Lvl.t 1 - 2 * Lvl.up t1
#guard kind (risch T_logx2 (κ / (Lvl.up X + 1))) == "notElementary"     -- v1's wrong answer
#guard kind (rischV T_logx2 (κ / (Lvl.up X + 1))) == "invalidTower"     -- fixed
#guard kind (rischV TL t1) == "integral"                                -- ∫ log x
#guard kind (rischV TE (Lvl.t 0 / X)) == "notElementary"                 -- ∫ eˣ/x

end Risch.Adr6Test
```

## Appendix B: the one-step transfer prototype (by the v3 reviewer)

Written by the fresh-context reviewer of draft v3 (`notes/reviews/2026-11-06-adr0006-v3.md`,
item 7), as `~/scratch/review-adr6v3/proto/Transfer.lean`. Kept unchanged, with an attribution
header added, as `~/scratch/adr6/proto/Transfer.lean`: the starting point for component 3 (stages
T0 and T1 of the timebox). Not signed off and not part of Part A's statements.

```lean
/- Starting point for the ADR 0006 component-3 work (S1 by descent).
Written by the fresh-context reviewer of ADR 0006 draft v3 (top-level review session, 2026-11-06;
report: notes/reviews/2026-11-06-adr0006-v3.md, item 7). Copied unchanged from
~/scratch/review-adr6v3/proto/Transfer.lean; only this header comment was added. -/
import Risch
/-! Review prototype (ADR 0006 v3 review, item 7): the single-step Lvl → RatFunc transfer
that S1's log step needs, ending in exactly T7's hypothesis shape. -/
open Risch Risch.Exp Risch.Exp.OracleSpec Polynomial
open scoped Differential

namespace ReviewProto

local notation "φ" => algebraMap (Lvl _)[X] (RatFunc (Lvl _))

/-- S1's log-step hypothesis `N·Dv = Du/u` at level `n+1`, carried to the model
`RatFunc (Lvl n)` with Phase 2's monomial derivation, in T7's shape (`A = 0`, one log term). -/
theorem log_step_transfer {n : ℕ} (T' : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1)) (hu : u ≠ 0)
    (h : (N : Lvl (n + 1)) * (T'.snoc (.log u0 hu0)).D v = (T'.snoc (.log u0 hu0)).D u / u) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    algebraMap (Lvl n) (RatFunc (Lvl n)) 0 =
      ∑ _x : Unit, algebraMap (Lvl n) (RatFunc (Lvl n)) ((N : Lvl n)⁻¹) *
        (monomialDerivation (φ (C (T'.D u0 / u0))) (Frac.toRF (ofL u)) / Frac.toRF (ofL u)) +
      monomialDerivation (φ (C (T'.D u0 / u0))) (Frac.toRF (ofL (-v))) := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hD : ∀ f : Lvl (n + 1), Frac.toRF ((T'.snoc (.log u0 hu0)).D f) =
      monomialDerivation (φ (C (T'.D u0 / u0))) (Frac.toRF (ofL f)) := by
    intro f
    show Frac.toRF (Frac.derivation (CompPoly.CPolynomial.C (T'.D u0 / u0)) (ofL f)) = _
    rw [Frac.toRF_derivation, monomialDerivation_apply, Frac.tpRF_C]
    rfl
  have h2 : (N : RatFunc (Lvl n)) * monomialDerivation (φ (C (T'.D u0 / u0)))
      (Frac.toRF (ofL v)) = monomialDerivation (φ (C (T'.D u0 / u0))) (Frac.toRF (ofL u)) /
      Frac.toRF (ofL u) := by
    have h1 : Frac.toRFHom ((N : Frac (Lvl n)) * ofL ((T'.snoc (.log u0 hu0)).D v)) =
        Frac.toRFHom (ofL ((T'.snoc (.log u0 hu0)).D u) / ofL u) :=
      congrArg (Frac.toRFHom (K := Lvl n)) h
    rw [map_mul, map_div₀, map_intCast] at h1
    rw [← hD, ← hD]
    exact h1
  have hu' : Frac.toRF (ofL u) ≠ 0 := toRF_ne_zero' hu
  have hN' : (N : RatFunc (Lvl n)) ≠ 0 := by exact_mod_cast hN
  have hneg : Frac.toRF (ofL (-v)) = -Frac.toRF (ofL v) := by
    show Frac.toRFHom (-v) = -Frac.toRFHom v; exact map_neg _ _
  rw [Fintype.sum_unique, map_zero, hneg, map_neg, ← h2]
  simp only [map_intCast, map_inv₀]
  field_simp
  ring

/-- The transfer feeds T7 on `Lvl` directly, with `hnc` from regularity. T7's conclusion is
untracked: it forgets `v` (what S1 needs is the tracked version). -/
theorem log_step_T7 {n : ℕ} (T' : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T'.snoc (.log u0 hu0)))
    (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1)) (hu : u ≠ 0)
    (h : (N : Lvl (n + 1)) * (T'.snoc (.log u0 hu0)).D v = (T'.snoc (.log u0 hu0)).D u / u) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    ∃ (ι₀ : Type) (_ : Fintype ι₀) (c₀ : ι₀ → Lvl n) (_ : ∀ x, (c₀ x)′ = 0)
      (u₀ : ι₀ → Lvl n) (v₀ : Lvl n), (0 : Lvl n) = ∑ x, c₀ x * Differential.logDeriv (u₀ x) + v₀′ := by
  letI : Differential (Lvl n) := ⟨T'.D⟩
  have hnc := hnc_of_regular T' (.log u0 hu0) hreg (CompPoly.CPolynomial.C (T'.D u0 / u0))
    (fun f => rfl)
  rw [CompPoly.CPolynomial.C_toPoly] at hnc
  have hc : ∀ _x : Unit, ((N : Lvl n)⁻¹)′ = 0 := fun _ => by
    have hN0 : ((N : Lvl n))′ = 0 := by
      show T'.D (N : Lvl n) = 0
      have := T'.D.map_algebraMap N; simp
    rw [Derivation.leibniz_inv, hN0]; simp
  exact exists_liouville_form_log (a := T'.D u0 / u0) (b := u0) rfl hnc 0
    (fun _ => (N : Lvl n)⁻¹) hc (fun _ => Frac.toRF (ofL u)) (Frac.toRF (ofL (-v)))
    (log_step_transfer T' u0 hu0 N hN v u hu h)
end ReviewProto

#print axioms ReviewProto.log_step_transfer
#print axioms ReviewProto.log_step_T7
```

## Appendix C: the descent stage statements (draft v5; for sign-off before T0)

The part of `~/scratch/adr6/Draft.lean` (v5) that is not in v4 (Appendix A), verbatim: the three
stage statements, placed just before S1, and their sanity instances, at the end of the test
section. Everything else in v5 is v4 unchanged.

```lean
/-! ## Descent stages for S1 (the 9.3.1 timebox, T0–T2; v5, for sign-off before T0)

S1 is proved by induction on the top step. Each stage statement takes S1's hypothesis
`N·Dv = Du/u` at level `n+1`, over a regular `T.snoc s`, and returns the form of `v` (and of `u`
when `u ≠ 0`) one level down, with a descended equation in S1's own shape, so that the induction
hypothesis applies to it directly. -/

/-- **T0: the exp step** (open risk 3). Over a regular `T.snoc (exp b)`: `v` lies in the level
below, `u` is `w·tᵉ` up to the lift, and `v₀ − (e/N)·b` satisfies S1's hypothesis one level down
**with the same `N`** and `u₀ = w`. In S1's induction, `r_n = −e/N`. -/
theorem exp_step_descent {n : ℕ} (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.exp b)).D v = (T.snoc (.exp b)).D u / u) :
    ∃ (v₀ w : Lvl n) (e : ℤ), v = Lvl.up v₀ ∧ w ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up w * Lvl.t n ^ e) ∧
      (N : Lvl n) * T.D (v₀ - (((e : ℚ) / N : ℚ) : Lvl n) * b) = T.D w / w := sorry

/-- **T1: the log step, tracked** (open risk 1). Over a regular `T.snoc (log u0)`: `v = c·t + v₀`
with `c ∈ ℚ`, `u` lies in the level below, and `v₀` satisfies S1's hypothesis one level down
**with `N` multiplied by `c`'s denominator** (`M = c.den·N`) and `u₀ = u₁^{c.den}·u0^{−N·c.num}`.
In S1's induction, `r_n = −c`. -/
theorem log_step_descent {n : ℕ} (T : Tower n) (u0 : Lvl n) (hu0 : u0 ≠ 0)
    (hreg : IsRegularTower (T.snoc (.log u0 hu0))) (N : ℤ) (hN : N ≠ 0) (v u : Lvl (n + 1))
    (h : (N : Lvl (n + 1)) * (T.snoc (.log u0 hu0)).D v = (T.snoc (.log u0 hu0)).D u / u) :
    ∃ (c : ℚ) (v₀ u₁ : Lvl n), v = (c : Lvl (n + 1)) * Lvl.t n + Lvl.up v₀ ∧ u₁ ≠ 0 ∧
      (u ≠ 0 → u = Lvl.up u₁) ∧
      ((((c.den : ℤ) * N : ℤ)) : Lvl n) * T.D v₀ =
        T.D (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) /
          (u₁ ^ (c.den : ℤ) * u0 ^ (-(N * c.num))) := sorry

/-- **T2: the θ bookkeeping** (open risk 2). The top sum splits into the lifted sum below and the
top step's term; `(T.snoc s).theta (Fin.last n)` is `t` for a log step and `up b` for an exp step
(by definition). -/
theorem combQ_snoc_theta {n : ℕ} (T : Tower n) (s : Step n) (r : Fin n → ℚ) (c : ℚ) :
    combQ (Fin.snoc r c : Fin (n + 1) → ℚ) (T.snoc s).theta =
      Lvl.up (combQ r T.theta) + (c : Lvl (n + 1)) * (T.snoc s).theta (Fin.last n) := sorry
```

```lean
/-! ### Descent stages (v5): instances of the stage statements' hypotheses and conclusions

Each group checks one instance: S1's hypothesis at level `n+1`, then the stated conclusion's
descended equation with the witnesses the statement predicts. A negative control with a wrong
sign shows the check can fail. -/

-- exp_step_descent on `eˣ`, `N = 2`, `v = x/2`, `u = eˣ`: predicts `v₀ = x/2`, `w = 1`, `e = 1`
#guard decide (((2 : ℤ) : Lvl 1) * TE.D (X / 2) = TE.D t1 / t1)
#guard decide (((2 : ℤ) : Lvl 0) * B.D (x / 2 - (((1 : ℚ) / (2 : ℤ) : ℚ) : Lvl 0) * x) = B.D 1 / 1)
#guard !decide (((2 : ℤ) : Lvl 0) * B.D (x / 2 - (((-1 : ℚ) / (2 : ℤ) : ℚ) : Lvl 0) * x) =
  B.D 1 / 1)                                                       -- wrong sign of `e`
-- exp_step_descent with a nontrivial `w` and `v₀`: tower `log x, eˣ`, `N = 1`,
-- `v = up(t₁ + X)` (= log x + x), `u = up X · t₂` (= x·eˣ): `Dv = 1/x + 1 = Du/u`. Predicts
-- `v₀ = t₁ + X`, `w = X`, `e = 1`: `D(t₁ + X − X) = 1/x = D X / X`
def T_le : Tower 2 := TL.snoc (.exp X)
#guard decide (T_le.D (Lvl.up (t1 + X)) = T_le.D (Lvl.up X * Lvl.t 1) / (Lvl.up X * Lvl.t 1))
#guard decide (((1 : ℤ) : Lvl 1) * TL.D (t1 + X - (((1 : ℚ) / (1 : ℤ) : ℚ) : Lvl 1) * X) =
  TL.D X / X)
#guard !decide (((1 : ℤ) : Lvl 1) * TL.D (t1 + X - (((0 : ℚ) / (1 : ℤ) : ℚ) : Lvl 1) * X) =
  TL.D X / X)                                                      -- `e = 0` is wrong
-- log_step_descent on `log x`, `N = 2`, `v = t/2`, `u = x`: predicts `c = 1/2`, `v₀ = 0`,
-- `u₁ = x`, `M = 2·2 = 4`, `u₀ = x²·x^{−2} = 1`
#guard decide (((2 : ℤ) : Lvl 1) * TL.D ((1 / 2 : Lvl 1) * t1) = TL.D X / X)
#guard decide ((((2 : ℤ) * 2 : ℤ) : Lvl 0) * B.D 0 =
  B.D (x ^ (2 : ℤ) * x ^ (-((2 : ℤ) * 1))) / (x ^ (2 : ℤ) * x ^ (-((2 : ℤ) * 1))))
#guard !decide ((((2 : ℤ) * 2 : ℤ) : Lvl 0) * B.D 0 =
  B.D (x ^ (2 : ℤ) * x ^ ((2 : ℤ) * 1)) / (x ^ (2 : ℤ) * x ^ ((2 : ℤ) * 1)))   -- wrong sign
-- log_step_descent with `v₀ ≠ 0` one level down: tower `eˣ, log(x)`, `N = 1`,
-- `v = 2·t₂ + up X` (`X` = x lifted), `u = x²·eˣ`: `Dv = 2/x + 1 = Du/u`. Predicts `c = 2`,
-- `v₀ = x`, `u₁ = x²·eˣ`, `M = 1`, `u₀ = x²·eˣ·x^{−2} = eˣ`: `D x = 1 = D(eˣ)/eˣ`
def T_el : Tower 2 := TE.snoc (.log X X_ne)
#guard decide (T_el.D (2 * Lvl.t 1 + Lvl.up X) =
  T_el.D (Lvl.up (X ^ 2 * t1)) / Lvl.up (X ^ 2 * t1))
#guard decide ((((1 : ℤ) * 1 : ℤ) : Lvl 1) * TE.D X =
  TE.D ((X ^ 2 * t1) ^ (1 : ℤ) * X ^ (-((1 : ℤ) * 2))) /
    ((X ^ 2 * t1) ^ (1 : ℤ) * X ^ (-((1 : ℤ) * 2))))
-- combQ_snoc_theta on `log x, log x²` with `r = (3)`, `c = −1`
#guard combQ (Fin.snoc (![3] : Fin 1 → ℚ) (-1) : Fin 2 → ℚ) T_logx2.theta ==
  Lvl.up (combQ ![3] TL.theta) + ((-1 : ℚ) : Lvl 2) * T_logx2.theta (Fin.last 1)
-- … and on `eˣ, exp(x/2)` (an exp top step: `θ` is `up b`)
#guard combQ (Fin.snoc (![1 / 2] : Fin 1 → ℚ) 5 : Fin 2 → ℚ) T_exphalf.theta ==
  Lvl.up (combQ ![1 / 2] TE.theta) + ((5 : ℚ) : Lvl 2) * T_exphalf.theta (Fin.last 1)
#guard T_exphalf.theta (Fin.last 1) == Lvl.up (X / 2)
#guard T_logx2.theta (Fin.last 1) == Lvl.t 1
```
