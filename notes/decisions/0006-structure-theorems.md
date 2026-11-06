# ADR 0006: the structure theorems (Bronstein Ch. 9): the tower check, then the `unknown` gap

**Date:** 2026-11-05
**Status:** **draft v2, for sign-off** (v1 reviewed; v2 has the review's resolutions,
"Review"). Nothing is signed off. The Lean draft is
`~/scratch/adr6/Draft.lean`; it compiles, and its 40 `#guard` controls pass. The statements end in
`sorry`. Inputs:
- the scoping note `notes/research/structure-theorems-scope.md`;
- its reviewed descent sketch (`notes/reviews/2026-11-05-structure-descent.md`).

Fresh-context review: see "Review".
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
  | `risch_correct` | **kept** with `hreg`: realizations are built only for regular towers. Re-proved from H1 and `exists_realization` |
  | `risch_correct_logTower` | **kept** with `hreg`, for the same reason. Re-proved from H1, H4 and `exists_realization` |
  | `Exp.risch_cited_undecided` | **kept** unchanged (it has no `hreg`). Re-proved: `invalidTower ≠ unknown`, then the old proof |
  | `Exp.risch_unknown_local_imp`, `_local_iff` | **kept** unchanged (they already take `hT` and `hreg`). Re-proved through `risch_eq_rischP11a`, which gains `hreg` |
  | `risch_eq_rischP11a` (a lemma) | **gains `hreg`**. Without it, it is false after the switch: on `log x, log x²` (`IsLogBelowExp`), `rischP11a` answers `notElementary` and `risch` answers `invalidTower` |
  | `risch_eq_risch'` (a lemma, `rfl`) | **becomes** H7 (`= risch'` on regular towers); no longer `rfl` |
  | the new H2 (`invalidTower` iff not regular) | new |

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

## Definitions for sign-off (Lean text: Appendix A)

| id | definition | meaning | sanity tests (draft, `#guard`) |
|---|---|---|---|
| D1 | `Tower.theta`, `Tower.rad`, `Tower.w` | per step `i`, lifted to the top: `θᵢ` (`tᵢ` for `log u`, `b` for `exp b`), `ρᵢ` (`u` / `tᵢ`), `wᵢ` (`u′/u` / `b′`); Bronstein (9.6)–(9.7), p.282 | `TL.w 0 = 1/x`, `TE.w 0 = 1`, `θ` values; `D θ₀ = w₀`, `D ρ₀ = w₀ ρ₀` |
| D2 | `flatQ`, `spanQ`, `combQ` | exact ℚ-span membership in `Lvl k` | `2/x ∈ span{1/x}` (`r = 2`); `1/(x+1)`, `1`, `2x` not in it; `0` in it (`r = 0`); the empty family |
| D3 | `TowerCheck`, `TowerRelation.up`, `denL`, `radProd`, `expWitness`, `stepCheck`, `checkTower` | the bottom-up check with witnesses. v2: the exp case decides `N·b′ = z′/z` one level down, and builds `t^N/z` as a polynomial (L-2) | §"Checklist" item 2 |
| D4 | `rischV` | `invalidTower` from the check, else `risch` | the path test |

## Statements for sign-off (Appendix A)

| id | statement | source |
|---|---|---|
| S0a, S0b | `T.D (θᵢ) = wᵢ`; `ρᵢ ≠ 0`, `D ρᵢ = wᵢ ρᵢ` | (9.6)–(9.7) |
| S0c `D_expWitness_eq_zero` | `N·b′ = z′/z`, `z ≠ 0` ⇒ `D(expWitness N z) = 0` in `T.snoc (exp b)` (v2) | — |
| S0d `expWitness_eq` | `z ≠ 0` ⇒ `expWitness N z = t^N/up z` (v2) | — |
| **S1** `structure_radical` | regular `T`, `N ≠ 0`, `u ≠ 0`, `N·Dv = Du/u` ⇒ `∃ r q, v + Σ rᵢθᵢ = q` | Thm 9.3.1, p.283, with `C = ℚ` |
| S2 `logDeriv_isDeriv_iff` | regular `T`: `(∃ v, Dv = u′/u) ↔ ∃ r, u′/u = Σ rᵢwᵢ` | Cor. 9.3.1 (i), p.284 |
| S3 `deriv_isLogDerivRadical_iff` | regular `T`: `IsLogDerivRadical (D b) ↔ ∃ r, D b = Σ rᵢwᵢ` | Cor. 9.3.1 (ii), p.284 |
| S4 `flatQ_spec` | `Σ rⱼvⱼ = 0 ↔` every row is orthogonal to `r` | — |
| S5 `spanQ_spec` | `some r ⇒ Σ rⱼgⱼ = f`; `none ⇒ ∀ r, Σ rⱼgⱼ ≠ f` | — |
| S6a `stepCheck_spec` | regular `T`: `regular ↔ IsRegularTower (T.snoc s)`, and never `failed` | Thms 5.1.1–5.1.2 with S2/S3 |
| S6 `checkTower_regular_iff` | `checkTower T = .regular ↔ IsRegularTower T` (ADR 0005 D4's stub) | — |
| S7 `checkTower_ne_failed` | never `failed` | — |
| H1 `rischV_sound` | every answer holds in every realization, **any tower** | was `risch_sound` (+`hreg`). For the other headlines on `risch`, see A3's table |
| H2 `rischV_invalidTower_iff` | `invalidTower` iff not regular | new |
| H3 `rischV_ne_internal` | never `notYetImplemented`/`internalError`, any tower | was `risch_ne_internal` (+`hreg`) |
| H4 `rischV_ne_unknown_of_logTower` | never `unknown` on log towers | was (+`hreg`) |
| H5, H6 | `risch_unknown_sound`, `risch_unknown_iff` without `hreg` | were (+`hreg`) |
| H7 `rischV_eq_risch` | on regular towers `rischV = risch` | new |

**Proof obligations inside definitions** (`sorry` in the draft):
- `stepCheck`'s exp case proves `not_rat`: `t^N = up(q·z)` is impossible for `N ≠ 0`. That is
  `t_zpow_ne_up`, now `private` in `Risch/Tower/RegularIff.lean`; it will be made public. With S0d.
- `expWitness` needs `RatFn.ofPoly_isReduced` (a polynomial over `1` is reduced).

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

**1. Rule 9c table.** No problem data is supplied anywhere. The witnesses are computed by the run
and checked.

| stage / checker | input | class |
|---|---|---|
| `checkTower` | `T` | problem data |
| `stepCheck` | `T`, `s` (from `T`) | problem data |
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
| zero / constant steps | `exp 0`, `log 1`, `exp 3` → `relation` (`a = t`) | `#guard` |
| repeated steps | `log x, log x` → `relation`; `log x, log x²` → `relation`, `a = t₂ − 2t₁` | `#guard` |
| radical relations | `exp x, exp(x/2)` → `a = t₂²/t₁`; `log x, exp(log x/2)` → `a = t₂²/x` (the descent review's example) | `#guard` |
| mixed relations | `log x, exp(log x)` → `t₂/x`; `exp x, log(eˣ)` → `t₂ − x` | `#guard` |
| degenerate witnesses | `r = 0` (`exp 0`: `N = 1`, empty product `z = 1`); a negative exponent (`exp x, exp(−x)` → `t₂·t₁`); `spanQ` on the zero target (`r = 0`) and on the empty family (target `0` yes, `1` no) | `#guard` |
| a lower irregular step | `log x, log x², exp x` → `relation` (lifted witness) | `#guard` |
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
| `checkTower` | S6, S7 |
| `rischV` | H1–H7 |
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

**6. Stand-ins.** None: every path test computes its stages.

**7. Failure-site table** (`scripts/check_failure_sites.py`, output below):

| failure site | excluded by |
|---|---|
| log step: `spanQ = some r` but `D(Σ rᵢθᵢ) ≠ u′/u` (`failed`) | `spanQ_spec`, `Tower.D_theta`, `stepCheck_spec` |
| exp step: `z = 0` (`failed`) | `Tower.rad_spec`, `stepCheck_spec` |
| exp step: `N·b′ ≠ z′/z` (`failed`; v2) | `spanQ_spec`, `Tower.rad_spec`, `stepCheck_spec`, `D_expWitness_eq_zero` |
| a `failed` below propagates up | `checkTower_ne_failed` |
| `rischV` answers `internalError` from the check | `checkTower_ne_failed`, `rischV_ne_internal` |
| `regular` on an irregular step (completeness of the check) | `spanQ_spec` (its none half), `logDeriv_isDeriv_iff`, `deriv_isLogDerivRadical_iff`, `structure_radical`, `IsRegularTower.snoc_log_iff`, `IsRegularTower.snoc_exp_iff` (review L-4) |
| `relation` on a regular tower | `checkTower_regular_iff` |

Checker output: see "Checklist outputs".

## Part B: the `unknown` gap (a separate decision)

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
    - the constant-coefficient theorem with root sums (p.285's footnote);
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

**Decision requested later:** B1, B2, B3 or B4, after the spike, as its own sign-off.

**Design notes from the review (I-4).**
- `rischV` refuses the whole input when any level is irregular, even when `f` lies in a regular
  prefix. This is intended: the descriptor is invalid.
- B1's recursive integration one level down should call `risch`, not `rischV`, so as not to
  re-run the check.

## Estimates

Lines and weeks follow the scoping note (§4), revised after the descent review (I-1) and after
this draft. The executable check (D1–D4, about 200 lines) already exists in the draft.

| # | component | lines | weeks |
|---|---|---|---|
| 1 | this sign-off draft (done, pending review) | ~350 | — |
| 3 | S1 by descent: tracked T7/T8, the single-`u` lemma, the `Lvl`↔model transfer | 400–1,200 | 2–5 |
| 4 | S2, S3 | 200–500 | 1–2 |
| 5 | S4–S7 (specs of the existing check), the switch, H1–H7, `Test/IrregularTower.lean` flip | 400–1,200 | 2–4 |
| | **Part A: the regularity milestone** | **1,000–2,900** | **5–11** |
| B0 | Part B spike | scratch | 1–2 |
| B1 | if chosen: route-R oracle, root extraction, headlines | 2,000–5,000 | 6–14 |
| B2 | if chosen instead: provenance | 1,500–4,000 | 6–14 (high risk) |

**Calibration.**
- The weeks are focused person-weeks, as in ADRs 0003–0005.
- Phase 3, estimated at 9–18 months, took about a week of AI-assisted calendar time. So the
  ratio is unstable, as ADR 0005 already noted.
- A calendar guess for Part A: 1–3 weeks. This is a guess, not a commitment.
- **The main risk** is the `Lvl`↔model transfer in S1, which no review has prototyped (descent
  review §6).

## Questions for the lead

1. Sign off D1–D4 and S0–S7. Sign off H1–H7, restating the v1 headlines without `hreg`, at the
   switch.
2. Keep `risch_correct` with `hreg`, as A3 proposes (realizations exist only for regular towers)?
   Or split it into `rischV_sound` plus an existence statement under `hreg`?
3. Part B: approve the spike as described, to run after this sign-off?

## Review

A fresh-context review of draft v1 (`notes/reviews/2026-11-05-adr0006.md`, verbatim with
resolutions) found no High finding. It found **one Medium**: M-1, the switch's full list of
headlines, now in A3. It also found four Low (L-1 to L-4, all fixed; L-2 by a definition change in
v2) and five Info. Its verdict: D1–D4 and S0–S7 are right to sign off. It found no counterexample,
and 33 of its 35 adversarial `#guard`s ran and passed; 2 were not run for cost.

## Checklist outputs

Run 2026-11-05 on draft v2 (v1: 18 `sorry` declarations, the same 40 guards passing):
- `lake env lean ~/scratch/adr6/Draft.lean`: exit 0, 0 errors. All 40 `#guard`s pass,
  including the exact witness values. The warnings are the 21 `sorry` declarations: the
  statements, `stepCheck`'s `not_rat`, `RatFn.ofPoly_isReduced`, and `expWitness` through it.
- The review's slow control on v2 (`~/scratch/adr6/l2/SlowV2.lean`): `checkTower` 10.5 s
  (v1: 304 s); the review's `isConst` check passes in 37.6 s.
- `python3 scripts/check_failure_sites.py notes/decisions/0006-structure-theorems.md --section
  "Pre-sign-off checklist" --draft ~/scratch/adr6/Draft.lean`:

  ```
  failure-site check passed (7 rows, draft /home/claude/scratch/adr6/Draft.lean)
  ```

## Appendix A: the Lean draft v2 (`~/scratch/adr6/Draft.lean`, verbatim)

v1, which the review read, is `~/scratch/adr6/Draft_v1.lean`. v2 differs in `stepCheck`'s exp
branch and in the new `RatFn.ofPoly_isReduced`, `expWitness`, S0c and S0d.

```lean
import Risch

/-!
# ADR 0006 draft v2: the tower-regularity check (Bronstein Ch. 9 by tower descent)

Scratch draft for sign-off. Definitions are executable and tested below. Statements end in
`sorry`. Nothing here is on `main`.

* **D1** `Tower.theta`, `Tower.rad`, `Tower.w`: per step `i`, `θᵢ` (`tᵢ` for `log u`, `b` for
  `exp b`), `ρᵢ` (`u` for `log u`, `tᵢ` for `exp b`) and `wᵢ = Dθᵢ = Dρᵢ/ρᵢ`, all lifted to the
  top level (Bronstein (9.6)–(9.7), p.282).
* **D2** `flatQ`, `spanQ`: exact ℚ-span membership in `Lvl k` (no derivation; any tower).
* **D3** `TowerCheck`, `checkTower`: bottom-up; at the first step where `u′/u` (log) or `b′` (exp)
  lies in the ℚ-span of the `wᵢ` below, a new constant built from the span witness.
* **D4** `rischV`: `invalidTower` from `checkTower`, else `risch`.
* **S1** `structure_radical` (Thm 9.3.1, constants ℚ, radical form); **S2/S3** Cor. 9.3.1 (i)/(ii)
  on towers; **S4–S7** the specs of D2–D3; **H1–H6** the headlines without `IsRegularTower`.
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

/-- **S0d.** The witness is `tᴺ/z`. -/
theorem expWitness_eq {k : ℕ} (N : ℕ) (z : Lvl k) (hz : z ≠ 0) :
    expWitness N z = Lvl.t k ^ N / Lvl.up z := sorry

/-- **S0c.** If `N·b′ = z′/z` one level down, then `tᴺ/z` is a constant of `T.snoc (exp b)`.
(Used inside `stepCheck`; review L-2.) -/
theorem D_expWitness_eq_zero {k : ℕ} (T : Tower k) (b : Lvl k) (N : ℕ) (z : Lvl k) (hz : z ≠ 0)
    (h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z) :
    (T.snoc (.exp b)).D (expWitness N z) = 0 := sorry

/-- **D3, one step**, on a tower already known to be regular: is `T.snoc s` regular? -/
def stepCheck {k : ℕ} (T : Tower k) : (s : Step k) → TowerCheck (T.snoc s)
  | .log u hu =>
    match spanQ T.w (T.D u / u) with
    | none => .regular
    | some r =>
      let v := combQ r T.theta
      if h : T.D v = T.D u / u then
        .relation
          { a := Lvl.t k - Lvl.up v
            deriv_eq := by rw [map_sub, Tower.D_log_t, Tower.D_up, h, sub_self]
            not_rat := fun q hq => Lvl.t_ne_up (v + (q : Lvl k))
              (by rw [map_add, map_ratCast, ← hq]; ring) }
      else .failed
  | .exp b =>
    match spanQ T.w (T.D b) with
    | none => .regular
    | some r =>
      let N : ℕ := denL r
      let z := radProd (fun j => ((N : ℚ) * r j).num) T.rad
      if hz : z ≠ 0 then
        -- the identity `N·b′ = z′/z` is decided one level down (review L-2: deciding
        -- `D(tᴺ/z) = 0` at the top level took 304 s on a 3-level control); S0c turns it into
        -- `D(tᴺ/z) = 0`
        if h : ((N : ℤ) : Lvl k) * T.D b = T.D z / z then
          .relation
            { a := expWitness N z
              deriv_eq := D_expWitness_eq_zero T b N z hz h
              -- `tᴺ = up (q·z)` is impossible for `N ≠ 0` (transcendence of `t`)
              not_rat := sorry }
        else .failed
      else .failed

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

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S0a.** `wᵢ` is the derivative of `θᵢ`. -/
theorem Tower.D_theta {n : ℕ} (T : Tower n) (i : Fin n) : T.D (T.theta i) = T.w i := sorry

/-- **S0b.** `wᵢ` is the logarithmic derivative of `ρᵢ`, and `ρᵢ ≠ 0`. -/
theorem Tower.rad_spec {n : ℕ} (T : Tower n) (i : Fin n) :
    T.rad i ≠ 0 ∧ T.D (T.rad i) = T.w i * T.rad i := sorry

/-- **S1 (Thm 9.3.1, p.283, radical form, constants ℚ; by tower descent).** On a regular tower,
if `N·Dv = Du/u` with `N ≠ 0`, then `v + Σ rᵢθᵢ ∈ ℚ` for some `r ∈ ℚⁿ`. -/
theorem structure_radical {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (N : ℤ) (hN : N ≠ 0)
    (v u : Lvl n) (hu : u ≠ 0) (h : (N : Lvl n) * T.D v = T.D u / u) :
    ∃ (r : Fin n → ℚ) (q : ℚ), v + combQ r T.theta = (q : Lvl n) := sorry

/-- **S2 (Cor. 9.3.1 (i), p.284, on towers).** On a regular tower, `u′/u` is a derivative iff it is
a ℚ-combination of the `wᵢ`. -/
theorem logDeriv_isDeriv_iff {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (u : Lvl n)
    (hu : u ≠ 0) :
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

/-! ### D3: negative controls (irregular), each with its new constant checked -/

-- exp 0: t′ = 0
def T_exp0 : Tower 1 := B.snoc (.exp 0)
#guard kindC (checkTower T_exp0) == "relation"
-- log 1: t′ = 0
def T_log1 : Tower 1 := B.snoc (.log 1 one_ne_zero)
#guard kindC (checkTower T_log1) == "relation"
-- exp c, c ∈ ℚ: t′ = 0
def T_expc : Tower 1 := B.snoc (.exp 3)
#guard kindC (checkTower T_expc) == "relation"
-- log x, log x²: κ = t₂ − 2t₁ (Test/IrregularTower.lean)
def T_logx2 : Tower 2 := TL.snoc (.log (X ^ 2) (pow_ne_zero _ X_ne))
#guard kindC (checkTower T_logx2) == "relation"
#guard relA (checkTower T_logx2) == some (Lvl.t 1 - Lvl.up (2 * t1))
-- log x, log x (a repeated step)
def T_logxx : Tower 2 := TL.snoc (.log X X_ne)
#guard kindC (checkTower T_logxx) == "relation"
-- exp x, exp(x/2): t₂²/t₁
def T_exphalf : Tower 2 := TE.snoc (.exp (X / 2))
#guard kindC (checkTower T_exphalf) == "relation"
#guard relA (checkTower T_exphalf) == some (Lvl.t 1 ^ 2 / Lvl.up t1)
-- exp x, exp(−x): t₂·t₁ (a negative exponent)
def T_expneg : Tower 2 := TE.snoc (.exp (-X))
#guard relA (checkTower T_expneg) == some (Lvl.t 1 ^ 1 / Lvl.up (t1 ^ (-1 : ℤ)))
-- log x, exp(log x): t₂/x
def T_explog : Tower 2 := TL.snoc (.exp t1)
#guard relA (checkTower T_explog) == some (Lvl.t 1 / Lvl.up X)
-- log x, exp(log(x)/2): t₂²/x (the review's example)
def T_explog2 : Tower 2 := TL.snoc (.exp (t1 / 2))
#guard relA (checkTower T_explog2) == some (Lvl.t 1 ^ 2 / Lvl.up X)
-- exp x, log(eˣ): t₂ − x
def T_logexp : Tower 2 := TE.snoc (.log t1 (Lvl.t_ne_zero 0))
#guard relA (checkTower T_logexp) == some (Lvl.t 1 - Lvl.up X)
-- an irregular step below a regular one: the witness is lifted
def T_lift : Tower 3 := T_logx2.snoc (.exp (Lvl.up (Lvl.up x)))
#guard kindC (checkTower T_lift) == "relation"
-- every witness is a constant (D a = 0) and not rational
#guard [relA (checkTower T_logx2), relA (checkTower T_exphalf)].all Option.isSome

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
#guard kindC (checkTower (T_logx2.snoc (.exp (Lvl.up X)))) == "relation"

/-! ### Path test (checklist item 5): `rischV` on the irregular tower of `Test/IrregularTower.lean`
answers `invalidTower`; on a regular tower it is `risch`. -/

def κ : Lvl 2 := Lvl.t 1 - 2 * Lvl.up t1
#guard kind (risch T_logx2 (κ / (Lvl.up X + 1))) == "notElementary"     -- v1's wrong answer
#guard kind (rischV T_logx2 (κ / (Lvl.up X + 1))) == "invalidTower"     -- fixed
#guard kind (rischV TL t1) == "integral"                                -- ∫ log x
#guard kind (rischV TE (Lvl.t 0 / X)) == "notElementary"                 -- ∫ eˣ/x

end Risch.Adr6Test
```
