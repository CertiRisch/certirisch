# ADR 0006: the structure theorems (Bronstein Ch. 9): the tower check, then the `unknown` gap

**Date:** 2026-11-05
**Status:** **draft v1, for sign-off.** Nothing is signed off. The Lean draft is
`~/scratch/adr6/Draft.lean`; it compiles, and its 40 `#guard` controls pass. The statements end in
`sorry`. Inputs:
- the scoping note `notes/research/structure-theorems-scope.md`;
- its reviewed descent sketch (`notes/reviews/2026-11-05-structure-descent.md`).

Fresh-context review: see "Review".
**Deciders:** project lead

## Context

v1 (ADR 0005, tag `v1.0`) proves `risch` correct on **regular** towers and assumes regularity. On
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

Span membership (`spanQ`) uses no derivation:
- clear denominators level by level (P11b's `coeffRows`);
- flatten to ℚ-rows (`flatQ`);
- solve exactly over ℚ (`Linear.solveArr`, with a solution or an inconsistency vector).

The two directions rest on different things:
- **The "irregular" answer** is sound by arithmetic alone. The new constant is checked
  (`D a = 0` is decided), and its irrationality follows from the transcendence of `t`.
- **The "regular" answer** needs Cor. 9.3.1 (S2, S3), i.e. Thm 9.3.1.

This replaces ADR 0005 D4's plan (Lemma 7.1.2 then linear algebra) with a simpler exact system.
D4's stub `checkTower_eq_none_iff` becomes S6 here, with a three-way answer (`regular`, a
witnessed `relation`, `failed`; S7 says `failed` never happens).

**A3. `risch` gains the check; the headlines lose `IsRegularTower`.**
- `rischV T f` answers `invalidTower w` from `checkTower`, and otherwise `risch T f`.
- On regular towers it **is** `risch` (H7), so every v1 theorem carries over.
- At the switch (as `risch := risch'` in P11b), `risch` becomes `rischV`, and the signed-off v1
  headlines are restated without `hreg` (H1–H6). This needs sign-off: they are headline
  statements.
- `risch_correct` keeps `IsRegularTower` for its realization-existence half: realizations are
  constructed only for regular towers.

**A4. Order.**
1. This sign-off.
2. The specs of D2 (S4, S5), which are pure algebra.
3. S1 by descent.
4. S2/S3.
5. S6/S6a/S7.
6. The switch and H1–H7.
7. Flip `Test/IrregularTower.lean` (below).
8. Tag the regularity milestone.

Part B starts with its spike (below) and can run after step 1, in parallel.

**Changed test expectation (rule 14), when the switch lands.** `Test/IrregularTower.lean`'s last
`#guard`, `risch T2 (κ/(x+1))`:
- old: `"notElementary"`, a wrong answer on an irregular tower, documented as such;
- new: `"invalidTower"`, with the witness `t₂ − 2t₁`;
- why: this is the test's own stated acceptance criterion for P7.

This is not an `integral` ↔ `notElementary` flip.

## Definitions for sign-off (Lean text: Appendix A)

| id | definition | meaning | sanity tests (draft, `#guard`) |
|---|---|---|---|
| D1 | `Tower.theta`, `Tower.rad`, `Tower.w` | per step `i`, lifted to the top: `θᵢ` (`tᵢ` for `log u`, `b` for `exp b`), `ρᵢ` (`u` / `tᵢ`), `wᵢ` (`u′/u` / `b′`); Bronstein (9.6)–(9.7), p.282 | `TL.w 0 = 1/x`, `TE.w 0 = 1`, `θ` values; `D θ₀ = w₀`, `D ρ₀ = w₀ ρ₀` |
| D2 | `flatQ`, `spanQ`, `combQ` | exact ℚ-span membership in `Lvl k` | `2/x ∈ span{1/x}` (`r = 2`); `1/(x+1)`, `1`, `2x` not in it; `0` in it (`r = 0`); the empty family |
| D3 | `TowerCheck`, `TowerRelation.up`, `denL`, `radProd`, `stepCheck`, `checkTower` | the bottom-up check with witnesses | §"Checklist" item 2 |
| D4 | `rischV` | `invalidTower` from the check, else `risch` | the path test |

## Statements for sign-off (Appendix A)

| id | statement | source |
|---|---|---|
| S0a, S0b | `T.D (θᵢ) = wᵢ`; `ρᵢ ≠ 0`, `D ρᵢ = wᵢ ρᵢ` | (9.6)–(9.7) |
| **S1** `structure_radical` | regular `T`, `N ≠ 0`, `u ≠ 0`, `N·Dv = Du/u` ⇒ `∃ r q, v + Σ rᵢθᵢ = q` | Thm 9.3.1, p.283, with `C = ℚ` |
| S2 `logDeriv_isDeriv_iff` | regular `T`: `(∃ v, Dv = u′/u) ↔ ∃ r, u′/u = Σ rᵢwᵢ` | Cor. 9.3.1 (i), p.284 |
| S3 `deriv_isLogDerivRadical_iff` | regular `T`: `IsLogDerivRadical (D b) ↔ ∃ r, D b = Σ rᵢwᵢ` | Cor. 9.3.1 (ii), p.284 |
| S4 `flatQ_spec` | `Σ rⱼvⱼ = 0 ↔` every row is orthogonal to `r` | — |
| S5 `spanQ_spec` | `some r ⇒ Σ rⱼgⱼ = f`; `none ⇒ ∀ r, Σ rⱼgⱼ ≠ f` | — |
| S6a `stepCheck_spec` | regular `T`: `regular ↔ IsRegularTower (T.snoc s)`, and never `failed` | Thms 5.1.1–5.1.2 with S2/S3 |
| S6 `checkTower_regular_iff` | `checkTower T = .regular ↔ IsRegularTower T` (ADR 0005 D4's stub) | — |
| S7 `checkTower_ne_failed` | never `failed` | — |
| H1 `rischV_sound` | every answer holds in every realization, **any tower** | was `risch_sound` (+`hreg`) |
| H2 `rischV_invalidTower_iff` | `invalidTower` iff not regular | new |
| H3 `rischV_ne_internal` | never `notYetImplemented`/`internalError`, any tower | was `risch_ne_internal` (+`hreg`) |
| H4 `rischV_ne_unknown_of_logTower` | never `unknown` on log towers | was (+`hreg`) |
| H5, H6 | `risch_unknown_sound`, `risch_unknown_iff` without `hreg` | were (+`hreg`) |
| H7 `rischV_eq_risch` | on regular towers `rischV = risch` | new |

**Proof obligations inside definitions.** `stepCheck`'s exp case proves `not_rat`: `t^N = up(q·z)`
is impossible for `N ≠ 0`. That is `t_zpow_ne_up`, now `private` in
`Risch/Tower/RegularIff.lean`; it will be made public. The draft has `sorry` there.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

**1. Rule 9c table.** No problem data is supplied anywhere. The witnesses are computed by the run
and checked.

| stage / checker | input | class |
|---|---|---|
| `checkTower` | `T` | problem data |
| `stepCheck` | `T`, `s` (from `T`) | problem data |
| `spanQ` | `g = T.w`, `f = u′/u` or `b′` | computed from `T` by the run |
| `flatQ` | the family `Fin.snoc g f` | computed |
| span witness `r` | from `solveArr` | witness: re-checked (log: `D v = u′/u` decided; exp: `D a = 0` decided) |
| `N`, `z`, `a` | from `r`, `T.rad` | computed from the witness; `z ≠ 0` and `D a = 0` decided |
| inconsistency vector (`spanQ = none`) | from `solveArr` | witness: `solve_spec`'s `y·A = 0 ∧ y·b ≠ 0` (S5) |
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
| exp step: `D(t^N/z) ≠ 0` (`failed`) | `spanQ_spec`, `Tower.rad_spec`, `stepCheck_spec` |
| a `failed` below propagates up | `checkTower_ne_failed` |
| `rischV` answers `internalError` from the check | `checkTower_ne_failed`, `rischV_ne_internal` |
| `regular` on an irregular step (completeness of the check) | `logDeriv_isDeriv_iff`, `deriv_isLogDerivRadical_iff`, `structure_radical` |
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
- **Exit criteria.**
  - **B1 goes ahead** if (1)–(4) all hold: the theorem is stated and source-checked, the three
    inputs answer as required, form (3) is settled, and the prototype decides `H-unknown-T4` as
    **no**, soundly.
  - **Otherwise** report the obstruction. B2 is then estimated from it, or B4 stays.
- **Estimate:** 1–2 weeks (guess).

**Decision requested later:** B1, B2, B3 or B4, after the spike, as its own sign-off.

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

A fresh-context review of this ADR and `~/scratch/adr6/Draft.lean`: see
`notes/reviews/` (added after the review).

## Checklist outputs

Run 2026-11-05 on draft v1:
- `lake env lean ~/scratch/adr6/Draft.lean`: exit 0, 0 errors. All 40 `#guard`s pass. The
  warnings are the 22 `sorry` declarations (the statements, and `stepCheck`'s `not_rat`).
- `python3 scripts/check_failure_sites.py notes/decisions/0006-structure-theorems.md --section
  "Pre-sign-off checklist" --draft ~/scratch/adr6/Draft.lean`:

  ```
  failure-site check passed (7 rows, draft /home/claude/scratch/adr6/Draft.lean)
  ```

## Appendix A: the Lean draft v1 (`~/scratch/adr6/Draft.lean`)

(Copied verbatim after the review's resolutions.)
