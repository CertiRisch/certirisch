# ADR 0044: the parametric front end (expressions with symbolic parameters → `QT k` → `rischK₀`)

**Status:** **signed off (the lead, 2026-11-20) as draft v2**: draft v1 (`bcfe2cce`) after its
independent review (`notes/reviews/2026-11-20-adr44.md`; no High or Medium findings), with the
review's Lows folded in (§ "Draft v2"). Reserved in
`RESERVED.md` (`37951e03`; first reserved as 0043 at `3fde9959`, then moved because branch
`adr43-gi5b` already uses 0043 without a reservation on `main`).

**Requested by the lead (2026-11-20):** "a small front-end stage first, before S2b or S3: expressions
with symbolic parameters → QT k levels (parameters as indeterminates) → rischK₀, so S2's proved
log-tower run answers real inputs. Draft it as its own ADR: the meaning of answers with parameters
(an answer over ℚ(c)(x) is a statement about the parametric integrand; any specialization to
numeric values is a separate, conditional step, stated explicitly), the front end's correctness,
reach measured through Lean on the 490 log-only parametric entries, an estimate on S2's actuals.
Note in the ADR which further reach S2b would add on top (exp towers over ℚ(c), ~14,000 entries,
and the tan pullback over ℚ(c) for the ~9,800 parametric trig entries). Full checklist
(--strict-listings); stop for my review brief."

## Summary

1. **The gap this closes.**
   - ADR 0039 (S2) proved `rischK₀` sound over every `ConstSpan` field, including `QT k = ℚ(c₀, …, c_k)`
     (S10a with `dyn_sound`).
   - But no expression reaches it: `rischK₀` takes a `TowerK`, and ADR 0018's expression
     entry points need `ConstCoords`, which `QT k` cannot have (it would make `QT k` algebraic over `ℚ`).
   - So today none of Rubi's parametric entries is answered through S2.
2. **The front end:**
   - an expression with parameters is an `ExprK (QT k)`, the parameters being the indeterminates
     `cvar k i` (as constants);
   - an untrusted producer offers a representation certificate (witnesses only);
   - the checker `repOfS` is ADR 0018's `repOfK` with ADR 0039's `checkTowerS` in place of
     `checkTowerK`, so it works over any `ConstSpan` field;
   - on a log tower, `rischK₀` with `dyn`'s parameters answers; on an exp tower, the run refuses
     (that is S2b's).
3. **The meaning (P-D7, P-S5).** Every answer is a statement about the parametric integrand.
   - **Where it holds:** in every exp/log structure on a field `L` whose constants are an
     algebraically closed `C`, with the parameters read by a field hom `κ : QT k →+* C`. Such a
     `κ` is injective, so the parameters go to constants **algebraically independent over `ℚ`**.
     The structure must be at a point `X` with `X′ = 1`, where the integrand is defined, and with
     `L` generated over `C` by `X` and the subterms' values (ADR 0008's E2E hypotheses).
   - **What it does not cover:** numeric values of the parameters, or algebraically dependent ones.
     Specialization is a separate, conditional step, not claimed here (§ "Specialization").
4. **The front end's correctness is proved in the draft** (P-S0 to P-S6; P-S7, non-vacuity, is
   stated with a plan).
   - **The tower:** a checked certificate gives a regular tower over `QT k` and a differential
     embedding sending its top value to the integrand's (P-S4, K11 over `ConstSpan`).
   - **The answer:** with that, S10a gives the answer's truth (P-S5).
   - **One proposed in-place change to signed-off files (P-C0):** the unused `[ConstCoords K]`
     binders dropped from four `BuildK` proof files, proof bodies unchanged. ADR 0018's
     statement check compiles unchanged. Decision 1 is in-place versus copies.
5. **Reach through Lean (the 490 log-only parametric entries): 74 of 484 written entries answered**
   (32 `integral`, 42 `notElementary`), all agreeing with Rubi's kind of answer.
   - **Who is answered:** all of them have one or two parameters (74 of 75 such entries). Every
     entry with three or more (409) timed out at 120 s; a 23-entry sample at 600 s answered 1 more.
   - **Why:** the cost is `QT k`'s nested fraction-field arithmetic, in every stage and most in
     `rischK₀` (decision 3).
   - **Not written (6):** radicals of parameters.
6. **Estimate on S2's actuals:** 1,070–1,750 raw lines with the in-place option (1,370–2,470 with
   S1's 2× on the non-vacuity proof), 3–5 working days. Most of it is already in the draft (344 lines,
   proved except P-S7). Copies instead of P-C0 add about 1,200.
7. **What S2b would add on top** (untrusted counts, `~/scratch/rubi-explog/REPORT.md`):
   - exp towers over `ℚ(c)`: 14,235 entries (≈8,900 with an elementary Rubi answer);
   - of those, 9,775 are trig/hyperbolic with symbolic arguments, which a tan pullback over
     `ℚ(c)(t)` might take to S2's level instead of an exp run;
   - parameter-free: at most 58 new verdicts.

## Decisions for the lead

1. **In place (P-C0) or copies.**
   - **(a) In place (recommended).** In `Risch/BuildK/{Walk,Model,Embed,Rep}.lean` (ADR 0018,
     signed off), drop the section's unused `[ConstCoords K]` binder. The four lemmas about
     `repOfK` itself take it explicitly: `regularB_iffK`, `repOfK_ok`, `towerModelK` and
     `repOfK_sound` (K11, K14).
     - 8 lines; proof bodies unchanged.
     - Every signed-off statement it touches becomes more general by an unused hypothesis.
       K9 and K10 lose the binder; K11 and K14 keep it.
     - **Definitions in the four files also lose the unused instance argument** (v2, review L-4),
       with unchanged bodies, so each `Prop` and structure is the same: `LocalOK`, `allSub`,
       `Visited`, `size`, `LocalAt`, `LocalInv`, `StepLawK`, `RepInvK`, `PosInvK` and `towerExpLogK`
       (K14's witness). None is in ADR 0018's signed-off CK list, which is all in
       `BuildK/Check.lean`; P-C0 does not touch that file.
     - `lake build` is green, and `Test/M2ISignedOff.lean` (ADR 0018's statement check, verbatim
       statements applied to the library theorems) compiles unchanged.
     - Committed on this branch as a proposal (`ee6d52bc`), not merged.
   - **(b) Copies.** Copy the walk's soundness chain (Walk, Model, Embed, Rep: 1,268 lines) without
     the binder. About +1,200 lines, with no gain in trust.
2. **The meaning's scope:** generic parameters only (Summary item 3: algebraically independent values),
   with specialization stated as a non-claim (recommended), or a specialization statement in this
   ADR. The latter would need a new argument, since S11 (ADR 0039 M4) covers only `notElementary`
   and only algebraically independent values, which P-S5 already covers directly.
3. **Cost.** The reach is limited by `QT k`'s arithmetic, nested `LvlK ℚ k` fraction fields (see
   "Reach"). Choose one:
   - accept the measured reach;
   - add a faster `ConstSpan` field for many parameters to this ADR (a flat sparse multivariate
     representation; not estimated);
   - leave the many-parameter entries to a follow-up.

## The lead's decisions (2026-11-20, on draft v1 `bcfe2cce`; then signed off as draft v2 after the review)

1. **In place (P-C0): signed off**, recorded as an amendment to ADR 0018: an unused `ConstCoords`
   binder dropped from four statements; strictly stronger; bodies unchanged (ADR 0018,
   "Amendment (ADR 0044 P-C0)").
2. **Specialization is stated as a non-claim**, with the `log(x + c)/x` example (§ "The meaning, and
   specialization", as drafted).
3. **This ADR's reach is the measured 74 entries.** The flat multivariate field for `ℚ(c…)` is the
   next ADR after this one, before S2b.

## Draft v2 (the review of `bcfe2cce`, 2026-11-20; the lead: "Signed off. Fold in: …")

| finding | resolution |
|---|---|
| L-1 never-`unknown` in prose only | **P-S8** added, proved: `PD_total` (`dyn`'s parameters are `Total` with `checkTowerS`) and `integrateP_ne_unknown` (the review's `cex/Probe.lean`); cited in item 5 and in a failure-site row |
| L-2 the meaning proved only through `κ` | **P-S9** `integrateP_sound_indep` added, proved (the review's `cex/Indep.lean`): for algebraically independent `γ` the reading `cᵢ ↦ γᵢ` exists and the answer holds; § "The meaning" now cites it |
| L-3 P-S7 asserts one structure | P-S7 restated as `∀ C κ, ∃ L S X` (same plan) |
| L-4 the text | P-C0's definitions named (decision 1); "changes form" for `∫ dx/(x² + c)` |
| L-5 one-log reach only | at the build: one two-log entry measured compiled; guarded if it answers, else the one-log limit recorded |
| L-6 the harness; the forgeries | the reviewer's forgeries G1–G9 (`cex/Forge.lean`) are in Appendix B as permanent rule-9b controls; the mutation table is re-run at the build with `main`'s harness |

## Context

- **ADR 0039 (S2)** built `rischK₀ P check` over any `ConstSpan` field (D1), with `QT k` (D4) as
  the purely transcendental instance. S10a plus `dyn_sound` (M5) make every answer true in every
  realization over `K₀`. S2 has no expression front end: its tests build `TowerK`s by hand.
- **ADR 0018 (M2-I)** built the expression language `ExprK K`, the builder `buildK` and the
  certificate checker `repOfK` over `ConstCoords` fields. Its `integrateK` checks a producer's
  antiderivative; it does not decide.
- **ADR 0008** gave the same over `ℚ`: `integrateExpr`, with E2E (`integrateExpr_sound`).
- **The lead's decision (2026-11-20)** after S2b's reach report: a small front-end stage first,
  so S2's proved run answers real inputs, before choosing S2b or S3.

## Scope

**In:**
- the front end for log towers over `ConstSpan` fields (instances `QT k`, and through S1 every
  `ConstCoords` field);
- the meaning of an answer with parameters;
- the checker's and the run's correctness (P-S4, P-S5) and non-vacuity (P-S7);
- the reach on the 490 log-only parametric Rubi entries, measured through Lean;
- a compiled corpus record of that reach.

**Out:**
- **Exp steps over `QT k`** (S2b: the run refuses them).
- **New constants**, e.g. `log c` in `log(cx) − log x`, or `√c` (6 of the 490 entries).
  These are algebraic or transcendental extensions of `QT k`; the producer offers nothing and the
  run refuses.
- **Specialization to numeric parameter values** (a non-claim).
- **Reports.** ADR 0018's builder reports (a new constant, a root) are refusals here; the checked
  report language is not ported.

## Definitions for sign-off (Lean text: Appendix A)

| | name | what |
|---|---|---|
| P-C0 | (in place) | `BuildK/{Walk,Model,Embed,Rep}`: the unused `[ConstCoords K]` dropped (decision 1) |
| P-D1 | `regularS` | regularity by `checkTowerS` |
| P-D2 | `repOfS` | `repOfK` with `regularS` (the checker over `ConstSpan`) |
| P-D3 | `logTowerB` | the `Bool` of `IsLogTower` |
| P-D4 | `PD` | `dyn`'s parameters (ADR 0039 M5) |
| P-D5 | `ParamResult` | `ran` (certificate, checked output, log tower, `rischK₀`'s answer) or `refused` |
| P-D6 | `integrateP prod e` | the run; `prod` untrusted |
| P-D7 | `ParamResult.Holds κ S X` | the meaning (with the parameters read by `κ : K →+* C`) |
| P-D8 | `decideS`, `buildS` | the producer: an untrusted helper, not signed off (`decideK` over `ConstSpan`, reports as refusals, post-order visits) |

Sanity tests of the definitions: Appendix B (honest answers of each kind, refusals, degenerate
inputs, forgeries, conservativity at parameter-free inputs).

## Statements for sign-off (Appendix A)

| | name | statement | status |
|---|---|---|---|
| P-S0 | `logTowerB_iff`, `regularS_iff` | the `Bool`s decide `IsLogTower` and regularity | proved |
| P-S1 | `repOfS_ok` | what `repOfS` checked | proved |
| P-S2 | `exists_baseS` | K9 with `hσ : ∀ c, (σ c)′ = 0` for `K` algebraic | proved |
| P-S3 | `walk_repS` | `walk_repK` with `hσ` | proved |
| P-S4 | `repOfS_sound` | K11 over `ConstSpan`, for every `σ` with constant values | proved |
| P-S5 | `integrateP_sound` | **E2E:** for any producer, under ADR 0008's E2E hypotheses and any field hom `κ : K →+* C`, the answer holds | proved |
| P-S6 | `towerModelS` | K14 over `ConstSpan` | proved |
| P-S7 | `integrateP_nonvacuous` | for every checked certificate, **every** algebraically closed `C` of characteristic 0 and **every** `κ : K →+* C`, there are `L`, `S`, `X` satisfying P-S5's hypotheses (v2, L-3) | **stated, plan** |
| P-S8 | `PD_total`, `integrateP_ne_unknown` | `dyn`'s parameters are `Total` with `checkTowerS`; `rischK₀ PD checkTowerS` never answers `unknown` on a log tower (v2, L-1) | proved |
| P-S9 | `integrateP_sound_indep` | for algebraically independent `γ`, a reading `κ` with `cᵢ ↦ γᵢ` exists and the answer holds for it (v2, L-2) | proved |

## The meaning, and specialization

- **Generic parameters only.** `κ : K →+* C` is a field hom, so it is injective on
  `ℚ[c₀, …, c_k]`: the images are algebraically independent over `ℚ`. Conversely, **P-S9**
  (`integrateP_sound_indep`) gives, for every algebraically independent `γ`, the reading
  `κ` with `cᵢ ↦ γᵢ` (ADR 0039's S7), and the answer holds for it. So the meaning is exactly
  "every assignment of algebraically independent constants" (e.g. `π` and `e^π`, if independent),
  and no other.
- **Specialization (not claimed).** Reading an answer at numeric or dependent values (`c = 1`,
  `c = √2`, `a = b`) is not covered.
  - `integral`: the certificate's denominators or the log arguments may vanish, or the antiderivative
    may change form at special values (`∫ x^c` at `c = −1`; here `∫ dx/(x + c)` is uniform, but
    `∫ dx/(x² + c)` changes form at `c = 0`: logs over `√−c` against `−1/x`; the answer's kind,
    `integral`, does not).
  - `notElementary`: at special values the integrand can become elementary to integrate
    (`∫ log(x + c)/x` at `c = 0` is `½ log² x`).
  - A specialization statement would need a separate argument (a Zariski-open set of good values,
    certified). The lead asked for it to be stated explicitly as a separate, conditional step.
  - ADR 0039's S11 (`notElem_transfer_indep`) is the only transfer we have, and it assumes
    algebraically independent values, which P-S5 already covers directly.
- **The test `∫ log(x + c)/x`** (Appendix B) is `notElementary` for generic `c`. At `c = 0` it is
  elementary. That is why the meaning has to be generic.

## Reach (through the Lean entry points; checklist item 9)

Measured through the Lean entry point itself: `integrateP buildS` compiled, as a scratch mode
`param` of `lake exe speccorpus` in a detached worktree at `ee6d52bc` with the draft as a module
(`~/scratch/wt-reach44`, not committed).
- **The entries:** `param_corpus.py` (untrusted) recomputes the 490 from the classifier and writes
  each integrand as an `ExprK (QT k)` tree, its parameters (sorted names) as `cvar k i`. 6 are not
  written: `√d`, `√e`, `√(−e/d)` are algebraic over `QT k`, so out of scope.
- **The run:** `run_reach.py`, per entry under proclimit (120 s, 6,144 MB), 6 jobs, nice 19,
  **no lock** (correctness; the times are not measurements). Records: `0044-draft/reach120.jsonl`,
  `0044-draft/reach600.jsonl`.

| parameters (k + 1) | entries | `integral` | `notElementary` | timeout (120 s) | Rubi elementary among answered |
|---|---|---|---|---|---|
| 1 | 56 | 25 | 31 | 0 | 25 of 56 |
| 2 | 19 | 7 | 11 | 1 | 7 of 18 |
| 3 | 47 | 0 | 0 | 47 | 0 of 0 |
| 4 | 40 | 0 | 0 | 40 | 0 of 0 |
| 5 | 14 | 0 | 0 | 14 | 0 of 0 |
| 6 | 9 | 0 | 0 | 9 | 0 of 0 |
| 7 | 9 | 0 | 0 | 9 | 0 of 0 |
| 8 | 141 | 0 | 0 | 141 | 0 of 0 |
| 9 | 149 | 0 | 0 | 149 | 0 of 0 |
| **all** | **484** | **32** | **42** | **410** | |

**74 of 484 answered (all with one or two parameters), every one in agreement with Rubi's kind of
answer:**
- each of the 32 `integral` answers has an elementary Rubi antiderivative;
- each of the 42 `notElementary` answers has a special-function one (`PolyLog`, `LogIntegral`,
  `ExpIntegralEi`);
- no disagreement (stop trigger 3);
- no failed run, and no refusal among the written entries: every timeout is a timeout;
- answered entries took a median of 1.4 s and at most 83 s; peak 86 MB.

**Every entry with three or more parameters timed out at 120 s.**
- **A sample of 23 timeouts at 600 s:** 1 answered (`P-3.4-233`, `x/log(c(a + b x²))`,
  `notElementary` in 290 s, agreeing with Rubi); 22 timed out again (1, 7, 5, 3, 3 and 3 entries
  with 2, 3, 4, 5, 8 and 9 parameters).
- **Stage profile** (scratch mode `paramprof`, two 3-parameter entries):

| entry | producer `buildS` | checker `repOfS` | `rischK₀` |
|---|---|---|---|
| `Log[(c(b + a x))/x]` | 6.6 s | 7.9 s | over 885 s (timeout at 900) |
| `x/Log[c(a + b x²)]` | 52.6 s | 53.6 s | 180.0 s (`notElementary`) |

**The cost is `QT k`'s arithmetic.** `QT k` is ADR 0039's nested `LvlK ℚ k`: a fraction field over
a fraction field, `k + 1` deep, normalized by gcds at every level. Every stage pays for it, and
`rischK₀` most. Nothing here is specific to this ADR: S2's own `QT 1` log-level runs took 130–240 s
interpreted (ADR 0039 §17.3). **The parameter count, not the front end, decides the reach:**
- 74 of 75 entries with one or two parameters;
- 0 of 409 with more (1 of 22 sampled at 600 s).

A flat representation of `ℚ(c₀, …, c_k)` (sparse multivariate polynomials, one gcd per operation)
is decision 3's option; it would serve S2b's 14,000 parametric exp entries too.

## What S2b would add on top

From `~/scratch/rubi-explog/REPORT.md` (untrusted classification of 51,837 Rubi entries):
- **14,235 parametric entries with an exp step** (≈8,900 with elementary Rubi answers), in the
  same meaning as here. 4,460 are exp/log, and 9,775 are trig/hyperbolic with symbolic arguments
  (`Sin[a + b x]`).
- **The trig part may need only a tan pullback over `ℚ(c)(t)`.** That gives a rational function
  over `QT k` (this front end's level, after the pullback) plus a `K₀` trig route, not S2b's exp
  run.
- **Parameter-free: at most 58 new verdicts.**
- **The cost finding below applies to S2b too:** exp towers over `QT 7`/`QT 8` would hit the same
  arithmetic.

## Stages, estimate, stop triggers

Raw Lean lines (library + tests), counted as ADR 0039 §15.2 counts them. Calibration (S2's
actuals, `~/scratch/stage-compare/REPORT.md`): S2 came in at about 1.2× its structural midpoint, and
composition proofs at about 2× (S1). Most of this ADR is already written and proved in the draft, so
only P-S7 and the build's packaging are estimates.

| part | raw lines | basis |
|---|---|---|
| P-C0 (in place) | 8 | done (`ee6d52bc`) |
| P-D1–P-D8, P-S0–P-S6 | 300–350 | the draft (344 lines, proved) |
| P-S7 (non-vacuity: the tower model carried into ADR 0039's `MO C n`, every generator a visited value) | 250–600 | structural; ADR 0008's E2E existence half is the precedent |
| `Test/Adr44Statements.lean` and its negative control | 100–150 | ADR 0039 M0's |
| tests (Appendix B split into 2–3 files under 300 s) | 150–250 | Appendix B, 125 lines, 141 s interpreted in one file |
| the compiled corpus record (`speccorpus` mode `param`) | 80–100 | the scratch runner, 90 lines (the driver is Python) |
| **total** | **890–1,460** | **× 1.2: 1,070–1,750; with 2× on P-S7: 1,370–2,470** |
| decision 1 (b), copies instead of P-C0 | +1,200 | the four files, 1,268 lines |
| decision 3, a faster field for many parameters | not estimated | likely larger than this ADR |

**Time:** 3–5 working days for the in-place option (P-C0 and the library: 1; P-S7: 1–2; tests,
statement check, corpus record and gate: 1–2).

**Stop triggers:**
1. the running total passes 2,500 raw;
2. P-S7 passes 1,200 lines;
3. any `integral`/`notElementary` disagreement with Rubi's kind of answer on the corpus (rule 14);
4. any signed-off body or statement edited beyond P-C0;
5. the measured reach (74 at 120 s) drops at the build.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage / checker | input | witness or problem data |
|---|---|---|
| `integrateP` | `e` | problem data (the user's) |
| | `prod e` (a `RepCertK`: visit order and `Ann` per position) | **witness**; checked by `repOfS` |
| `repOfS` | `e`, `c` | `e`: problem; `c`: witness. The tower, the values and every identity are computed by `walk` from `e` and `c`; regularity by `checkTowerS` on the computed tower |
| `rischK₀ PD checkTowerS` | `o.T`, `o.top` | computed by `repOfS` from `e` (not supplied) |
| `PD` | — | fixed parameters (`dyn`); `Sound` by `dyn_sound` |
| `buildS`/`decideS` | `e` | the producer: computes witnesses only; untrusted, any output is checked |

No output cites a sub-problem: `RischResultK.unknown` carries no reason, and refusals claim
nothing.

### 2. Degenerate settings (machine-checked rows in Appendix B unless marked)

| setting | behaviour | test |
|---|---|---|
| characteristic `p` | excluded: `K` has `CharZero` (and `QT k` is characteristic 0) | type-level |
| zero derivation / `X′ ≠ 1` | excluded by P-S5's `hX` | statement |
| `e = 0`, `e = c` (a constant) | `integral` | `run (q 0)`, `run c` |
| a parameter that cancels: `(c − c)·log x` | `integral` (the value is 0) | yes |
| a repeated factor: `1/(x + c)²` | `integral` | yes |
| `log 0`, `1/(c − c)` (undefined) | refused (the producer offers nothing; `repOfS` rejects `log 0` and `0⁻¹` too) | yes |
| a new constant `log c` (`log c · x`, `log(cx) − log x`) | refused | yes |
| an exp step | refused (`logTowerB`) | yes |
| degenerate witnesses: the empty certificate, a dropped visit, a repeated visit, a rewrite claiming `log u = 0`, two dependent log generators | rejected by `repOfS` | F1–F5 |
| `κ` not injective | impossible: a field hom | type-level (this is why the meaning is generic) |
| parameters at special values | not claimed | § Specialization (`log(x + c)/x` at `c = 0`) |

### 3. Honest-input controls

Every reject or refusal exit has an honest input that is not rejected:
- `repOfS`: the producer's certificate for `x·log(cx)` passes (the honest control beside F1–F4).
- The regularity rejection (F5) has `log(cx)` alone, with `x·log(cx)` answered `integral`.
- The exp refusal has the log-tower inputs.
- `notElementary`'s exit has `integral` answers on the same kind of tower (`x·log(cx)` against
  `1/log(cx)`).

### 4. No unstated signatures

Every definition and statement is in Appendix A; P-S7 is stated, with its plan.

### 5. Path coverage

`integrateP`'s branches:
- the producer offers nothing: refused (tested);
- `repOfS` errors: refused (F1–F5 through the run with a forging producer);
- an exp tower: refused (tested);
- a log tower: `rischK₀`, then `integral` and `notElementary` (tested).

`invalidTower` cannot occur after `repOfS` (it checked regularity with the same `checkTowerS`).
`unknown` is not produced on log towers: **P-S8** (`PD_total`, `integrateP_ne_unknown`; v2, review
L-1). End-to-end path tests: `x·log(cx)` and `1/log(cx)` flow
through every stage (producer, checker, `rischK₀`), as do the reach entries.

### 6. Stand-ins

None.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the checker accepts a certificate whose tower is not regular over `QT k` | `repOfS_ok`, `regularS_iff` |
| the computed value is not the integrand's value in the structure | `repOfS_sound`, `walk_repS` |
| the parameters are read as non-constants in `L` | `exists_baseS` (its hypothesis that σ's values are constants), `integrateP_sound` (that hypothesis from hconst through κ) |
| `rischK₀` runs on an exp tower, where S10a does not apply | `logTowerB_iff`, `integrateP_sound` |
| the realization built from the representation is not a realization (`gen`) | `adjoin_range_of_isRepS`, `integrateP_sound` |
| an answer at generic parameters is read at special values | `integrateP_sound` (its κ is a field hom: generic only; specialization is a non-claim) |
| a forged certificate makes the run answer | `integrateP_sound` (any producer) |
| the run answers `unknown` on a checked log tower (v2, review L-1) | `integrateP_ne_unknown`, `PD_total` |
| no structure satisfies the hypotheses (item 10) | `integrateP_nonvacuous` (stated; plan), `towerModelS` (proved: the tower model makes the integrand defined with the computed value) |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec: `notes/decisions/0044-draft/mutants.json`, with `Draft.lean` and `Tests.lean` beside it (copies of
`~/scratch/adr44/`). Command (from `~/scratch/adr44`; the harness is this branch's, i.e. `main`'s
at `37951e03`): `nice -n 19 python3 ~/scratch/wt-adr44/scripts/mutate_common.py mutants.json
--strict-listings`.
Output (`mutants.out`, exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (136.2 s)
M1 regularS accepts every tower: 2 #guard failures, 0 other errors -> caught
M2 repOfS without the length check: 0 #guard failures, 0 other errors -> survives (equivalent: every visit reads its children's values (visitOne's `ch`), and the last position is `e` itself, whose value repOfS reads; every subterm of `e` is a descendant of `e`, so a walk that reaches the last position has visited every subterm: the length check never fires after a successful walk and read)
M3 repOfS returns position 0's value, not e's: 4 #guard failures, 0 other errors -> caught
M4 logTowerB accepts exp steps: 1 #guard failures, 1 other errors -> caught
M5 dyn's stage replaced by `no` everywhere: 5 #guard failures, 0 other errors -> caught
M6 the producer makes every log a generator: 2 #guard failures, 0 other errors -> caught
summary: 5 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (148.8 s)
P1 integral read as its negation: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 notElementary read without the negation: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 a refusal read as a claim (False): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 3 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []

real	25m12.223s
user	26m18.200s
sys	1m25.501s
exit 0
```

- **M2 is argued equivalent.** Every visit reads its children's values, and the last position is
  `e` itself. So a walk that reaches it has visited every subterm, and the length check never
  fires after a successful walk and read.
- **P1–P3 mutate the meaning** (proofs-on mode); P-S5's proof breaks for each.

### 9. Corpus reach

See "Reach". Measured through the Lean entry point itself (`integrateP buildS`, compiled), not
through the producer.

### 10. Non-vacuity

P-S5's hypotheses quantify over structures. P-S7 (`integrateP_nonvacuous`, stated with its plan)
says they are satisfiable for every checked certificate, every `C` and every `κ` (v2, L-3), and P-S6 (`towerModelS`, proved) is its
core: the tower model makes `e` defined with the computed value. Failure-site row "no structure
satisfies the hypotheses".

### 11. Routing conservativity

Not a routing change: a new entry point beside `integrateExpr`. As a conservativity guard
nonetheless, on four parameter-free inputs embedded in `QT 0` the verdict equals `integrateExpr`'s
(Appendix B: `x log x`, `1/log x`, `log(x + 1)/x`, `1/(x² + 1)`).

### 12. Negative controls are non-vacuous

| control | why it is not trivially refused |
|---|---|
| F1 | the producer's certificate with only the log witnesses changed |
| F2 | the honest certificate minus one visit |
| F3 | the honest certificate plus one repeated visit |
| F5 | an honest-shaped certificate (every node visited, generators for the logs) whose only defect is the dependent second log |
| F4 (the empty certificate) | **vacuous by item 12's definition**; kept as a degenerate-witness row only |
| G1–G9 (the review's, v2) | each near an honest certificate: `log c` as a generator (G1), a wrong rewrite (G2), `N = 2` (G5), `1/0` and `log 0` as plain or generator (G6, G7), an out-of-range position (G8), the visits reversed (G9); G3 and G4 are honest certificates of the same shapes, accepted |

### 13. Implementations of a level's questions

None implemented here. The run calls `rischK₀` with ADR 0039's `dyn` parameters, whose `Sound`
obligations are `dyn_sound`.

### 14. Statement check in ci.yml

At build: `Test/Adr44Statements.lean` (P-S0 to P-S7 verbatim) with its negative control. It joins
`fullsuite.sh` and `ci.yml`'s statement step in the same merge.

## Build log (2026-11-20; branch `adr44-param-front`)

**State: built, not merged; stopped for the lead's trust-base sign-off before the gate.**

| commit | content |
|---|---|
| `ee6d52bc` | P-C0 (signed off as an ADR 0018 amendment) |
| `8b460774` | `Risch/ParamFront/Run.lean` (P-D1–P-D8, 143 lines) and `Sound.lean` (P-S0–P-S9, 400 lines); **P-S7 proved** (ADR 0008's `e2eModel` over `K`, for every `C` and `κ`: `exists_realizationK`, `ofFamilies_map`, an `ExprK` port of `Expr.defined_eval_map`, the walk invariant `GenInvS`, `adjoin_range_comp_gensK`). Every statement uses only `propext`, `Classical.choice`, `Quot.sound` |
| `ca1b12a0`, `4bbd081a` | `Test/Adr44.lean` (honest answers, refusals, degenerate inputs, conservativity), `Test/Adr44Forge.lean` (F1–F5, G1–G9), `Test/Adr44TwoLog.lean` (L-5); narrow imports (the harness's rule 10) |
| `d5d03f71`, `2742d6c9` | **trust base:** `Test/Adr44Statements.lean` (P-S0–P-S9 verbatim, `type_of%` `rfl`, `#same_binders`; P-D1–P-D7 by body copies), its negative control `scripts/test_adr44_statements.py` (2 positive, 21 negative controls: passed); the lemma map's RISCH-0044-1 |
| `45bcd66b` | **trust base (proposal):** the statement check in `fullsuite.sh` and `ci.yml`'s trust-base step (checklist item 14) |
| `1b323d77` | `speccorpus` modes `param`/`paramprof`; `scripts/run_paramcorpus.py` (selects the 490 entries: the same ids and trees as the reach measurement; selftest 0 failures); `corpus/param_entries.json` |
| `ea4d911f` | merge of `origin/main` (`main`'s harness `66ba4048`; the trust-base lists keep `main`'s ADR 11A and 43 controls) |

**Lines** (raw, as §15.2 of ADR 0039 counts them): library 543, tests 245, statement check 334,
`SpecCorpus` +98, P-C0 8, `Risch.lean` 2: **1,230**, inside the estimate (1,070–1,750).

**Tests** (`lake env lean`, a loaded machine): `Adr44` 114 s, `Adr44Forge` 76 s, `Adr44TwoLog` 89 s,
`Adr44Statements` 3 s, all exit 0.

**Solo times** (under the lock, load 1.25, 2026-11-20; the lead: a file above ~75 s alone gets a
parallel-phase budget of about 4× solo, in this merge): `Adr44` 101.5 s (4.1 GB), `Adr44Forge`
61.8 s, `Adr44TwoLog` 62.6 s, `Adr44Statements` 2.6 s. So `Test/Adr44.lean` has a BUDGET of 400 s
in `scripts/run_tests.py`; the others keep the 300 s default. **Signed off by the lead (2026-11-20):**
`Test/Adr44Statements.lean`, `scripts/test_adr44_statements.py`, RISCH-0044-1, the `fullsuite.sh`
and `ci.yml` lines.

**L-5 (two-log towers over `ℚ(c)`, compiled, `paramprof`, proclimit 1,500 s):**

| integrand | answer | time |
|---|---|---|
| `log x / (x · log(x + c))` | `notElementary`, `n = 2` | 9 s (guarded: `Test/Adr44TwoLog.lean`, 65–89 s interpreted) |
| `log x + log(x + c)` | `integral`, `n = 2` | 365 s (too slow for a test file) |
| `log x · log(x + c)` | timeout | over 1,500 s (producer and checker under 1 s each; `rischK₀` the rest) |

So two-log towers over `ℚ(c)` are answered through this front end, but cost grows quickly with the
tower as well as with the parameters (the flat field's ADR, next).

**L-6 (mutation with `main`'s harness, `notes/decisions/0044-mutants.json` over the library files, `--strict-listings`, exit 0):**

```
proofs sorried (rule 12): 14; kept: ['ExprK.defined_eval_mapS (equations)', 'LvlK.gens_zeroS (equations)', 'logTowerB_iff (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (295.3 s)
M1 regularS accepts every tower: 4 #guard failures, 0 other errors -> caught
M2 repOfS without the length check: 0 #guard failures, 0 other errors -> survives (equivalent: every visit reads its children's values (visitOne's `ch`), and the last position is `e` itself, whose value repOfS reads; every subterm of `e` is a descendant of `e`, so a walk that reaches the last position has visited every subterm: the length check never fires after a successful walk and read)
M3 repOfS returns position 0's value, not e's: 5 #guard failures, 0 other errors -> caught
M4 logTowerB accepts exp steps: 1 #guard failures, 1 other errors -> caught
M5 dyn's stage replaced by `no` everywhere: 6 #guard failures, 0 other errors -> caught
M6 the producer makes every log a generator: 2 #guard failures, 0 other errors -> caught
summary: 5 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (292.1 s)
P1 integral read as its negation: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 notElementary read without the negation: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 a refusal read as a claim (False): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 3 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []

real	50m27.036s
user	52m42.904s
sys	3m15.070s
exit 0
```

**CI self-tests after the `ci.yml` change** (CLAUDE.md rule 12):
- `test_docs_only.sh`, `test_preflight.sh` and `test_gate_merge.sh`: all cases ok. The first runs
  of the last two failed because the lemma map then lacked RISCH-0044-1; fixed in `2742d6c9`.
- `test_ci_local.sh`: the first run failed one case, `busy-detected` (mean other cores 26.6 → 31.9
  on an already busy machine; it compares load before and after its own stress). The re-run after
  this session's runs ended: all cases ok (358 s).
- `preflight.sh`: passed.

**The corpus record** (`scripts/run_paramcorpus.py --run --par 6 --secs 120`, no lock): printed "74 of 484 answered (32 integral, 42 notElementary); 410 timeouts;
problems 0", exit 0. The same as the reach measurement with the draft (§ Reach): every answered
entry agrees with Rubi's kind, and every entry with three or more parameters times out at 120 s.
Records: `corpus/param_results.json`, `corpus/PARAM_RESULTS.md`:

| parameters | entries | `integral` | `notElementary` | timeout | answers agreeing with Rubi's kind |
|---|---|---|---|---|---|
| 1 | 56 | 25 | 31 | 0 | 56 of 56 |
| 2 | 19 | 7 | 11 | 1 | 18 of 18 |
| 3 | 47 | 0 | 0 | 47 | 0 of 0 |
| 4 | 40 | 0 | 0 | 40 | 0 of 0 |
| 5 | 14 | 0 | 0 | 14 | 0 of 0 |
| 6 | 9 | 0 | 0 | 9 | 0 of 0 |
| 7 | 9 | 0 | 0 | 9 | 0 of 0 |
| 8 | 141 | 0 | 0 | 141 | 0 of 0 |
| 9 | 149 | 0 | 0 | 149 | 0 of 0 |


## Commands run (2026-11-20)

All in `~/scratch/wt-adr44` (branch `adr44-param-front`: `main` at `37951e03` plus P-C0, `ee6d52bc`).
- **P-C0:** `lake build Risch` printed "Build completed successfully (4807 jobs)" (exit 0), and
  `lake env lean Test/M2ISignedOff.lean` exited 0.
- **The draft:** `lake env lean ~/scratch/adr44/Draft.lean`: one warning (`integrateP_nonvacuous`
  uses `sorry`), no error.
- **Draft and tests together** (`cat Draft.lean Tests.lean`): no error, every `#guard` passes;
  141 s interpreted (v1); v2 (P-S7 restated, P-S8, P-S9, G1–G9): no error, every `#guard` passes,
  189 s.
- **Failure-site check (v2):** `python3 scripts/check_failure_sites.py notes/decisions/0044-param-front-end.md --section "7. Failure-site table" --draft ~/scratch/adr44/Draft.lean --root ~/scratch/wt-adr44`:

```
ok   row the checker accepts a certificate whose tower is not regular over `QT k`: repOfS_ok, regularS_iff
ok   row the computed value is not the integrand's value in the structure: repOfS_sound, walk_repS
ok   row the parameters are read as non-constants in `L`: exists_baseS, integrateP_sound
ok   row `rischK₀` runs on an exp tower, where S10a does not apply: logTowerB_iff, integrateP_sound
ok   row the realization built from the representation is not a realization (`gen`): adjoin_range_of_isRepS, integrateP_sound
ok   row an answer at generic parameters is read at special values: integrateP_sound
ok   row a forged certificate makes the run answer: integrateP_sound
ok   row the run answers `unknown` on a checked log tower (v2, review L-1): integrateP_ne_unknown, PD_total
ok   row no structure satisfies the hypotheses (item 10): integrateP_nonvacuous, towerModelS
failure-site check passed (9 rows, draft /home/claude/scratch/adr44/Draft.lean)
exit 0
```

- **Mutation:** §8 (exit 0, 25 min).
- **Reach:** `param_corpus.py` printed "490 entries; 484 written; max k 8". `run_reach.py 120 6`
  over all 484, then `run_reach.py 600 6` on 23 sampled timeouts (§ Reach).
- **Stage profile:** the scratch `paramprof` mode, proclimit 900 s.

## Appendix A: the Lean draft v2 (`~/scratch/adr44/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0044 draft: the parametric front end

Expressions with symbolic parameters are `ExprK (QT k)`: the parameters are the indeterminates
`cvar k i` of `QT k = ℚ(c₀, …, c_k)` (ADR 0039 D4), as constants. The run: an untrusted producer
offers a representation certificate (witnesses only, rule 9c); `repOfS` checks it over any
`ConstSpan` field (ADR 0018's walk, then `checkTowerS` in place of `checkTowerK`); on a log tower,
`rischK₀` with `dyn`'s parameters (ADR 0039, S10a with `dyn_sound`) answers; otherwise the run
refuses.

The meaning (P-D7, P-S5): every answer is a statement about the integrand **with its parameters as
indeterminates**: in every exp/log structure on a field `L` with algebraically closed constants
`C`, for every field hom `κ : K →+* C` (so the parameters go to constants algebraically
independent over `ℚ`), at `X` with `X′ = 1`, where `e` is defined and `L` is generated over `C` by
`X` and the subterms' values. Specialization to numeric values is not claimed.

Compiled against `main` with the in-place change P-C0 (the unused `[ConstCoords K]` binders
dropped from `Risch/BuildK/{Walk,Model,Embed,Rep}.lean`; `regularB_iffK`, `repOfK_ok`,
`towerModelK`, `repOfK_sound` keep theirs explicitly).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.PF

open Risch Risch.Run Risch.Exp Risch.P11b Risch.M2I Risch.S2
open Risch.Build (ExpLog)
open scoped Differential

section Defs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **P-D1.** Regularity, decided by ADR 0039's `checkTowerS` (over `ConstSpan`). -/
def regularS {n : ℕ} (T : TowerK K n) : Bool :=
  match checkTowerS T with
  | .regular => true
  | _ => false

/-- **P-D2. The representation checker over `ConstSpan`:** ADR 0018's `repOfK` (D4) with
`regularS` in place of `regularB`. Walk all positions with the checker's own step (`walk`),
check regularity, return the tower and the value of `e` (the last position). -/
def repOfS (e : ExprK K) (c : RepCertK) : Except String (RepOutK K) := do
  let sub := e.subterms
  let s ← walk sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  if !regularS s.T then throw "the tower is not regular"
  let v ← s.getE (sub.length - 1)
  pure ⟨s.n, s.T, s.val, v⟩

/-- **P-D3.** Every step is a log (the `Bool` of `TowerK.IsLogTower`). -/
def logTowerB : {n : ℕ} → TowerK K n → Bool
  | 0, .base => true
  | _, .snoc T (.log _ _) => logTowerB T
  | _, .snoc _ (.exp _) => false

/-- **P-D4.** `dyn`'s parameters over `K` (ADR 0039 M5; `Sound` by `RunParamsK.dyn_sound`). -/
def PD : RunParamsK K :=
  RunParamsK.ofFP (FactorProducer.dyn0 K) (fun n => FactorProducer.dyn K (LvlK K n))
    (fun T lc w => limitedIntegrateXK T lc w)

/-- **P-D5. The answer:** `rischK₀`'s answer on the tower and value a checked certificate gives,
on a log tower; or a refusal (claims nothing). -/
inductive ParamResult (e : ExprK K) where
  | ran (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) (hL : logTowerB o.T = true)
      (r : RischResultK o.T o.top)
  | refused (why : String)

/-- **P-D6. The run.** The producer `prod` is untrusted (it offers witnesses only); the tower,
the values and every identity are computed from `e` and checked (rule 9c). -/
def integrateP (prod : ExprK K → Option RepCertK) (e : ExprK K) : ParamResult e :=
  match prod e with
  | none => .refused "no representation offered"
  | some c =>
    match h : repOfS e c with
    | .error m => .refused m
    | .ok o =>
      if hL : logTowerB o.T = true then .ran c o h hL (rischK₀ PD checkTowerS o.T o.top)
      else .refused "an exp step (S2b)"

/-- **P-D8 (untrusted producer).** ADR 0018's `decideK` over `ConstSpan` (`spanQS` for `spanQK`),
with every report a refusal (`none`). -/
def decideS (sub : List (ExprK K)) (s : St K) (p : ℕ) : Option Ann := do
  let node ← sub[p]?
  let ch (c : ExprK K) : Option (LvlK K s.n) := s.get (posOf sub c)
  let kOf (r : Fin s.n → ℚ) : List ℤ :=
    (List.finRange s.n).map fun j => ((denL r : ℚ) * r j).num
  match node with
  | .exp b => do
      let v ← ch b
      match spanQS s.T.w (s.T.D v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let q ← constOfK ((N : LvlK K s.n) * v - combZ (vecOf k s.n) s.T.theta)
        if q = 0 ∧ N = 1 then pure (.rw 1 k) else none
  | .log b => do
      let v ← ch b
      if v = 0 then none
      match spanQS s.T.w (s.T.D v / v) with
      | none => pure .gen
      | some r =>
        let N := denL r
        let k := kOf r
        let κ ← constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad)
        if κ = 1 ∧ N = 1 then pure (.rw 1 k) else none
  | _ => pure .plain

/-- **P-D8 (untrusted producer).** Visit the subterms in order (children first: `subterms` is
post-order), deciding each witness with `decideS` and advancing with the checker's own step. -/
def buildS (e : ExprK K) : Option RepCertK :=
  let sub := e.subterms
  let rec go : List ℕ → St K → List (ℕ × Ann) → Option RepCertK
    | [], _, acc => some ⟨acc⟩
    | p :: ps, s, acc => do
      let a ← decideS sub s p
      match visitOne sub s p a with
      | .ok s' => go ps s' (acc ++ [(p, a)])
      | .error _ => none
  go (List.range sub.length) St.init []

end Defs

/-! ## P-D7: what an answer means -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **P-D7. The meaning** in `S` at `X`, with the parameters read by `κ : K →+* C` (a field hom:
the parameters go to constants of `L` algebraically independent over `ℚ`). -/
def ParamResult.Holds {e : ExprK K} (κ : K →+* C) (S : ExpLog L) (X : L) : ParamResult e → Prop
  | .ran _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) S X)
    | .notElementary =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .refused _ => True

end Meaning

/-! ## Statements -/

section Statements

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **P-S0.** `logTowerB` decides `IsLogTower`. -/
theorem logTowerB_iff : {n : ℕ} → (T : TowerK K n) → (logTowerB T = true ↔ T.IsLogTower)
  | 0, .base => by simp [logTowerB, TowerK.IsLogTower]
  | _, .snoc T (.log _ _) => by simp only [logTowerB, TowerK.IsLogTower]; exact logTowerB_iff T
  | _, .snoc _ (.exp _) => by simp [logTowerB, TowerK.IsLogTower]

/-- **P-S0.** `regularS` decides regularity (ADR 0039's `checkTowerS_regular_iff`). -/
theorem regularS_iff {n : ℕ} (T : TowerK K n) : regularS T = true ↔ IsRegularTowerK T := by
  rw [← checkTowerS_regular_iff]
  unfold regularS
  split <;> simp_all

set_option linter.unusedSimpArgs false in
/-- **P-S1.** What `repOfS` checked. -/
theorem repOfS_ok {e : ExprK K} {c : RepCertK} {o : RepOutK K} (h : repOfS e c = .ok o) :
    ∃ s : St K, walk e.subterms c.visit = .ok s ∧ s.val.length = e.subterms.length ∧
      IsRegularTowerK s.T ∧ ∃ v, s.get (e.subterms.length - 1) = some v ∧
      o = ⟨s.n, s.T, s.val, v⟩ := by
  unfold repOfS at h
  cases hw : walk e.subterms c.visit with
  | error m => simp [hw, bind, Except.bind] at h
  | ok s =>
    simp only [hw, bind, Except.bind] at h
    by_cases hl : s.val.length = e.subterms.length
    · by_cases hr : regularS s.T = true
      · simp only [hl, hr, ne_eq, not_true_eq_false, ite_false, Bool.not_true, Bool.false_eq_true,
          pure, Except.pure] at h
        cases hv : s.get (e.subterms.length - 1) with
        | none => simp [St.getE, hv, throw, throwThe, MonadExceptOf.throw] at h
        | some v =>
          simp only [St.getE, hv] at h
          cases h
          exact ⟨s, rfl, hl, (regularS_iff _).mp hr, v, hv, rfl⟩
      · simp [hl, hr, throw, throwThe, MonadExceptOf.throw] at h
    · simp [hl, throw, throwThe, MonadExceptOf.throw] at h

variable {L : Type u} [Field L] [Differential L]

/-- **P-S2 (K9 with constant constants).** The base: `X′ = 1` and any `σ : K →+* L` whose values
are constants give a differential embedding of `K(x)` with `x ↦ X` and `φ ∘ cst = σ`. (K9 derives
`hσ` from `K` algebraic over `ℚ`; here it is a hypothesis, since `ℚ(c)` is not algebraic.) -/
theorem exists_baseS [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (X : L) (hX : X′ = 1) :
    ∃ φ : LvlK K 0 →+* L, (∀ a, φ ((TowerK.base : TowerK K 0).D a) = (φ a)′) ∧
      φ (LvlK.x 0) = X ∧ ∀ c, φ (LvlK.cst 0 c) = σ c := by
  let _ : Differential K := ⟨0⟩
  let _ : Algebra K L := σ.toAlgebra
  have _ : DifferentialAlgebra K L := ⟨fun c => by
    change (σ c)′ = σ ((0 : Derivation ℤ K K) c)
    rw [hσ, Derivation.zero_apply, map_zero]⟩
  have htr : Transcendental K X := by
    intro halg
    obtain ⟨v, hv⟩ := Risch.Build.s3_log_core X halg.isIntegral (1 : K) (by rw [hX, map_one])
    exact one_ne_zero (hv.symm.trans rfl)
  obtain ⟨ψ, hD, hC, hXψ⟩ := Risch.Build.exists_fracLift X htr (CompPoly.CPolynomial.C 1) (by
    rw [CompPoly.CPolynomial.C_toPoly, Polynomial.aeval_C, hX, map_one])
  exact ⟨ψ, hD, hXψ, fun c => hC c⟩

/-- **P-S3 (`walk_repK` with constant constants).** The walk gives an embedding on every regular
end state. -/
theorem walk_repS [CharZero L] {σ : K →+* L} (hσ : ∀ c, (σ c)′ = 0) {e : ExprK K} {S : ExpLog L}
    {X : L} (hX : X′ = 1) (hdef : e.Defined σ S X) {vs : List (ℕ × Ann)} {s : St K}
    (hw : walk e.subterms vs = .ok s) (hreg : IsRegularTowerK s.T) :
    ∃ φ, RepInvK σ e.subterms S X s φ := by
  have hloc := (ExprK.defined_iff σ S X e).mp hdef
  refine walk_induction' (sub := e.subterms)
    (fun s => IsRegularTowerK s.T → ∃ φ, RepInvK σ e.subterms S X s φ) ?_ ?_ hw hreg
  · intro _
    obtain ⟨φ, hD, hx, hc⟩ := exists_baseS σ hσ X hX
    refine ⟨φ, ?_⟩
    unfold RepInvK
    exact ⟨hD, hx, hc, (fun pv hpv => by cases hpv), fun j => Fin.elim0 j⟩
  · intro s p s' _ hv ih hreg'
    obtain ⟨φ, hφ⟩ := ih (hv.regular_ofK hreg')
    exact RepInvK.visit hloc hv hreg' hφ

/-- **P-S4 (K11 over `ConstSpan`).** A checked certificate gives a tower regular over `K` in
which every subterm has a value, and in every exp/log structure in which `e` is defined, for
every `σ` with constant values, a differential embedding of the tower with `IsRepK σ` sends the
top value to `e`'s. -/
theorem repOfS_sound [CharZero L] (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) :
    IsRegularTowerK o.T ∧
    (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (σ : K →+* L), (∀ c, (σ c)′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 → e.Defined σ S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK σ e.subterms o.T o.vals S X φ ∧ φ o.top = e.eval σ S X := by
  obtain ⟨s, hw, hl, hreg, v, hv, rfl⟩ := repOfS_ok h
  refine ⟨hreg, ?_, ?_⟩
  · have hpos : PosInvK e.subterms s :=
      walk_induction' (PosInvK e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
        (fun _ _ _ hn hv h => h.visit hn hv) hw
    exact hpos.covers hl
  · intro σ hσ S X hX hdef
    obtain ⟨φ, hD, hx, hc, hvals, -⟩ := walk_repS hσ hX hdef hw hreg
    refine ⟨φ, ⟨hD, hx, hc, hvals⟩, ?_⟩
    rw [hvals _ (St.mem_val_of_get hv), getD_of_getElem?K (ExprK.getElem?_subterms_last e)]

/-- **P-S6 (K14 over `ConstSpan`).** The tower model on the computed tower's own field, with the
constants read by `LvlK.cst`, makes `e` defined with the computed value. -/
theorem towerModelS (e : ExprK K) (c : RepCertK) (o : RepOutK K) (h : repOfS e c = .ok o) :
    letI : Differential (LvlK K o.n) := ⟨o.T.D⟩
    ∃ S : ExpLog (LvlK K o.n), e.Defined (LvlK.cst o.n) S (LvlK.x o.n) ∧
      e.eval (LvlK.cst o.n) S (LvlK.x o.n) = o.top := by
  obtain ⟨s, hw, -, hreg, v, hv, rfl⟩ := repOfS_ok h
  have hinv : LocalInv e.subterms s :=
    walk_induction' (LocalInv e.subterms) (LocalInv.init _) (fun _ _ _ _ hv h => h.visit hv) hw
  exact ⟨towerExpLogK s.T hreg, hinv.eval hreg e _ v (St.mem_val_of_get hv)
    (ExprK.getElem?_subterms_last e)⟩

/-- Every visited value's image generates: `X` and the subterms' values lie in `φ`'s range. -/
theorem adjoin_range_of_isRepS {C : Type u} [Field C] [Algebra C L] (σ : K →+* L) (e : ExprK K)
    (o : RepOutK K) (hcov : ∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) (S : ExpLog L) (X : L)
    (φ : LvlK K o.n →+* L) (hφ : IsRepK σ e.subterms o.T o.vals S X φ)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤) :
    IntermediateField.adjoin C (Set.range φ) = ⊤ := by
  refine eq_top_iff.2 (hgen ▸ IntermediateField.adjoin.mono C _ _ ?_)
  rintro y (rfl | ⟨s, hs, rfl⟩)
  · exact ⟨LvlK.x o.n, hφ.2.1⟩
  · obtain ⟨p, hp, hps⟩ := List.getElem_of_mem hs
    obtain ⟨v, hv⟩ := hcov p hp
    refine ⟨v, ?_⟩
    rw [hφ.2.2.2 _ hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some, hps]

/-- **P-S5 (E2E, the front end's correctness).** For any producer, if `L`'s constants are an
algebraically closed `C`, `L` is generated over `C` by `X` and the values of `e`'s subterms, and
`κ : K →+* C` reads the parameters, then in every exp/log structure on `L` in which `e` is
defined at `X` (`X′ = 1`), `integrateP prod e`'s answer holds. -/
theorem integrateP_sound (prod : ExprK K → Option RepCertK) (e : ExprK K) {C : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e.Defined ((algebraMap C L).comp κ) S X) :
    (integrateP prod e).Holds κ S X := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  unfold integrateP
  split
  · trivial
  · rename_i c _
    split
    · trivial
    · rename_i o h
      split
      · rename_i hL
        set σ : K →+* L := (algebraMap C L).comp κ
        have hσ : ∀ c, (σ c)′ = 0 := fun c => hconst (κ c)
        obtain ⟨-, hcov, hrep⟩ := repOfS_sound (L := L) e c o h
        obtain ⟨φ, hφ, htop⟩ := hrep σ hσ S X hX hdef
        let ρ : RealizationK o.T C L :=
          { ρ := φ
            κ := κ
            cst := hφ.2.2.1
            deriv := hφ.1
            const := hconst
            constants := hC
            gen := adjoin_range_of_isRepS σ e o hcov S X φ hφ hgen }
        have hs := rischK₀_sound PD checkTowerS RunParamsK.dyn_sound o.T
          ((logTowerB_iff o.T).mp hL) o.top ρ
        have hρ : ρ.ρ o.top = e.eval σ S X := htop
        unfold ParamResult.Holds
        generalize rischK₀ PD checkTowerS o.T o.top = r at hs
        cases r with
        | integral a b => simpa [RischResultK.Holds, hρ] using hs
        | notElementary => simpa [RischResultK.Holds, hρ] using hs
        | invalidTower w => simpa [RischResultK.Holds] using hs
        | unknown => trivial
      · trivial

/-- **P-S7 (non-vacuity of P-S5's hypotheses; v2, review L-3: for every `C` and `κ`).** For every
checked certificate, every algebraically closed `C` of characteristic 0 and every field hom
`κ : K →+* C`, there are `L`, `S` and `X` satisfying P-S5's hypotheses. So the meaning is non-vacuous
for each generic reading, a consumer's actual constants included. *Plan: `L` = ADR 0039's model
`MO C o.n` with `embK` (`exists_realizationK` at `C`, `κ`); the structure `towerExpLogK` carried along
`embK` (`ofFamilies` on the images of `θ` and `ρ`); `hgen` from `embK_gen` and every generator being
a visited value (an invariant of the walk: each `push` is a `.gen` visit).* -/
theorem integrateP_nonvacuous (e : ExprK K) (c : RepCertK) (o : RepOutK K)
    (h : repOfS e c = .ok o) (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (κ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      X′ = 1 ∧
      IntermediateField.adjoin C
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ ∧
      e.Defined ((algebraMap C L).comp κ) S X := by
  sorry

/-- **P-S8 (v2, review L-1).** `dyn`'s parameters are total with `checkTowerS` (assembled from
ADR 0039's components: `logStageK_dyn_ok`, `logStageK0_dyn_ok`, `limitedIntegrateXK_LI_ne_fail`,
`limitedIntegrateXK_LI_sol_ok`, `checkTowerS_ne_failed`). -/
theorem PD_total : (PD : RunParamsK K).Total checkTowerS :=
  ⟨fun T u hu f hT hreg => logStageK_dyn_ok (fun n => lvlToConst_lawful n) T u hu f hT hreg,
    fun f => logStageK0_dyn_ok f,
    fun T u hu lc hT hreg => limitedIntegrateXK_LI_ne_fail T u hu lc hT hreg,
    fun T u hu p b c hT hreg h => limitedIntegrateXK_LI_sol_ok T u hu p b c hT hreg h,
    fun T => checkTowerS_ne_failed T⟩

/-- **P-S8 (v2, review L-1).** The run never answers `unknown` on a log tower (ADR 0039's
`rischK₀_total_log` with `PD_total`). -/
theorem integrateP_ne_unknown {n : ℕ} (T : TowerK K n) (hT : T.IsLogTower) (f : LvlK K n) :
    rischK₀ PD checkTowerS T f ≠ .unknown :=
  rischK₀_total_log PD checkTowerS PD_total (fun T h => checkTowerS_regular T h) T hT f

end Statements

/-! ## P-S9: the meaning in terms of algebraically independent values (v2, review L-2) -/

section Indep

open scoped Differential

/-- **P-S9 (v2, review L-2).** For algebraically independent `γ`, the reading `cᵢ ↦ γᵢ` exists
(ADR 0039's S7, `evalQT_exists`), and the answer holds for it in every structure meeting P-S5's
hypotheses. With P-S5's `κ` (a field hom: its images are algebraically independent), this is the
meaning sentence "generic parameters"; specialization is its complement, not claimed. -/
theorem integrateP_sound_indep (k : ℕ) (prod : ExprK (QT k) → Option RepCertK) (e : ExprK (QT k))
    {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : QT k →+* C, (∀ i, κ (cvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L),
        X′ = 1 →
        IntermediateField.adjoin C
          (insert X {y | ∃ s ∈ e.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤ →
        e.Defined ((algebraMap C L).comp κ) S X → (integrateP prod e).Holds κ S X := by
  obtain ⟨κ, hκ⟩ := evalQT_exists k γ hγ
  exact ⟨κ, hκ, fun hconst hC S X hX hgen hdef =>
    integrateP_sound prod e κ hconst hC S X hX hgen hdef⟩

end Indep

end Risch.PF
```

## Appendix B: the tests v2 (`~/scratch/adr44/Tests.lean`, verbatim; appended to the draft)

```lean
/-! ## Appendix B: the tests (appended to the draft; `QT 0`, and `QT 1` at the base, for cost) -/

namespace Risch.PF.Tests

open Risch Risch.M2I Risch.S2 Risch.PF

abbrev E0 := ExprK (QT 0)
abbrev E1 := ExprK (QT 1)
/-- The parameter `c` of `QT 0 = ℚ(c)`. -/
def c : E0 := .cst (cvar 0 0)
def q (r : ℚ) : E0 := .cst (r : QT 0)
def X : E0 := .x
def a1 : E1 := .cst (cvar 1 0)
def b1 : E1 := .cst (cvar 1 1)

def kind {k : ℕ} {e : ExprK (QT k)} : ParamResult e → String
  | .ran _ _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown => "unknown"
    | .invalidTower _ => "invalidTower"
  | .refused m => s!"refused: {m}"

/-- The run with the untrusted producer `buildS`. -/
def run {k : ℕ} (e : ExprK (QT k)) : String := kind (integrateP buildS e)

/-! ### Honest answers -/

-- `integral` (log tower over `ℚ(c)`; the log part over `ℚ(c)`, and a root sum for `x² + c`)
#guard run (.mul X (.log (.mul c X))) == "integral"
#guard run (.mul c (.inv X)) == "integral"
#guard run (.inv (.add (.zpow X 2) c)) == "integral"
#guard run (.mul (.zpow X 2) (.zpow (.log (.mul c X)) 2)) == "integral"
-- `notElementary` (S10a with `dyn_sound`): `∫ dx/log(cx)` (li) and `∫ log(x + c)/x` (dilog)
#guard run (.inv (.log (.mul c X))) == "notElementary"
#guard run (.mul (.log (.add X c)) (.inv X)) == "notElementary"
-- `QT 1` at the base: `∫ a·b·x`
#guard run (.mul (.mul a1 b1) .x) == "integral"

/-! ### Refusals (claim nothing) -/

-- an exp step: S2b's
#guard run (.exp (.mul c X)) == "refused: an exp step (S2b)"
-- a new constant `log c` (`log(cx) − log x`, `log c · x`): the producer offers nothing
#guard run (.add (.log (.mul c X)) (.neg (.log X))) == "refused: no representation offered"
#guard run (.mul (.log c) X) == "refused: no representation offered"

/-! ### Degenerate inputs (checklist item 2) -/

#guard run (q 0) == "integral"
#guard run c == "integral"
#guard run (.mul (.add c (.neg c)) (.log X)) == "integral"
-- a repeated factor
#guard run (.inv (.zpow (.add X c) 2)) == "integral"
-- the parameter only in a log's argument, squared
#guard run (.mul (.zpow (.log (.mul c X)) 2) (.inv X)) == "integral"
-- `log 0` and `1/0` are undefined: the producer offers nothing, the run refuses
#guard run (.log (q 0)) == "refused: no representation offered"
#guard run (.inv (.add c (.neg c))) == "refused: no representation offered"

/-! ### The checker against forged certificates (rules 9b, 9c) -/

def okB (r : Except String (RepOutK (QT 0))) : Bool :=
  match r with
  | .ok _ => true
  | .error _ => false

def e1 : E0 := .mul X (.log (.mul c X))
def c1 : RepCertK := (buildS e1).getD ⟨[]⟩
-- honest control: the producer's certificate passes
#guard (buildS e1).isSome && okB (repOfS e1 c1)
-- F1: every log witnessed as a rewrite `log u = 0` (`.rw 1 []`): the identity fails
#guard !okB (repOfS e1 ⟨c1.visit.map fun pa => match pa.2 with
    | .gen => (pa.1, Ann.rw 1 []) | a => (pa.1, a)⟩)
-- F2: the last visit dropped: not every subterm is visited
#guard !okB (repOfS e1 ⟨c1.visit.dropLast⟩)
-- F3: a visit repeated
#guard !okB (repOfS e1 ⟨c1.visit ++ c1.visit.take 1⟩)
-- F4: the empty certificate
#guard !okB (repOfS e1 ⟨[]⟩)
-- F5: `log(cx)` and `log x` both as generators: the tower is not regular (`checkTowerS`)
def e5 : E0 := .add (.log (.mul c X)) (.neg (.log X))
def c5 : RepCertK := ⟨(List.range e5.subterms.length).map fun p =>
  match e5.subterms[p]? with
  | some (ExprK.log _) => (p, Ann.gen)
  | _ => (p, Ann.plain)⟩
#guard !okB (repOfS e5 c5)
-- the run with a forging producer refuses, never answers
#guard (kind (integrateP (fun _ => some c5) e5)).startsWith "refused"
#guard (kind (integrateP (fun _ => some ⟨c1.visit.dropLast⟩) e1)).startsWith "refused"

/-! ### The review's forgeries G1–G9 (v2, review item 2 and L-6: permanent rule-9b controls; each
near an honest certificate; G3 and G4 are the honest controls for G2's and G5's shapes) -/

/-- a certificate: every position plain, except the given annotations -/
def cert (e : E0) (f : E0 → Option Ann) : RepCertK :=
  ⟨(List.range e.subterms.length).map fun p =>
    match e.subterms[p]? with
    | some s => (p, (f s).getD Ann.plain)
    | none => (p, Ann.plain)⟩

-- G1: `log c` forged as a generator (a new constant: `D(log c) = 0`): irregular, rejected
def g1 : E0 := .mul (.log c) X
#guard !okB (repOfS g1 (cert g1 fun s => match s with | .log _ => some .gen | _ => none))
#guard (kind (integrateP (fun _ => some (cert g1 fun s => match s with
    | .log _ => some .gen | _ => none)) g1)).startsWith "refused"
-- G2: `log (c x)` forged as the rewrite `log x` (k = [1] after `log x`): identity fails
def g2 : E0 := .add (.log X) (.log (.mul c X))
#guard !okB (repOfS g2 (cert g2 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 1 [1]) | _ => none))
-- G3 (honest control for G2's shape): `log (x²)` as the rewrite `2 log x`: accepted
def g3 : E0 := .add (.log X) (.log (.zpow X 2))
#guard okB (repOfS g3 (cert g3 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 1 [2]) | _ => none))
#guard kind (integrateP (fun _ => some (cert g3 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 1 [2]) | _ => none)) g3) == "integral"
-- G4: `log (c² x²)` as `2 log (c x)`: accepted (Lg_mul), the run answers
def g4 : E0 := .mul (.log (.mul c X)) (.log (.zpow (.mul c X) 2))
#guard okB (repOfS g4 (cert g4 fun s => match s with
    | .log (.mul _ _) => some .gen | .log _ => some (.rw 1 [2]) | _ => none))
-- G5: a rewrite with N = 2 (`log x = ½ log x²`-style): rejected by the checker (N ≠ 1)
#guard !okB (repOfS g3 (cert g3 fun s => match s with
    | .log .x => some .gen | .log _ => some (.rw 2 [4]) | _ => none))
-- G6: `1/(c − c)` forged as plain: the checker rejects (inverse of 0)
def g6 : E0 := .inv (.add c (.neg c))
#guard !okB (repOfS g6 (cert g6 fun _ => none))
-- G7: `log(c − c + x)·…` fine; `log (c − c)` forged as a generator: rejected (log 0)
def g7 : E0 := .log (.add c (.neg c))
#guard !okB (repOfS g7 (cert g7 fun s => match s with | .log _ => some .gen | _ => none))
-- G8: an out-of-range position appended: rejected
#guard !okB (repOfS e1 ⟨c1.visit ++ [(99, Ann.plain)]⟩)
-- G9: visits permuted (parent before child): rejected
#guard !okB (repOfS e1 ⟨c1.visit.reverse⟩)


/-! ### Conservativity at parameter-free inputs (checklist item 11): the same verdict as
`integrateExpr` (ADR 0008) on the corresponding `Expr` -/

def ofE : Risch.Build.Expr → E0
  | .x => .x
  | .rat r => .cst (r : QT 0)
  | .add a b => .add (ofE a) (ofE b)
  | .mul a b => .mul (ofE a) (ofE b)
  | .neg a => .neg (ofE a)
  | .inv a => .inv (ofE a)
  | .zpow a k => .zpow (ofE a) k
  | .exp a => .exp (ofE a)
  | .log a => .log (ofE a)

def vE (e : Risch.Build.Expr) : String :=
  match Risch.Build.integrateExpr e with
  | .ran _ _ _ r =>
    match r with
    | .integral .. => "integral"
    | .notElementary => "notElementary"
    | .unknown _ => "unknown"
    | .invalidTower _ => "invalidTower"
  | .report .. => "report"
  | .failed _ => "failed"

#guard run (ofE (.mul .x (.log .x))) == vE (.mul .x (.log .x))
#guard run (ofE (.inv (.log .x))) == vE (.inv (.log .x))
#guard run (ofE (.mul (.log (.add .x (.rat 1))) (.inv .x))) ==
  vE (.mul (.log (.add .x (.rat 1))) (.inv .x))
#guard run (ofE (.inv (.add (.zpow .x 2) (.rat 1)))) == vE (.inv (.add (.zpow .x 2) (.rat 1)))

end Risch.PF.Tests
```
