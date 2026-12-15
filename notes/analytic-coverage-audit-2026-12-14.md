# Coverage audit: the analytic meaning of the integrators' answers (2026-12-14)

Requested by the lead (2026-12-14). This is a docs-only audit: no build was started, and no Lean was changed.

Every soundness or completeness headline on `main` (at `db6c0b67` plus ADR 0067's merges, through `3129314f`)
was checked for a theorem saying that the certified output is an actual antiderivative of an actual function on
an actual domain.

## Method

Every row was checked against `main`'s source: `Risch/Analytic/*`, `Risch/S2b/*`, `Risch/Route/*`,
`Risch/G0F/Route.lean`, `Risch/GCRoute/*`, `Risch/Trig/Run3.lean`, the AlgC milestone headlines and
`Test/ReleaseStatements.lean`. A name cited below exists on `main`.

"No reading" means that no file under `Risch/Analytic/` (nor `Risch/S2b`, `Risch/TB`, `Risch/E1b`, `Risch/Const`)
states the answer about germs or real functions. Each such claim was checked by a grep for the route's or
integrator's name, and for `IsElementaryGerm` and `HasDerivAt`, in those directories.

Estimates are rough new Lean lines, including tests and statement checks. Those taken from an ADR say so.

## Forms

- **(a) local:** a germ at a point `z₀` (or a real `r`), with chosen local branches (logarithms, roots, `y`).
- **(b) interval:** on an open real interval `J` minus an explicit excluded set, with **one** antiderivative on
  all of `J` (the branch continued along `J`). In A6c and A6d-1a the excluded set is `exclSet`. It is closed and
  discrete in `J`, so it is finite on every compact subinterval, but **not finite in general on unbounded `J`**.
  That is weaker than "finite"; A6c's statement says closed and discrete.
- **(b−) interval without crossing:** a real antiderivative on any open set where the conditions hold **and no
  excluded point lies**. Nothing is said across an excluded point.
- For a `notElementary` answer, (a) at every point of `J` already rules out an elementary antiderivative on any
  subinterval: an antiderivative on `J` would give an elementary germ at each point. The interval statement is
  then a short corollary, and no row below states it as a theorem. Such rows are marked "(b) by corollary".

**⚑** marks a row that has (a) but not (b), as asked.

## The table

| # | Headline (soundness / completeness) | Answer kind | Analytic theorem on `main` | Form | Gap: blocked or unblocked (size) |
|---|---|---|---|---|---|
| T1 | `integrateRational_sound` (ADR 0003; ℚ(x)) | `integral` | none for this function. The same integrands through `integrateExpr` are covered by T3 | — | **Gap, unblocked.** (a) + (b) via A6d's generic `realForm_cross_gen`, the evaluation family being trivially coherent. The certificate needs converting from RatFn log terms to a `TowerIntegralCert`. 250–500 |
| T2 | `risch_sound`, `risch_correct`, `risch_ne_unknown`; `rischW_*` (B1, ADR 0007); towers given directly | `notElementary` | `risch_notElementary_germ` (any point, any differential hom into `M z₀`) | (a); (b) by corollary | — |
| T2′ | the same | `integral` | **no named theorem.** `risch_sound` plus A7's `certVal_eq_antiGerm_deriv` give it for any hom into `M z₀`; on expressions, T3 covers it | — ⚑ | **Gap, unblocked.** (a) as a named corollary: 80–150. (b) via `realForm_cross_gen`, with the coherent family as a hypothesis: 150–300 |
| T3 | `integrateExpr_sound`, `integrateExpr_ne_failed` (ADR 0008) | `integral` | `integral_germ`, `integral_germ_struct`, `integral_germ_real` (A5a); `realForm_hasDerivAt` (A6b); `realForm_cross_unconditional`, `realForm_cross`, `realForm_cross_exists`, `realForm_cross_integral`, `run_maps_exist` (A6c) | (a), (b−), **(b)** | none. A6c's `Z` is closed and discrete, not finite; points where a *condition* fails (e.g. `exp(log x)` at `x < 0`) are not crossed (README) |
| T3′ | the same | `notElementary` | `integrateExpr_notElementary_germ`, `ran_notElementary_germ` (A3a); `integrateExpr_notElementary_real` (A3c) | (a) at every point; (b) by corollary | — |
| T4 | `integrateC_sound` (ADR 0026: candidates with transcendental constants) | `integral` | `integrateC_hasDerivAt_all`, `integrateC_sample` (real functions, every point where the conditions of `e` and `G` hold) | (b−) | **Gap for crossing, unblocked.** An A6c analogue for the candidate's log terms: 400–800. Low priority |
| T5 | `integrateK_sound`, `integrateK_elementary` (ADR 0018: candidates over a number field `K`, e.g. ℚ(i)) | `integral` | none (README: "the trigonometric answers of `integrateK` … have no analytic reading yet") | — | **Gap, unblocked.** (a) via ADR 0041's `kbridge`: 200–400. (b−) as T4: 300–600 |
| T6 | `routeTrig3` (ADR 0022/0024/0030; trig route), `direct` answers on ℚ(x) (`o.n = 0`) | `integral` | `trig_direct_germ` (A5b); `trig_cross`, `trig_cross_exists`, `trig_cross_unconditional`, `trig_cross_of_hyps`, `trig_pullback`, `trig_real` (A6d-1a) | (a), **(b)** | none. A6d-1b (the floor-and-period formula) is shelved, listed below |
| T6′ | `routeTrig3`, `direct` answers on mixed towers (`o.n > 0`, trig with exp/log) | `integral` | (a) only, through `trig_direct_germ` | (a) ⚑ | **Gap, blocked:** it needs a coherent choice of A5b's realization across points (ADR 0066 §17.7, a known limitation). It is not scoped and has no estimate |
| T7 | `routeTrig3` through G0, Hyp, HypB, HypK | `integral` | `trig_g0_germ`, `trig_hyp_germ`, `trig_hypB_germ`, `trig_hypK_germ`, their `_base` forms, `trig_hypB_germR` (A5b) | (a) ⚑ | **Gap, blocked on A6e** (row T9's (b)): this is A6d-2, which is A6e composed with A6d-1. 700–1,300 after A6e (ADR 0066 §4.4, §19) |
| T8 | `routeTrig3_notElementary` (W10c) | `notElementary` | `routeTrig3_notElementary_germ`, `routeTrig3_notElementary_real`, `negRad_not_elementary`, `ell_germ_not_elementary` | (a) at every point; (b) by corollary | — |
| T9 | `routeExpr_sound` … `routeExpr4_sound`, `routeExpr5_sound`: the G0 (ADR 0009) and Hyp, HypB, HypK (ADR 0011A, 0014, 0017) routes | `integral` | `g0_germ`, `g0_germ3`, `g0_germ5`, `hyp_germ3`, `hypB_germ3`, `hypK_germ3`, their `_base` forms (A7), lifted to `routeExpr4`/`routeExpr5` by `routeExpr4_base_eq`, `routeExpr5_base_base_eq` (A5b-L) | (a) ⚑ | **Gap, unblocked: A6e**, the real branch of `√P` and the real forms of A7's certificates on intervals. 1,650–3,300 (ADR 0066 §4.4's estimate) |
| T10 | the same routers' other algebraic answers: `g0k` (ADR 0017), `sub` (G0Sub), `sq` (`routeExpr2`), `g0x` (`routeExpr4`, ADR 0028), `g0f` (`routeExpr5`, ADR 0031), `gc` (`routeExpr6_sound`, ADR 0032's `rischGC`) | `integral` | **none**: no `Risch/Analytic` file names these answers | — | **Gap, unblocked.** (a) on A7's pattern (the route's certificate identity in a realization embedded in `M z₀`, then `kbridge`): 150–400 per route, about 900–2,400 for the six. (b) would extend A6e |
| T11 | all routers `routeExpr` … `routeExpr6` (including Tor, Jac, JacK's `notElementary` exits) | `notElementary` | **none** for the routed algebraic answers. Only the trig route's is transferred (T8) | — | **Gap, unblocked.** One generic transfer from `routeExpr6_sound`, `valField_germ` and ADR 0037's T4–T6 (as `routeTrig3_notElementary_germ` does): 150–300, plus a real-point corollary of 50–100. It gives (a) at every point and (b) by corollary |
| T12 | `integrateE_completeOn`, `integrateE_completeOn_repCanon` (S2b, ADR 0051), with ADR 0063's widening of the scope (`S2bInW₂`) | `notElementary` | **none.** `hyp_real` and `hyp_real_indep` discharge the answers' **hypotheses** at `cS r`. But `ExpSound` asks for `L` generated by `e`'s values, which `M r` is not, and no theorem restricts to the values field and transfers | — | **Gap, unblocked.** Restrict `cS r` to the values field, carry `Hyp` to the restriction, then T4–T6: 300–700. `ranGen` and `ranRel` answers stay conditional on `LedgerIndep` (the Schanuel boundary), as a stated hypothesis, not a blocker |
| T12′ | the same | `integral` | **none.** The answer means `HasElementaryIntegral` in an abstract realization; no certified antiderivative germ is stated | — | **Gap, unblocked.** (a): an A5a analogue for `RepCertC` certificates over `FQ k` at real parameter values `κ`, the ledger constants read as constants: 600–1,200. (b): A6d's `realForm_cross_gen` plus a coherence lemma for parametric towers: 800–1,500 after (a) |
| T13 | `integrateE_completeOn_N1_of_R2` (ADR 0064, radical constants) | both | as T12 and T12′; additionally `hypRad_of_N1` discharges `HypRad` at `cS r` | — | **Gap, as T12/T12′.** The readings are unblocked: soundness does not use R2. Completeness itself is **blocked on R2** (known debt 43; radical constants paused) |
| T14 | `completeOn_M1`, `completeOn_M2`, `completeOn_M3`, `completeOn_M4` (AlgC milestones 1–4) | both | `germ_holds`, `germ_M1`, `germ_M2`, `germ_M3`, `germ_M4` (A8-G, at every branch `Y` of `y` at every `z₀`). Non-vacuity: `germReal`, `realization_exists` (A8-R), `superF_branch`, `superF_branches`, `realization_superM1`, `realization_S3` (A8-B) | (a) ⚑ (`notElementary`: (b) by corollary) | **(b) for `integral`, milestones 1–3 and milestone 4's S3 part: unblocked.** The branch `c·exp(log(T/T(a))/n)` is continued along any interval avoiding the real zeros of `T` (a finite set); log branches as in A6c. A6c's machinery is keyed to `TowerIntegralCert`, so it needs a form for `AlgResult2`'s blocks. 1,200–2,500. **Milestone 4's class-P part: blocked on A8-B′** (branch existence on plane curves), deferred until class C's C2 (ADR 0067 §13) |
| T15 | class C (ADR 0065) | — | **no integrator answer on `main` yet.** Only C1's normalization (`round2_total`, `AbsIrr`, `span_eq_integralClosure`) is merged | n/a | **Blocked on class C itself** (C2 onward). A8-G's `germ_holds` is curve-generic and will apply to class C's `AlgResult2` answers once they exist; non-vacuity needs A8-B′ |

## Summary

- **Both (a) and (b), for `integral`:**
  - T3: `integrateExpr`, through A5a, A6b and A6c.
  - T6: the trig route's `direct` answers on ℚ(x), through A6d-1a.
- **(a) only (⚑):**
  - T2′: named corollary missing.
  - T6′: blocked.
  - T7: blocked on A6e.
  - T9: unblocked; A6e is 1,650–3,300.
  - T14: unblocked for milestones 1–3 at 1,200–2,500; class P blocked on A8-B′.
- **No reading at all:**
  - T1, T5, T10 (six routes' `integral` answers): unblocked.
  - T11 (routed algebraic `notElementary` answers): unblocked, 200–400.
  - T12 and T13 (the whole parametric side, both answer kinds): unblocked.
- **`notElementary` with (a) at every point:** T2, T3′, T8 and T14. The interval form follows by a short
  corollary, which no row states.
- **Cheapest closures:**
  1. T11: one generic transfer covers every routed algebraic `notElementary` answer, 200–400.
  2. T2′'s named corollary: 80–150.
  3. T12's `notElementary` transfer: 300–700.

## A finding for the README (not fixed here; the lead decides)

The README's "Germs at a point (the parametric side)" says: "`notElementary` answers transfer to the statement that
no elementary germ at `r` is an antiderivative."

**No theorem on `main` states that** for S2b (T12): no `IsElementaryGerm` occurs under `Risch/S2b`, `Risch/TB`,
`Risch/E1b` or `Risch/Const`. The proved part is the discharge of the answers' hypotheses at `cS r` (`hyp_real`,
`hyp_real_indep`, `hypRad_of_N1`). The transfer is T12's gap.

The README's "What has no continuity result" list also predates A6d-1a (merged since) and A8.

## Continuity polish (excluded, listed only)

These are possible future stages from ADR 0066 §19. They refine (b) where it exists and are not counted above:
- A6d-1b: the floor-and-period formula. Shelved.
- A6r: Rioboo's real-form rewriting, as a witness.
- Jeffrey–Rich rectification (unverified source).
- Certified rewrites.

A6d-2 is not polish: it is T7's (b).
