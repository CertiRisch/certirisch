# ADR 0017: routing expressions to the newer radical entry points (G0K, HypB, HypK, Sq)

**Status: signed off (lead, 2026-11-10) as draft v2,** which answers the independent review
(`notes/reviews/2026-11-10-adr17.md`). Sign-off record below. Branch `adr17-route-more`. Lean draft: Appendix A
(`~/scratch/adr17/v2/Draft.lean`, verbatim; compiles, statements `sorry`). Tests: Appendix B (37
guards, all pass). Commands and outputs: Appendix C.

**v2 changes (review):**
- **M-1:** N2 gains `checkParamK`, and the empty-coordinate offer becomes a guarded degenerate
  witness.
- **M-2:** the R-exp-345 guard is relabelled; the reviewer's N4 pair, two chain guards and the
  `toXYk` guard are added; Appendix C gains a mutation run.
- **L-1:** ADR 0014's precedent is kept for `notElementary` (decision 7), and HypK's `.base` case
  is `False`.
- **L-2:** the statement-level controls are checklist 2b.
- **N-1, N-2:** docstrings, the N-count, N8's staging and the missing path tests.
- **Stop triggers and failure-site rows:** the reviewer's.

No statement changed beyond N2's hypothesis and HypK's case of `Routed2.Holds`.

## Summary

ADR 0014's router (`routeExpr`) sends a `rootOverLog`/`expPair` report to G0, G0.Sub or Hyp on
a problem `toXY` computes from `e`. This ADR adds the newer entry points:

- **ADR 0013's `rischHypB`** (log parts on `y² = P`): the same route and input as Hyp; K4
  (`hyp_bridge`) applies unchanged. No new bridge.
- **ADR 0012's `rischG0K`** (conics without a rational point, over `ℚ(√d)`): route `g0`; the
  input drops `toXY`'s steps (G0K's source has none), and a bridge **N2** transports through the
  radicand's `log a`, as K4 does.
- **ADR 0016's `rischSq`** (several square roots): a new trusted computation **`toXYk`** (E1;
  `toXY` refuses two radicands), its meaning lemma **N1**, and a bridge **N3** with `k` log steps.
- **ADR 0015's `rischHypK`** (log parts over `ℚ(√d)`; merged to main as `c5575c8` while this
  draft was written): HypB's route, tried after HypB, with a producer offer over `ℚ(√d)` like
  G0K's, and a bridge **N2′** (K4 plus the `evK` of `HypRealizationK`).

**Design: extension by fallback.** The new run `routeExpr2 pr pr2 e` runs `routeExpr pr e` and
acts only where it gives ADR 0008's report back on a routable report. Nothing ADR 0014 signed
off changes. Wherever ADR 0014's run does not give the report back, its answer is kept (**N4**,
conservativity; a non-routable report is also kept, by E6's definition, though no statement says
so: review N-1).

## Context

**What the entry points take** (survey of main at `9e52101` and `hypk-build` at `3bbc6da`; re-checked
on main at `0754658`, after `hypk-build` and `adr13-f5-nogen` merged; file:line in Appendix C):

| entry point | input | source | realization | meaning lemmas on main |
|---|---|---|---|---|
| `rischHypB` (0013) | `HypInput` (Hyp's) + `HypLogCert` | `XYExpr`, steps unused | `HypRealization` | `rischHypB_sound`, `rischHypB_integralLog_elementary`, `rischHypB_stage2a`, `rischHypB_refused_iff` |
| `rischG0K` (0012) | `G0KInput (QF d)` + `G0KWitness` | `Source`, **no steps** (`checkSrcK`) | `OrigRealizationK` (`ρ`, `ev`, `agree`) | `rischG0K_sound`, `rischG0K_hasElementaryIntegral`, `rischG0K_refused_iff`, `exists_origRealizationK` (per `σ : K →+* C`) |
| `rischSq` (0016) | `SqInput` (`P : List`, `src : XYkExpr`, `comps`) + `SqCert` | `XYkExpr` (`y i`, no generators) | `SqRealization` | `rischSq_sound` (both answers, S3 merged), `rischSq_hasElementaryIntegral`, `rischSq_refused_iff`, `exists_sqRealization`, `sq_consistent` |
| `rischHypK` (0015) | `HypInput` + `HypLogCertK K` | Hyp's | `HypRealizationK` (`evK`, `agree`) | `rischHypK_sound`, `rischHypK_base`, `rischHypK_refused_iff`, `exists_hypRealizationK` (per `σ`), `checkLogK_consistent` |

`adr13-f5-nogen` (merged with it) adds `src.hasGen = false` to `HypBResult.Holds`'s log clauses;
the draft reads `r.Holds` and is unaffected (it compiles and its tests pass on `0754658`).

**Obstacles found, and how the draft meets them:**
- `checkSrcK` requires `src.steps = []`, but `toXY` always adds the radicand's `log a` (ADR 0014
  decision 3). `toG0K` passes `⟨[], p.src.f⟩`, computed from `toXY`'s problem (as `toHyp`
  ignores the steps), and N2 transports through the one log step.
- `K = ℚ(√d)` varies per entry: the producer's offer carries `d` and the kernel-checked
  `Fact (¬ IsSquare d)` (`QF.fact_not_isSquare (by decide +kernel)`), so `LvlK (QF d) 0` is a
  type. The proof cannot be forged; any `d` is sound (the meaning holds through every
  realization, for any embedding of `ℚ(√d)` into `C`).
- `toXY` refuses two radicands (`XY.lean:55`); ADR 0008 reports such expressions `rootOverLog`
  (routable; checked: `√x·√(x+1)`, `√(x³+1)/√x`). `toXYk` handles them when every radical is a
  square root and `e` has no other `exp`/`log` (`XYkExpr` has no generators).
- Sq's radicand order: `toXYk` takes first occurrence; the Sq front end its own order. The
  producer (T3) computes components in `toXYk`'s order. (The draft's path test writes
  `√x/√(1 − x)` as `√(1 − x)·√x/(1 − x)` so that the merged corpus test's components apply.)

## Decisions proposed

1. **Extension by fallback** (`routeExpr2`, E6): ADR 0014 unchanged; N4. Alternative (amending
   `routeExpr`) rejected: it would re-open K5–K8 and their statement checks.
2. **Order on route `g0`:** G0K, then (for `n = 2`) HypB, then HypK. Their domains are disjoint in practice
   (G0K: genus-0 conics; HypB: `deg P ≥ 3`), so the order only decides which producer is asked
   first. Route `sub` has no new entry point (no `ℚ(√d)` version of G0.Sub): R-exp-1051 and
   R-exp-1142 (conics in `θ₀` without a rational point) stay reports. Recorded as a follow-up.
3. **Sq only when `toXY e = none`**, on `toXYk e`.
4. **HypB is tried with its own producer triple** `(HypStored, Option HypCert, HypLogCert)`;
   stage 2a re-runs inside `rischHypB` (cheap), so ADR 0014's Hyp answer and HypB's stage 2a
   agree when the producers agree, and any stage-2a answer is sound either way.
5. **Meaning (E7–E8)** as ADR 0014's `hypReads`: realizations in `D`-stable subfields `K ⊆ L`
   (the user's `L` also holds the radicands' logs); `integral`: one exists and every one gives
   the certificate's identity; `notElementary`: none over `L` with any constants.
6. **HypK after HypB**, with its own producer pair (`HypStored`, `HypKOffer`). `rischHypK`
   re-runs `rischHypB` first; the router passes it empty stage-2a and `ℚ` producers, so that
   part refuses and only the `ℚ(√d)` certificate is tried (HypB's own answers come from the
   `hypB` branch before it).
7. **`notElementary`-kind answers state the `L`-level claim only** (`¬ HasElementaryIntegralAnyConstants L (e.eval S X)`),
   as ADR 0014's routed `notElementary` for G0, G0.Sub and Hyp does (review L-1, precedent kept).
   - It is the user-facing claim, and it is proved from the entry point's own meaning through
     the bridge's transport.
   - Restating the entry points' certificates as well would add statements without
     strengthening what the user is told.
   - A run that skipped a certificate check on a truly non-elementary input would still satisfy
     the statement. This is recorded as a failure-site row; the entry points' own soundness
     theorems (`rischHypB_sound`, `rischSq_sound`) keep those checks honest.

## Definitions for sign-off (Lean text: Appendix A)

- **E1** `XYkProblem`, `sqRadicands`, `zpowXYk`, `trk`, `toXYk` (trusted: computes the Sq
  problem from `e`).
- **E2** `SqStored`, `XYkProblem.toSq`.
- **E3** `G0KStored`, `XYProblem.toG0K` (steps dropped), `G0KOffer`. **E3′** `HypKOffer`.
- **E4** `Producers2` (untrusted).
- **E5** `Routed2`. **E6** `routeExpr2`.
- **E7** `g0kReads`, `hypBReads`, `hypKReads`, `sqReads`. **E8** `Routed2.Holds`. **E9** `Routed2.verdict`.

## Statements for sign-off (Appendix A)

| | statement | reuses |
|---|---|---|
| **N1** | `toXYk_sound`: `yᵢ² = Pᵢ(X)`, `yᵢ ≠ 0`, `ℓᵢ′ = logDeriv Pᵢ(X)`, the source's value is `e`'s, both generation inclusions | K1's proof pattern |
| **N2** | `g0k_bridge`: with `checkParamK` and `checkSrcK` (v2: `checkParamK` added, review M-1), a realization `OrigRealizationK` in `K = C(X, y)` whose source is `e`'s value | K4's pattern; `exists_origRealizationK`'s `σ` |
| **N2′** | `hypK_bridge`: a `HypRealizationK` over `ℚ(√d)` in `K = C(X, y)` whose source is `e`'s value | K4; `exists_hypRealizationK`'s `σ` |
| **N3** | `sq_bridge`: a `SqRealization` in `K = C(X, y₀ … y_{k−1})`, and transport of non-elementarity from `L = K(log P₀ … log P_{k−1})` | K4, iterated |
| **N4** | `routeExpr2_base`: where `routeExpr` does not give the report back, `routeExpr2 = .base (routeExpr …)` | — |
| **N5, N5′** | `routeExpr2_sound`, `routeExpr2_integral` under E2E's hypotheses | K5 on `base`; `rischHypB_sound`, `rischHypK_sound`, `rischG0K_sound`, `rischSq_sound` |
| **N6** | `routeExpr2_g0k`, `routeExpr2_hypB`, `routeExpr2_hypK`, `routeExpr2_sq`: provenance (the problem is `toXY e`'s / `toXYk e`'s, the answer the entry point's run with the producer's offer, after `routeExpr` gave the report; never a refusal) | K6's pattern |
| **N7** | `routed_model_g0k`, `routed_model_sq`: models of E2E's hypotheses (non-vacuity) | K7's pattern; `exists_origRealizationK`, `exists_sqRealization` |
| **N8** | `routed2_no_flip` (proved after the last route, T3′: it needs N5 on every route; review N-2) | K8, `sq_consistent`, `checkLog_consistent` |

N7 for HypB and HypK is deferred like Hyp's (ADR 0014, lead's answer 3) unless the lead asks for
it.

## Rule 9c table (checklist item 1)

| input | of | kind |
|---|---|---|
| `e` | `routeExpr2` | the problem |
| `XYProblem` (`kind`, `n`, `a`, `src`) | G0K, HypB | computed from `e` (`toXY`) |
| `XYkProblem` (`P`, `src`) | Sq | computed from `e` (`toXYk`) |
| `⟨[], p.src.f⟩` (G0K's source) | G0K | computed (`toG0K`) |
| `d`, `Fact (¬ IsSquare d)` | G0K | witness (any `d` sound; the proof kernel-checked) |
| `G0KStored` (`coord`, `f`) | G0K | stored part, checked against the computed source (`checkSrcK`) |
| `G0KWitness` | G0K | witness |
| `HypStored` (`A`, `B`) | HypB | stored part, checked (`checkSrcH`) |
| `HypCert`, `HypLogCert` | HypB | witnesses |
| `d`, `Fact`, `HypLogCertK (QF d)` (`HypKOffer`) | HypK | witnesses |
| `HypStored` | HypK | stored part, checked (`checkSrcH`) |
| `SqStored` (`comps`) | Sq | stored part, checked (`checkSrcQ`) |
| `SqCert` | Sq | witness |

No sub-problem is chosen by a producer: each entry point's problem data (`n`, `a`, `P`, the
source) is computed from `e`.

## Corpus impact (Appendix C: the probes)

- **S6's exp/log corpus: no new answers.** Of the 24 entries with `toXY = none`, `toXYk` (the
  draft, evaluated in Lean) is `none` on all 24 (each has an `exp`/`log` outside its radicals:
  `√(x + eˣ)`, `log(√x + √(x + 1))`, …). The two conics on route `sub` (R-exp-1051, R-exp-1142)
  have no entry point (decision 2). No S6 entry is on HypB's or G0K's class.
- **The algebraic corpora through ADR 0008's sugar** (`√P` is `exp(½·log P)`), measured with the
  compiled `expcorpus xy` (`~/scratch/adr17/probe_reach.py`, `probe_sq.py`):
  - **G0K:** all 122 of its `integral` answers reach route `g0`, `n = 2` (`report rootOverLog`).
  - **HypB:** all 76 of its answers (74 `integralLog`, 2 `notElementaryLog`) reach route `g0`,
    `n = 2`.
  - **HypK:** no corpus results on main yet. Its class, HypB's 126 refusals with an irrational
    residue (118 finite, 8 at infinity), all reach route `g0`, `n = 2`; HypK's answers on them
    are measured in T3′ (below).
  - **Sq:** of its 1,147 answers (552 `integral`, 595 `notElementary`), 1,139 reach
    `report rootOverLog` with `toXY = none`, and the draft's `toXYk` (in Lean) computes a problem
    on all 1,139: `k = 2` on 770 (552 `integral`, 218 `notElementary`), `k = 3` on 369 (all
    `notElementary`). The other 8 hit the probe's 60 s limit in `integrateExpr` (ADR 0008's
    builder, before routing).
  - These are reach numbers (the problem the router would hand over); the routed answers need
    the producers (T1–T3) and are measured there, with the stop triggers below.

## Stages, timeboxes, stop triggers

**T1 — the skeleton and HypB.** E4–E9 (HypB constructors), N4, N5/N5′ and N6 for `base` and
`hypB` (N8 after T3′); the producer (`route_producers.py`: `hyp_log_producer.py` on `toXY`'s
problem); the runner mode; HypB's 76 through the router; tests. Size 500–900 Lean lines. Cap 3
days.

**T2 — G0K.** E3, N2, N5/N6/N7 for `g0k`; the producer (`g0k_frontend.py` on `toXY`'s problem);
G0K's 122 through the router. Size 600–1,100. Cap 4 days.

**T3 — Sq.** E1–E2, N1, N3, N5/N6/N7 for `sq`; the producer (components in `toXYk`'s order); Sq's
answers through the router. Size 900–1,600. Cap 6 days; N1 alone 2 days.

**T3′ — HypK** (after T1, independent of T2–T3): E3′, N2′, N5/N6 for `hypK`; the producer
(ADR 0015's on `toXY`'s problem); the 126 through the router. Size 300–600. Cap 2 days.

**Each stage:** one milestone through `gate_merge.sh`; the routed corpus as `Test/` files under
the 6,144 MB cap and well under 120 s each; README, lemma map, build log; the statement check
(`Test/Adr17Statements.lean`, generated as ADR 0014's) with its negative-control script, added
to `fullsuite.sh` (trust base: for sign-off with the stage).

**Stop and report:**
- T2: N2 needs more than `checkParamK` and `checkSrcK` (review M-1);
- each stage: N5's meaning for the stage's route needs more than its bridge and the entry
  point's G-statement (ADR 0014 R2's trigger; review);
- T1: any ADR 0014 corpus answer changes. This is a test (the N4 pair in Appendix B) as well as
  the corpus re-run (review);
- any routed answer that differs from the entry point's own corpus answer (a flip; rule 14);
- any of ADR 0014's routed answers changing (S6's 56 and Hyp's 483 re-run each stage: N4 made
  measurable);
- a bridge needing a hypothesis beyond E2E's, or N2's realization depending on the choice of
  `σ` in a way the statements do not cover;
- N1 false as stated, or `toXYk` needing a change;
- N3's transport needing more than the `k` log steps;
- a routed run's entry point over 60 s (ADR 0014's narrowed trigger);
- a stage over its cap.
- a **loss without an explanation** (lead, 2026-11-10, answer 4): an entry point's corpus answer
  not reached through the router, for which no reason is recorded. Losses with a recorded reason
  (e.g. `integrateExpr` over the limit before routing, a producer refusing on `toXY`'s computed
  problem where the front end's problem differed) are recorded, not stops.

**Estimate:** 2,300–4,200 Lean lines plus about 350 Python; 15 days of caps (T1 3, T2 4, T3 6,
T3′ 2). N8, the no-flip statement, closes T3′ (its proof is N5 in a model on both runs, so it
needs every route's N5).

## Pre-sign-off checklist (CLAUDE.md), run on draft v2 (v1's, re-run)

1. **Rule 9c table:** above. No problem data is supplied by a producer.
2. **Degenerate settings** (machine-checked in Appendix B unless noted):
   - `toXYk` on a cube root with a square root, one radicand, an extra `exp`, an extra `log`:
     `none`; a repeated radicand counts once; `x^{3/2}` is `y₀³`; a rational radicand is
     computed and left to `checkIndep` (the run).
   - Degenerate witnesses: G0K's zero witness, HypB's zero log certificate and a wrong stored
     part, HypK's zero certificate, Sq's zero components and an empty certificate: each gives
     the report back.
   - Characteristic `p` and the zero derivation: excluded by E2E's hypotheses (`CharZero C`,
     `X′ = 1`), as in ADR 0014; not re-tested.
   - **The empty-coordinate G0K offer** (v2, review M-1). `checkSrcK` passes on it, but no
     `OrigRealizationK` exists. Guarded: on `eGK`, `checkSrcK = true` and `checkParamK = false`,
     and the run gives the report. N2 now assumes `checkParamK`.
   - N2 with `d` a square: the offer's `Fact` cannot be built. The reviewer machine-checked it:
     `QF.fact_not_isSquare (by decide +kernel)` is rejected for `d = 4`, `0` and `9/4`, and
     accepted for `−1`, `2/9` and `−4` (`~/scratch/review-adr17/d/NegD.lean`). T2 adds it as a
     negative compile test.

2b. **Statement-level controls** (v2, review L-2; the reviewer's `d/Ctrl.lean`, now `#guard`s in
   Appendix B). On each new route's path input, an S1-type forgery fails the entry point's
   check and changes the identity's right-hand side. So with the check skipped, the routed
   `integral` meaning would be false through every realization:

   | route | honest | forgery | check passes on the forgery? | RHS changes |
   |---|---|---|---|---|
   | G0K (`eGK`) | `checkIntegral` true | `v ↦ 2v` | false | `v` nonconstant: `(ρ v)′ ≠ 0` |
   | HypB (`eHB`) | `checkLog` true | `w ↦ w + 1`; `c ↦ c + 1` | false; false | by `y′ ≠ 0` |
   | HypK (`eHK`) | `checkLogK` true | `w ↦ w + 1` | false | by `y′ ≠ 0` |
   | Sq (`eSQ`) | `checkAllComps` true | genus-0 component's `v ↦ 2v` | false | `D v ≠ 0` |

   The routed statement excludes the forgery only if a model of E2E's hypotheses exists. N7 gives
   one for G0K and Sq. For HypB and HypK the models are deferred (lead's answer 3), so there the
   exclusion awaits them.
3. **Honest-input controls:**
   - With no producers, the HypB input gives the report.
   - Each route's honest producer is answered: HypB `integralLog`, G0K `integral`, HypK
     `integralLogK`, Sq `integral`.
   - **N4** (v2, review M-2): a G0K offer that answers √x when asked (`g0k integral` with empty
     ADR 0014 producers) is not used when ADR 0014's G0 producer answers (`base g0 integral`).
   - **The fallback chain:** G0K refuses and HypB answers; HypB refuses and HypK answers.
   - **Relabelled:** the R-exp-345 guard is a forged-producer test on ADR 0014's report (each new
     producer refuses on another problem's data), not N4's.
4. **No unstated signatures:** E1–E9 and N1–N8 are in Appendix A.
5. **Path coverage:** each new branch of E6 has a path test on a real corpus example
   (Appendix B): HypB `1/(x·√(x³ + 1))`, G0K `x⁵·√(−4x² − 9)` over `ℚ(i)`, HypK
   `1/(x·√(x³ − 1))` over `ℚ(i)`, Sq `√x/√(1 − x)`.
   No path test yet for HypB's `stage2a` and `notElementaryLog` branches (T1) or Sq's
   `notElementary` (T3) (review N-2).
6. **Stand-ins:** the path tests' producers are hand-supplied, copied from the merged corpus
   tests (`HypCorpusLog1`, `G0KRubiAlg1`, `HypKChecks`, `SqCorpus1`). Re-run with the computed producers in
   T1–T3 before completeness is claimed.
7. **Failure-site table** (below), checked by `scripts/check_failure_sites.py` (Appendix C).

### Failure-site table

| failure site | what could go wrong | excluded by |
|---|---|---|
| `toXYk` picks radicands | a radicand the producer chose, or a misread exponent | `toXYk_sound`, `routeExpr2_sq` |
| `toG0K` drops the steps | the dropped `log a` changes the meaning | `g0k_bridge` |
| G0K's field | a producer-chosen `d` makes the answer depend on the embedding | `g0k_bridge`, `routeExpr2_sound` |
| HypB on Hyp's route | ADR 0013's realization differs from K4's | `hyp_bridge`, `routeExpr2_sound` |
| HypK's field | a producer-chosen `d`, or `evK` not agreeing with `ev` | `hypK_bridge`, `routeExpr2_hypK` |
| Sq's transport | `k` log steps lose non-elementarity | `sq_bridge` |
| the fallback | a new route overrides an ADR 0014 answer | `routeExpr2_base` |
| provenance | an answer about a chosen problem | `routeExpr2_g0k`, `routeExpr2_hypB`, `routeExpr2_hypK`, `routeExpr2_sq` |
| vacuity | the hypotheses have no model | `routed_model_g0k`, `routed_model_sq` |
| two runs disagree | `integral` and `notElementary` on one `e` | `routed2_no_flip` |
| a degenerate G0K offer (empty coordinate) passes the source check | N2 without a realization | `g0k_bridge` |
| a `notElementary`-kind answer whose certificates no statement reads | a skipped certificate check unseen by the routed statement (decision 7) | `routeExpr2_sound` |

## Questions for the lead

1. **Order and scope** (decision 2): G0K before HypB; route `sub` conics left as reports.
2. **HypK** (decision 6): included, since `hypk-build` merged while this draft was written. Keep it
   in this ADR (stage T3′), or split it out?
3. **N7 for HypB and HypK:** defer like Hyp's, or include in T1?
4. **Losses:** record only, or a threshold (e.g. stop if fewer than 90% of an entry point's
   corpus answers are reached through the router)?
5. **`run_tests.py`'s default limit** (separate; proposed in chat): for sign-off.

## Lead's answers (2026-11-10)

1. **Order and scope:** G0K, then HypB, then HypK on route `g0` is fine. Route-`sub` conics
   (R-exp-1051, R-exp-1142) stay reports.
2. **HypK stays in** this ADR (stage T3′).
3. **Non-vacuity (N7):** deferred for HypB and HypK, as ADR 0014 did for Hyp; included for G0K
   (`routed_model_g0k`) and Sq (`routed_model_sq`), as drafted.

**Update (ADR 0030, signed off 2026-11-14; built on branch `adr30-build`):** N7 for HypB and HypK (N8's no-flip: `routed2_no_flip_of_check`) is discharged
**per accepted input**. For every `e` with `modelCheck e c = true`, the E2E hypotheses hold over
every algebraically closed `C` (`Risch.NonVac.modelCheck_sound`). Measured through the Lean checker
(ADR 0030 §4.9): route `hyp` 483/483, HypB 76/76, HypK 45/45, G0K 122/122, Sq 774/774. The
route-level form (every input the route answers) stays open: `e4`, a routed `hypB` input with no
model certificate (ADR 0030, Appendix B, F7).

**Update (ADR 0030 amendment F7, signed off 2026-11-15):** the route-level form of N7 for HypB
and HypK is proved. Every verdict of routes `hypB`/`hypK` comes with an accepted model certificate
(`Risch.NonVac.routed2_check_of_hypB`, `Risch.NonVac.routed2_check_of_hypK`; S7b, S7c), so N8's
no-flip holds on every input these routes answer. `e4` is accepted (by the `rootOf` witness).
ADR 0024's normalized routes (W8d's route-level form) are the next amendment (S7d).
4. **Losses:** recorded with their reasons; **any loss without an explanation stops** (added to
   the stop triggers above).

## Sign-off record (lead, 2026-11-10)

The lead's direction after the review: v2 answers M-1, M-2, L-1, L-2, N-1 and N-2, adds the
reviewer's stop triggers and failure-site rows, and runs the checklist. If no statement changed
beyond N2's hypothesis and HypK's catch-all, ADR 0017 is recorded as signed off and merged
(docs-only, under the lock), and T1–T3′ are built through `gate_merge.sh`, batching at
milestones.

- **Statements changed in v2:** N2 (`g0k_bridge`) gains `hc : checkParamK …` (review M-1). The
  definition `Routed2.Holds` changes HypK's catch-all to `.base _ => False` and `.refused .. =>
  True` (review L-1). Nothing else.
- **Checklist run on v2:**
  - items 1–7 (above);
  - item 2b, the statement-level controls (4 guards, pass);
  - the mutation run (10 of 12 killed; 2 equivalent);
  - `check_failure_sites.py`, 12 rows, pass;
  - the draft compiles (14 statements `sorry`), and the 37 test guards pass (10.2 s, 3.5 GB);
  - five flipped-expectation controls fail.
- **Signed off:** definitions E1–E9 and statements N1–N8 as in Appendix A, with the lead's answers
  (above). The statement check `Test/Adr17Statements.lean` will restate them verbatim, with its
  negative-control script.

### Amendment (lead, 2026-11-10, during T3)

**N3 (`sq_bridge`) without `hsrc : checkSrcQ (p.toSq s) = true`.** T3's proof does not use it:
the realization and the transport hold without Sq's source check. So dropping it strengthens the
statement. N7 for Sq (`routed_model_sq`) keeps its `hs : checkSrcQ …`, which it needs: `trk` does
not check inverse nodes, so an input such as `√x·√(x+1)/(√x − √x)` gets a problem from `toXYk` but
has no model in which `e` is defined; `checkSrcQ` rules it out (`mqInv?` checks `u·v = 1`).
The statement check restates N3 without `hsrc` (`~/scratch/adr17/gen_stmts.py`'s `AMEND`), and
its negative control gains "N3 with `checkSrcQ` back", which fails as it should.

## Build log

### T1 (the skeleton and HypB), 2026-11-10, branch `adr17-t1`

- **Definitions:** E1–E9 are in `Risch/Route/Run2.lean`, verbatim from Appendix A (the module
  docstring replaces the draft's; the statements are not in it).
- **Proved** (`Risch/Route/Run2Sound.lean`; axioms: `propext`, `Classical.choice` and
  `Quot.sound` on all six):
  - **N4** `routeExpr2_base` (the signed-off statement, verbatim);
  - `routeExpr2_base_eq`: every `.base` answer is ADR 0014's own;
  - **N6 for HypB** `routeExpr2_hypB` (verbatim);
  - toward N5/N5′, the route lemmas `routeExpr2_holds_base` (through K5), `routeExpr2_holds_hypB`
    (through K4 `hyp_bridge`, unchanged, and ADR 0013's `rischHypB_sound`) and
    `routeExpr2_integral_hypB` (through `rischHyp_hasElementaryIntegral`,
    `rischHypB_integralLog_elementary` and `lf_val`), with the helper `rischHypB_eq_stage2a`.
  - N5, N5′ and N8 themselves close after the last route (T3′), as scheduled.
- **Tests:** `Test/Route2Run.lean` is Appendix B (37 guards), plus the path tests the review
  found missing:
  - HypB `notElementaryLog` on `x/((2 − x)·√(x³ + 1))`;
  - HypB `stage2a integral` on `x¹¹/√(x³ + 1)`, which with ADR 0014's own Hyp producer stays
    ADR 0014's (N4);
  - 40 guards in all, 9.7 s, 3.5 GB peak, alone. The three new guards' flipped expectations each
    fail.
- **Producer and runner:**
  - `route_producers.produce_hypB` runs ADR 0013's `certify` on `toXY`'s problem.
  - `run_route_corpus.py` gains a `routeExpr2` mode, `--hypB` and `--conservativity`. Its
    selftest gains 8 classifier cases: a flip stops, an unexplained loss stops, an explained loss
    is recorded, and a changed ADR 0014 answer stops.
- **HypB's corpus through the router** (`corpus/ROUTE2_HYPB_RESULTS.md`): 76 of 76 reproduced
  (74 `integralLog`, 2 `notElementaryLog`); no stop and no losses. The slowest entry point takes
  0.04 s, with a 4.2 GB peak per file.
- **Conservativity, measured** (`corpus/ROUTE2_CONSERVATIVITY.md`): every entry ADR 0014 routed
  (S6's 56, Hyp's 483) through `routeExpr2` with ADR 0014's producers and the HypB producer.
  All 539 come back unchanged (`base`), with no stop and no new route. N4 made measurable; the
  stop trigger "any ADR 0014 corpus answer changes" did not fire.
- **Lemma map:** RISCH-131.
- **Statement check:** `Test/Adr17Statements.lean` and its negative-control script are trust base
  (CLAUDE.md). They will be proposed for sign-off once every signed-off statement is proved (after
  T3′), as ADR 0014's were.

### T2 (G0K) and T3′ (HypK), 2026-11-10, branches `adr17-t2`, `adr17-t3k` (merged into `adr17-t2`)

- **Proved** (axioms: `propext`, `Classical.choice` and `Quot.sound` on all; the signed-off
  statements are byte-identical to Appendix A, docstrings included, compared by script). Both
  were proved by sub-agents on their own branches and re-checked here.
  - T2 (`Risch/Route/BridgeG0K.lean`):
    - **N2** `g0k_bridge`, with v2's `checkParamK`. It uses K4's shape (`K = C⟮X, y⟯`), `X`
      transcendental over `C` (`psiAt`), `σ : ℚ(√d) → C` (`IsAlgClosed.lift`), and K2's
      parametrization over `ℚ(√d)` (`exists_paramK_hom`). The source value holds because `toTK`
      refuses generators.
    - **N6** `routeExpr2_g0k`.
    - **N7** `routed_model_g0k`: K2's scaled `C(s)`, with `log a` as a primitive monomial over it.
      There are no new constants, because `a′/a` is not a derivative: `Y(t)` is not constant for
      `n ≥ 2`, and `Risch.CC.cc_base` applies.
    - The `g0k` cases of N5 and N5′.
    - N2's `hgen` is unused by its proof; it is part of the signed-off statement and stays.
  - T3′ (`Risch/Route/BridgeHypK.lean`):
    - **N2′** `hypK_bridge`: K4's realization, extended by `evK := ψ ∘ ρS σ` (ADR 0015's M7
      construction).
    - **N6** `routeExpr2_hypK`.
    - The `hypK` cases of N5 and N5′. With empty stage-2a and `ℚ` producers, `rischHypK` never
      returns `.base` (`rischHypK_empty_ne_base`), so E8's `False` case is unreachable.
- **Producers:**
  - `produce_g0k`: ADR 0012's front end from the radicand on, with the candidate fields'
    rational poles taken from `toXY`'s source.
  - `produce_hypK`: ADR 0015's `classify`/`certify_K`, for the corpus's fields (`D_VALUES`).
  - Each routed file declares a kernel-checked `Fact` instance for the offer's `d`.
- **The corpora through `routeExpr2`** (`run_route_corpus.py --route2`):
  - **G0K:** 122 of 122 `integral` (`corpus/ROUTE2_G0K_RESULTS.md`; slowest entry point 0.06 s,
    peak 4.1 GB).
    - The first run lost 108 of 122 as `leanError`, which the runner stopped on as unexplained
      losses. The generated header lacked `open CompPoly` for the certificates' log polynomials;
      this was a harness error, not a routed answer, and the re-run is clean.
  - **HypK:** 45 of 45 `integralLogK` (`corpus/ROUTE2_HYPK_RESULTS.md`; slowest 0.6 s).
  - No stop, no losses.
- **Conservativity, with every producer so far** (`--conservativity`; the new producers are asked
  only where ADR 0014 gave the report back; `corpus/ROUTE2_CONSERVATIVITY.md`):
  all 539 of ADR 0014's routed entries come back unchanged, with 0 new routes and 0 stops. On
  ADR 0014's four reports (R-exp-1051 and R-exp-1142 on route `sub`; R-exp-1234 and R-exp-1239,
  `log 2`/`log 10` in the tower), no new producer offers a certificate.
- **Tests:**
  - `Test/Route2Run.lean` adds T2's deferred negative compile test as guards: the decided premise
    of `QF.fact_not_isSquare` is false for `d = 4, 0, 9/4` and true for `−1, 2/9, −4, 3, 35`.
  - The routed corpora are `Test/Route2HypB01–02`, `Route2G0k01–03` and `Route2HypK01` (one
    `#guard` per entry, 243 in all). Each alone under the lock (`--time-tests`): `Route2G0k01`
    22.3 s, `02` 53.4 s, `03` 34.0 s; `Route2HypB01` 8.8 s, `02` 7.1 s; `Route2HypK01` 12.6 s; peaks
    4,172–4,328 MB. That is under 120 s and under the 6,144 MB cap, with no BUDGET entries.
  - Negative controls: a flipped expectation in `Route2G0k01` and in `Route2HypK01` each make
    the file fail.
- **Statement check:** `Test/Adr17Statements.lean` now has N4, N6 (HypB, G0K, HypK), N2, N2′ and
  N7 (G0K), with `scripts/test_adr17_statements.py` in `fullsuite.sh` (signed off in advance).
  The control passed: all 7 perturbations fail, and both honest copies pass.
- **Lemma map:** RISCH-132 (T2) and RISCH-133 (T3′).
- **Follow-up:** HypK's producer keeps ADR 0015's four corpus fields. Since routed files declare
  their own `Fact`, the ~50 entries ADR 0015 left for want of an instance (`d = 1190, −385, 210,
  …`) could be tried through the router later.

### T3 (Sq) and N5, N5′, N8, 2026-11-10/11, branches `adr17-t3`, `adr17-t3b` (merged into `adr17-t3`)

- **Proved** (axioms: `propext`, `Classical.choice` and `Quot.sound` on all; the signed-off
  statements are byte-identical to Appendix A, except N3 as amended above). Proved by a sub-agent
  on its own branch and re-checked here.
  - `Risch/Route/XYkSound.lean`: **N1** `toXYk_sound`. `yᵢ = E(½·Lg aᵢ)` and `ℓᵢ = Lg aᵢ`; the
    source's value is `e`'s; generation both ways.
  - `Risch/Route/BridgeSq.lean`:
    - **N3** `sq_bridge`: a D-stable `K = C(X, y₀ … y_{k−1})` in `L`, a `SqRealization` in `K`
      whose source is `e`'s value, and the transport through the `k` log steps. Its `hsrc` was
      unused and is dropped (the amendment).
    - **N6** `routeExpr2_sq`, and the `sq` cases of N5 and N5′.
  - `Risch/Route/ModelSq.lean`: **N7** `routed_model_sq`. ADR 0016's `C(x, y₀ … y_{k−1})`
    (constants `AlgebraicClosure ℚ`), then the `k` logarithms as primitive monomials over it.
    There are no new constants: `P_m′/P_m` minus any constant combination of the earlier
    `P_j′/P_j` is not a derivative, by the `y`-coordinate projection and the residue at a root of
    `P_m`. Rosenlicht's lemma carries this up the steps.
  - `Risch/Route/Run2Final.lean`: **N5** `routeExpr2_sound`, **N5′** `routeExpr2_integral` (by
    cases on the route, over the route lemmas) and **N8** `routed2_no_flip` (N5 in a model on
    both runs; helper `verdict2_false_holds`).
- **Producer:** `produce_sq` runs ADR 0016's front end (`check_independent`, `to_mq`, `sq_cert`)
  on `toXYk`'s problem, with components in `toXYk`'s order. `expcorpus xy` also prints that
  problem when `toXY` has none.
- **Sq's corpus through `routeExpr2`** (`--route2 sq --jobs 6`; `corpus/ROUTE2_SQ_RESULTS.md`):
  - Of 1,147 definite answers, **552 `sq integral` and 587 `sq notElementary` are reproduced**.
    No flip, no stop, no unexplained loss. The slowest entry point takes 1.6 s.
  - **8 losses, recorded with their reason.** All are four-root products from Rubi 1.1.1.4,
    e.g. `1/(√(2−3x)·√(2x−5)·√(4x+1)·√(5x+7))`, expected `sq notElementary`. ADR 0008's
    `integrateExpr` is over the 300 s limit before routing (the ADR's own example of an explained
    loss). Checked under the lock: compiled `expcorpus expr` (`integrateExpr` alone) on
    `…q.m:237` and `…q.m:190` was still running at 900 s.
  - **Routed time is bimodal.** 770 entries take at most 1.3 s routed (`#eval`). The other 369,
    all `notElementary`, take 102–112 s each. 350 of them are three-root products from Rubi
    1.1.1.3, e.g. `1/(√x·√(1−x)·√(x+1))`, at about 16 s through the compiled front end. As with
    ADR 0014's slow entries, the cost is ADR 0008's `integrateExpr` interpreted, not Sq: the
    entry point takes at most 1.6 s.
- **Conservativity, with every producer** (`--conservativity`; Sq's producer is asked where
  `toXY` has no problem and `toXYk` has one, and ADR 0014 gave the report back. No entry ADR 0014
  routed is of that kind, since all have a `toXY` problem; `corpus/ROUTE2_CONSERVATIVITY.md`): all
  539 of ADR 0014's routed entries come back unchanged, with 0 new routes and 0 stops.
- **Tests:** `Test/Route2Sq01–22.lean` hold the 770 fast entries (`--write-tests2 sq 35
  --max-routed-secs 5`), one `#guard` per entry. Each alone under the lock (`--time-tests`):
  40.4–48.7 s, peaks 4,188–4,224 MB. That is under 120 s and under the 6,144 MB cap, with no
  BUDGET entries; about 16 min in all, serial. Negative control: `Route2Sq22` with its first
  expectation flipped (`sq integral` to `sq notElementary`) fails at that guard. Of the 369 slow
  entries, a sample of 4 is in `Test/` (below).
  - `Test/Route2SqSlow01–04.lean`: one slow entry per Rubi section, the fastest of each, all
    `sq notElementary` (`--write-tests2 sq 1 --out-name SqSlow --ids …`):
    - 1.2.1.2's m:683, `√(1−x)/(√(−x)·√(x+1))`;
    - 1.2.1.4's m:1252, `1/(√(x−1)·√(x+1)·√(2x²−1))`;
    - 1.1.1.4's m:90, `√(2−3x)·√(2x−5)·√(4x+1)·(5x+7)³`;
    - 1.1.1.3's m:4130, `(1−2x)^{5/2}/((3x+2)^{5/2}·(5x+3)^{3/2})`.

    Each alone under the lock: 99.7–100.7 s, peaks 4,131–4,138 MB. They are under
    `run_tests.py`'s 300 s default limit (on main since 48d2f17), so they need no BUDGET entries.
    Negative control: `Route2SqSlow01` with its expectation flipped fails at its guard.
- **Statement check:** `Test/Adr17Statements.lean` restates all 14 signed-off statements N1–N8.
  `scripts/test_adr17_statements.py`, re-run on the merged branch, passed: 2 positive and 12
  negative controls.
- **Lemma map:** RISCH-134 (T3) and RISCH-135 (N5, N5′, N8).
- **The 369 slow entries (lead's decision, 2026-11-11).** The stage plan puts the routed corpus
  in `Test/` files well under 120 s each. The 369 slow entries cannot meet that, even one per
  file (about 100 s), and together they would add about 11 h to the suite. Decided:
  - the 770 fast entries in `Test/Route2Sq01–22`;
  - the 369 covered by this run's record and by Sq's own corpus tests, as ADR 0014 did for Hyp's
    483. `Test/SqCorpus1–5` and `SqCorpusNE1–5` guard all 1,147 answers, through `rischSq` on
    Sq's stored input rather than through the router;
  - a sample of 4, one per Rubi section, in `Test/Route2SqSlow01–04`, so that the three-root
    routed path is checked on every merge. BUDGET entries were signed off for these in case the
    300 s default limit was not on main; it is, so none are added.

  Recorded as a P14 follow-up (`notes/p14-slow-inputs.md`): `integrateExpr`'s interpreted cost,
  about 7× compiled, keeps these 369 routed entries out of `Test/`.

### After T3: the compiled routed check (signed off by the lead, 2026-11-11)

**What it is.** `routecheck`, generated by `run_route_corpus.py --write-routecheck`
(`Scripts/RouteCheck.lean`, `Scripts/RouteCheck/Common.lean`, `Chunk01–08.lean`). It computes,
compiled, the routed answers of Sq's 369 slow entries and ADR 0014 R3's 4, and compares them with
the recorded ones. `lakefile.toml` gains the executable `routecheck` and the library
`RouteCheckData`.

**Measured on the prototype** (host pinned to 16 CPUs, under the lock):
- the cold build takes 54.6 s;
- the full check passes, 373 of 373, in 442 s with 16 jobs (11.1–19.5 s per check, peak 101 MB);
- the negative control (`--wrong`) makes 16 of 16 checks FAIL.

**Lead's decisions:**
- a local-only gate step (build, negative control, full check, 30 min limit);
- run only when the merge touches `Risch/Route/`, `Risch/Build/`, `Risch/Sqrt/` or the data;
  otherwise an explicit skip row naming the paths, and a record with neither row is an ERROR;
- always run before release tags (`CI_LOCAL_ROUTECHECK=always`);
- R3's 4 stay in `Test/` as well;
- not in `ci.yml` for now.

See `notes/ci-local.md` §1, item 4, and CLAUDE.md rule 12.

## Appendix A: the Lean draft v2 (`~/scratch/adr17/v2/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0017 draft v2: routing to the newer entry points (G0K, HypB, HypK, Sq)

Definitions E1–E9 and statements N1–N8 for sign-off (v2: N2 gains `checkParamK`, review M-1;
`hypK`'s `.base` case is `False`, review L-1). Statements are `sorry` (the draft compiles);
nothing here is in `Risch/`. ADR 0014's definitions and statements are reused unchanged: the new
run `routeExpr2` calls `routeExpr` first and only acts where it gives ADR 0008's report back
(N4, conservativity).
-/

namespace Risch.Route

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt
open scoped Differential

universe u

/-! ## E1: several square roots (`toXYk`) -/

/-- **E1.** The several-square-roots problem computed from `e`: the radicands `Pᵢ` (`yᵢ² = Pᵢ`,
in order of first occurrence) and the source in `x` and the `yᵢ`. No steps: `e` may contain no
`exp`/`log` other than the radical nodes. -/
structure XYkProblem where
  P : List (Lvl 0)
  src : XYkExpr

/-- **E1.** The radicands of `e`'s radical nodes `exp(c·log a)` with `c ∉ ℤ`: every such `c` has
denominator `2` (square roots only), else `none`. In order of first occurrence, without
repetition (syntactic equality). -/
def sqRadicands (e : Expr) : Option (List Expr) :=
  e.subterms.foldl (fun acc s => do
    let cur ← acc
    match radNode? s with
    | some (c, a) =>
      if c.den = 1 then pure cur
      else if c.den = 2 then pure (if cur.contains a then cur else cur ++ [a])
      else none
    | none => pure cur) (some [])

/-- `v^k` for an integer `k` in `XYkExpr`. -/
def zpowXYk (v : XYkExpr) (k : ℤ) : XYkExpr :=
  if 0 ≤ k then .pow v k.toNat else .inv (.pow v (-k).toNat)

/-- **E1.** The source: a radical node `exp(c·log aᵢ)` (with `2c ∈ ℤ`) is `yᵢ^{2c}`; `x`,
rationals and the field operations are themselves; any other `exp`/`log` gives `none`. -/
def trk (rads : List Expr) : Expr → Option XYkExpr
  | .x => some .x
  | .rat q => some (.rat q)
  | .add a b => do pure (.add (← trk rads a) (← trk rads b))
  | .mul a b => do pure (.mul (← trk rads a) (← trk rads b))
  | .neg a => do pure (.neg (← trk rads a))
  | .inv a => do pure (.inv (← trk rads a))
  | .zpow a k => do pure (zpowXYk (← trk rads a) k)
  | e@(.exp _) =>
    match radNode? e with
    | some (c, a) => do
      let i ← rads.idxOf? a
      if (2 * c).den = 1 then pure (zpowXYk (.y i) (2 * c).num) else none
    | none => none
  | .log _ => none

/-- **E1.** `toXYk`: at least two square-root radicands, each a rational function of `x`, and a
source with no other `exp`/`log`. -/
def toXYk (e : Expr) : Option XYkProblem := do
  let rads ← sqRadicands e
  if rads.length < 2 then none else
  let P ← rads.mapM (toLvl0 (some (Lvl.x 0)) (fun _ => none))
  let src ← trk rads e
  pure ⟨P, src⟩

/-- **E2.** The stored part for `rischSq` (the components, written by the producer). -/
structure SqStored where
  comps : List (Lvl 0)

/-- **E2.** The input: problem data from `toXYk`, the stored components from the producer. -/
def XYkProblem.toSq (p : XYkProblem) (s : SqStored) : SqInput := ⟨p.P, p.src, s.comps⟩

/-! ## E3: G0K's input (a conic over `ℚ(√d)`) -/

/-- **E3.** G0K's stored part over `K = ℚ(√d)`: the coordinate and the stored integrand. -/
structure G0KStored (d : ℚ) [Fact (¬ IsSquare d)] where
  coord : List (LvlK (QF d) 0)
  f : LvlK (QF d) 0

/-- **E3.** G0K's input from the routed problem: `n`, `a` and the source integrand are `toXY`'s,
the steps are dropped (G0K's source has none; the radicand's own `log a`, decision 3 of ADR
0014, is transported by N2, as K4 does for Hyp). -/
def XYProblem.toG0K (p : XYProblem) {d : ℚ} [Fact (¬ IsSquare d)] (s : G0KStored d) :
    G0KInput (QF d) :=
  ⟨p.n, p.a, s.coord, ⟨[], p.src.f⟩, s.f⟩

/-- **E3.** A producer's G0K offer: the field `ℚ(√d)` (with its non-square proof, checked by the
kernel when the producer is elaborated), the stored part and the witness. -/
structure G0KOffer where
  d : ℚ
  [hd : Fact (¬ IsSquare d)]
  s : G0KStored d
  w : G0KWitness (QF d)

attribute [instance] G0KOffer.hd

/-- **E3′.** A producer's HypK offer (ADR 0015): the field `ℚ(√d)` (non-square proof checked by
the kernel) and the log certificate over it. -/
structure HypKOffer where
  d : ℚ
  [hd : Fact (¬ IsSquare d)]
  c : HypLogCertK (QF d)

attribute [instance] HypKOffer.hd

/-! ## E4: the producers -/

/-- **E4.** The new producers (untrusted). `hypB` gives Hyp's stored part, an optional stage-2a
certificate and a log certificate (ADR 0013). -/
structure Producers2 where
  g0k : XYProblem → Option G0KOffer
  hypB : XYProblem → Option (HypStored × Option HypCert × HypLogCert)
  hypK : XYProblem → Option (HypStored × HypKOffer)
  sq : XYkProblem → Option (SqStored × SqCert)

/-! ## E5–E6: the routed answer and the run -/

/-- **E5.** The answer of the extended run: ADR 0014's (`base`), or one of the newer entry
points on a problem computed from `e` (`hp`). -/
inductive Routed2 (e : Expr) where
  | base (r : Routed e)
  | g0k (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
      (r : G0KResult (p.toG0K o.s))
  | hypB (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2)
      (s : HypStored) (r : HypBResult (p.toHyp s))
  | hypK (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2)
      (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (p.toHyp s))
  | sq (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))

/-- **E6. The run.** `routeExpr` first. Only where it gives ADR 0008's report back on a routable
report: on route `g0`, G0K, then (for `n = 2`) HypB, then HypK; with `toXY e = none`, Sq on
`toXYk e`. A refusal of the newer entry point gives the report back. HypK is run only with the
HypK producer's own stored part, with no stage-2a or ℚ log certificate (`rischHypK` re-runs
`rischHypB` first; with empty producers that part refuses). -/
def routeExpr2 (pr : Producers) (pr2 : Producers2) (e : Expr) : Routed2 e :=
  match routeExpr pr e with
  | .direct r =>
    if routable r then
      match hp : toXY e with
      | some p =>
        match hk : p.kind with
        | .g0 =>
          let viaHypK : Routed2 e :=
            if hn : p.n = 2 then
              match pr2.hypK p with
              | some (s, o) =>
                match rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) with
                | .refused .. => .base (.direct r)
                | h => .hypK p hp hk hn s o h
              | none => .base (.direct r)
            else .base (.direct r)
          let viaHypB : Routed2 e :=
            if hn : p.n = 2 then
              match pr2.hypB p with
              | some (s, ca, cl) =>
                match rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s) with
                | .refused _ _ => viaHypK
                | h => .hypB p hp hk hn s h
              | none => viaHypK
            else .base (.direct r)
          match pr2.g0k p with
          | some o =>
            match rischG0K (fun _ => some o.w) (p.toG0K o.s) with
            | .refused _ => viaHypB
            | a => .g0k p hp hk o a
          | none => viaHypB
        | .sub _ => .base (.direct r)
      | none =>
        match hq : toXYk e with
        | some q =>
          match pr2.sq q with
          | some (s, c) =>
            match rischSq (fun _ => some c) (q.toSq s) with
            | .refused _ => .base (.direct r)
            | a => .sq q hq s a
          | none => .base (.direct r)
        | none => .base (.direct r)
    else .base (.direct r)
  | r => .base r

/-! ## E7–E8: what a routed answer means -/

variable {L : Type u} [Field L] [Differential L]

/-- **E7.** A G0K answer read in `L`: realizations live in `D`-stable subfields `K ⊆ L` (the
user's `L` also holds the radicand's `log a`), as ADR 0014's `hypReads`. -/
def g0kReads (C : Type u) [Field C] [Algebra C L] (o : G0KOffer) (inp : G0KInput (QF o.d))
    (r : G0KResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp C K, ((R.srcVal inp.src.f : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : OrigRealizationK inp C K, ((R.srcVal inp.src.f : K) : L) = v → r.Holds R

/-- **E7.** A HypB answer read in `L` (ADR 0014's `hypReads`, for `HypBResult`). -/
def hypBReads (C : Type u) [Field C] [Algebra C L] (inp : HypInput) (r : HypBResult inp)
    (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **E7.** A HypK answer read in `L` (realizations over `ℚ(√d)`, in subfields). -/
def hypKReads (C : Type u) [Field C] [Algebra C L] (o : HypKOffer) (inp : HypInput)
    (r : HypKResult (QF o.d) inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **E7.** A Sq answer read in `L`. -/
def sqReads (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] (inp : SqInput)
    (r : SqResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : SqRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

/-- **E8.** What a routed answer means in `S` at `X`, about `e.eval S X`: ADR 0014's `Holds` on
`base`; an `integral`-kind answer of a newer entry point holds through every realization (in a
subfield) whose source is `e`'s value, and one exists; a `notElementary`-kind answer means `e`'s
value has no elementary integral over `L`, with any constants: ADR 0014's precedent (its routed
`notElementary` for G0, G0.Sub and Hyp is the same `L`-level claim, the user-facing one), so the
routed statement does not restate the entry points' certificates (review L-1, recorded). Refusals
are never returned (N6); their case claims nothing. HypK's `.base` case is `False`: the router
passes empty stage-2a and `ℚ` log producers, so `rischHypK` never returns it, and a `.base`
answer cannot hold vacuously (review L-1). -/
def Routed2.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    (S : ExpLog L) (X : L) : Routed2 e → Prop
  | .base r => r.Holds C S X
  | .g0k p _ _ o r =>
    match r with
    | .integral .. => g0kReads C o (p.toG0K o.s) r (e.eval S X)
    | .refused _ => True
  | .hypB p _ _ _ s r =>
    match r with
    | .stage2a (.integral ..) | .integralLog .. => hypBReads C (p.toHyp s) r (e.eval S X)
    | .stage2a (.notElementary ..) | .notElementaryLog .. =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True
  | .hypK p _ _ _ s o r =>
    match r with
    | .integralLogK .. => hypKReads C o (p.toHyp s) r (e.eval S X)
    | .base _ => False
    | .refused .. => True
  | .sq p _ s r =>
    match r with
    | .integral .. => sqReads C (p.toSq s) r (e.eval S X)
    | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | .refused _ => True

/-- **E9.** The verdict, for the no-flip statement. -/
def Routed2.verdict {e : Expr} : Routed2 e → Option Bool
  | .base r => r.verdict
  | .g0k _ _ _ _ (.integral ..) => some true
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) | .hypB _ _ _ _ _ (.integralLog ..) => some true
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) | .hypB _ _ _ _ _ (.notElementaryLog ..) =>
      some false
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => some true
  | .sq _ _ _ (.integral ..) => some true
  | .sq _ _ _ (.notElementary ..) => some false
  | _ => none

/-! ## Statements N1–N8 (for sign-off) -/

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **N1 (the meaning lemma of `toXYk`; K1's analogue).** In every exp/log structure in which `e`
is defined there are square roots `yᵢ` and log values `ℓᵢ` with: `yᵢ² = Pᵢ(X)`, `yᵢ ≠ 0`,
`ℓᵢ′ = logDeriv Pᵢ(X)`; the source's value is `e`'s; every subterm's value lies in the field
generated by `X`, the `yᵢ` and the `ℓᵢ`; and the `yᵢ`, `ℓᵢ` lie in the field generated by `X`
and the subterms' values. -/
theorem toXYk_sound [CharZero L] (e : Expr) (p : XYkProblem) (hp : toXYk e = some p)
    (S : ExpLog L) (X : L) (hdef : e.Defined S X) :
    ∃ (y ℓ : ℕ → L),
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X → y i ^ 2 = ev (p.P.getD i 1)) ∧
      (∀ i < p.P.length, y i ≠ 0) ∧
      (∀ i < p.P.length, ∀ ev : Lvl 0 →+* L, ev (Lvl.x 0) = X →
        ev (p.P.getD i 1) ≠ 0 ∧ (ℓ i)′ = Differential.logDeriv (ev (p.P.getD i 1))) ∧
      p.src.eval X y = e.eval S X ∧
      (∀ s ∈ e.subterms, s.eval S X ∈
        Subfield.closure (insert X (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length))) ∧
      (y '' Set.Iio p.P.length ∪ ℓ '' Set.Iio p.P.length ⊆
        Subfield.closure (insert X {z | ∃ s ∈ e.subterms, z = s.eval S X})) := by
  sorry

/-- **N2 (the G0K bridge; K4's pattern).** With G0K's parametrization and source checks on the
routed input (v2: `checkParamK` added; review M-1: with an empty coordinate `checkSrcK` passes but
`OrigRealizationK.coord` admits no realization), E2E's hypotheses give a `D`-stable `K = C(x, y) ⊆ L`, a realization of the G0K input in `K` (for an
embedding of `ℚ(√d)` into `C`) whose source integrand is `e`'s value. -/
theorem g0k_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hsrc : checkSrcK (p.toG0K o.s) o.w = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK (p.toG0K o.s) C K,
        ((R.srcVal (p.toG0K o.s).src.f : K) : L) = e.eval S X := by
  sorry

/-- **N2′ (the HypK bridge; K4 with `evK`).** With Hyp's source check on the routed input,
E2E's hypotheses give a `D`-stable `K = C(x, y) ⊆ L` and a realization over `ℚ(√d)` in `K` whose
source is `e`'s value. -/
theorem hypK_bridge {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.srcVal : K) : L) = e.eval S X := by
  sorry

/-- **N3 (the Sq bridge).** With Sq's source check, E2E's hypotheses give a `D`-stable
`K = C(x, y₀, …, y_{k−1}) ⊆ L`, a realization in `K` whose source is `e`'s value, and the
transport of non-elementarity from `K` to `L` (`L = K(log P₀, …, log P_{k−1})`, `k` log steps
over `K`). -/
theorem sq_bridge {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    (hsrc : checkSrcQ (p.toSq s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization (p.toSq s) C K, ((R.srcVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.srcVal) := by
  sorry

/-- **N4 (conservativity).** Wherever ADR 0014's run does not give ADR 0008's report back, the
extended run is ADR 0014's, unchanged. (A non-routable `.direct` answer is also returned
unchanged, by E6's definition; not stated: review N-1.) -/
theorem routeExpr2_base (pr : Producers) (pr2 : Producers2) (e : Expr)
    (h : ∀ r : ExprResult e, routeExpr pr e ≠ .direct r) :
    routeExpr2 pr pr2 e = .base (routeExpr pr e) := by
  sorry

/-- **N5 (soundness).** Under ADR 0008's E2E hypotheses, the extended run's answer holds. -/
theorem routeExpr2_sound (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr2 pr pr2 e).Holds C S X := by
  sorry

/-- **N5′ (a routed integral has an elementary integral).** The corollary of N5 on every
`integral`-kind answer, over `L` with constants `C`. -/
theorem routeExpr2_integral (pr : Producers) (pr2 : Producers2) (e : Expr)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (h : (routeExpr2 pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval S X) := by
  sorry

/-- **N6 (provenance, rule 9c).** A G0K answer is `rischG0K` on `toXY e`'s problem with the
producer's offer for that problem, after ADR 0014's run gave the report back; it is not a
refusal. -/
theorem routeExpr2_g0k (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer) (r : G0KResult (p.toG0K o.s))
    (h : routeExpr2 pr pr2 e = .g0k p hp hk o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.g0k p = some o ∧
      r = rischG0K (fun _ => some o.w) (p.toG0K o.s) ∧ ∀ why, r ≠ .refused why := by
  sorry

/-- **N6 (provenance, HypB).** -/
theorem routeExpr2_hypB (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s)) (h : routeExpr2 pr pr2 e = .hypB p hp hk hn s r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧
      (∃ ca cl, pr2.hypB p = some (s, ca, cl) ∧
        r = rischHypB (fun _ => ca) (fun _ => some cl) (p.toHyp s)) ∧
      ∀ w wl, r ≠ .refused w wl := by
  sorry

/-- **N6 (provenance, HypK).** A HypK answer is `rischHypK` on `toXY e`'s problem with the HypK
producer's offer (and empty stage-2a and `ℚ` producers), after ADR 0014's run gave the report
back; it is not a refusal. (That G0K and HypB refused or had no producer first is E6's body, not
stated here: review N-1.) -/
theorem routeExpr2_hypK (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s)) (h : routeExpr2 pr pr2 e = .hypK p hp hk hn s o r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ pr2.hypK p = some (s, o) ∧
      r = rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) (p.toHyp s) ∧
      ∀ w wl wk, r ≠ .refused w wl wk := by
  sorry

/-- **N6 (provenance, Sq).** -/
theorem routeExpr2_sq (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYkProblem)
    (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (h : routeExpr2 pr pr2 e = .sq p hp s r) :
    (∃ r₀, routeExpr pr e = .direct r₀ ∧ routable r₀ = true) ∧ toXY e = none ∧
      (∃ c, pr2.sq p = some (s, c) ∧ r = rischSq (fun _ => some c) (p.toSq s)) ∧
      ∀ why, r ≠ .refused why := by
  sorry

/-- **N7 (models, G0K; non-vacuity).** For a checked G0K input built from a computed problem,
there is a model of E2E's hypotheses in which `e` is defined (constants `AlgebraicClosure ℚ`). -/
theorem routed_model_g0k {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (o : G0KOffer) (hc : checkParamK (p.toG0K o.s) o.w = true)
    (hs : checkSrcK (p.toG0K o.s) o.w = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by
  sorry

/-- **N7 (models, Sq).** -/
theorem routed_model_sq {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored)
    {c : SqCert} (hi : checkIndep p.P c.indep = true) (hs : checkSrcQ (p.toSq s) = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X := by
  sorry

/-- **N8 (no flip).** Two extended runs (any producers) on the same `e`, where `e` has a model
of E2E's hypotheses, never answer `integral` and `notElementary`. -/
theorem routed2_no_flip {e : Expr}
    (hmod : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (S : ExpLog L) (X : L), X′ = 1 ∧
      (∀ c : AlgebraicClosure ℚ, (algebraMap (AlgebraicClosure ℚ) L c)′ = 0) ∧
      (∀ y : L, y′ = 0 → y ∈ (algebraMap (AlgebraicClosure ℚ) L).range) ∧
      IntermediateField.adjoin (AlgebraicClosure ℚ)
        (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ ∧ e.Defined S X)
    (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeExpr2 pr pr2 e).verdict = some true ∧ (routeExpr2 pr' pr2' e).verdict = some false) := by
  sorry

end Risch.Route
```

## Appendix B: the tests v2 (`~/scratch/adr17/v2/Tests.lean`, verbatim; generated by `make_tests.py`)

```lean


namespace Risch.Route.Adr17GK
open Risch Risch.G0 Risch.G0K Risch.HypK CompPoly
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
def sGK : Risch.Route.G0KStored (-1) := ⟨[(cc (⟨(0 : ℚ), (-2 : ℚ)⟩ : QF (-1)) * tt), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)))], ((cc (⟨(0 : ℚ), (1/2048 : ℚ)⟩ : QF (-1)) * tt ^ 12 + cc (⟨(0 : ℚ), (9/512 : ℚ)⟩ : QF (-1)) * tt ^ 10 + cc (⟨(0 : ℚ), (405/2048 : ℚ)⟩ : QF (-1)) * tt ^ 8 + cc (⟨(0 : ℚ), (-32805/2048 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(0 : ℚ), (-59049/512 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(0 : ℚ), (-531441/2048 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 6))⟩
def wGK : G0KWitness (QF (-1)) :=
  { X := ((cc (⟨(0 : ℚ), (1/4 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(0 : ℚ), (9/4 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)),
    Y := ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-9/2 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)),
    integral := some { v := (show Frac (QF (-1)) from ((cc (⟨(-1/57344 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 14 + cc (⟨(-27/40960 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 12 + cc (⟨(-27/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 10 + cc (⟨(3645/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 8 + cc (⟨(-32805/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 6 + cc (⟨(19683/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(1594323/40960 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(4782969/57344 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 7))).1,
                       logs := [] } }
local notation "X" => Lvl.x 0
def cHK : HypLogCertK (QF (-1)) :=
  ⟨((-1 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), (cc (⟨(0 : ℚ), (0 : ℚ)⟩ : QF (-1))),
   [⟨(⟨(0 : ℚ), (1/3 : ℚ)⟩ : QF (-1)), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))), (cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-1)))⟩]⟩
end Risch.Route.Adr17GK
/-! ## Appendix B: path tests (generated by make_tests.py; certificates from the merged corpus tests) -/

namespace Risch.Route.Adr17Tests
open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Risch.Route CompPoly
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
abbrev xq : Lvl 0 := Lvl.x 0
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero
def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (subst Xp (mqGet inp.comps n) * Yp * D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero

def tag2 {e : Expr} : Routed2 e → String
  | .base (.direct (.report ..)) => "base report"
  | .base (.direct _) => "base direct"
  | .base _ => "base routed"
  | .g0k _ _ _ _ (.integral ..) => "g0k integral"
  | .g0k _ _ _ _ (.refused _) => "g0k refused"
  | .hypB _ _ _ _ _ (.stage2a (.integral ..)) => "hypB stage2a integral"
  | .hypB _ _ _ _ _ (.stage2a (.notElementary ..)) => "hypB stage2a notElementary"
  | .hypB _ _ _ _ _ (.integralLog ..) => "hypB integralLog"
  | .hypB _ _ _ _ _ (.notElementaryLog ..) => "hypB notElementaryLog"
  | .hypB _ _ _ _ _ _ => "hypB other"
  | .hypK _ _ _ _ _ _ (.integralLogK ..) => "hypK integralLogK"
  | .hypK _ _ _ _ _ _ _ => "hypK other"
  | .sq _ _ _ (.integral ..) => "sq integral"
  | .sq _ _ _ (.notElementary ..) => "sq notElementary"
  | .sq _ _ _ (.refused _) => "sq refused"

def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

/-! G0K: `x⁵·√(−4x² − 9)` (no rational point; `ℚ(i)`). -/
def eGK : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.zpow Risch.Build.Expr.x (5 : ℤ)) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-4 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (2 : ℤ))) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) (Risch.Build.Expr.rat ((9 : ℚ) / 1))))))))
def oGK : G0KOffer := { d := -1, s := Adr17GK.sGK, w := Adr17GK.wGK }
#guard (toXY eGK).map (fun p => p.a) == some ((((-4 : ℚ) : Lvl 0) * xq ^ 2 + ((-9 : ℚ) : Lvl 0)))
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGK, fun _ => none, fun _ => none, fun _ => none⟩ eGK) == "g0k integral"

local notation "X" => Lvl.x 0

/-! HypB: `1/(x·√(x³ + 1))` (Hyp's stage 2a refuses: a nonzero finite residue; ADR 0013's log part). -/
def eHB : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.zpow (Risch.Build.Expr.mul Risch.Build.Expr.x (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.zpow Risch.Build.Expr.x (3 : ℤ)) (Risch.Build.Expr.rat ((1 : ℚ) / 1))))))) (-1 : ℤ)))
def sHB : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
def lHB : HypLogCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩
#guard (toXY eHB).map (fun p => p.a) == some (((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)))
#guard tag2 (routeExpr2 none₃ none₂ eHB) == "base report"
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => some (sHB, none, lHB), fun _ => none, fun _ => none⟩ eHB) == "hypB integralLog"

/-! HypK: `1/(x·√(x³ − 1))` over `ℚ(i)` (ADR 0015; certificate from `Test/HypKChecks.lean`). -/
def eHK : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.zpow (Risch.Build.Expr.mul Risch.Build.Expr.x (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.zpow Risch.Build.Expr.x (3 : ℤ)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) (Risch.Build.Expr.rat ((1 : ℚ) / 1)))))))) (-1 : ℤ)))
def sHK : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (-1 : Lvl 0) * X ^ 1))⟩
def oHK : HypKOffer := { d := -1, c := Adr17GK.cHK }
#guard tag2 (routeExpr2 none₃ none₂ eHK) == "base report"
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, oHK), fun _ => none⟩ eHK) == "hypK integralLogK"
-- a zero HypK certificate: the report
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => none, fun _ => some (sHK, { d := -1, c := ⟨0, 0, 0, []⟩ }), fun _ => none⟩ eHK) == "base report"

/-! Sq: `√x/√(1 − x)` (two radicands: `toXY = none`). -/
-- `√x/√(1 − x)` written `√(1 − x)·√x/(1 − x)`, so that `toXYk`'s order (first occurrence) is the
-- front end's (`[1 − x, x]`) and the merged corpus test's components apply unchanged
def eSQ : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) Risch.Build.Expr.x))))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x)))) (Risch.Build.Expr.zpow (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) Risch.Build.Expr.x)) (-1 : ℤ)))
def sqIn : SqInput := ⟨[((-1 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((1 : Lvl 0) * X ^ 1)], (.mul (.mul (.y 0) (.y 1)) (.inv (.add (.rat (1 : ℚ)) (.mul (.rat (-1 : ℚ)) .x)))), [((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩
def cSQ : SqCert := ⟨⟨[(((0 : Lvl 0)), ((-1 : Lvl 0))), (((0 : Lvl 0)), ((1 : Lvl 0)))], [(((1 : Lvl 0)), ((1 : Lvl 0)))]⟩, [.zero, .zero, .zero, (g0c sqIn 3 (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) [((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1))])], none⟩
#guard toXY eSQ |>.isNone
#guard (toXYk eSQ).map (fun p => p.P) == some [1 - xq, xq]
#guard (toXYk eSQ).map (fun p => p.P) == some [((-1 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((1 : Lvl 0) * X ^ 1)]
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩, cSQ)⟩ eSQ) == "sq integral"

/-! ### Degenerate settings (checklist item 2): `toXYk` -/

-- a cube root with a square root: not Sq's class
#guard toXYk ((Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 3)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1)))))))) |>.isNone
-- one radicand: `toXY`'s (G0/Hyp), not `toXYk`'s
#guard toXYk ((Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x)))) |>.isNone
-- another `exp` or `log`: XYkExpr has no generators
#guard toXYk ((Risch.Build.Expr.mul (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1))))))) (Risch.Build.Expr.exp Risch.Build.Expr.x))) |>.isNone
#guard toXYk ((Risch.Build.Expr.mul (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1))))))) (Risch.Build.Expr.log Risch.Build.Expr.x))) |>.isNone
-- a repeated radicand counts once; `x^{3/2}` is `y₀³`
#guard (toXYk ((Risch.Build.Expr.mul (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x)))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1))))))))).map (fun p => p.P.length) == some 2
#guard (toXYk ((Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((3 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1))))))))).map (fun p => p.P) == some [xq, xq + 1]
-- a rational (non-polynomial) radicand is computed; `checkIndep` (the run) then refuses it
#guard (toXYk ((Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (-1 : ℤ)))))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1))))))))).map (fun p => p.P) == some [xq⁻¹, xq + 1]

/-! ### Forgeries and degenerate witnesses (checklist items 2–3): each gives the report back -/

-- G0K: the right stored part offered over the wrong field (`ℚ(√3)`'s data is not available, so
-- the zero witness): refused, then no HypB producer: the report
def oGK0 : G0KOffer := { d := -1, s := Adr17GK.sGK, w := ⟨0, 0, none⟩ }
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGK0, fun _ => none, fun _ => none, fun _ => none⟩ eGK) == "base report"
-- HypB: a zero log certificate
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => some (sHB, none, ⟨0, 0, 0, []⟩), fun _ => none, fun _ => none⟩ eHB) == "base report"
-- HypB: another entry's stored part (Hyp's source check fails)
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => some (⟨0, 1⟩, none, lHB), fun _ => none, fun _ => none⟩ eHB) == "base report"
-- Sq: zero components (the source check fails), and an empty certificate
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[0, 0, 0, 0]⟩, cSQ)⟩ eSQ) == "base report"
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩, ⟨⟨[], []⟩, [], none⟩)⟩ eSQ) == "base report"
-- G0K: an empty-coordinate offer (v2, review M-1: `checkSrcK` passes, `checkParamK` does not, and
-- `OrigRealizationK` admits no realization): refused, so the report
def oGKnil : G0KOffer := { d := -1, s := ⟨[], Adr17GK.sGK.f⟩, w := Adr17GK.wGK }
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGKnil, fun _ => none, fun _ => none, fun _ => none⟩ eGK) == "base report"
#guard (toXY eGK).map (fun p => (checkSrcK (p.toG0K oGKnil.s) oGKnil.w, checkParamK (p.toG0K oGKnil.s) oGKnil.w)) == some (true, false)
-- a producer for one route is not asked on another: the G0K and HypB producers on the Sq input
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGK, fun _ => some (sHB, none, lHB), fun _ => none, fun _ => none⟩ eSQ) == "base report"

/-! Forged producers on ADR 0014's report (v2: relabelled, review M-2; this is not N4's test: with
empty ADR 0014 producers R-exp-345 is a report, the new producers are asked and each refuses on
another problem's data). N4's own pair is the reviewer's guards below. -/
def e345 : Expr := (Risch.Build.Expr.exp (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((3 : ℚ) / 1)) Risch.Build.Expr.x) (Risch.Build.Expr.rat ((5 : ℚ) / 1)))))))
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGK, fun _ => some (sHB, none, lHB), fun _ => none, fun _ => some (⟨[]⟩, cSQ)⟩ e345) == "base report"

end Risch.Route.Adr17Tests

/-! ### v2: the reviewer's extra guards (review M-2; `~/scratch/review-adr17/d/Extra.lean`, verbatim) -/


/-! ## Reviewer's extra guards (each kills one surviving mutant) -/
namespace Risch.Route.Rev17X
open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Risch.Route
open Risch.Route.Adr17Tests
abbrev u : Lvl 0 := Lvl.x 0
def rt (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
-- a G0K offer that answers √x when asked (over ℚ(i): `x = t²`, `y = t`, `v = 2t³/3`)
def sGKx : G0KStored (-1) := ⟨[0, 1], tt⟩
def wGKx : G0KWitness (QF (-1)) := ⟨tt ^ 2, tt,
    some { v := (show Frac (QF (-1)) from (cc (⟨2/3, 0⟩ : QF (-1)) * tt ^ 3)).1, logs := [] }⟩
def oGKx : G0KOffer := { d := -1, s := sGKx, w := wGKx }
def sq : G0Stored := ⟨[0, 1], 1, Tower.base.snoc (.log (u ^ 2) (by decide +kernel)), from0 1 u⟩
def prSq : Producers := ⟨fun _ => some (sq, ⟨u ^ 2, u⟩), fun _ => none, fun _ => none⟩
def isBaseG0 {e : Expr} : Routed2 e → Bool
  | .base (.g0 ..) => true | _ => false
-- N4: the offer answers when ADR 0014 gives the report back ...
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGKx, fun _ => none, fun _ => none, fun _ => none⟩
  (rt (1/2) .x)) == "g0k integral"
-- ... and is not used when ADR 0014 answers (kills `ignore0014`)
#guard isBaseG0 (routeExpr2 prSq ⟨fun _ => some oGKx, fun _ => none, fun _ => none, fun _ => none⟩
  (rt (1/2) .x))
-- G0K refuses (an offer for another problem), HypB answers (kills `g0kRefusalNoHypB`)
#guard tag2 (routeExpr2 none₃ ⟨fun _ => some oGK, fun _ => some (sHB, none, lHB), fun _ => none,
  fun _ => none⟩ eHB) == "hypB integralLog"
-- HypB refuses (a zero log certificate), HypK answers (kills `hypBRefusalNoHypK`)
#guard tag2 (routeExpr2 none₃ ⟨fun _ => none, fun _ => some (sHK, none, ⟨0, 0, 0, []⟩),
  fun _ => some (sHK, oHK), fun _ => none⟩ eHK) == "hypK integralLogK"
-- an integer power of a radicand reads `y^{2c}` (kills `expC`)
#guard (toXYk (.mul (.exp (.mul (.rat 1) (.log .x))) (.mul (rt (1/2) .x)
  (rt (1/2) (.add .x (.rat 1)))))).map (fun p => p.src.eval (3 : ℚ) (fun i => if i = 0 then 5 else 7))
  == some (5 * 5 * 5 * 7)
end Risch.Route.Rev17X

/-! ### v2: statement-level controls (checklist 2b; review L-2: the reviewer's `d/Ctrl.lean`, its four prints
made `#guard`s on the values the review reports) -/

/-! ## Reviewer's statement-level controls (K(t) side): S1-type forgeries on each new route's
path-test input fail the entry point's identity check, and each changes the identity's
right-hand side (a nonconstant `v`; `w ↦ w + 1` changes it by `y′ ≠ 0`). -/
namespace Risch.Route.Rev17C
open Risch Risch.Run Risch.Build Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Sqrt Risch.Route
open Risch.Route.Adr17Tests
-- G0K on eGK: v ↦ 2v
def gkCtrl : Option (Bool × Bool × Bool) := (toXY eGK).map fun p =>
  let inp := p.toG0K (d := -1) Adr17GK.sGK
  let g := (show Frac (QF (-1)) from gOfK inp Adr17GK.wGK).1
  match Adr17GK.wGK.integral with
  | some ic => (checkIntegral g ic, checkIntegral g { ic with v := { ic.v with num := 2 * ic.v.num } },
      decide (ic.v.num.natDegree > 0 ∨ ic.v.den.natDegree > 0))
  | none => (false, false, false)
#guard gkCtrl == some (true, false, true)
-- HypB on eHB: w ↦ w + 1, and the first log coefficient + 1
def hbCtrl : Option (Bool × Bool × Bool) := (toXY eHB).map fun p =>
  let inp := p.toHyp sHB
  (checkLog inp lHB, checkLog inp { lHB with w := lHB.w + 1 },
   checkLog inp { lHB with logs := lHB.logs.modifyHead fun l => { l with c := l.c + 1 } })
#guard hbCtrl == some (true, false, false)
-- HypK on eHK: w ↦ w + 1
def hkCtrl : Option (Bool × Bool) := (toXY eHK).map fun p =>
  let inp := p.toHyp sHK
  (checkLogK inp oHK.c, checkLogK inp { oHK.c with w := oHK.c.w + 1 })
#guard hkCtrl == some (true, false)
-- Sq on eSQ: the genus-0 component's v ↦ 2v
def dbl : CompCert → CompCert
  | .g0 X Y coord v logs roots => .g0 X Y coord (2 * v) logs roots
  | c => c
def sqS : SqStored := ⟨[0, 0, 0, (-1 : Lvl 0) / ((1 : Lvl 0) * Lvl.x 0 ^ 1 + (-1 : Lvl 0))]⟩
def sqCtrl : Option (Bool × Bool × Bool) := (toXYk eSQ).map fun p =>
  let inp := p.toSq sqS
  (checkAllComps inp cSQ, checkAllComps inp { cSQ with comps := cSQ.comps.map dbl },
   cSQ.comps.any fun c => match c with | .g0 _ _ _ v _ _ => decide (D0 v ≠ 0) | _ => false)
#guard sqCtrl == some (true, false, true)
end Risch.Route.Rev17C
```

## Appendix C: commands and outputs (draft v2)

On main at `0754658`, built in `~/scratch/wt-r3` (detached at that commit). Draft v1's commands
and outputs (Appendix C of `aba4778`) still hold for v1; v2 re-ran the following.

- `lake env lean ~/scratch/adr17/v2/Draft.lean`: 14 `declaration uses 'sorry'` warnings (the
  statements), no errors.
- Draft + Tests (`All.lean`, generated by `make_tests.py`): 37 `#guard`s, no errors; 10.2 s,
  3.5 GB peak (`/usr/bin/time`). The 37 are v1's 26, 2 for the empty-coordinate offer, the
  reviewer's 5 (`Rev17X`), and 4 statement-level controls (`Rev17C`).
- Negative controls on the tests, each expectation flipped in a copy: `eHB … "hypB integralLog"`,
  `eGK … "g0k integral"`, `eHK … "hypK integralLogK"`, `eSQ … "sq integral"` and
  `e345 … "base report"`. All five copies fail (`did not evaluate to true`).
- **Mutation run** (v2, review M-2; `~/scratch/adr17/v2/mutants.py`, the reviewer's 12 mutants
  verbatim, each one exact replacement in v2's `Draft.lean`, run against v2's tests):
  ```
  ignore0014: killed (614:0)          g0kRefusalNoHypB: killed (617:0)
  hypBRefusalNoHypK: killed (620:0)   g0kRefusalReturned: killed (565:0)
  sqRefusalReturned: killed (571:0)   toG0KKeepSteps: killed (514:0)
  anyDen: SURVIVED                     expC: killed (623:0)
  noDedup: SURVIVED                    oneRadOK: killed (551:0)
  hypKfirst: killed (514:0)            sqAlways: killed (182:25)
  10 of 12 mutants killed (v2)
  ```
  The survivors are equivalent (review M-2): `trk` re-checks `(2c).den = 1`, and `Expr.subterms`
  already removes duplicates.
- `#synth DecidablePred (IsSquare : ℤ → Prop)`: `Int.instDecidablePredIsSquare`. `QF` is
  `Risch.QF (d : ℚ)` (`Risch/Const/Quadratic.lean:30`), and `QF.fact_not_isSquare` is at :36.
- The corpus reach (v1, unchanged; the reviewer's spot-check of 85 entries through the trusted
  Lean parser agrees): G0K 122/122, HypB 76/76 and HypK's class 126/126 reach route `g0` with
  `n = 2`; Sq reaches `toXYk` on 1,139/1,147 (8 hit 60 s in `integrateExpr`); S6 gains nothing.
- `python3 scripts/check_failure_sites.py notes/decisions/0017-route-newer-entry-points.md
  --section "Failure-site table" --draft ~/scratch/adr17/v2/Draft.lean`: `ok` on all 12 rows,
  "failure-site check passed (12 rows …)", exit 0.
