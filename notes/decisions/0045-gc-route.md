# ADR 0045: routing to the general-curve runs (R1)

**Status: signed off by the lead as draft v2 (2026-11-21)**, after the independent review
(`notes/reviews/2026-11-21-adr45.md`): GC-D1–GC-D5 and GC-S1–GC-S7 as in Appendix A, with the
review's M-1, L-1, L-2 and nits applied and the lead's answers to Q1–Q4 (§Changes in v2). The build
runs under T1–T8.
- Reserved in `RESERVED.md` (`b6f99a60`, rule 14b). Branch `adr45-gc-route` (`~/scratch/wt-adr45`).
  Documentation only on the branch: this ADR and its mutation spec `notes/decisions/0045-mutants.json`.
- Lean draft `~/scratch/adr45/Draft.lean` (Appendix A, verbatim): `import Risch`. The definitions
  are complete and computable. GC-S1–GC-S3 are proved; GC-S4–GC-S7 are `sorry`.
- Tests `~/scratch/adr45/Tests.lean` (Appendix B, verbatim).
- Scoping: `~/scratch/scope-gc-answers/REPORT.md` (2026-11-20), with the reach triage
  `reach/REACH.md`.

## The lead's brief (2026-11-20), verbatim

> Agreed: R1, routing, first. Draft it as its own ADR: an entry point from expressions to the
> general-curve runs (GI5a, GI5b, and G5's answers where they apply), with curve recognition and the
> producers it needs; its place in the router (after which existing routes, and conservativity: no
> existing verdict changes, rule 14); the answers' meaning through the existing signed-off
> statements; reach measured through Lean on the corpus. Calibrated estimate; full checklist
> (--strict-listings); stop for my review brief. Then the GI5b producer's measurement on its 139
> candidates, then G5 over a number field, in that order.

## The lead's answers to Q1–Q4 (2026-11-20), verbatim

> Answers: (1) several radicands later, a follow-up after R1; (2) G5 out of the Lean route,
> agreed; (3) the automatic curve-data producer is part of R1's build (it is R1's real reach), with
> reach re-measured through Lean once it exists; (4) the stored integrand stays checked producer
> data (HypStored precedent). The review is starting.

## The lead's sign-off (2026-11-21), verbatim

> ADR 0045 review: copy ~/scratch/review-adr45/REPORT.md verbatim into notes/reviews/ with the
> provenance check. M-1: restate GC-S6 in hyp_bridge's form (∃ K hK, ∃ R, R.gVal = e.eval S X ∧
> (Elem L … → Elem K R.gVal)); if the iff is ever wanted, a separate lemma with its own sketch and
> cost; shrink row E toward hyp_bridge's size. L-1: the reviewer's P8 guards (routed gi5a
> notElementary) in Appendix B and the path table; X2, X3 in the spec. L-2: reword "unanswered on
> main" (no route has a producer for them; routeExpr5 with empty producers gives the report,
> guarded); T7's wording. Nits: X1 as equivalent (or drop 2 ≤ n); the eSubL guard. Re-run the
> checklist (--strict-listings); then record ADR 0045 as signed off by the lead, merge it
> (docs-only, under the lock), and build, including the automatic curve-data producer and reach
> re-measured through Lean, stopping for trust-base sign-off before the gate.

## Changes in v2 (the review's findings, `notes/reviews/2026-11-21-adr45.md`; the lead's answers)

| item | change |
|---|---|
| M-1 | GC-S6 restated in `hyp_bridge`'s form: `∃ K hK, ∃ R, R.gVal = e.eval S X ∧ (Elem L … → Elem K R.gVal)`. The iff is dropped; if it is ever wanted, it is a separate lemma with its own sketch and cost (it needs an upward transfer `K → L = K(log a)` and the invariance of elementarity under the automorphisms between realizations; review M-1). Row E shrunk toward `hyp_bridge`'s size. |
| L-1 | The review's P8 guards (a routed GI5a `notElementary`, ADR 0032's inconsistency vector, on the Picard curve) appended to Appendix B verbatim; the path table gains the row. X2, X3 in the spec (§8). |
| L-2 | §9 and the Summary reworded: no route on `main` has a producer for the four entries (the records: `hyp_results.json`, `sup_results.json`), and `routeExpr5` with empty producers gives the report (guarded). T7 reworded. |
| nit: X1 | `2 ≤ n` kept as a definitional choice; X1 listed as equivalent (`toXY`'s route `g0` always has `n ≥ 2`; no statement needs it). |
| nit: `eSubL` | The review's `√(1 + log x)` guard (route `sub log`) added with L-1's. |
| nit: rule 9c | The table notes that the answer carries `inpOf p st` (producer-proposed, checked): two producers may give answers with different but equivalent `GInput`s, whose meanings agree. |
| Q1 | Several radicands: a follow-up after R1 (§Scope, Out). |
| Q2 | G5 out of the Lean route (decision 5 stands). |
| Q3 | The automatic curve-data producer is part of R1's build (stage P below), and reach is re-measured through Lean once it exists. |
| Q4 | The stored integrand stays checked producer data (decision 3 stands). |

No other definition or statement changed.

## Summary

- **The entry point.** `routeExpr6` extends ADR 0031's `routeExpr5`, the top of the router.
  - It acts only where `routeExpr5` gives ADR 0008's checked report of kind `rootOverLog` back,
    the allowlist of ADR 0031 amendment R's RF2b, unchanged.
  - There it takes ADR 0014's `toXY e` (signed off): one radicand `a ∈ ℚ(x)`, index `n`.
  - It computes the curve `wⁿ = T` with `w = Q·y`, `T = P·Q^{n−1}`, `a = P/Q` (`curveOf`).
  - It runs ADR 0043's `rischGC5b`, which contains GI5a's `rischGC5`, which contains ADR 0032's
    `rischGC`.
  - An `integral` or `notElementary` is the answer. Everything else gives `routeExpr5`'s answer
    back.
- **Curve recognition is computed, the integrand's form is checked.**
  - The curve comes from `toXY`'s radicand alone (rule 9c).
  - The producer stores GI1's form of the integrand, `g = Σ numᵢ wⁱ / den`. `checkSrcGC` checks it
    against `toXY`'s source, evaluated as a fraction `N/M` over `ℚ(x)[w]`: `(Σ numᵢ wⁱ)·M ≡ den·N`
    modulo `wⁿ − T`, with every inverted value nonzero modulo `wⁿ − T`. This is ADR 0014's
    precedent for Hyp (`HypStored`, checked by `checkSrcH`).
  - The producer also gives **Eisenstein's witness** (`checkDegGC`): a squarefree `π | T` coprime
    to `T/π`, so `T` has a simple root and `wⁿ − T` is irreducible over `C(x)` for every
    algebraically closed `C` (GC-S5). The bridge needs it for `GReal.deg` (ADR 0032 amendment A1).
- **Conservativity (rule 14), proved in the draft:**
  - GC-S1: off the allowlist, the answer is `routeExpr5`'s;
  - GC-S2: where `routeExpr5` has a verdict, the answer is `routeExpr5`'s;
  - GC-S3: no verdict is lost or flipped.
- **The meaning goes through the signed-off statements.**
  - `integral` is `gcReads`, ADR 0014's `hypReads` with ADR 0032's `GReal`: a `D`-stable `K ⊆ L`
    carries a realization whose integrand is `e`'s value, and through every such realization
    ADR 0043's `GResult5b.Holds` holds.
  - `notElementary` is `¬ HasElementaryIntegralAnyConstants L (e.eval S X)`.
  - GC-S6 (the bridge) and GC-S7 (soundness) state this. GC-S7's proof is GI5b-S3 through GC-S6,
    with ADR 0014's `anyConstants_of_tower`.
- **G5 is not wired in (decision 5, Q2).** A `nonTorsion` certificate gives `notElementary` only
  through the consumer theorem C-S1, which is not built. By the reach measurement it would answer no
  corpus entry, since the superelliptic residues are irrational. A G5 `torsion` certificate is a
  GI5a log term (`checkPrin` contains `checkInv`), so it is a producer aid and needs no Lean.
- **Reach, measured through Lean.** `routeExpr6` answers **4 Rubi entries** for which no route on
  `main` has a producer: 1.1.3.2:3077 and 3078, 1.3.2:1598 and 1599. The records are Hyp's and
  Sup's front-end refusals (`hyp_results.json`, `sup_results.json`), and `routeExpr5` with empty
  producers gives the report (guarded). All four are `integral`, as Rubi says. This uses
  certificates from a producer written for these two curves (`~/scratch/adr45/prod/`); stage P
  generalizes it and re-measures reach through Lean.
  - Measured upper bounds of what follows, not measured through Lean: up to 116 one-radicand
    `integral` candidates once GI5b's root-term producer exists (being built by another session; R1 consumes it when ready); up to 7 more with a
    several-radicand translation (Q1).
- **Evidence:**
  - the draft compiles, and draft plus tests run **166 `#guard`s**, all passing (2:43 solo with 154 guards; 5:49 with 162 while the mutation harness ran alongside; 4.4–4.5 GB);
  - mutation (`--strict-listings`): §8;
  - failure sites: §7.
- **Estimate:** **≈ 2,130–3,635 calibrated Lean lines** (raw 2,110–3,420), tests included, plus stage
  P (Python, ≈ 800–1,500): the automatic curve-data and ADR 0032 certificate producer for `wⁿ = T`.

## Context and sources

- **ADR 0014** (signed off; the router R1–R2): `toXY` (F1–F3), K1 `toXY_sound`
  (`Risch/Route/XYSound.lean`), `hypReads`, `restrictDifferential`, and K4's `anyConstants_of_tower`
  (`Risch/Route/BridgeHyp.lean`). GC reuses `toXY` unchanged and follows `hypReads` and K4's shape.
- **ADR 0031 amendment R** (signed off; `routeExpr5`, `Routed5`, `rootOverLog4`, RF2b's allowlist,
  RF6–RF9, `routeExpr5_sound`): the template for GC-S1–GC-S4 and GC-S7, and the layer below.
- **ADR 0032** (GI1–GI4: `rischGC`, `GInput`, `GReal` with `deg`, `checkCurveG`), **ADR 0035**
  (GI5a: `rischGC5`), **ADR 0043** (GI5b: `rischGC5b`, `GResult5b.Holds`, GI5b-S3): the runs and
  their meanings, used as signed off.
- **ADR 0038** (G5): not used in Lean (decision 5).
- **The scoping report** (`~/scratch/scope-gc-answers/REPORT.md`): no unanswered genus `≥ 1` entry
  is on a genuinely general curve; all are hyperelliptic or superelliptic.

## Scope

**In:**
- `routeExpr6` and its meaning, for integrands with one radicand `a ∈ ℚ(x)` (`toXY`'s route `g0`)
  whose source has no other `exp`/`log` (`fracGC` refuses a generator);
- the answers of ADR 0032's, GI5a's and GI5b's runs;
- the producers for the measured entries;
- the statement check at the build.

**Out:**
- several radicands (Q1);
- radicands over `exp`/`log` (`toXY`'s route `sub`);
- G5's `nonTorsion` (decision 5);
- a general producer for root terms (the next task) and for torsion;
- constants beyond `ℚ` (`√3`, `i` in the integrand: the 12 several-radicand hyperelliptic entries
  and 1.2.1.2:1111–1113).

## Decisions proposed

1. **Place in the router: after `routeExpr5`, on RF2b's allowlist only.**
   - `routeExpr6` evaluates `routeExpr5` once. It acts only when `gcTrigger` holds: the answer is
     `routeExpr4`'s `rootOverLog` report, which G0-F did not replace.
   - Every verdict, every `undefined` report, every `unknown` with its cited questions, and every
     other report is kept (GC-S1–GC-S3).
   - On every measured candidate `routeExpr5` answers exactly this report (guarded: 3077, 1598, the
     Fermat integrands).
2. **Curve recognition is `toXY` plus `curveOf`, computed from `e` alone.** No new translation in
   R1; several radicands are Q1.
3. **The stored integrand is checked problem data** (ADR 0014's `HypStored` precedent). Computing
   GI1's form in Lean would invert elements of `ℚ(x)[w]/(wⁿ − T)` (norms); the check needs only
   products and a reduction (`wRed`). A forged stored integrand fails `checkSrcGC` (§12).
4. **Eisenstein's witness** makes `GReal.deg` provable on the bridge's `K` without
   regular-extension theory (ADR 0032's follow-up (a)). Every measured candidate has a simple root
   of `T`: the superelliptic `T` are squarefree, and 1598's `T` has the simple root `0`.
5. **G5 is a producer aid, not a Lean route, in R1.** `nonTorsion` waits for the consumer, which
   the scoping recommends over a number field. A `torsion` certificate becomes a GI5a log term
   (Python).
6. **Producers** (untrusted; Q3):
   - **On `main`:** G1–G3 and ADR 0032's (`scripts/gc/`).
   - **Written for this draft:** `~/scratch/adr45/prod/prod45.py`, curve data for
     `w³ = x⁴(x² + 1)` and `w² = (x² − 1)²·x·(x² + 1)`. The places are hand-specified, as
     `prod32.py`'s are. The Hermite parts were derived by hand and are checked by `verify.py`
     (sympy) and by the run.
   - **Needed for reach beyond hand cases:** an automatic curve-data producer for `wⁿ = T` (places
     from `T`'s factorization), GI5a's `prod35.py` and `pcert.py` moved to `main`, and GI5b's
     root-term producer (being built by another session; R1's build consumes it when ready and does
     not build its own; the lead, 2026-11-21).

## Definitions for sign-off (Appendix A)

| # | names | what | kind |
|---|---|---|---|
| GC-D1 | `WP`, `wGet`, `wAdd`, `wNeg`, `wMul`, `wPow`, `wStep`, `wRed`, `wZero` | `ℚ(x)[w]` and reduction modulo `wⁿ − T` | checker arithmetic |
| GC-D2 | `curveT`, `curveOf` | the curve computed from `toXY`'s radicand | problem data (rule 9c) |
| GC-D3 | `fracGC`, `GCStored`, `inpOf`, `checkDegGC`, `checkSrcGC` | the source as a fraction; the stored part and its two checks | checker |
| GC-D4 | `ProducerGC`, `Routed6`, `gcTrigger`, `gcAnswer`, `routeExpr6` | the run (a provenance body) | run |

`checkSrcGC`'s `2 ≤ n` is a definitional choice: `toXY`'s route `g0` always has `n ≥ 2` (integer
exponents give `toXY = none`), and no statement needs it (review nit; X1 equivalent).
| GC-D5 | `gcReads`, `Routed6.Holds`, `Routed6.verdict` | the meaning and the verdict | meaning |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | status |
|---|---|---|---|
| GC-S1 | `routeExpr6_base_of_not_trigger` | off the allowlist, `routeExpr5`'s answer | **proved** |
| GC-S2 | `routeExpr6_base_of_verdict` | where `routeExpr5` has a verdict, its answer (rule 14) | **proved** |
| GC-S3 | `routeExpr6_verdict_of` | no verdict lost or flipped | **proved** |
| GC-S4 | `routeExpr6_gc` | provenance: the trigger, `toXY e`, the producer's stored part and certificate, both checks, `rischGC5b`, an answer | `sorry` |
| GC-S5 | `irreducible_of_checkDegGC` | `wⁿ − T` irreducible over `C(x)` | `sorry` |
| GC-S6 | `gc_bridge` | under the router's hypotheses: a `D`-stable `K ⊆ L` with a `GReal` `R` whose integrand is `e`'s value, and an elementary integral over `L` is one of `R.gVal` over `K` (v2: `hyp_bridge`'s form) | `sorry` |
| GC-S7 | `routeExpr6_sound` | every answer holds, every producer (the hypotheses of `routeExpr5_sound`) | `sorry` |

**Proof sketches** (*our reading*):
- **GC-S4.** Unfold `routeExpr6` (as RF9).
- **GC-S5.** `π` has a root `α ∈ C`. It is simple, and `U(α) ≠ 0` by the Bézout pairs, so `T` has a
  simple root at `α`. Eisenstein at `(x − α)` in `C[x]` (Mathlib's `IsEisensteinAt.irreducible`)
  and Gauss's lemma to `C(x)`.
- **GC-S6.**
  - K1 (`toXY_sound`) gives `y` with `yⁿ = a(X)`.
  - `K = C⟮X, Q(X)·y⟯` is `D`-stable, with constants `C` (`hC`). Its `GReal` fields: the curve, by
    `curveT`; `gen`, by construction; `deg`, by GC-S5 and `X` transcendental.
  - The integrand: `fracGC`'s value is `N(w)/M(w)` with `M(w) ≠ 0`, because `{1, …, wⁿ⁻¹}` is a
    `C(X)`-basis (`deg`) and every inverted value is nonzero modulo `wⁿ − T`. `checkSrcGC` then
    gives `R.gVal = e`'s value.
  - `L` is an elementary tower over `K`: the routed steps' values, `log a` among them, as K4; then
    `anyConstants_of_tower` gives `Elem L v → Elem K R.gVal` (downward only, as `hyp_bridge`).
- **GC-S7.** By cases: `base` is `routeExpr5_sound`. `gc` uses GC-S4, GC-S6 and GI5b-S3
  (`rischGC5b_sound`) for `integral`; for `notElementary`, GI5b-S3's meaning in `K` and
  `anyConstants_of_tower`.

## Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| GC-S2 | the verdict of `routeExpr5` | `eRat` keeps `base verdict true` under a producer that answers for every problem (guarded) |
| GC-S5 | `checkDegGC` | `T` with no simple root: 3973's `(1 + x)²(1 − x + x²)²` under `n = 3` (a several-radicand entry, out of R1). Forged witnesses (multiplicity `4`, `π = 1`, `U` off, a non-squarefree `π`, `x − 1` double in 1598) are refused (guarded) |
| GC-S6 | `checkSrcGC` | the right certificate for the wrong integrand (`stYd` on `eF1`), a wrong numerator, a wrong denominator, a short list, `den = 0`: refused, and the route gives the report back (guarded) |
| GC-S7 | (none: every producer) | the forgeries of §12, each refused at its check |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | kind |
|---|---|
| `e` | problem |
| `toXY e`, `curveOf`, `curveT`, the fraction `fracGC` | computed from `e` |
| `GCStored.num`, `.den` (GI1's form of the integrand) | problem data from the producer, **checked against the computed source** (`checkSrcGC`; ADR 0014's `HypStored` precedent) |
| `GCStored.pi`, `.U`, `.s`, `.t`, `.u`, `.v` | witnesses (`checkDegGC`) |
| `GCert5b` | witnesses, checked by ADR 0032's, GI5a's and GI5b's checks |
| `pr`, `pr2`, `prF` | the existing router's producers, unchanged |

The answer carries `inpOf p st`, which the producer proposes and the checks verify. Two producers
may give answers with different but equivalent `GInput`s; their meanings agree, both being about
`e.eval S X`, and no cited data depend on them (`gcAnswer` keeps only `integral` and
`notElementary`; review nit).

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p`, zero derivation | excluded by the router's hypotheses (`CharZero C`, `X′ = 1`) | (hypothesis) |
| no producer | `routeExpr5`'s answer | `prG0` (guarded) |
| `den = 0`, a short `num` | refused by `checkSrcGC` | **guarded** |
| `π = 1` (degree 0) | refused by `checkDegGC` | **guarded** |
| `T` without a simple root | refused (no Bézout pair `u, v`) | **guarded** (multiplicity 4; `x − 1` double) |
| an inverse of a value `≡ 0` modulo `wⁿ − T` | `fracGC` refuses, so `checkSrcGC` is false | **guarded** (`y³ − a` on 3077's curve; its honest twin `y³⁻¹` passes) |
| GI5b's refusal (no log part) | `routeExpr5`'s answer | **F6** (guarded) |
| an expression with a verdict from `routeExpr5` | kept | **`eRat`** (guarded) |

### 3. Honest-input controls

Every check passes on its honest twin (guarded): `checkSrcGC` and `checkDegGC` for 3077, 3078,
1598, 1599, F1 and Q4. Every routed answer that should exist exists: 4 corpus `integral`s, F1
(GI5a), `RTyd` (GI5b) and Q4 `notElementary` (GI5b).

### 4. No unstated signatures

GC-S1–GC-S7 are stated in Appendix A.

### 5. Path coverage

| branch of `routeExpr6` | test |
|---|---|
| no trigger | `eRat` (`base verdict true`) |
| trigger, no producer answer | `prG0` on `e3077` |
| trigger, checks fail | the forged stored part, the forged witness, `stYd` on `eF1` |
| trigger, checks pass, the run refuses | F6 |
| `integral` (ADR 0032 through GI5a) | 3077, 3078, 1598, 1599 |
| `integral` (GI5a's log term) | F1 |
| `integral` (GI5b's root term) | `RTyd` |
| `notElementary` (GI5b) | Q4 |
| `notElementary` (GI5a's pass-through: ADR 0032's inconsistency) | **P8** on the Picard curve (v2, review L-1) |
| trigger, `toXY e = none` | **`e1434`** (two radicands, 1.1.1.3:1434's shape) |

**End-to-end:** 1.1.3.2:3077 flows through every stage, measured on the corpus: `routeExpr5`'s
`rootOverLog` report, then `toXY`, `curveOf` (= the producer's `C_rb1`), both checks, `rischGC5b`,
GI5a's pass-through, and ADR 0032's `integral` (Hermite part `−(3/8)·(x² + 1)·w/x⁴`, Rubi's
`−3(1 + x⁻²)^{4/3}/8`).

### 6. Stand-ins

None: the corpus certificates are witnesses checked by the runs.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a forged stored integrand (an answer about another integrand) | `checkSrcGC`, `gc_bridge` |
| a curve not computed from `e` | `curveOf`, `curveT`, `routeExpr6_gc` |
| an inverse of a zero value read as a value | `fracGC`, `wZero`, `gc_bridge` |
| `GReal.deg` unavailable on the bridge's field | `irreducible_of_checkDegGC`, `checkDegGC` |
| a verdict of `routeExpr5` changed (rule 14) | `routeExpr6_base_of_verdict`, `routeExpr6_verdict_of` |
| an `undefined` report or an `unknown` replaced | `gcTrigger`, `routeExpr6_base_of_not_trigger` |
| a refusal of the runs returned as an answer | `gcAnswer`, `routeExpr6_gc` |
| a false `integral` or `notElementary` | `routeExpr6_sound` |
| an `integral` meaning about a field other than the router's | `gcReads`, `gc_bridge` |
| a vacuous `integral` meaning (no realization) | `gcReads`, `gc_bridge` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr45/mutants.json` (= `notes/decisions/0045-mutants.json`): 23 executable mutants
on GC-D1–GC-D5 (v1's 20 plus the review's X1–X3), each a fresh copy of the draft, with the proved
helpers (`verdict_of_gcTrigger`, GC-S1–GC-S3) `sorry`'d. Command (in `~/scratch/wt-adr45`,
`nice -n 19`, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr45/mutants.json --root ~/scratch/wt-adr45 --strict-listings`.

**Run 1** (v1, 154 guards): exit 1, **5 unexplained survivors**, each fixed in the tests (§12):
- **M4** (`kind = g0` dropped; soundness-relevant): a radicand over `eˣ` would be read as a
  polynomial in `x` whenever the source is `y` alone. Guarded by `√(1 + eˣ)`.
- **M6** (no zero check before an inverse): guarded by `y³ − a` on 3077's curve, with its honest
  twin.
- **M11** (squarefreeness dropped): guarded by `π = (x² − 1)²` on 1598.
- **M14** (`π·U = T` dropped): guarded by `π = x + 5`.
- **M20**: ill-typed, so no run can take it; listed as equivalent.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (202.0 s)
M1 checkSrcGC drops the comparison: 5 #guard failures, 0 other errors -> caught
M2 checkSrcGC drops the length check: 1 #guard failures, 0 other errors -> caught
M3 checkSrcGC drops den != 0: 1 #guard failures, 0 other errors -> caught
M4 checkSrcGC drops kind = g0: 0 #guard failures, 0 other errors -> SURVIVES
M5 fracGC reads y as w (forgets Q): 9 #guard failures, 0 other errors -> caught
M6 fracGC inverts without the zero check: 0 #guard failures, 0 other errors -> SURVIVES
M7 fracGC add drops a cross term: 2 #guard failures, 0 other errors -> caught
M8 wStep adds T one place too high: 6 #guard failures, 0 other errors -> caught
M9 curveT uses den^n: 11 #guard failures, 0 other errors -> caught
M10 curveOf with +T: 13 #guard failures, 0 other errors -> caught
M11 checkDegGC drops the squarefree Bezout pair: 0 #guard failures, 0 other errors -> SURVIVES
M12 checkDegGC drops the coprime Bezout pair: 1 #guard failures, 0 other errors -> caught
M13 checkDegGC drops deg pi >= 1: 1 #guard failures, 0 other errors -> caught
M14 checkDegGC drops pi*U = T: 0 #guard failures, 0 other errors -> SURVIVES
M15 the run skips checkSrcGC: 1 #guard failures, 0 other errors -> caught
M16 the run skips checkDegGC: 1 #guard failures, 0 other errors -> caught
M17 gcAnswer keeps refusals: 2 #guard failures, 0 other errors -> caught
M18 gcTrigger on every base answer: 2 #guard failures, 0 other errors -> caught
M19 verdict of a routed notElementary is true: 1 #guard failures, 0 other errors -> caught
M20 the run uses the base certificate's input (ignores the stored integrand): 0 #guard failures, 19 other errors -> SURVIVES
summary: 15 caught, 0 equivalent, 0 required by a statement, 5 unexplained survivors ['M4', 'M6', 'M11', 'M14', 'M20'], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 1
```

**Run 2** (v1, 162 guards): 19 caught, 1 equivalent, exit 0.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (349.0 s)
M1 checkSrcGC drops the comparison: 5 #guard failures, 0 other errors -> caught
M2 checkSrcGC drops the length check: 1 #guard failures, 0 other errors -> caught
M3 checkSrcGC drops den != 0: 1 #guard failures, 0 other errors -> caught
M4 checkSrcGC drops kind = g0: 1 #guard failures, 0 other errors -> caught
M5 fracGC reads y as w (forgets Q): 10 #guard failures, 0 other errors -> caught
M6 fracGC inverts without the zero check: 1 #guard failures, 0 other errors -> caught
M7 fracGC add drops a cross term: 3 #guard failures, 0 other errors -> caught
M8 wStep adds T one place too high: 7 #guard failures, 0 other errors -> caught
M9 curveT uses den^n: 11 #guard failures, 0 other errors -> caught
M10 curveOf with +T: 13 #guard failures, 0 other errors -> caught
M11 checkDegGC drops the squarefree Bezout pair: 1 #guard failures, 0 other errors -> caught
M12 checkDegGC drops the coprime Bezout pair: 1 #guard failures, 0 other errors -> caught
M13 checkDegGC drops deg pi >= 1: 1 #guard failures, 0 other errors -> caught
M14 checkDegGC drops pi*U = T: 1 #guard failures, 0 other errors -> caught
M15 the run skips checkSrcGC: 1 #guard failures, 0 other errors -> caught
M16 the run skips checkDegGC: 1 #guard failures, 0 other errors -> caught
M17 gcAnswer keeps refusals: 2 #guard failures, 0 other errors -> caught
M18 gcTrigger on every base answer: 2 #guard failures, 0 other errors -> caught
M19 verdict of a routed notElementary is true: 1 #guard failures, 0 other errors -> caught
M20 the run uses the base certificate's input (ignores the stored integrand): 0 #guard failures, 20 other errors -> survives (equivalent: ill-typed, so no run can take it: Routed6.gc's result has type GResult5b (inpOf p st), so the run's input is pinned to inpOf p st by the answer's type (run 1: 0 guard failures, 19 type errors))
summary: 19 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

**Run 3** (v2, 166 guards, X1–X3 added), the printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (300.9 s)
M1 checkSrcGC drops the comparison: 5 #guard failures, 0 other errors -> caught
M2 checkSrcGC drops the length check: 1 #guard failures, 0 other errors -> caught
M3 checkSrcGC drops den != 0: 1 #guard failures, 0 other errors -> caught
M4 checkSrcGC drops kind = g0: 2 #guard failures, 0 other errors -> caught
M5 fracGC reads y as w (forgets Q): 10 #guard failures, 0 other errors -> caught
M6 fracGC inverts without the zero check: 1 #guard failures, 0 other errors -> caught
M7 fracGC add drops a cross term: 3 #guard failures, 0 other errors -> caught
M8 wStep adds T one place too high: 10 #guard failures, 0 other errors -> caught
M9 curveT uses den^n: 11 #guard failures, 0 other errors -> caught
M10 curveOf with +T: 16 #guard failures, 0 other errors -> caught
M11 checkDegGC drops the squarefree Bezout pair: 1 #guard failures, 0 other errors -> caught
M12 checkDegGC drops the coprime Bezout pair: 1 #guard failures, 0 other errors -> caught
M13 checkDegGC drops deg pi >= 1: 1 #guard failures, 0 other errors -> caught
M14 checkDegGC drops pi*U = T: 1 #guard failures, 0 other errors -> caught
M15 the run skips checkSrcGC: 1 #guard failures, 0 other errors -> caught
M16 the run skips checkDegGC: 1 #guard failures, 0 other errors -> caught
M17 gcAnswer keeps refusals: 2 #guard failures, 0 other errors -> caught
M18 gcTrigger on every base answer: 2 #guard failures, 0 other errors -> caught
M19 verdict of a routed notElementary is true: 2 #guard failures, 0 other errors -> caught
M20 the run uses the base certificate's input (ignores the stored integrand): 0 #guard failures, 22 other errors -> survives (equivalent: ill-typed, so no run can take it: Routed6.gc's result has type GResult5b (inpOf p st), so the run's input is pinned to inpOf p st by the answer's type (run 1: 0 guard failures, 19 type errors))
X1 checkSrcGC drops 2 <= n: 0 #guard failures, 0 other errors -> survives (equivalent: toXY's route g0 always has n ≥ 2: integer exponents give toXY = none (the review's ProbeN1.lean), and no statement needs the conjunct (for n = 1 the runs are still sound); kept as a definitional choice)
X2 verdict of a routed GI5a notElementary is none: 1 #guard failures, 0 other errors -> caught
X3 gcAnswer drops GI5a's notElementary: 2 #guard failures, 0 other errors -> caught
summary: 21 caught, 2 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

**Listed as equivalent:**
- **M20:** ill-typed. `Routed6.gc`'s result has type `GResult5b (inpOf p st)`, so the answer's type
  pins the run's input.
- **X1:** `toXY`'s route `g0` always has `n ≥ 2` (integer exponents give `toXY = none`), and no
  statement needs the conjunct; it is a definitional choice (review nit).

Nothing is listed as required by a statement. No stale or orphan listing.

### 9. Corpus reach (through Lean)

| set | entries | `routeExpr6` | measured how |
|---|---|---|---|
| one radicand, residue-free, on ℚ-curves, no producer on `main` (Hyp's and Sup's front ends refuse them: `hyp_results.json`, `sup_results.json`) | 4 (1.1.3.2:3077, 3078; 1.3.2:1598, 1599) | **4 `integral`**, each Rubi's kind | guards in Appendix B, with `prod45.py`'s certificates; `routeExpr5` with empty producers gives the report (guarded) |
| one radicand, irrational residues, Rubi-elementary | ≤ 116 | refused until root terms are produced (GI5b without root terms: F6's behaviour) | the triage only; the next task measures them |
| several radicands, residue-free | ≤ 7 | out (`toXY` refuses) | the triage only (Q1) |
| Rubi-special with residues | ≤ 166 | refused (no consumer) | the triage only |

No entry answered on `main` is touched: each has a verdict from the routes below or is outside the
router, so GC-S2 keeps it. Even if a lower route later gained a producer for one of the four entries,
GC-S2 keeps its verdict, so no flip is possible (review L-2).

**Stage P re-measures this table through Lean** (the lead's answer 3): every one-radicand entry on a
ℚ-curve, its certificate from P's producer, through `routeExpr6`.

### 10. Non-vacuity

`gcReads` contains its existence clause, and GC-S6 states it. Non-vacuity of the runs themselves:
ADR 0032's `exists_gReal`.

### 11. Routing conservativity

GC-S1–GC-S3 are proved in the draft and guarded (`eRat`). The routes below `routeExpr5` are
unchanged.

### 12. Negative controls are non-vacuous

Every forgery is beside an honest twin that passes:
- the stored numerator `2w` beside `w`;
- 3078's stored part on 3077's problem, and the converse (both pass on their own problems);
- `den` `x⁴` beside `x⁵`;
- the Eisenstein forgeries beside `π = x² + 1`, and `x − 1` beside `π = x` on 1598;
- a certificate for another integrand (`CE3078b` on 3077), refused by the run;
- **adversarial (rule 9b):** `stYd` with GI5b's honest certificate `CEyd` on `eF1`. Every other
  field is honest; only the source check stands between it and an answer about another integrand.
- **`√(1 + log x)`** (route `sub log`, v2, review nit): as `√(1 + eˣ)`, refused only by `kind = g0`.
- **adversarial (rule 9b), from the first mutation run's survivors:**
  - `π = (x² − 1)²` on 1598: `π·U = T` and the coprime Bézout pair hold (guarded); only
    squarefreeness refuses it (M11);
  - `π = x + 5`, `U = 1`: both Bézout pairs hold; only `π·U = T` refuses it (M14);
  - `√(1 + eˣ)` (route `sub`): its Eisenstein witness passes and its source is `y` alone; only
    `kind = g0` stops the curve being misread as `w² = 1 + x` (M4).

### 13. `ImplSound` and `ImplDecides` (ADR 0034 §7.12)

As GI5a and GI5b: `notElementary` is a checked negative, and no completeness is claimed.

### 14. Statement check in CI

At the build: `Test/Adr45Statements.lean`, `scripts/test_adr45_statements.py`, `fullsuite.sh` and
`ci.yml` lines, and lemma-map row RISCH-0045-1. These are trust base, proposed with the build.

## Estimate (the refined calibration)

| # | piece | kind | raw | calibrated |
|---|---|---|---|---|
| A | definitions GC-D1–D5 (Appendix A's ≈ 230 lines) | new 0.85 | 250–350 | 210–300 |
| B | GC-S4 provenance | port 0.45 | 60–120 | 30–55 |
| C | GC-S5 Eisenstein | new 0.85 | 150–300 | 130–255 |
| D | the evaluation lemmas: `wRed` keeps values; `fracGC`'s value; nonzero modulo `wⁿ − T` ⇒ nonzero | **bridge 2×** | 300–550 | 600–1,100 |
| E | GC-S6 in `hyp_bridge`'s form (v2): `K`, the `GReal` fields, the integrand, the downward transfer (`Risch/Route/BridgeHyp.lean` is 304 lines, generalized to `n` and `deg`) | **bridge 2×** | 200–400 | 400–800 |
| F | GC-S7 assembly | port 0.45 | 200–350 | 90–160 |
| G | tests (Appendix B's new ≈ 270 lines and the corpus data) | new 0.85 | 600–900 | 510–765 |
| H | statement check, script, lemma map | port 0.45 | 350–450 | 160–200 |
| | **total** | | **2,110–3,420** | **≈ 2,130–3,635** |

**Stage P (Python, not in the Lean total; the lead's answer 3):** an automatic producer for
`wⁿ = T`. It computes the places from `T`'s factorization (ramification `n/gcd(n, k)` over a factor
of multiplicity `k`, the unramified fibres from `wⁿ − T(α)` over the residue field, and `∞`), G1's
basis (`maxcert.py`), the support, Eisenstein's witness, and ADR 0032's certificate (Hermite
reduction on G1's basis, the `L(D∞)` data), emitted as Lean data with self-tests and negative
controls. ≈ 800–1,500 lines. Then reach is re-measured through Lean (§9).

## Stop triggers (the build)

- **T1:** any signed-off definition or statement (ADR 0014's `toXY` and K1, ADR 0031's `routeExpr5`,
  GI, GI5, GI5b) needs a change.
- **T2:** rows D + E exceed 1,150 raw lines.
- **T3:** GC-S5 needs more than Eisenstein and Gauss (Newton polygons), or a measured candidate has
  no simple root of `T`.
- **T4:** GC-S6's `deg` or constants need more than GC-S5 and the router's hypotheses.
- **T5:** the total exceeds 1.5 × 3,635 ≈ 5,450.
- **T6:** a test file exceeds the 6,144 MB cap, or its solo time exceeds 225 s. Under the lead's
  sizing rule (2026-11-20, `run_tests.py`'s BUDGET comments), a parallel-phase budget is about 4× the
  solo time. Appendix B's file is ≈ 2:43 solo as draft plus tests (mostly ADR 0043's data, which
  `Test/Adr43Checks.lean` runs in ≈ 156 s, with 630 s on branch `gate-shorten`), so the build's
  `Test/Adr45Checks.lean` needs a BUDGET entry of about 4× its measured solo time. That is a
  trust-base change, proposed with the build.
- **T7:** a verdict of `routeExpr5` changes. GC-S2 forbids it by proof. On the corpus, the
  `routecheck` families (which do not contain R1's entries) run unchanged in CI, and stage P's
  measurement checks every measured entry's `routeExpr5` answer is the report.
- **T8 (stage P):** the producer cannot certify a measured curve's places with ADR 0029's checks
  (e.g. a place type the checkers do not cover), or exceeds 1,500 Python lines.

## Open questions

None open: Q1–Q4 are answered by the lead (§Changes in v2).

## Commands run (v2, 2026-11-21)

All in `~/scratch/wt-adr45` (branch `adr45-gc-route`), `nice -n 19`, no lock:

| command | result |
|---|---|
| `~/scratch/adr45/prov/prov45.py` on the reviewer's transcript, then the two in-place heredocs applied; `md5sum` | see the review note: the replay and REPORT.md are both `028a729ac903e94719cffcf0fe56ea8a` |
| `awk` extraction of the note's copy, `diff` with `~/scratch/review-adr45/REPORT.md` | empty (identical) |
| `lake env lean ~/scratch/adr45/Draft.lean` | exit 0; 4 `sorry` warnings (GC-S4–GC-S7); GC-S1–GC-S3 proved |
| `cat Draft.lean Tests.lean > All.lean; /usr/bin/time -v lake env lean ~/scratch/adr45/All.lean` | no error: **166 `#guard`s pass**; 5:17 wall on a loaded host (v1's solo run: 2:43), max RSS 4,644,424 kB |
| `~/scratch/adr45/prod/`: `prod45.py`, `Pass1.lean`, `prod45.py --linv`, `verify.py`, `Check.lean` (v1) | all pass (25 guards); `Flip.lean` fails on exactly its two flipped guards |
| `python3 scripts/check_failure_sites.py notes/decisions/0045-gc-route.md --section "7. Failure-site table" --draft ~/scratch/adr45/Draft.lean` | passed, 10 rows, exit 0 (output below) |
| `python3 scripts/mutate_common.py ~/scratch/adr45/mutants.json --root ~/scratch/wt-adr45 --strict-listings` | run 3 (v2): **21 caught, 2 equivalent (M20, X1), 0 unexplained survivors, exit 0** (§8) |

`check_failure_sites.py` output:

```
ok   row a forged stored integrand (an answer about another integrand): checkSrcGC, gc_bridge
ok   row a curve not computed from `e`: curveOf, curveT, routeExpr6_gc
ok   row an inverse of a zero value read as a value: fracGC, wZero, gc_bridge
ok   row `GReal.deg` unavailable on the bridge's field: irreducible_of_checkDegGC, checkDegGC
ok   row a verdict of `routeExpr5` changed (rule 14): routeExpr6_base_of_verdict, routeExpr6_verdict_of
ok   row an `undefined` report or an `unknown` replaced: gcTrigger, routeExpr6_base_of_not_trigger
ok   row a refusal of the runs returned as an answer: gcAnswer, routeExpr6_gc
ok   row a false `integral` or `notElementary`: routeExpr6_sound
ok   row an `integral` meaning about a field other than the router's: gcReads, gc_bridge
ok   row a vacuous `integral` meaning (no realization): gcReads, gc_bridge
failure-site check passed (10 rows, draft /home/claude/scratch/adr45/Draft.lean)
```

## Appendix A: the Lean draft (`~/scratch/adr45/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0045 draft: routing to the general-curve runs (R1)

Draft v2 (2026-11-21), signed off by the lead.

`routeExpr6` extends ADR 0031's `routeExpr5`. Only where `routeExpr5` gives ADR 0008's checked
report of kind `rootOverLog` back (the allowlist of ADR 0031 amendment R's RF2b, unchanged), it
takes ADR 0014's `toXY e` (one radicand `a ∈ ℚ(x)`, index `n`), the curve `wⁿ = T` computed from
`a = P/Q` (`w = Q·y`, `T = P·Q^{n−1}`), and a producer's stored integrand and certificate. It checks
the stored integrand against `toXY`'s source (`checkSrcGC`) and a simple root of `T` (`checkDegGC`,
Eisenstein's witness), then runs ADR 0043's `rischGC5b` (which runs GI5a's `rischGC5`, which runs
ADR 0032's `rischGC`). An `integral` or `notElementary` is the answer; every other result gives
`routeExpr5`'s answer back.

* **GC-D1.** `ℚ(x)[w]` arithmetic and reduction modulo `wⁿ − T`: `WP`, `wAdd`, `wNeg`, `wMul`,
  `wPow`, `wRed`, `wZero`.
* **GC-D2.** The curve computed from `toXY`'s problem: `curveT`, `curveOf`.
* **GC-D3.** The source as a fraction over `ℚ(x)[w]` (`fracGC`); the stored part (`GCStored`), its
  checks (`checkSrcGC`, `checkDegGC`) and the input (`inpOf`).
* **GC-D4.** The producer, the routed answer `Routed6`, the trigger, `gcAnswer`, the run
  `routeExpr6` (a provenance body).
* **GC-D5.** The meaning (`gcReads`, `Routed6.Holds`) and the verdict.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCRoute

open Risch Risch.Build Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route Risch.GC Risch.GCInt

/-! ## GC-D1: polynomials in `w` over `ℚ(x)` -/

/-- Polynomials in `w` with coefficients in `ℚ(x)` (index `i` is the coefficient of `wⁱ`). -/
abbrev WP := List (Lvl 0)

def wGet (a : WP) (i : ℕ) : Lvl 0 := a.getD i 0

def wAdd (a b : WP) : WP := (List.range (max a.length b.length)).map fun i => wGet a i + wGet b i

def wNeg (a : WP) : WP := a.map (- ·)

def wMul (a b : WP) : WP :=
  (List.range (a.length + b.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => wGet a i * wGet b (k - i)).sum

def wPow (a : WP) : ℕ → WP
  | 0 => [1]
  | k + 1 => wMul (wPow a k) a

/-- One step of the reduction: `c·wᵏ ↦ c·T·w^{k−n}` (`k ≥ n`). -/
def wStep (n : ℕ) (T : Lvl 0) (b : WP) (k : ℕ) : WP :=
  let c := wGet b k
  (List.range (max b.length (k + 1))).map fun i =>
    if i = k then 0 else if i = k - n then wGet b i + c * T else wGet b i

/-- **GC-D1.** Reduction modulo `wⁿ − T` to exactly `n` coefficients (from the top; `[]` for
`n = 0`). -/
def wRed (n : ℕ) (T : Lvl 0) (a : WP) : WP :=
  if n = 0 then [] else
  let a' := ((List.range a.length).reverse.filter (n ≤ ·)).foldl (wStep n T) a
  (List.range n).map (wGet a')

/-- **GC-D1.** `a ≡ 0` modulo `wⁿ − T`. -/
def wZero (n : ℕ) (T : Lvl 0) (a : WP) : Bool := (wRed n T a).all (· == 0)

/-! ## GC-D2: the curve computed from the problem -/

/-- **GC-D2.** `T = P·Q^{n−1}` for `a = P/Q` (reduced): `w = Q·y` gives `wⁿ = Qⁿ·a = T`. -/
def curveT (p : XYProblem) : PQ := p.a.1.num * p.a.1.den ^ (p.n - 1)

/-- **GC-D2.** The curve `wⁿ − T = 0` in ADR 0029's form (`low = [−T, 0, …, 0]`). -/
def curveOf (p : XYProblem) : Curve := ⟨p.n, (-curveT p) :: List.replicate (p.n - 1) 0⟩

/-! ## GC-D3: the source, the stored part and its checks -/

/-- **GC-D3.** `toXY`'s source as a fraction `N/M` over `ℚ(x)[w]`, reading `y` as `w/Q`. `none` on
a generator (`e` not algebraic) or on an inverse of an element `≡ 0` modulo `wⁿ − T`. -/
def fracGC (n : ℕ) (T Q : Lvl 0) : XYExpr → Option (WP × WP)
  | .x => some ([Lvl.x 0], [1])
  | .y => some ([0, 1], [Q])
  | .gen _ => none
  | .rat q => some ([(q : Lvl 0)], [1])
  | .add a b => do
    let (na, ma) ← fracGC n T Q a
    let (nb, mb) ← fracGC n T Q b
    pure (wAdd (wMul na mb) (wMul nb ma), wMul ma mb)
  | .neg a => do
    let (na, ma) ← fracGC n T Q a
    pure (wNeg na, ma)
  | .mul a b => do
    let (na, ma) ← fracGC n T Q a
    let (nb, mb) ← fracGC n T Q b
    pure (wMul na nb, wMul ma mb)
  | .inv a => do
    let (na, ma) ← fracGC n T Q a
    if wZero n T na then none else pure (ma, na)
  | .pow a k => do
    let (na, ma) ← fracGC n T Q a
    pure (wPow na k, wPow ma k)

/-- **GC-D3. The stored part** (from the producer): the integrand in GI1's form
`g = Σ numᵢ wⁱ / den`, and Eisenstein's witness for `wⁿ − T`: `T = π·U` with `π` squarefree
(`s·π + t·π′ = 1`) and coprime to `U` (`u·π + v·U = 1`), so every root of `π` is a simple root of
`T`. Witnesses and problem data checked against the computed source (as ADR 0014's `HypStored`). -/
structure GCStored where
  num : List PQ
  den : PQ
  pi : PQ
  U : PQ
  s : PQ
  t : PQ
  u : PQ
  v : PQ
deriving Inhabited

/-- **GC-D3.** The input of the general-curve runs. -/
def inpOf (p : XYProblem) (st : GCStored) : GInput := ⟨curveOf p, st.num, st.den⟩

/-- **GC-D3.** Eisenstein's witness: a squarefree `π` of degree `≥ 1` with `T = π·U` and
`gcd(π, U) = 1`. -/
def checkDegGC (p : XYProblem) (st : GCStored) : Bool :=
  decide (1 ≤ st.pi.natDegree) && st.pi * st.U == curveT p &&
  st.s * st.pi + st.t * CPolynomial.derivative st.pi == 1 &&
  st.u * st.pi + st.v * st.U == 1

/-- **GC-D3. The source check:** the route is `g0` (`a ∈ ℚ(x)`), `n ≥ 2`, the stored shape, and
`(Σ numᵢ wⁱ)·M ≡ den·N` modulo `wⁿ − T` for `toXY`'s source `N/M`. -/
def checkSrcGC (p : XYProblem) (st : GCStored) : Bool :=
  let T := Frac.ofP (curveT p)
  let Q := Frac.ofP p.a.1.den
  decide (p.kind = .g0) && decide (2 ≤ p.n) && st.den != 0 && st.num.length == p.n &&
  match fracGC p.n T Q p.src.f with
  | some (N, M) =>
    wZero p.n T (wAdd (wMul (st.num.map Frac.ofP) M) (wNeg (wMul [Frac.ofP st.den] N)))
  | none => false

/-! ## GC-D4: the run -/

/-- **GC-D4.** The producer (untrusted): for a problem, a stored part and ADR 0043's certificate. -/
abbrev ProducerGC := XYProblem → Option (GCStored × GCert5b)

/-- **GC-D4.** The answer: `routeExpr5`'s (`base`), or the general-curve runs' on the problem
`toXY` computed from `e` (`hp`). -/
inductive Routed6 (e : Expr) where
  | base (r : Routed5 e)
  | gc (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (r : GResult5b (inpOf p st))

/-- **GC-D4. The trigger, an allowlist:** `routeExpr5`'s answer is `routeExpr4`'s `rootOverLog`
report (ADR 0031's RF2b; so G0-F did not answer). Every other answer is kept. -/
def gcTrigger {e : Expr} : Routed5 e → Bool
  | .base r4 => rootOverLog4 r4
  | _ => false

/-- **GC-D4.** The answers the route keeps: an `integral` or `notElementary`, GI5b's or GI5a's. -/
def gcAnswer {inp : GInput} : GResult5b inp → Bool
  | .integral .. | .notElementary .. => true
  | .gi5a (.integral ..) | .gi5a (.notElementary ..) => true
  | _ => false

/-- **GC-D4. The run** (a provenance body, rule 9c). `routeExpr5` first; only on the trigger,
`toXY e`, the producer's stored part and certificate, both checks, and `rischGC5b`; anything else
gives `routeExpr5`'s answer back. -/
def routeExpr6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) : Routed6 e :=
  let r5 := routeExpr5 pr pr2 prF e
  if gcTrigger r5 then
    match hp : toXY e with
    | none => .base r5
    | some p =>
      match prG p with
      | none => .base r5
      | some (st, c) =>
        if checkSrcGC p st && checkDegGC p st then
          let r := rischGC5b (fun _ => c) (inpOf p st)
          if gcAnswer r then .gc p hp st r else .base r5
        else .base r5
  else .base r5

/-! ## GC-D5: the meaning and the verdict -/

section Meaning

variable {L : Type u} [Field L] [Differential L]

/-- **GC-D5.** An `integral` answer: there is a `D`-stable `K ⊆ L` with a realization of the input
(ADR 0032's `GReal`) whose integrand is `v`, and through every such realization the run's meaning
holds (as ADR 0014's `hypReads`). -/
def gcReads (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L]
    (inp : GInput) (r : GResult5b inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : GReal inp C K, ((R.gVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : GReal inp C K, ((R.gVal : K) : L) = v → r.Holds R

/-- **GC-D5. What an answer means** in `S` at `X`, about `e.eval S X`: `routeExpr5`'s on `base`;
on `gc`, `integral` is `gcReads`, `notElementary` says no elementary integral (new constants
allowed). -/
def Routed6.Holds {e : Expr} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
    [CharZero L] (S : ExpLog L) (X : L) : Routed6 e → Prop
  | .base r => r.Holds C S X
  | .gc p _ st r =>
    match r with
    | .integral .. | .gi5a (.integral ..) => gcReads C (inpOf p st) r (e.eval S X)
    | .notElementary .. | .gi5a (.notElementary ..) =>
        ¬ HasElementaryIntegralAnyConstants L (e.eval S X)
    | _ => True

end Meaning

/-- **GC-D5. The verdict.** -/
def Routed6.verdict {e : Expr} : Routed6 e → Option Bool
  | .base r => r.verdict
  | .gc _ _ _ r =>
    match r with
    | .integral .. | .gi5a (.integral ..) => some true
    | .notElementary .. | .gi5a (.notElementary ..) => some false
    | _ => none

/-! ## Statements (GC-S1–GC-S7) -/

/-- The trigger's answers have no verdict. -/
lemma verdict_of_gcTrigger {e : Expr} (r : Routed5 e) (h : gcTrigger r = true) :
    r.verdict = none := by
  match r, h with
  | .base r4, h => exact verdict_of_rootOverLog4 r4 h

/-- **GC-S1 (the allowlist).** Unless `routeExpr5`'s answer is the `rootOverLog` report, the
extended run is `routeExpr5`'s answer. -/
theorem routeExpr6_base_of_not_trigger (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) (h : gcTrigger (routeExpr5 pr pr2 prF e) = false) :
    routeExpr6 pr pr2 prF prG e = .base (routeExpr5 pr pr2 prF e) := by
  unfold routeExpr6; dsimp only; rw [h]; rfl

/-- **GC-S2 (conservativity, rule 14).** Where `routeExpr5` has a verdict, the extended run is its
answer. -/
theorem routeExpr6_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) {b : Bool} (h : (routeExpr5 pr pr2 prF e).verdict = some b) :
    routeExpr6 pr pr2 prF prG e = .base (routeExpr5 pr pr2 prF e) := by
  apply routeExpr6_base_of_not_trigger
  cases hr : gcTrigger (routeExpr5 pr pr2 prF e)
  · rfl
  · rw [verdict_of_gcTrigger _ hr] at h; cases h

/-- **GC-S3 (no answer lost, no flip; same producers).** -/
theorem routeExpr6_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) (b : Bool) (h : (routeExpr5 pr pr2 prF e).verdict = some b) :
    (routeExpr6 pr pr2 prF prG e).verdict = some b := by
  rw [routeExpr6_base_of_verdict pr pr2 prF prG e h]; exact h

/-- **GC-S4 (provenance, rule 9c).** A `gc` answer comes after the trigger (so `routeExpr5` had
no verdict); its problem is `toXY e`; its stored part and certificate are the producer's, and both
checks passed; its result is `rischGC5b` on them, and an `integral` or `notElementary`. -/
theorem routeExpr6_gc (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (r : GResult5b (inpOf p st))
    (h : routeExpr6 pr pr2 prF prG e = .gc p hp st r) :
    gcTrigger (routeExpr5 pr pr2 prF e) = true ∧ (routeExpr5 pr pr2 prF e).verdict = none ∧
      ∃ c, prG p = some (st, c) ∧ checkSrcGC p st = true ∧ checkDegGC p st = true ∧
        r = rischGC5b (fun _ => c) (inpOf p st) ∧ gcAnswer r = true := by
  sorry

/-- **GC-S5 (Eisenstein).** With `checkDegGC`, `wⁿ − T` is irreducible over `C(x)` for every
algebraically closed `C` of characteristic `0` (a simple root of `T`). -/
theorem irreducible_of_checkDegGC (p : XYProblem) (st : GCStored) (h : checkDegGC p st = true)
    (hn : 1 ≤ p.n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    Irreducible ((X : (RatFunc C)[X]) ^ p.n -
      Polynomial.C (algebraMap C[X] (RatFunc C) ((CPolynomial.toPoly (curveT p)).map
        (algebraMap ℚ C)))) := by
  sorry

/-- **GC-S6 (the bridge; v2, review M-1: `hyp_bridge`'s form).** Under the router's hypotheses,
with both checks: a `D`-stable `K ⊆ L` carries a realization of the input whose integrand is `e`'s
value, and an elementary integral over `L` is one over `K` (`L` is an elementary tower over `K`;
ADR 0014's `anyConstants_of_tower`). -/
theorem gc_bridge {L : Type u} [Field L] [Differential L] (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] [Algebra C L] [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (e : Expr) (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (st : GCStored)
    (hs : checkSrcGC p st = true) (hd : checkDegGC p st = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : GReal (inpOf p st) C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.gVal) := by
  sorry

/-- **GC-S7. Soundness:** every answer of the extended run holds, for all producers (the router's
hypotheses, as `routeExpr5_sound`). -/
theorem routeExpr6_sound {L : Type u} [Field L] [Differential L] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (pr : Producers) (pr2 : Producers2)
    (prF : ProducerF) (prG : ProducerGC) (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr6 pr pr2 prF prG e).Holds C S X := by
  sorry

end Risch.GCRoute
```

## Appendix B: the tests (`~/scratch/adr45/Tests.lean`, verbatim)

```lean

/-!
# ADR 0043's tests (Appendix B v2, verbatim, then the build's additions): GI5b's root terms and run

Lines 15–508 of `Test/Adr35Checks.lean` (on `main`, `e41e9424`) are copied unchanged below the
header: ADR 0035's curve data (`py/prod35.py`, untrusted), left inverses, untrusted Lean producers
(`qFin`, `mkRW`, `finishG`, `mk5`, …) and GI5a's corpus certificates on the Picard curve and
`x⁴ + y⁴ = 1`. GI5b's own tests follow ("ADR 0043").
-/

namespace Risch.GC

open CompPoly

def C_pic5 : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic5 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic5 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_pic5 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic5 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_pic5_p01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic5_p0w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic50 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5_p01, PW_pic5_p0w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic5_p4 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1536 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/18432 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11/10616832 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-19/84934656 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩, μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FW_pic51 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_pic5_p4], []⟩

def PW_pic5_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic5 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5_pinf], []⟩

def S_pic5 : WSupp := ⟨[FW_pic50, FW_pic51], FWi_pic5⟩

def IA_pic5 : ℚ := (1 : ℚ)
def IC_pic5 : IrrCert := ⟨7, [([0, 0, 6], [3])]⟩

def C_fer : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩

def B_fer : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_fer : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_fer : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_fer : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-256 : ℚ)], al' := ofList [(1/256 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)], ofList [(-1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_fer_f1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 4, c := ofList [(-1/4 : ℚ)], cinv := ofList [(-4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(35/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(483/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(507/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/4 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_fer0 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_fer_f1], []⟩

def PW_fer_fm1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(-1 : ℚ)], e := 4, c := ofList [(1/4 : ℚ)], cinv := ofList [(4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(35/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(483/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(507/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/4 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_fer1 : FibreW := ⟨ofList [(1 : ℚ), (1 : ℚ)], [PW_fer_fm1], []⟩

def PW_fer_fi : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 4, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(35/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(483/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(507/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/4 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_fer2 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_fer_fi], []⟩

def PW_fer_f01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-1463/65536 : ℚ)], dinv := ofList [(1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_fer_f0m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(1463/65536 : ℚ)], dinv := ofList [(-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_fer_f0i : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1463/65536 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)] }

def FW_fer3 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_fer_f01, PW_fer_f0m, PW_fer_f0i], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]]⟩

def PW_fer_finf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-231/8192 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1463/65536 : ℚ)], dinv := ofList [(0 : ℚ), (-1/4 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FWi_fer : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_fer_finf], []⟩

def S_fer : WSupp := ⟨[FW_fer0, FW_fer1, FW_fer2, FW_fer3], FWi_fer⟩

def IA_fer : ℚ := (2 : ℚ)
def IC_fer : IrrCert := ⟨13, [([0, 0, 0, 10], [7])]⟩

def C_pic5c : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic5c : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic5c : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_pic5c : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic5c : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_pic5c_p01c : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic5c_p0wc : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic5c0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5c_p01c, PW_pic5c_p0wc], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic5c_p4c : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/4 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1536 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/18432 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11/10616832 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-19/84934656 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩, μZ := some ⟨1, [⟨3, [[2, 1, 1], [2, 2, 1]], [[([1, 2], [1])], [([2, 2], [1])]]⟩], 2, [[8, 4, 1], [8, 5, 1]]⟩ }

def FW_pic5c1 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_pic5c_p4c], []⟩

def PW_pic5c_pinfc : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(8 : ℚ)], cinv := ofList [(1/8 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(16384/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/48 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic5c : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic5c_pinfc], []⟩

def S_pic5c : WSupp := ⟨[FW_pic5c0, FW_pic5c1], FWi_pic5c⟩

def IA_pic5c : ℚ := (1 : ℚ)
def IC_pic5c : IrrCert := ⟨7, [([0, 0, 6], [3])]⟩

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MC_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_cusp_c0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_c0], []⟩

def PW_cusp_c1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(3/128 : ℚ)], ofList [(-3/256 : ℚ)], ofList [(7/1024 : ℚ)], ofList [(-9/2048 : ℚ)], ofList [(99/32768 : ℚ)], ofList [(-143/65536 : ℚ)], ofList [(429/262144 : ℚ)], ofList [(-663/524288 : ℚ)], ofList [(4199/4194304 : ℚ)], ofList [(-6783/8388608 : ℚ)], ofList [(22287/33554432 : ℚ)], ofList [(-37145/67108864 : ℚ)], ofList [(1002915/2147483648 : ℚ)], ofList [(-1710855/4294967296 : ℚ)], ofList [(5892945/17179869184 : ℚ)], ofList [(-10235115/34359738368 : ℚ)], ofList [(71645805/274877906944 : ℚ)], ofList [(-126233085/549755813888 : ℚ)], ofList [(447553665/2199023255552 : ℚ)], ofList [(-797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(11435320455/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_c1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-3/128 : ℚ)], ofList [(3/256 : ℚ)], ofList [(-7/1024 : ℚ)], ofList [(9/2048 : ℚ)], ofList [(-99/32768 : ℚ)], ofList [(143/65536 : ℚ)], ofList [(-429/262144 : ℚ)], ofList [(663/524288 : ℚ)], ofList [(-4199/4194304 : ℚ)], ofList [(6783/8388608 : ℚ)], ofList [(-22287/33554432 : ℚ)], ofList [(37145/67108864 : ℚ)], ofList [(-1002915/2147483648 : ℚ)], ofList [(1710855/4294967296 : ℚ)], ofList [(-5892945/17179869184 : ℚ)], ofList [(10235115/34359738368 : ℚ)], ofList [(-71645805/274877906944 : ℚ)], ofList [(126233085/549755813888 : ℚ)], ofList [(-447553665/2199023255552 : ℚ)], ofList [(797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-11435320455/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_c1p, PW_cusp_c1m], [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]]⟩

def PW_cusp_c2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], ofList [(0 : ℚ), (-3/1024 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (7/8192 : ℚ)], ofList [(0 : ℚ), (-9/16384 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (99/524288 : ℚ)], ofList [(0 : ℚ), (-143/1048576 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (429/8388608 : ℚ)], ofList [(0 : ℚ), (-663/16777216 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4199/268435456 : ℚ)], ofList [(0 : ℚ), (-6783/536870912 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (22287/4294967296 : ℚ)], ofList [(0 : ℚ), (-37145/8589934592 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1002915/549755813888 : ℚ)], ofList [(0 : ℚ), (-1710855/1099511627776 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (5892945/8796093022208 : ℚ)], ofList [(0 : ℚ), (-10235115/17592186044416 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (71645805/281474976710656 : ℚ)], ofList [(0 : ℚ), (-126233085/562949953421312 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (447553665/4503599627370496 : ℚ)], ofList [(0 : ℚ), (-797813055/9007199254740992 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (11435320455/288230376151711744 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_cusp2 : FibreW := ⟨ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_cusp_c2], []⟩

def PW_cusp_cinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_cusp : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_cinf], []⟩

def PW_cusp_ct1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-1/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-5/128 : ℚ)], ofList [(7/256 : ℚ)], ofList [(-21/1024 : ℚ)], ofList [(33/2048 : ℚ)], ofList [(-429/32768 : ℚ)], ofList [(715/65536 : ℚ)], ofList [(-2431/262144 : ℚ)], ofList [(4199/524288 : ℚ)], ofList [(-29393/4194304 : ℚ)], ofList [(52003/8388608 : ℚ)], ofList [(-185725/33554432 : ℚ)], ofList [(334305/67108864 : ℚ)], ofList [(-9694845/2147483648 : ℚ)], ofList [(17678835/4294967296 : ℚ)], ofList [(-64822395/17179869184 : ℚ)], ofList [(119409675/34359738368 : ℚ)], ofList [(-883631595/274877906944 : ℚ)], ofList [(1641030105/549755813888 : ℚ)], ofList [(-6116566755/2199023255552 : ℚ)], ofList [(11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-171529806825/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_ct1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-1/2 : ℚ)], ofList [(1/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(5/128 : ℚ)], ofList [(-7/256 : ℚ)], ofList [(21/1024 : ℚ)], ofList [(-33/2048 : ℚ)], ofList [(429/32768 : ℚ)], ofList [(-715/65536 : ℚ)], ofList [(2431/262144 : ℚ)], ofList [(-4199/524288 : ℚ)], ofList [(29393/4194304 : ℚ)], ofList [(-52003/8388608 : ℚ)], ofList [(185725/33554432 : ℚ)], ofList [(-334305/67108864 : ℚ)], ofList [(9694845/2147483648 : ℚ)], ofList [(-17678835/4294967296 : ℚ)], ofList [(64822395/17179869184 : ℚ)], ofList [(-119409675/34359738368 : ℚ)], ofList [(883631595/274877906944 : ℚ)], ofList [(-1641030105/549755813888 : ℚ)], ofList [(6116566755/2199023255552 : ℚ)], ofList [(-11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(171529806825/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWt1_cusp : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_ct1p, PW_cusp_ct1m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_cusp : WSupp := ⟨[FW_cusp0, FW_cusp1, FW_cusp2], FWi_cusp⟩

def IA_cusp : ℚ := (2 : ℚ)
def IC_cusp : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_six2 : Curve := ⟨2, [ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_six2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_six2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(8 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/2 : ℚ)], t := ofList [(0 : ℚ), (-1/12 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_six2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_six2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (8 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/4 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_six2_r6 : PlaceW := { πIrr := ⟨7, [([0, 0, 0, 0, 0, 2], [4]), ([0, 0, 0, 0, 0, 1], [4])]⟩, μ := ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 0, 0, 0, 0, 2], [4]), ([0, 0, 0, 0, 0, 1], [4])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 2, c := ofList [(0 : ℚ), (-1/12 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (6 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), ofList [(-5/48 : ℚ)], (0 : PQ), ofList [(85/13824 : ℚ)], (0 : PQ), ofList [(-55/663552 : ℚ)], (0 : PQ), ofList [(-1309/382205952 : ℚ)], (0 : PQ), ofList [(-371/2038431744 : ℚ)], (0 : PQ), ofList [(-7055/5283615080448 : ℚ)], (0 : PQ), ofList [(176545/253613523861504 : ℚ)], (0 : PQ), ofList [(17463139/292162779488452608 : ℚ)], (0 : PQ), ofList [(16996793/14023813415445725184 : ℚ)], (0 : PQ), ofList [(-826787141/4038858263648368852992 : ℚ)], (0 : PQ), ofList [(-467012105/21540577406124633882624 : ℚ)]], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)] }

def FW_six20 : FibreW := ⟨ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_six2_r6], []⟩

def PW_six2_rinfp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/8 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six2_rinfm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/8 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_six2 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six2_rinfp, PW_six2_rinfm], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_six2 : WSupp := ⟨[FW_six20], FWi_six2⟩

def IA_six2 : ℚ := (0 : ℚ)
def IC_six2 : IrrCert := ⟨3, [([0, 2], [1])]⟩

def M_p5_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p5_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p5_7inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(7 : ℤ)]⟩
def LC_p5_7inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_f_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ), (0 : ℤ), (0 : ℤ)]], [(0 : ℤ)]⟩
def LC_f_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0, 0], hexp := [0, 0, 0, 0], gexp := [0, 0, 0, 0], L := [[], [], [], []], Linf := [] }

def M_f_2inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ), (0 : ℤ), (0 : ℤ)]], [(2 : ℤ)]⟩
def LC_f_2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0, 0], hexp := [0, 0, 0, 0], gexp := [0, 0, 0, 0], L := [[], [], [], []], Linf := [] }

def M_p5c_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p5c_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_c5_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c5_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_s2_zero : Mults := ⟨[[(0 : ℤ)]], [(0 : ℤ), (0 : ℤ)]⟩
def LC_s2_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_c5_3inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(3 : ℤ)]⟩
def LC_c5_3inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

end Risch.GC

namespace Risch.GC
open CompPoly
def LCL_p5_zero : LCert := { LC_p5_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p5_7inf : LCert := { LC_p5_7inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_f_zero : LCert := { LC_f_zero with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_f_2inf : LCert := { LC_f_2inf with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1/4 : ℚ), (0 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_p5c_zero : LCert := { LC_p5c_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1/4096 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/16384 : ℚ)], [(0 : ℚ), (1/8192 : ℚ), (0 : ℚ)]] }
def LCL_c5_zero : LCert := { LC_c5_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_s2_zero : LCert := { LC_s2_zero with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_c5_3inf : LCert := { LC_c5_3inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
end Risch.GC

/-! # ADR 0035 draft, Appendix B: tests (`#guard`s; curve data from `py/prod35.py`, untrusted) -/

namespace Risch.GCInt

open Risch.GC CompPoly

/-! ## Untrusted producers (Lean, for the tests)

The quotient series at places over `∞` and the linear solve are ADR 0032's (`Test/Adr32Checks.lean`,
`qProd`, `solveLin`), copied. The finite-place quotient series `qFin` is new; it inverts `D̃(0)`
in `ℚ(θ)` by the extended Euclidean algorithm (`invMod`). -/

def qProd5 (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  let d0inv : ℚ := ((lget den 0).coeff 0)⁻¹
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget den (k - i)).sum
    q ++ [nred w.μ (pC d0inv * (lget num k - acc))]) []

/-- `a⁻¹ mod μ` by the extended Euclidean algorithm (untrusted; `0` if `a ≡ 0`). -/
def invMod (μ a : PQ) : PQ :=
  let rec go : ℕ → PQ → PQ → PQ → PQ → PQ
    | 0, _, _, _, _ => 0
    | k + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (if r0.natDegree = 0 then nred μ (pC ((r0.coeff 0)⁻¹) * s0) else 0)
      else let q := r0 / r1; go k r1 (r0 - q * r1) s1 (s0 - q * s1)
  go (μ.natDegree + 3) μ (nred μ a) 0 1

def qFin (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let K : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  let d0 := nred w.μ (lget dsh 0)
  let inv : PQ := if d0.natDegree = 0 then pC ((d0.coeff 0)⁻¹) else invMod w.μ d0
  if K < 0 then [] else
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget dsh (k - i)).sum
    q ++ [nred w.μ (inv * (lget num k - acc))]) []

def solveLin5 (n : ℕ) (c : GCert) : LinW :=
  let cols := linCols n c
  let rhs := linRhs n c
  let deg := (rhs ++ cols.flatten).foldl (fun a p => max a (p.natDegree + 1)) 1
  let rowsIdx := (List.range n).flatMap fun k => (List.range deg).map fun m => (k, m)
  let nr := rowsIdx.length
  let nc := cols.length
  let rows : List (List ℚ) := (List.range nr).map fun r =>
    let (k, m) := rowsIdx.getD r (0, 0)
    (cols.map fun col => (lget col k).coeff m) ++ [(lget rhs k).coeff m] ++
      (List.range nr).map fun r' => if r = r' then 1 else 0
  let step := fun (st : List (List ℚ) × List (ℕ × ℕ) × ℕ) (col : ℕ) =>
    let (rs, piv, r0) := st
    match (List.range rs.length).find? (fun i => r0 ≤ i ∧ (rs.getD i []).getD col 0 ≠ 0) with
    | none => (rs, piv, r0)
    | some i =>
      let ri := rs.getD i []
      let rs := (rs.set i (rs.getD r0 [])).set r0 ri
      let p := ri.getD col 0
      let rp := ri.map (· / p)
      let rs := (List.range rs.length).map fun j =>
        if j = r0 then rp else
          let rj := rs.getD j []
          let fct := rj.getD col 0
          (List.range rj.length).map fun t => rj.getD t 0 - fct * rp.getD t 0
      (rs, piv ++ [(r0, col)], r0 + 1)
  let (rs, piv, rk) := (List.range nc).foldl step (rows, [], 0)
  match (List.range rs.length).find? (fun i => rk ≤ i ∧ (rs.getD i []).getD nc 0 ≠ 0) with
  | some i =>
    let lamFlat := ((rs.getD i []).drop (nc + 1))
    .incons ((List.range n).map fun k => (List.range deg).map fun m => lamFlat.getD (k * deg + m) 0)
  | none =>
    .sol ((List.range nc).map fun col =>
      match piv.find? (fun pc => pc.2 = col) with
      | some (r, _) => (rs.getD r []).getD nc 0
      | none => 0)

/-- The residue witnesses for a certificate's remainder `c.hw.r`. -/
def mkRW (C : Curve) (c : GCert) : ResW :=
  ⟨c.s.fins.map (fun fw => fw.places.map (qFin C c.B c.hw.r)),
   c.s.inf.places.map (qProd5 C c.B c.hw.r)⟩

/-- Fill in a certificate's `qs` and linear witness (ADR 0032's `finish2`). -/
def finishG (C : Curve) (c : GCert) : GCert :=
  let c := { c with qs := c.s.inf.places.map fun w => qProd5 C c.B c.hw.r w }
  { c with lin := solveLin5 C.n c }

/-- The remainder's witnesses, finished against the remainder the run computes. -/
def finishRem (C : Curve) (c : GCert) (ts : List LogTerm) (w : RemW) : RemW :=
  let c1 := finishG C (c.withRem (remG C.n c ts) w)
  { w with qs := c1.qs, lin := c1.lin }

/-- A GI5a certificate whose base Hermite remainder is `g` itself (`h = 0`, Bézout pair `s, t`),
with computed residue witnesses and a finished remainder. -/
def mk5 (C : Curve) (base : GCert) (g : BElt) (s t : PQ) (ts : List LogTerm) (w : RemW) : GCert5 :=
  let c := finishG C { base with g := g, hw := ⟨⟨[], 1⟩, g, s, t⟩, k := 1, Q := [] }
  ⟨c, mkRW C c, ts, finishRem C c ts w⟩

/-- A result's tag (for the guards). -/
def tag5 {inp : GInput} : GResult5 inp → String
  | .integral _ ts => s!"integral/{ts.length}"
  | .notElementary _ ts => s!"notElementary/{ts.length}"
  | .refused (.base r) => s!"base {repr r}"
  | .refused .residueCheckFailed => "residueCheckFailed"
  | .refused (.residuesIrrational A) => s!"irrational {A}"
  | .refused (.logPartUnproved D) => s!"unproved {D.fin} {D.inf}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- The rational residues the run reads (for the guards). -/
def resRead (C : Curve) (c5 : GCert5) : Option (List (List ℚ) × List ℚ) :=
  (readRes C c5.base c5.rw).map fun v => let ρ := ratRes c5.base.s v; (ρ.fin, ρ.inf)

/-! ## Bézout pairs (sympy, untrusted) -/

def BZs_x : PQ := ofList [(0 : ℚ)]
def BZt_x : PQ := ofList [(1 : ℚ)]
def BZs_3xEp : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/12 : ℚ)]
def BZt_3xEp : PQ := ofList [(1/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/12 : ℚ)]
def BZs_xEp : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/4 : ℚ)]
def BZt_xEp : PQ := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ)]
def BZs_3Ep : PQ := ofList [(1/3 : ℚ)]
def BZt_3Ep : PQ := ofList [(0 : ℚ), (-1/12 : ℚ)]
def BZs_Ep : PQ := ofList [(1 : ℚ)]
def BZt_Ep : PQ := ofList [(0 : ℚ), (-1/4 : ℚ)]
def BZs_xEf : PQ := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-25/4 : ℚ)]
def BZt_xEf : PQ := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5/4 : ℚ)]
def BZs_Ef : PQ := ofList [(-1 : ℚ)]
def BZt_Ef : PQ := ofList [(0 : ℚ), (1/4 : ℚ)]

/-! ## The Picard curve `y³ = x⁴ + 1` (fibres `x`, `x⁴ + 1`; the rational place at `∞`) -/

def Ep : PQ := ofList [(1 : ℚ), 0, 0, 0, 1]

/-- `E·bᵢ′ = Σ Mᵢₖ bₖ` on the power basis: `y′ = (4x³/3)·y/(x⁴ + 1)`. -/
def DWp : DerivW := ⟨Ep, [[0, 0, 0], [0, pC (4/3) * pX ^ 3, 0], [0, 0, pC (8/3) * pX ^ 3]]⟩

/-- `−f + (y/3)·f_y = x⁴ + 1` (fibres `[x, x⁴ + 1]`, exponents `[0, 1]`). -/
def COVp : CoverW := ⟨[0, 1], [pC (-1)], [0, pC (1/3)]⟩

def baseP : GCert :=
  { a := IA_pic5, irr := IC_pic5, B := B_pic5, mc := MC_pic5, Bi := Bi_pic5, mci := MCi_pic5,
    s := S_pic5, A := (true, 0, 0), cov := COVp, dw := DWp, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- `(x) = p01 + p0w − 3·∞`: `u = x`, `u⁻¹ = 1/x`. -/
def PCx : PCert := ⟨[pX, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩
def Mx : Mults := ⟨[[1, 1], [0]], [-3]⟩
/-- `(y − 1) = 4·p01 − 4·∞` (order 4 in `Pic⁰`): `u⁻¹ = (y² + y + 1)/x⁴`. -/
def PCy1 : PCert := ⟨[pC (-1), 1, 0], [0, 0], [1, 1, 1], [4, 0]⟩
def My1 : Mults := ⟨[[4, 0], [0]], [-4]⟩

def Tx : LogTerm := ⟨1, Mx, PCx⟩
def Ty1q : LogTerm := ⟨1/4, My1, PCy1⟩

/-- The remainder `0`: `h = 0`, `r = 0`, `L(0)`. -/
def RZp : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_p5_zero, .sol []⟩

/-- **P1.** `∫ dx/x = log x`. -/
def INp1 : GInput := ⟨C_pic5, [1], pX⟩
def Gp1 : BElt := ⟨[1, 0, 0], pX⟩
def CEp1 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [Tx] RZp

/-- **P2.** `∫ (1/4)·(y − 1)′/(y − 1) = (1/4)·log(y − 1)`: `g = (E + y + y²)/(3xE)`; the divisor
`p01 − ∞` has order 4 (its principal multiple `(y − 1)` is exhibited). -/
def INp2 : GInput := ⟨C_pic5, [Ep, 1, 1], pC 3 * pX * Ep⟩
def Gp2 : BElt := ⟨[Ep, 1, 1], pC 3 * pX * Ep⟩
def CEp2 : GCert5 := mk5 C_pic5 baseP Gp2 BZs_3xEp BZt_3xEp [Ty1q] RZp

/-- **P3.** `∫ (1/x + (xy)′) = xy + log x`: the remainder `(xy)′` goes through ADR 0032's linear system
(`D∞ = 7·∞`). -/
def G3c : PQ := ofList [3, 0, 0, 0, 7]
def INp3 : GInput := ⟨C_pic5, [pC 3 * Ep, pX * G3c], pC 3 * pX * Ep⟩
def Gp3 : BElt := ⟨[pC 3 * Ep, pX * G3c, 0], pC 3 * pX * Ep⟩
def RWp3 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3c, 0], pC 3 * Ep⟩, BZs_3Ep, BZt_3Ep⟩, 3,
  [pC (1/3) * G3c ^ 3, 0, 0], [], LCL_p5_7inf, .sol []⟩
def CEp3 : GCert5 := mk5 C_pic5 baseP Gp3 BZs_3xEp BZt_3xEp [Tx] RWp3

/-- **P3b.** `1/x + y(7x⁴ + 6)/(3E) = 1/x + (xy)′ + 1/y²` (this draft's first P3, with the numerator
of `(xy)′` on `y³ = x⁴ + 2` copied by mistake): the remainder `(xy)′ + dx/y²` (`dx/y²` holomorphic)
fails the system, and the run answers `notElementary`, which is true. -/
def G3b : PQ := ofList [6, 0, 0, 0, 7]
def INp3b : GInput := ⟨C_pic5, [pC 3 * Ep, pX * G3b], pC 3 * pX * Ep⟩
def Gp3b : BElt := ⟨[pC 3 * Ep, pX * G3b, 0], pC 3 * pX * Ep⟩
def RWp3b : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3b, 0], pC 3 * Ep⟩, BZs_3Ep, BZt_3Ep⟩, 3,
  [pC (1/3) * G3b ^ 3, 0, 0], [], LCL_p5_7inf, .sol []⟩
def CEp3b : GCert5 := mk5 C_pic5 baseP Gp3b BZs_3xEp BZt_3xEp [Tx] RWp3b

/-- **P4.** `1/x + 1/y`: the log part `log x` is exhibited; the remainder `1/y = y²/E` (a
holomorphic differential) fails ADR 0032's system: `notElementary`. -/
def INp4 : GInput := ⟨C_pic5, [Ep, 0, pX], pX * Ep⟩
def Gp4 : BElt := ⟨[Ep, 0, pX], pX * Ep⟩
def RWp4 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, 0, 1], Ep⟩, BZs_Ep, BZt_Ep⟩, 3, [Ep, 0, 0], [], LCL_p5_zero, .sol []⟩
def CEp4 : GCert5 := mk5 C_pic5 baseP Gp4 BZs_xEp BZt_xEp [Tx] RWp4

/-- **P5.** Two log terms: `∫ (2/x − (1/2)(y − 1)′/(y − 1)) = 2 log x − (1/2) log(y − 1)`;
`g = (4E − 2y − 2y²)/(3xE)`. Residues `0` at `p01`, `2` at `p0w`, `−4` at `∞`. -/
def INp5 : GInput := ⟨C_pic5, [pC 4 * Ep, pC (-2), pC (-2)], pC 3 * pX * Ep⟩
def Gp5 : BElt := ⟨[pC 4 * Ep, pC (-2), pC (-2)], pC 3 * pX * Ep⟩
def Ty1h : LogTerm := ⟨-1/2, My1, PCy1⟩
def Tx2 : LogTerm := ⟨2, Mx, PCx⟩
def CEp5 : GCert5 := mk5 C_pic5 baseP Gp5 BZs_3xEp BZt_3xEp [Tx2, Ty1h] RZp

/-- **P6.** `y/x`: residue `θ` (a cube root of unity) at `p0w`: `residuesIrrational` (GI5b). -/
def INp6 : GInput := ⟨C_pic5, [0, 1], pX⟩
def Gp6 : BElt := ⟨[0, 1, 0], pX⟩
def CEp6 : GCert5 := mk5 C_pic5 baseP Gp6 BZs_x BZt_x [] RZp

/-- **P7.** `1/x` with no log part: `logPartUnproved`, citing `D = p01 + p0w − 3·∞`. -/
def CEp7 : GCert5 := mk5 C_pic5 baseP Gp1 BZs_x BZt_x [] RZp

/-- **P8 (conservativity).** `1/y = y²/E`, residue-free: ADR 0032's run answers `notElementary`
through its producer; GI5a's answer is the same, with no log terms. -/
def INp8 : GInput := ⟨C_pic5, [0, 0, 1], Ep⟩
def Gp8 : BElt := ⟨[0, 0, 1], Ep⟩
def baseP8 : GCert := finishG C_pic5
  { baseP with g := Gp8, hw := ⟨⟨[], 1⟩, Gp8, BZs_Ep, BZt_Ep⟩, k := 3, Q := [Ep, 0, 0], lc := LCL_p5_zero }
def CEp8 : GCert5 := ⟨baseP8, default, [], default⟩

/-! ## `x⁴ + y⁴ = 1` (fibres `x − 1`, `x + 1`, `x² + 1`, `x`; `∞` with residue field `ℚ(ζ₈)`) -/

def Ef : PQ := ofList [(-1 : ℚ), 0, 0, 0, 1]

/-- `y′ = x³·y/(x⁴ − 1)`. -/
def DWf : DerivW := ⟨Ef, [[0, 0, 0, 0], [0, pX ^ 3, 0, 0], [0, 0, pC 2 * pX ^ 3, 0], [0, 0, 0, pC 3 * pX ^ 3]]⟩

/-- `f − (y/4)·f_y = x⁴ − 1 = (x − 1)(x + 1)(x² + 1)`. -/
def COVf : CoverW := ⟨[1, 1, 1, 0], [1], [0, pC (-1/4)]⟩

def baseF : GCert :=
  { a := IA_fer, irr := IC_fer, B := B_fer, mc := MC_fer, Bi := Bi_fer, mci := MCi_fer,
    s := S_fer, A := (false, 0, 0), cov := COVf, dw := DWf, g := default, hw := default, k := 0,
    Q := [], qs := [], lc := default, lin := .sol [] }

/-- `(x) = f01 + f0m + f0i − ∞` (the place at `∞` has degree 4). -/
def PCxf : PCert := ⟨[pX, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]⟩
def Mxf : Mults := ⟨[[0], [0], [0], [1, 1, 1]], [-1]⟩
/-- `(y − 1) = 4·f01 − ∞`: `u⁻¹ = −(y³ + y² + y + 1)/x⁴`. -/
def PCy1f : PCert := ⟨[pC (-1), 1, 0, 0], [0, 0, 0, 0], [pC (-1), pC (-1), pC (-1), pC (-1)], [0, 0, 0, 4]⟩
def My1f : Mults := ⟨[[0], [0], [0], [4, 0, 0]], [-1]⟩

def RZf : RemW := ⟨⟨⟨[], 1⟩, ⟨[], 1⟩, 1, 0⟩, 1, [], [], LCL_f_zero, .sol []⟩

/-- **F1.** `∫ (y − 1)′/(y − 1) = log(y − 1)`: `g = (Ef − y − y² − y³)/(x·Ef)`. -/
def INf1 : GInput := ⟨C_fer, [Ef, pC (-1), pC (-1), pC (-1)], pX * Ef⟩
def Gf1 : BElt := ⟨[Ef, pC (-1), pC (-1), pC (-1)], pX * Ef⟩
def CEf1 : GCert5 := mk5 C_fer baseF Gf1 BZs_xEf BZt_xEf [⟨1, My1f, PCy1f⟩] RZf

/-- **F2.** `∫ dx/x = log x` (residue `1` at three places over `x = 0`, `−1` at `∞`). -/
def INf2 : GInput := ⟨C_fer, [1], pX⟩
def Gf2 : BElt := ⟨[1, 0, 0, 0], pX⟩
def CEf2 : GCert5 := mk5 C_fer baseF Gf2 BZs_x BZt_x [⟨1, Mxf, PCxf⟩] RZf

/-- **F3.** `∫ (1/x + (xy)′) = xy + log x`: the remainder `y(2x⁴ − 1)/Ef` (`D∞ = 2·∞`). -/
def G3f : PQ := ofList [-1, 0, 0, 0, 2]
def INf3 : GInput := ⟨C_fer, [Ef, pX * G3f], pX * Ef⟩
def Gf3 : BElt := ⟨[Ef, pX * G3f, 0, 0], pX * Ef⟩
def RWf3 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, G3f, 0, 0], Ef⟩, BZs_Ef, BZt_Ef⟩, 4,
  [-(G3f ^ 4), 0, 0, 0], [], LCL_f_2inf, .sol []⟩
def CEf3 : GCert5 := mk5 C_fer baseF Gf3 BZs_xEf BZt_xEf [⟨1, Mxf, PCxf⟩] RWf3

/-- **F4.** `1/x + 1/y³`: the remainder `−y/Ef` (`dx/y³`, holomorphic) fails the system:
`notElementary`. -/
def INf4 : GInput := ⟨C_fer, [Ef, -pX], pX * Ef⟩
def Gf4 : BElt := ⟨[Ef, -pX, 0, 0], pX * Ef⟩
def RWf4 : RemW := ⟨⟨⟨[], 1⟩, ⟨[0, pC (-1), 0, 0], Ef⟩, BZs_Ef, BZt_Ef⟩, 4, [pC (-1), 0, 0, 0], [],
  LCL_f_zero, .sol []⟩
def CEf4 : GCert5 := mk5 C_fer baseF Gf4 BZs_xEf BZt_xEf [⟨1, Mxf, PCxf⟩] RWf4

/-- **F5.** `∫ ((1/4)(y − 1)′/(y − 1) − 1/x) = (1/4) log(y − 1) − log x`: residue `3/4` at `∞`. -/
def INf5 : GInput := ⟨C_fer, [pC (-3/4) * Ef, pC (-1/4), pC (-1/4), pC (-1/4)], pX * Ef⟩
def Gf5 : BElt := ⟨[pC (-3/4) * Ef, pC (-1/4), pC (-1/4), pC (-1/4)], pX * Ef⟩
def CEf5 : GCert5 := mk5 C_fer baseF Gf5 BZs_xEf BZt_xEf [⟨1/4, My1f, PCy1f⟩, ⟨-1, Mxf, PCxf⟩] RZf

/-- **F6.** `y/x`: residue `θ` (`θ² = −1`) at `f0i`: `residuesIrrational`. -/
def INf6 : GInput := ⟨C_fer, [0, 1], pX⟩
def Gf6 : BElt := ⟨[0, 1, 0, 0], pX⟩
def CEf6 : GCert5 := mk5 C_fer baseF Gf6 BZs_x BZt_x [] RZf

/-- **F7.** F5's integrand with no log part: `logPartUnproved` cites `D = 4·ρ` (`N = 4`). -/
def CEf7 : GCert5 := mk5 C_fer baseF Gf5 BZs_xEf BZt_xEf [] RZf


/-! # ADR 0043 (GI5b): tests

Untrusted helpers first (`tag5b`, `mk5b`); then the sanity tests of the definitions, GI5a's corpus
cases with irrational residues (P6, F6), constructed root-sum cases on `x⁴ + y⁴ = 1` (Q7), the
conservativity guards, honest-input controls for every exit, and the forgeries (rule 9b). -/

/-- A GI5b result's tag (for the guards). -/
def tag5b {inp : GInput} : GResult5b inp → String
  | .gi5a r => s!"gi5a {tag5 r}"
  | .integral _ ts rts => s!"integral/{ts.length}/{rts.length}"
  | .notElementary _ ts rts => s!"notElementary/{ts.length}/{rts.length}"
  | .refused (.logPartUnproved A _) => s!"unproved {A}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- A GI5b certificate (untrusted): GI5a's (`mk5`), the root terms, the remainder's witnesses
finished against the remainder the run computes (`remGB`), and its residue witness (`mkRW`). -/
def mk5b (C : Curve) (base : GCert) (g : BElt) (s t : PQ) (ts : List LogTerm)
    (rts : List RootTerm) (w : RemW) : GCert5b :=
  let c5 := mk5 C base g s t ts w
  let c := c5.base
  let g₁ := remGB C.n c ts rts
  let c₁ := finishG C (c.withRem g₁ w)
  let rem : RemW := { w with qs := c₁.qs, lin := c₁.lin }
  ⟨c5, rts, rem, mkRW C (c.withRem g₁ rem)⟩

/-- GI5a's certificate alone (no root terms). -/
def only5 (c5 : GCert5) : GCert5b := ⟨c5, [], default, default⟩

/-! ## D1 sanity: reduction, power sums, trace -/

def Rz2 : PQ := ofList [1, 0, 1]                 -- z² + 1
#guard rzRed Rz2 [0, 0, 1] == [pC (-1), 0]        -- z² ≡ −1
#guard rzRed Rz2 [pX, pC (-1), 0, 0] == [pX, pC (-1)]   -- trailing zeros are dropped
#guard rzRed Rz2 [] == [0, 0]
#guard rzRed (ofList [2, 0, 2]) [0, 0, 1] == [pC (-1), 0]   -- non-monic R
#guard rzRed 1 [pX] == []                         -- deg R = 0: the zero ring
#guard rzRed 0 [pX] == []                         -- R = 0
#guard rzRed (ofList [1, 1, 1]) [0, 0, 0, 1] == [1, 0]   -- z³ ≡ 1 mod z² + z + 1 (reduction top-down)
#guard rzRed (ofList [1, 1, 1]) [0, 0, 0, 0, 1] == [0, 1] -- z⁴ ≡ z
#guard rzMul [pX, pC (-1)] [pX, 1] == [pX ^ 2, 0, pC (-1)]
#guard Risch.Run.powerSumsC Rz2 == [2, 0]
#guard trZ Rz2 [1] == 0                           -- Tr(z) = 0
#guard trZ Rz2 [0, 1] == pC (-2)                  -- Tr(z²) = −2
#guard trZ (ofList [-2, 1]) [pX] == pC 2 * pX     -- R = z − 2: Tr(z·x) = 2x

/-! ## Root terms on `x⁴ + y⁴ = 1` (fibres `x − 1`, `x + 1`, `x² + 1`, `x`)

`RTi`: `Σ_{α² = −1} α·log(x − α)`, `u = x − z`, `u⁻¹ = (x + z)/(x² + 1)` mod `z² + 1`. -/

def BZs_q : PQ := 1
def BZt_q : PQ := ofList [0, -1/2]
def RTi : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[pX, pC (-1)], [], [], []], [0, 0, 0, 0], [[pX, 1], [], [], []],
   [0, 0, 1, 0]⟩
#guard checkRoot C_fer baseF RTi
-- the root sum `Σ α/(x − α)` is `−2/(x² + 1)`: its trace in G1's basis
#guard (ldTrace 4 baseF RTi).c.map (fun p => p * ofList [1, 0, 1]) ==
  [pC (-2) * (ldTrace 4 baseF RTi).d, 0, 0, 0]

/-- **Q1.** `−2/(x² + 1) = Σ_{α²=−1} α·(x − α)′/(x − α)` (residues `±i·e` over `x² + 1`). -/
def INq1 : GInput := ⟨C_fer, [pC (-2)], ofList [1, 0, 1]⟩
def Gq1 : BElt := ⟨[pC (-2), 0, 0, 0], ofList [1, 0, 1]⟩
def CEq1 : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi] RZf

/-- **Q2.** `∫ dx/(x² + 1) = −(1/2)·Σ_{α²=−1} α·log(x − α)` (`e = −2`). -/
def RTh : RootTerm := { RTi with e := -2 }
def INq2 : GInput := ⟨C_fer, [1], ofList [1, 0, 1]⟩
def Gq2 : BElt := ⟨[1, 0, 0, 0], ofList [1, 0, 1]⟩
def CEq2 : GCert5b := mk5b C_fer baseF Gq2 BZs_q BZt_q [] [RTh] RZf

/-- **Q3.** mixed residues: `1/x − 2/(x² + 1)`: GI5a's `log x` and `RTi`. -/
def INq3 : GInput := ⟨C_fer, [ofList [1, -2, 1]], ofList [0, 1, 0, 1]⟩
def Gq3 : BElt := ⟨[ofList [1, -2, 1], 0, 0, 0], ofList [0, 1, 0, 1]⟩
def BZs_q3 : PQ := ofList [0, -9/2]
def BZt_q3 : PQ := ofList [1, 0, 3/2]
def CEq3 : GCert5b := mk5b C_fer baseF Gq3 BZs_q3 BZt_q3 [⟨1, Mxf, PCxf⟩] [RTi] RZf

/-- **Q4.** `−2/(x² + 1) − y/(x⁴ − 1)`: the remainder `−y/(x⁴ − 1)` (`dx/y³` up to sign, F4's)
fails the system: `notElementary`. -/
def INq4 : GInput := ⟨C_fer, [ofList [2, 0, -2], pC (-1)], Ef⟩
def Gq4 : BElt := ⟨[ofList [2, 0, -2], pC (-1), 0, 0], Ef⟩
def CEq4 : GCert5b := mk5b C_fer baseF Gq4 BZs_Ef BZt_Ef [] [RTi] RWf4

/-- **Q5.** `RTi` encoded with trailing zeros and unreduced (`u = x − z + (z² + 1)`): the same answer. -/
def RTtz : RootTerm := { RTi with u := [[pX, pC (-1), 0, 0], [], [], []] }
def RTur : RootTerm := { RTi with u := [[pX + 1, pC (-1), 1], [], [], []] }
def CEq5a : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTtz] RZf
def CEq5b : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTur] RZf

/-- **Q6.** non-monic `R = 2z² + 2` (Bézout `(1/2)·R − (z/4)·R′ = 1`). -/
def RTnm : RootTerm := { RTi with R := ofList [2, 0, 2], s := pC (1/2), t := ofList [0, -1/4] }
def CEq6 : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTnm] RZf


/-- **Q7.** a root term with a denominator: `u = (x − z)/x` (`δ = x`), `u⁻¹ = x(x + z)/(x² + 1)`;
`Σ α·(1/(x − α) − 1/x) = −2/(x² + 1)` since `Σ α = 0`. -/
def RTd : RootTerm := { RTi with aexp := [0, 0, 0, 1], u' := [[pX ^ 2, pX], [], [], []] }
def CEq7 : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTd] RZf
#guard checkRoot C_fer baseF RTd

/-! ## GI5a's step on the constructed inputs: `residuesIrrational` -/

#guard tag5 (rischGC5 (fun _ => CEq1.c5) INq1) = "irrational (false, (2, 0))"
#guard tag5 (rischGC5 (fun _ => CEq2.c5) INq2) = "irrational (false, (2, 0))"
#guard tag5 (rischGC5 (fun _ => CEq4.c5) INq4) = "irrational (false, (2, 0))"

/-! ## Honest answers -/

#guard tag5b (rischGC5b (fun _ => CEq1) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq2) INq2) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq3) INq3) = "integral/1/1"
#guard tag5b (rischGC5b (fun _ => CEq4) INq4) = "notElementary/0/1"
#guard tag5b (rischGC5b (fun _ => CEq5a) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq5b) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq6) INq1) = "integral/0/1"
#guard tag5b (rischGC5b (fun _ => CEq7) INq1) = "integral/0/1"
-- the computed remainder of Q1 is `0`
#guard (remGB 4 CEq1.c5.base [] [RTi]).c.all (· == 0)

/-! ## GI5a's corpus with irrational residues (P6, F6: `y/x`, residues `θ`): `logPartUnproved` -/

def CEp6b : GCert5b := mk5b C_pic5 baseP Gp6 BZs_x BZt_x [] [] RZp
def CEf6b : GCert5b := mk5b C_fer baseF Gf6 BZs_x BZt_x [] [] RZf
#guard tag5b (rischGC5b (fun _ => CEp6b) INp6) = "unproved (false, (0, 1))"
#guard tag5b (rischGC5b (fun _ => CEf6b) INf6) = "unproved (false, (3, 2))"
#guard tag5b (rischGC5b (fun _ => only5 CEp6) INp6) = "unproved (false, (0, 1))"
#guard tag5b (rischGC5b (fun _ => only5 CEf6) INf6) = "unproved (false, (3, 2))"
-- the cited readings are GI5a's (`readRes`): `θ` at P6's `p0w`
#guard (match rischGC5b (fun _ => CEp6b) INp6 with
  | .refused (.logPartUnproved A v) => some (nred (S_pic5.placeAt A).μ (v.at A))
  | _ => none) == some pX

/-! ## Conservativity over GI5a (GI5b-S4): every other GI5a result is passed through -/

#guard tag5b (rischGC5b (fun _ => only5 CEp1) INp1) = "gi5a integral/1"
#guard tag5b (rischGC5b (fun _ => only5 CEp3b) INp3b) = "gi5a notElementary/1"
#guard tag5b (rischGC5b (fun _ => only5 CEp7) INp1) = "gi5a unproved [[1, 1], [0]] [-3]"
#guard tag5b (rischGC5b (fun _ => only5 CEp8) INp8) = "gi5a notElementary/0"
#guard tag5b (rischGC5b (fun _ => only5 CEf5) INf5) = "gi5a integral/2"
#guard tag5b (rischGC5b (fun _ => only5 CEf7) INf5) = "gi5a unproved [[0], [0], [0], [0, -4, -4]] [3]"
-- root terms are ignored off GI5a's irrational exit
#guard tag5b (rischGC5b (fun _ => { only5 CEf2 with rts := [RTi] }) INf2) = "gi5a integral/1"

/-! ## The `remainder` exit and its controls (Q2(c))

`Q1L`: Q1 with a forged linear witness: the log part is complete (the remainder `0` reads `0`), and
ADR 0032's run refuses the remainder: `remainder linRejected`. -/

def CEq1L : GCert5b := { CEq1 with rem := { CEq1.rem with lin := .incons [] } }
#guard tag5b (rischGC5b (fun _ => CEq1L) INq1) = "remainder Risch.GCInt.GRefuse.linRejected"
-- evidence outside the read range: the second residue witness dropped
#guard tag5b (rischGC5b (fun _ => { CEq1L with rw2 := ⟨[], []⟩ }) INq1) = "unproved (false, (2, 0))"
#guard tag5b (rischGC5b (fun _ => { CEq1L with rw2 := { CEq1L.rw2 with inf := [] } }) INq1) =
  "unproved (false, (2, 0))"

/-- Half of Q1's log part (`e = 2`): the remainder `−1/(x² + 1)` with an honest Hermite witness
`r = −1/(x² + 1)`; its residues are not `0`. -/
def RThalf : RootTerm := { RTi with e := 2 }
def RWhalf : RemW := ⟨⟨⟨[], 1⟩, ⟨[pC (-1), 0, 0, 0], ofList [1, 0, 1]⟩, BZs_q, BZt_q⟩, 1, [], [],
  LCL_f_zero, .sol []⟩
def CEhalf : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RThalf] RWhalf
#guard checkHerm C_fer B_fer DWf (remGB 4 CEhalf.c5.base [] [RThalf]) RWhalf.hw
#guard tag5b (rischGC5b (fun _ => CEhalf) INq1) = "unproved (false, (2, 0))"
-- a forged second witness (zero quotient series) does not make the residues read `0`
def CEhalfZ : GCert5b :=
  { CEhalf with rw2 := ⟨CEhalf.rw2.fin.map (·.map fun q => q.map fun _ => 0),
                        CEhalf.rw2.inf.map fun q => q.map fun _ => 0⟩ }
#guard tag5b (rischGC5b (fun _ => CEhalfZ) INq1) = "unproved (false, (2, 0))"
-- a Hermite witness `r = 0` reads `0` but fails the Hermite check
def CEhalfH : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RThalf] RZf
#guard (match readRes C_fer (CEhalfH.c5.base.withRem (remGB 4 CEhalfH.c5.base [] [RThalf]) CEhalfH.rem)
    CEhalfH.rw2 with
  | some v => S_fer.idx.all fun A => nred (S_fer.placeAt A).μ (v.at A) == 0
  | none => false)
#guard tag5b (rischGC5b (fun _ => CEhalfH) INq1) = "unproved (false, (2, 0))"

/-! ## Forgeries of root terms (rule 9b), each beside the honest `RTi` -/

/-- `u = 0`. -/
def RT0 : RootTerm := { RTi with u := [[], [], [], []] }
#guard !checkRoot C_fer baseF RT0
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi, RT0] RZf) INq1) =
  "unproved (false, (2, 0))"

/-! ## Degenerate-witness rejections (not forgeries: `deg0_harmless`, `e0_harmless` show such a root
term contributes `0` to both the trace and the meaning, so accepting it would claim nothing false;
`checkRoot`'s `1 ≤ deg R` and `e ≠ 0` are a definitional choice, pinned by these guards) -/

/-- `deg R = 0` (`R = 1`, Bézout `1·1 + 0 = 1`): the zero ring, where every product check passes;
rejected as a degenerate witness. -/
def RTc : RootTerm := ⟨1, 1, 0, 1, [[pX], [], [], []], [0, 0, 0, 0], [[1], [], [], []], [0, 0, 0, 0]⟩
#guard (List.range 4).all fun k =>
  rzL (prodZ 4 MC_fer RTc.R RTc.u RTc.u') k == rzRed RTc.R [lget MC_fer.one k]
#guard !checkRoot C_fer baseF RTc
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi, RTc] RZf) INq1) =
  "unproved (false, (2, 0))"

/-- `e = 0`: rejected as a degenerate witness. -/
def RTe0 : RootTerm := { RTi with e := 0 }
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTi, RTe0] RZf) INq1) =
  "unproved (false, (2, 0))"

-- `R = 0` (Bézout fails).
#guard !checkRoot C_fer baseF { RTi with R := 0 }

/-- **Non-squarefree `R = (z² + 1)²` with a fake Bézout pair**: `u = x − z` is invertible modulo
`R` (`u⁻¹ = (x + z)(x² + z² + 2)/(x² + 1)²`), and with `e = 2` the trace (counting each root twice)
removes the residues exactly, so without the Bézout check the run would answer `integral` with the
false meaning `g = (1/2)·Σ_{distinct α} α/(x − α) = −1/(x² + 1)`. -/
def Rsq : PQ := ofList [1, 0, 2, 0, 1]
def RTsq : RootTerm :=
  ⟨Rsq, 1, 0, 2, [[pX, pC (-1)], [], [], []], [0, 0, 0, 0],
   [[pX ^ 3 + pC 2 * pX, pX ^ 2 + 2, pX, 1], [], [], []], [0, 0, 2, 0]⟩
-- every conjunct but Bézout holds
#guard (List.range 4).all fun k =>
  rzL (prodZ 4 MC_fer Rsq RTsq.u RTsq.u') k ==
    rzRed Rsq [lget MC_fer.one k * piPow (S_fer.fins.map (·.π)) RTsq.aexp']
#guard !checkRoot C_fer baseF RTsq
#guard (remGB 4 CEq1.c5.base [] [RTsq]).c.all (· == 0)
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTsq] RZf) INq1) =
  "unproved (false, (2, 0))"

/-- `u` vanishing at one root: `R = (z² + 1)(z − 1)`, `u = z − 1`: no inverse modulo `R`. -/
def R3 : PQ := ofList [-1, 1, -1, 1]
def RTv : RootTerm :=
  ⟨R3, pC (1/4) * ofList [-1, 0, -1] , 0, 1, [[pC (-1), 1], [], [], []], [0, 0, 0, 0],
   [[1], [], [], []], [0, 0, 0, 0]⟩
#guard !checkRoot C_fer baseF RTv

/-- A GI5a log term with `u = 0` on GI5b's path (beside the honest mixed log part of Q3). -/
def PCzero : PCert := ⟨[0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0]⟩
#guard tag5b (rischGC5b (fun _ =>
  mk5b C_fer baseF Gq3 BZs_q3 BZt_q3 [⟨1, Mxf, PCxf⟩, ⟨1, Mxf, PCzero⟩] [RTi] RZf) INq3) =
  "unproved (false, (2, 0))"

-- Shapes: a root term with three basis coordinates on a degree-4 curve.
#guard !checkRoot C_fer baseF { RTi with u := [[pX, pC (-1)], [], []] }
#guard !checkRoot C_fer baseF { RTi with aexp' := [0, 0, 1] }

-- A wrong inverse (`u⁻¹ = x + z` with `δ' = 1`).
#guard !checkRoot C_fer baseF { RTi with aexp' := [0, 0, 0, 0] }

/-- Wrong sign of the root sum (`u = x + z`, the conjugate pairing): the remainder is `−4/(x² + 1)`,
the run refuses (never `integral`). -/
def RTneg : RootTerm := { RTi with u := [[pX, 1], [], [], []], u' := [[pX, pC (-1)], [], [], []] }
#guard checkRoot C_fer baseF RTneg
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTneg] RZf) INq1) =
  "unproved (false, (2, 0))"

end Risch.GCInt

/-! # The review's guards (ADR 0043 review M-1 and nits, `~/scratch/review-adr43/a/RevTail.lean`,
verbatim from its namespace line) -/

namespace Risch.GCInt
open Risch.GC CompPoly


/-- **A curve-level root term:** `u = y·(x − z)` (basis coordinate 1), `u⁻¹ = −y³(x + z)/δ'` with
`δ' = (x − 1)(x + 1)(x² + 1)²` (`y⁴ = 1 − x⁴`). `Σ_{α²=−1} α·log u(α) = (Σα)·log y + Σ α·log(x − α)`,
so it is Q1's answer again, through `m3 1 3 0 = 1 − x⁴` and `dcoord` on the `y`-coordinate. -/
def RTy : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[], [pX, pC (-1)], [], []], [0, 0, 0, 0],
   [[], [], [], [-pX, pC (-1)]], [1, 1, 2, 0]⟩
#guard checkRoot C_fer baseF RTy
#guard (remGB 4 baseF [] [RTy]).c.all (· == 0)
def CEqy : GCert5b := mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTy] RZf
#guard tag5b (rischGC5b (fun _ => CEqy) INq1) = "integral/0/1"
-- its forged twin: an inverse with an extra `y` term (product off in coordinate 2 only)
#guard !checkRoot C_fer baseF { RTy with u' := [[], [1], [], [-pX, pC (-1)]] }
-- `u = y²·(x − z)`: `u⁻¹ = y²(x + z)/((x − 1)(x + 1)(x² + 1)²)` up to sign; `Σα·log y² = 0` again
def RTy2 : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[], [], [pX, pC (-1)], []], [0, 0, 0, 0],
   [[], [], [-pX, pC (-1)], []], [1, 1, 2, 0]⟩
#guard checkRoot C_fer baseF RTy2
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq1 BZs_q BZt_q [] [RTy2] RZf) INq1) =
  "integral/0/1"
-- a curve-level root term with a genuinely `y`-dependent log derivative: `u = y − z·x`?
-- (not used: its inverse needs a norm computation; RTy/RTy2 already reach m3 with i, j ≥ 1)

/-! ## `deg R = 0` and `e = 0` root terms contribute nothing (the meaning agrees): M2, M3 -/

-- `R = 1` beside the honest term: the trace contributes `0` (empty power-sum range)
#guard (ldTrace 4 baseF RTc).c.all (· == 0)
#guard (ldTrace 4 baseF { RTi with e := 0 }).c.all (· == 0)

/-! ## D > deg R coefficient lists and degree-1 root terms -/

-- a degree-1 root term `R = z − 1`, `u = x` (GI5a's `log x` as a root term) on Q3
def RTlin : RootTerm :=
  ⟨ofList [-1, 1], 0, 1, 1, [[pX], [], [], []], [0, 0, 0, 0], [[1], [], [], []], [0, 0, 0, 1]⟩
#guard checkRoot C_fer baseF RTlin
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gq3 BZs_q3 BZt_q3 [] [RTlin, RTi] RZf) INq3) =
  "integral/0/2"

end Risch.GCInt

/-! # Build additions (ADR 0043 v2, the build)

**T9 (the lead, 2026-11-20, review M-1): a root term whose `Σ α·log u(α)` is genuinely
`y`-dependent.** `u = y − z` over `R = z² + 1` on `x⁴ + y⁴ = 1`:
`Σ_{α²=−1} α·log(y − α) = i·log((y − i)/(y + i))`, which is not a function of `x` alone. Its
inverse comes from the norm: `(y − z)(−y³ − z·y² + y + z) = 1 − y⁴ = x⁴` modulo `z² + 1`, so
`u⁻¹ = (−y³ − z·y² + y + z)/x⁴`, over the listed fibre `x`. The integrand is
`g = Σ α·(y − α)′/(y − α) = −2y′/(y² + 1) = 2x³/(y³(y² + 1)) = (2y³ − 2y)/(x·(x⁴ − 1))`; its only
poles with nonzero residue are the two places over `x = 0` with `y = ±i` (`f0i`, residues `±4i`),
so GI5a refuses `residuesIrrational`. -/

namespace Risch.GCInt
open Risch.GC CompPoly

def RTyd : RootTerm :=
  ⟨Rz2, 1, ofList [0, -1/2], 1, [[0, pC (-1)], [1], [], []], [0, 0, 0, 0],
   [[0, 1], [1], [0, pC (-1)], [pC (-1)]], [0, 0, 0, 4]⟩
#guard checkRoot C_fer baseF RTyd
def INyd : GInput := ⟨C_fer, [0, pC (-2), 0, pC 2], pX * Ef⟩
def Gyd : BElt := ⟨[0, pC (-2), 0, pC 2], pX * Ef⟩
def CEyd : GCert5b := mk5b C_fer baseF Gyd BZs_xEf BZt_xEf [] [RTyd] RZf
-- GI5a alone refuses at the irrational place over `x = 0`
#guard tag5 (rischGC5 (fun _ => CEyd.c5) INyd) = "irrational (false, (3, 2))"
-- the remainder is exactly `0`, and GI5b answers `integral` with the root term
#guard (remGB 4 CEyd.c5.base [] [RTyd]).c.all (· == 0)
#guard tag5b (rischGC5b (fun _ => CEyd) INyd) = "integral/0/1"
-- controls: the conjugate pairing `u = y + z` (the sign of the log part flips) leaves `2g`
#guard checkRoot C_fer baseF { RTyd with u := [[0, 1], [1], [], []], u' := [[0, pC (-1)], [1], [0, 1], [pC (-1)]] }
#guard tag5b (rischGC5b (fun _ => mk5b C_fer baseF Gyd BZs_xEf BZt_xEf []
  [{ RTyd with u := [[0, 1], [1], [], []], u' := [[0, pC (-1)], [1], [0, 1], [pC (-1)]] }] RZf) INyd) =
  "unproved (false, (3, 2))"
-- a forged inverse, wrong only in the `y²` coordinate's `z`-part
#guard !checkRoot C_fer baseF { RTyd with u' := [[0, 1], [1], [0, 1], [pC (-1)]] }
-- the `y`-coordinates carry the value: dropping `u`'s `y` (so `u = −z`, a constant) is refused
-- (its inverse no longer matches)
#guard !checkRoot C_fer baseF { RTyd with u := [[0, pC (-1)], [], [], []] }

end Risch.GCInt

/-! # Corpus certificates for ADR 0045's reach (Rubi 1.1.3.2:3077–3078, 1.3.2:1598–1599): untrusted
data from `~/scratch/adr45/prod/` (`prod45.py`, hand-derived Hermite parts checked by `verify.py`),
verbatim except for four helpers already defined above (`finishG`, `qProd5`, `solveLin5`, `tag5`). -/

-- Generated by ~/scratch/adr45/prod/prod45.py (untrusted data for the checkers).

namespace Risch.GC

open CompPoly

def C_rb1 : Curve := ⟨3, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_rb1 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]⟩

def MC_rb1 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (-27 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_rb1 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_rb1 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_rb1_a0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ)], M := 32, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FW_rb10 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_rb1_a0], []⟩

def PW_rb1_ai : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/2 : ℚ)], cinv := ofList [(0 : ℚ), (2 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-3/4 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/48 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1152 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/4608 : ℚ)], (0 : PQ), (0 : PQ), ofList [(11/165888 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/221184 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)] }

def FW_rb11 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_rb1_ai], []⟩

def PW_rb1_ainf1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), ofList [(-154/6561 : ℚ)], (0 : PQ), ofList [(374/19683 : ℚ)], (0 : PQ), ofList [(-935/59049 : ℚ)], (0 : PQ), ofList [(21505/1594323 : ℚ)], (0 : PQ), ofList [(-55913/4782969 : ℚ)], (0 : PQ), ofList [(147407/14348907 : ℚ)], (0 : PQ)], M := 24, z0 := ofList [(-1179256/129140163 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_rb1_ainfw : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-154/6561 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (374/19683 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-935/59049 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (21505/1594323 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-55913/4782969 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (147407/14348907 : ℚ)], (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-1179256/129140163 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FWi_rb1 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_rb1_ainf1, PW_rb1_ainfw], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def S_rb1 : WSupp := ⟨[FW_rb10, FW_rb11], FWi_rb1⟩

def IA_rb1 : ℚ := (1 : ℚ)
def IC_rb1 : IrrCert := ⟨7, [([0, 0, 6], [3])]⟩

def C_rb2 : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_rb2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (1 : ℚ)]]⟩

def MC_rb2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_rb2 : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_rb2 : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_rb2_b0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(3/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-13/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(17/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_rb20 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_rb2_b0], []⟩

def PW_rb2_b1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(0 : ℚ), (2 : ℚ)], ofList [(0 : ℚ), (3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (1/4 : ℚ)], ofList [(0 : ℚ), (-1/16 : ℚ)], ofList [(0 : ℚ), (1/32 : ℚ)], ofList [(0 : ℚ), (-1/64 : ℚ)], ofList [(0 : ℚ), (1/128 : ℚ)], ofList [(0 : ℚ), (-5/1024 : ℚ)], ofList [(0 : ℚ), (9/2048 : ℚ)], ofList [(0 : ℚ), (-19/4096 : ℚ)], ofList [(0 : ℚ), (39/8192 : ℚ)], ofList [(0 : ℚ), (-149/32768 : ℚ)], ofList [(0 : ℚ), (269/65536 : ℚ)], ofList [(0 : ℚ), (-473/131072 : ℚ)], ofList [(0 : ℚ), (833/262144 : ℚ)], ofList [(0 : ℚ), (-11949/4194304 : ℚ)], ofList [(0 : ℚ), (21865/8388608 : ℚ)], ofList [(0 : ℚ), (-40559/16777216 : ℚ)], ofList [(0 : ℚ), (75659/33554432 : ℚ)], ofList [(0 : ℚ), (-282495/134217728 : ℚ)], ofList [(0 : ℚ), (527247/268435456 : ℚ)], ofList [(0 : ℚ), (-984887/536870912 : ℚ)]], M := 25, z0 := ofList [(0 : ℚ), (1844135/1073741824 : ℚ)], dinv := ofList [(0 : ℚ), (1/8 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_rb21 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_rb2_b1], []⟩

def PW_rb2_bm1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(2 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 4], [3])]⟩, α := ofList [(-1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(0 : ℚ), (-2 : ℚ)], ofList [(0 : ℚ), (3 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)], ofList [(0 : ℚ), (1/4 : ℚ)], ofList [(0 : ℚ), (1/16 : ℚ)], ofList [(0 : ℚ), (1/32 : ℚ)], ofList [(0 : ℚ), (1/64 : ℚ)], ofList [(0 : ℚ), (1/128 : ℚ)], ofList [(0 : ℚ), (5/1024 : ℚ)], ofList [(0 : ℚ), (9/2048 : ℚ)], ofList [(0 : ℚ), (19/4096 : ℚ)], ofList [(0 : ℚ), (39/8192 : ℚ)], ofList [(0 : ℚ), (149/32768 : ℚ)], ofList [(0 : ℚ), (269/65536 : ℚ)], ofList [(0 : ℚ), (473/131072 : ℚ)], ofList [(0 : ℚ), (833/262144 : ℚ)], ofList [(0 : ℚ), (11949/4194304 : ℚ)], ofList [(0 : ℚ), (21865/8388608 : ℚ)], ofList [(0 : ℚ), (40559/16777216 : ℚ)], ofList [(0 : ℚ), (75659/33554432 : ℚ)], ofList [(0 : ℚ), (282495/134217728 : ℚ)], ofList [(0 : ℚ), (527247/268435456 : ℚ)], ofList [(0 : ℚ), (984887/536870912 : ℚ)]], M := 25, z0 := ofList [(0 : ℚ), (1844135/1073741824 : ℚ)], dinv := ofList [(0 : ℚ), (1/8 : ℚ)], unif := [ofList [(1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_rb22 : FibreW := ⟨ofList [(1 : ℚ), (1 : ℚ)], [PW_rb2_bm1], []⟩

def PW_rb2_bi : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 2, c := ofList [(-1/8 : ℚ)], cinv := ofList [(-8 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (7/32 : ℚ)], (0 : PQ), ofList [(-39/2048 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-47/65536 : ℚ)], (0 : PQ), ofList [(-21/8388608 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (65/268435456 : ℚ)], (0 : PQ), ofList [(413/17179869184 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1343/549755813888 : ℚ)], (0 : PQ), ofList [(-35661/140737488355328 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (120493/4503599627370496 : ℚ)], (0 : PQ), ofList [(826887/288230376151711744 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-2875145/9223372036854775808 : ℚ)]], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)] }

def FW_rb23 : FibreW := ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_rb2_bi], []⟩

def PW_rb2_binf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(3/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-13/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(17/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_rb2 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_rb2_binf], []⟩

def S_rb2 : WSupp := ⟨[FW_rb20, FW_rb21, FW_rb22, FW_rb23], FWi_rb2⟩

def IA_rb2 : ℚ := (2 : ℚ)
def IC_rb2 : IrrCert := ⟨7, [([0, 4], [1])]⟩

def M_rb1_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ), (0 : ℤ)]⟩
def LC_rb1_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_rb2_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_rb2_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0, 0], hexp := [0, 0, 0, 0], gexp := [0, 0, 0, 0], L := [[], [], [], []], Linf := [] }

end Risch.GC

namespace Risch.GC
open CompPoly
def LCL_rb1_zero : LCert := { LC_rb1_zero with L := [[[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)]]], Linf := [[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]] }
def LCL_rb2_zero : LCert := { LC_rb2_zero with L := [[[(-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (1/2 : ℚ)]], [[(-1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ)]], [[(-1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
end Risch.GC

/-! # Rubi 1.1.3.2:3077–3078 and 1.3.2:1598–1599 through ADR 0032's run (and GI5a's wrapper)

Untrusted data above (`prod45.py`, `Linv45.lean`); the certificates below are hand-derived
(`verify.py` checks the antiderivatives with sympy) and finished by ADR 0035's Lean producers
(`finishG`, copied from `Test/Adr35Checks.lean`). -/

namespace Risch.GCInt

open Risch.GC CompPoly

/-! ## Producers copied from `Test/Adr35Checks.lean` (untrusted) -/

/-- ADR 0032's answer, as a tag. -/
def tagG {inp : GInput} : GResult inp → String
  | .integral _ => "integral"
  | .notElementary _ => "notElementary"
  | .refused r => s!"refused {repr r}"

/-- A residue-free certificate with Hermite part `h` and remainder `0` (`L(0)` for the bound). -/
def mkInt (C : Curve) (base : GCert) (g h : BElt) : GCert :=
  finishG C { base with g := g, hw := ⟨h, ⟨[], 1⟩, 1, 0⟩, k := 1, Q := [] }

/-! ## Curve 1: `w³ = x⁴(x² + 1)` (`w = x²·(1 + 1/x²)^{1/3}`), basis `{1, w/x, w²/x²}` -/

def T1 : PQ := pX ^ 4 * (pX ^ 2 + 1)

/-- `E·bᵢ′ = Mᵢᵢ·bᵢ`: `(w/x)′ = (3x² + 1)/(3x(x² + 1))·(w/x)`, `(w²/x²)′` twice that. -/
def DW1 : DerivW := ⟨pC 3 * pX * (pX ^ 2 + 1),
  [[0, 0, 0], [0, pC 3 * pX ^ 2 + 1, 0], [0, 0, pC 2 * (pC 3 * pX ^ 2 + 1)]]⟩

/-- `−f + (y/3)·f_y = x⁴(x² + 1)` (fibres `[x, x² + 1]`). -/
def COV1 : CoverW := ⟨[4, 1], [pC (-1)], [0, pC (1/3)]⟩

def base1 : GCert :=
  { a := IA_rb1, irr := IC_rb1, B := B_rb1, mc := MC_rb1, Bi := Bi_rb1, mci := MCi_rb1,
    s := S_rb1, A := (false, 0, 0), cov := COV1, dw := DW1, g := default, hw := default, k := 1,
    Q := [], qs := [], lc := LCL_rb1_zero, lin := .sol [] }

/-- **Rubi 1.1.3.2:3077.** `(1 + 1/x²)^{1/3}/x³ = w/x⁵`; `∫ = −(3/8)(x² + 1)·w/x⁴`
(Rubi: `−3(1 + x⁻²)^{4/3}/8`). -/
def IN3077 : GInput := ⟨C_rb1, [0, 1, 0], pX ^ 5⟩
def G3077 : BElt := ⟨[0, 1, 0], pX ^ 4⟩
def H3077 : BElt := ⟨[0, pC (-3) * (pX ^ 2 + 1), 0], pC 8 * pX ^ 3⟩
def CE3077 : GCert := mkInt C_rb1 base1 G3077 H3077

/-- **Rubi 1.1.3.2:3078.** `(1 + 1/x²)^{5/3}/x³ = w⁵/x¹³ = w²·x⁴(x² + 1)/x¹³`;
`∫ = −(3/16)(x² + 1)²·w²/x⁸` (Rubi: `−3(1 + x⁻²)^{8/3}/16`). -/
def IN3078 : GInput := ⟨C_rb1, [0, 0, T1], pX ^ 13⟩
def G3078 : BElt := ⟨[0, 0, pX ^ 2 + 1], pX ^ 7⟩
def H3078 : BElt := ⟨[0, 0, pC (-3) * (pX ^ 2 + 1) ^ 2], pC 16 * pX ^ 6⟩
def CE3078 : GCert := mkInt C_rb1 base1 G3078 H3078

/-! ## Curve 2: `w² = (x² − 1)²·x(x² + 1)` (`w = x(x² + 1)·y`), basis `{1, w/(x² − 1)}` -/

/-- `(w/(x² − 1))′ = (3x² + 1)/(2x(x² + 1))·w/(x² − 1)`. -/
def DW2 : DerivW := ⟨pC 2 * pX * (pX ^ 2 + 1), [[0, 0], [0, pC 3 * pX ^ 2 + 1]]⟩

/-- `−f + (y/2)·f_y = x(x − 1)²(x + 1)²(x² + 1)` (fibres `[x, x − 1, x + 1, x² + 1]`). -/
def COV2 : CoverW := ⟨[1, 2, 2, 1], [pC (-1)], [0, pC (1/2)]⟩

def base2 : GCert :=
  { a := IA_rb2, irr := IC_rb2, B := B_rb2, mc := MC_rb2, Bi := Bi_rb2, mci := MCi_rb2,
    s := S_rb2, A := (false, 0, 0), cov := COV2, dw := DW2, g := default, hw := default, k := 1,
    Q := [], qs := [], lc := LCL_rb2_zero, lin := .sol [] }

/-- **Rubi 1.3.2:1598 and 1599** (the same function: `x(1 + x²) = x + x³`).
`√((x² − 1)²/(x(x² + 1)))/(1 + x²) = w/(x(x² + 1)²)`; `∫ = −2w/((x² − 1)(x² + 1))`
(Rubi: `2x·√(…)/(1 − x²)`). -/
def IN1598 : GInput := ⟨C_rb2, [0, 1], pX * (pX ^ 2 + 1) ^ 2⟩
def G1598 : BElt := ⟨[0, pX ^ 2 - 1], pX * (pX ^ 2 + 1) ^ 2⟩
def H1598 : BElt := ⟨[0, pC (-2)], pX ^ 2 + 1⟩
def CE1598 : GCert := mkInt C_rb2 base2 G1598 H1598

/-! ## Curve-level checks -/

#guard checkCurveG IN3077 base1
#guard checkCurveG IN1598 base2
#guard checkDeriv C_rb1 B_rb1 DW1
#guard checkDeriv C_rb2 B_rb2 DW2

/-! ## The answers -/

#guard tagG (rischGC (fun _ => CE3077) IN3077) = "integral"
#guard tagG (rischGC (fun _ => CE3078) IN3078) = "integral"
#guard tagG (rischGC (fun _ => CE1598) IN1598) = "integral"
#guard tag5 (rischGC5 (fun _ => ⟨CE3077, default, [], default⟩) IN3077) = "integral/0"
#guard tag5 (rischGC5 (fun _ => ⟨CE3078, default, [], default⟩) IN3078) = "integral/0"
#guard tag5 (rischGC5 (fun _ => ⟨CE1598, default, [], default⟩) IN1598) = "integral/0"
-- the remainder is `0` and `D∞ = 0`; the linear system's solution is the zero vector
#guard (match CE3077.lin with | .sol cs => cs.all (· == 0) | _ => false)
#guard (match CE1598.lin with | .sol cs => cs.all (· == 0) | _ => false)

/-! ## Negative controls (CLAUDE.md rules 9, 9b) -/

-- A wrong source numerator (`2w/x⁵`) with 3077's certificate: `sourceMismatch`.
#guard tagG (rischGC (fun _ => CE3077) ⟨C_rb1, [0, 2, 0], pX ^ 5⟩) = "refused Risch.GCInt.GRefuse.sourceMismatch"
-- 3078's input with 3077's certificate: `sourceMismatch`.
#guard tagG (rischGC (fun _ => CE3077) IN3078) = "refused Risch.GCInt.GRefuse.sourceMismatch"
-- A forged Hermite part (`−1/2` in place of `−3/8`): `hermiteRejected`.
#guard tagG (rischGC (fun _ => mkInt C_rb1 base1 G3077 ⟨[0, pC (-1) * (pX ^ 2 + 1), 0], pC 2 * pX ^ 3⟩)
  IN3077) = "refused Risch.GCInt.GRefuse.hermiteRejected"
-- Forgery: `g.d = x⁵` copied from the input's `den` while the coordinates `[0, 1, 0]` are over the
-- basis element `w/x` (so `g` claims `w/x⁶`): the source check catches it.
#guard tagG (rischGC (fun _ => mkInt C_rb1 base1 ⟨[0, 1, 0], pX ^ 5⟩ H3077) IN3077) =
  "refused Risch.GCInt.GRefuse.sourceMismatch"
-- Forgery: the honest `h`, and the "remainder" `w/x⁵` claimed squarefree-denominator with a
-- Bézout pair (it is not: `x⁵`): `hermiteRejected`.
#guard tagG (rischGC (fun _ => finishG C_rb1 { base1 with g := G3077, hw := ⟨⟨[], 1⟩, ⟨[0, 1, 0], pX ^ 4⟩, 1, 0⟩ }) IN3077) = "refused Risch.GCInt.GRefuse.hermiteRejected"
-- Curve-level: drop the fibre over `x² + 1` (a bad prime unlisted): `notCurve`.
#guard tagG (rischGC (fun _ => { CE3077 with s := ⟨[FW_rb10], FWi_rb1⟩, cov := ⟨[4], [pC (-1)], [0, pC (1/3)]⟩ })
  IN3077) = "refused Risch.GCInt.GRefuse.notCurve"
-- 3078: a wrong source numerator (`x⁵(x² + 1)` in place of `x⁴(x² + 1)`).
#guard tagG (rischGC (fun _ => CE3078) ⟨C_rb1, [0, 0, pX * T1], pX ^ 13⟩) =
  "refused Risch.GCInt.GRefuse.sourceMismatch"
-- 3078: a forged Hermite part (sign flipped).
#guard tagG (rischGC (fun _ => mkInt C_rb1 base1 G3078 ⟨[0, 0, pC 3 * (pX ^ 2 + 1) ^ 2], pC 16 * pX ^ 6⟩)
  IN3078) = "refused Risch.GCInt.GRefuse.hermiteRejected"

-- 1598: a wrong source numerator (`w/(x(x² + 1))`, one factor `x² + 1` short).
#guard tagG (rischGC (fun _ => CE1598) ⟨C_rb2, [0, 1], pX * (pX ^ 2 + 1)⟩) =
  "refused Risch.GCInt.GRefuse.sourceMismatch"
-- 1598: a forged Hermite part (Rubi's antiderivative with the wrong sign: `+2w/(x⁴ − 1)`).
#guard tagG (rischGC (fun _ => mkInt C_rb2 base2 G1598 ⟨[0, pC 2], pX ^ 2 + 1⟩) IN1598) =
  "refused Risch.GCInt.GRefuse.hermiteRejected"
-- 1598: the derivative matrix forged (`M₁₁ = 3x² − 1`): `hermiteRejected` (`checkDeriv` fails).
#guard tagG (rischGC (fun _ => { CE1598 with dw := ⟨pC 2 * pX * (pX ^ 2 + 1), [[0, 0], [0, pC 3 * pX ^ 2 - 1]]⟩ })
  IN1598) = "refused Risch.GCInt.GRefuse.hermiteRejected"
-- 1598: an unlisted singular fibre (drop `x − 1`; cover exponents adjusted): `notCurve`.
#guard tagG (rischGC (fun _ => { CE1598 with s := ⟨[FW_rb20, FW_rb22, FW_rb23], FWi_rb2⟩, cov := ⟨[1, 2, 1], [pC (-1)], [0, pC (1/2)]⟩ }) IN1598) = "refused Risch.GCInt.GRefuse.notCurve"
-- 1598 through GI5a's wrapper: the forged Hermite part is passed through as ADR 0032's refusal.
#guard tag5 (rischGC5 (fun _ => ⟨mkInt C_rb2 base2 G1598 ⟨[0, pC 2], pX ^ 2 + 1⟩, default, [], default⟩) IN1598)
  = "base Risch.GCInt.GRefuse.hermiteRejected"

end Risch.GCInt

/-! # ADR 0045's tests (draft v1): routing to the general-curve runs -/

namespace Risch.GCRoute.Tests

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.GC Risch.GCInt Risch.GCRoute CompPoly

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def prF0 : ProducerF := fun _ => none
def prG0 : ProducerGC := fun _ => none
/-- `A^c` as the corpus's sugar writes it. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))

/-- The route an answer took. -/
def kind6 {e : Expr} : Routed6 e → String
  | .base r => if gcTrigger r then "base rootOverLog" else
      match r.verdict with | some b => s!"base verdict {b}" | none => "base other"
  | .gc _ _ _ r => s!"gc {tag5b r}"

def lx (p : PQ) : Lvl 0 := Frac.ofP p

/-! ## GC-D1: arithmetic modulo `wⁿ − T` -/

#guard wRed 3 (lx (pX ^ 2)) [0, 0, 0, 1] == [lx (pX ^ 2), 0, 0]          -- w³ ≡ T
#guard wRed 3 (lx (pX ^ 2)) [0, 0, 0, 0, 1] == [0, lx (pX ^ 2), 0]       -- w⁴ ≡ T·w
#guard wRed 3 (lx (pX ^ 2)) [0, 0, 0, 0, 0, 0, 1] == [lx (pX ^ 4), 0, 0] -- w⁶ ≡ T²
#guard wRed 3 (lx (pX ^ 2)) [1] == [1, 0, 0]                              -- canonical length
#guard wRed 0 (lx pX) [1] == []
#guard wMul [1, 1] [1, 1] == [1, 2, 1]
#guard wZero 3 (lx (pX ^ 2)) [-(lx (pX ^ 2)), 0, 0, 1]                   -- w³ − T ≡ 0
#guard !wZero 3 (lx (pX ^ 2)) [0, 0, 0, 1]

/-! ## Rubi 1.1.3.2:3077–3078: `(1 + x⁻²)^{k/3}/x³` on `w³ = x⁴(x² + 1)` -/

def e3077 : Expr := .mul (rpow (.add (.rat 1) (.zpow .x (-2))) (1/3)) (.zpow .x (-3))
def e3078 : Expr := .mul (rpow (.add (.rat 1) (.zpow .x (-2))) (5/3)) (.zpow .x (-3))
/-- Eisenstein's witness: `π = x² + 1`, `U = x⁴`, `1·π − (x/2)·π′ = 1`, `(1 − x²)·π + 1·U = 1`. -/
def st3077 : GCStored := ⟨[0, 1, 0], pX ^ 5, pX ^ 2 + 1, pX ^ 4, 1, ofList [0, -1/2],
  1 - pX ^ 2, 1⟩
def st3078 : GCStored := { st3077 with num := [0, 0, T1], den := pX ^ 13 }

#guard (toXY e3077).any fun p => (curveOf p).low == C_rb1.low && p.n == 3
#guard (toXY e3077).any fun p => checkSrcGC p st3077 && checkDegGC p st3077
#guard (toXY e3078).any fun p => checkSrcGC p st3078 && checkDegGC p st3078
#guard (toXY e3077).any fun p => (inpOf p st3077).num == IN3077.num
-- forgeries of the stored integrand (rule 9b)
#guard (toXY e3077).any fun p => !checkSrcGC p { st3077 with num := [0, 2, 0] }
#guard (toXY e3077).any fun p => !checkSrcGC p { st3077 with den := pX ^ 4 }
#guard (toXY e3077).any fun p => !checkSrcGC p { st3077 with num := [0, 1] }   -- short
#guard (toXY e3077).any fun p => !checkSrcGC p st3078                          -- 3078's
#guard (toXY e3078).any fun p => !checkSrcGC p st3077
#guard (toXY e3077).any fun p => !checkSrcGC p { st3077 with num := [0, 0, 0], den := 0 }
-- forgeries of Eisenstein's witness: `x` has multiplicity 4 (no Bézout pair exists), `π = 1`
-- (degenerate), `U` off, `π` not squarefree
#guard (toXY e3077).any fun p => !checkDegGC p
  { st3077 with pi := pX, U := pX ^ 3 * (pX ^ 2 + 1), s := 0, t := 1, u := 0, v := 0 }
#guard (toXY e3077).any fun p => !checkDegGC p
  { st3077 with pi := 1, U := curveT p, s := 1, t := 0, u := 1, v := 0 }
#guard (toXY e3077).any fun p => !checkDegGC p { st3077 with U := pX ^ 3 }
#guard (toXY e3077).any fun p => !checkDegGC p
  { st3077 with pi := (pX ^ 2 + 1) ^ 2, U := pX ^ 4 * (pX ^ 2 + 1) ^ 0 }

/-! ## Rubi 1.3.2:1598–1599: a square root with a denominator, on `w² = (x² − 1)²·x·(x² + 1)` -/

def a1598 : Expr := .mul (.zpow (.add (.zpow .x 2) (.rat (-1))) 2)
  (.inv (.mul .x (.add (.rat 1) (.zpow .x 2))))
def e1598 : Expr := .mul (rpow a1598 (1/2)) (.inv (.add (.rat 1) (.zpow .x 2)))
def e1599 : Expr := .mul (rpow (.mul (.zpow (.add (.rat (-1)) (.zpow .x 2)) 2)
  (.inv (.add .x (.zpow .x 3)))) (1/2)) (.inv (.add (.rat 1) (.zpow .x 2)))
/-- `π = x`, `U = (x² − 1)²(x² + 1)`, `0·π + 1·π′ = 1`, `−(x⁵ − x³ − x)·π + 1·U = 1`. -/
def st1598 : GCStored := ⟨[0, 1], pX * (pX ^ 2 + 1) ^ 2, pX, (pX ^ 2 - 1) ^ 2 * (pX ^ 2 + 1), 0, 1,
  -(pX ^ 5 - pX ^ 3 - pX), 1⟩

#guard (toXY e1598).any fun p => (curveOf p).low == C_rb2.low && p.n == 2
#guard (toXY e1598).any fun p => checkSrcGC p st1598 && checkDegGC p st1598
#guard (toXY e1599).any fun p => checkSrcGC p st1598 && checkDegGC p st1598
/-- A forged witness: `x − 1` is a double root of `T` (so no `u, v` exist). -/
def st1598d : GCStored :=
  { st1598 with pi := pX - 1, U := (pX - 1) * (pX + 1) ^ 2 * (pX ^ 3 + pX), s := 1, t := 0, u := 0, v := 0 }
#guard (toXY e1598).any fun p => !checkDegGC p st1598d

/-! ## Review-of-mutation guards (the first mutation run's survivors M4, M6, M11, M14) -/

/-- M11's forgery: `π = (x² − 1)²` is coprime to `T/π` (a valid `u, v`) but not squarefree, so it
gives no simple root; only the squarefree Bézout pair refuses it (no `s, t` exist). -/
def st1598sq : GCStored := ⟨[0, 1], pX * (pX ^ 2 + 1) ^ 2, (pX ^ 2 - 1) ^ 2, pX ^ 3 + pX, 0, 0,
  ofList [1, 0, 3/4], ofList [0, 5/4, 0, -3/4]⟩
#guard (toXY e1598).any fun p => !checkDegGC p st1598sq
#guard (pX ^ 2 - 1) ^ 2 * ofList [1, 0, 3/4] + (pX ^ 3 + pX) * ofList [0, 5/4, 0, -3/4] == 1
/-- M14's forgery: `π = x + 5`, `U = 1`, both Bézout pairs valid, but `π·U ≠ T`. -/
def stOff : GCStored := { st3077 with pi := pX + 5, U := 1, s := 0, t := 1, u := 0, v := 1 }
#guard (toXY e3077).any fun p => !checkDegGC p stOff
-- M6: an inverse of a value `≡ 0` modulo `w³ − T` (`y³ − a` on 3077's curve) is refused.
#guard (fracGC 3 (lx T1) (lx (pX ^ 2)) (.inv (.add (.pow .y 3)
  (.neg (.add (.rat 1) (.inv (.pow .x 2))))))).isNone
#guard (fracGC 3 (lx T1) (lx (pX ^ 2)) (.inv (.pow .y 3))).isSome   -- its honest twin
/-- M4: a radicand over `exp(x)` (`toXY`'s route `sub`): `√(1 + eˣ)`. Its source is `y` alone, so
only `kind = g0` stops the curve being misread as `w² = 1 + x`. -/
def eSub : Expr := rpow (.add (.rat 1) (.exp .x)) (1/2)
def stSub : GCStored := ⟨[0, 1], 1, pX + 1, 1, 0, 1, 0, 1⟩
#guard (toXY eSub).any fun p => p.kind != .g0 && checkDegGC p stSub && !checkSrcGC p stSub
/-- A trigger with `toXY e = none`: two radicands (1.1.1.3:1434's shape). -/
def e1434 : Expr := .mul .x (.mul (rpow (.add (.rat 1) (.neg .x)) (-1/3)) (rpow (.add (.rat 2) (.neg .x)) (-1/3)))
#guard (toXY e1434).isNone
#guard kind6 (routeExpr6 pr0 pr20 prF0 prG0 e1434) = "base rootOverLog"

/-! ## The producer (untrusted) and the routed answers -/

def CE3077b : GCert5b := only5 ⟨CE3077, default, [], default⟩
def CE3078b : GCert5b := only5 ⟨CE3078, default, [], default⟩
def CE1598b : GCert5b := only5 ⟨CE1598, default, [], default⟩

/-- The producer: the first stored part whose source check passes. -/
def prGC : ProducerGC := fun p =>
  [(st3077, CE3077b), (st3078, CE3078b), (st1598, CE1598b)].find? fun sc => checkSrcGC p sc.1

#guard kind6 (routeExpr6 pr0 pr20 prF0 prG0 e3077) = "base rootOverLog"
#guard kind6 (routeExpr6 pr0 pr20 prF0 prGC e3077) = "gc gi5a integral/0"
#guard kind6 (routeExpr6 pr0 pr20 prF0 prGC e3078) = "gc gi5a integral/0"
#guard kind6 (routeExpr6 pr0 pr20 prF0 prGC e1598) = "gc gi5a integral/0"
#guard kind6 (routeExpr6 pr0 pr20 prF0 prGC e1599) = "gc gi5a integral/0"
#guard (routeExpr6 pr0 pr20 prF0 prGC e3077).verdict = some true
-- controls: a forged stored part, a forged certificate, a failing Eisenstein witness: `base`
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some ({ st3077 with num := [0, 2, 0] }, CE3077b))
  e3077) = "base rootOverLog"
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (st3077, CE3078b)) e3077) = "base rootOverLog"
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some ({ st3077 with U := pX ^ 3 }, CE3077b))
  e3077) = "base rootOverLog"

/-! ## Fermat `x⁴ + y⁴ = 1` (ADR 0035's and ADR 0043's data): GI5a and GI5b answers -/

def yF : Expr := rpow (.add (.rat 1) (.neg (.zpow .x 4))) (1/4)
def ExF : Expr := .add (.zpow .x 4) (.rat (-1))
/-- **F1**: `(x⁴ − 1 − y − y² − y³)/(x·(x⁴ − 1))` (GI5a: `log(y − 1)`). -/
def eF1 : Expr := .mul (.add ExF (.neg (.add yF (.add (.zpow yF 2) (.zpow yF 3)))))
  (.inv (.mul .x ExF))
/-- **RTyd**: `(2y³ − 2y)/(x·(x⁴ − 1))` (GI5b: a `y`-dependent root term). -/
def eYd : Expr := .mul (.add (.mul (.rat 2) (.zpow yF 3)) (.mul (.rat (-2)) yF)) (.inv (.mul .x ExF))
/-- **F6**: `y/x` (irrational residues; GI5b without root terms refuses). -/
def eF6 : Expr := .mul yF (.inv .x)
/-- `π = T = 1 − x⁴`, `U = 1`, `1·π − (x/4)·π′ = 1`, `0·π + 1·U = 1`. -/
def stF : GCStored := ⟨[], 1, 1 - pX ^ 4, 1, 1, ofList [0, -1/4], 0, 1⟩
def stF1 : GCStored := { stF with num := [Ef, pC (-1), pC (-1), pC (-1)], den := pX * Ef }
def stYd : GCStored := { stF with num := [0, pC (-2), 0, pC 2], den := pX * Ef }
def stF6 : GCStored := { stF with num := [0, 1, 0, 0], den := pX }

#guard (toXY eF1).any fun p => (curveOf p).low == C_fer.low && checkSrcGC p stF1 && checkDegGC p stF1
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stF1, only5 CEf1)) eF1) = "gc gi5a integral/1"
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stYd, CEyd)) eYd) = "gc integral/0/1"
#guard (routeExpr6 pr0 pr20 prF0 (fun _ => some (stYd, CEyd)) eYd).verdict = some true
/-- **Q4**: `−2/(x² + 1) − y/(x⁴ − 1)` (GI5b: `notElementary`, the root term exhibited). -/
def eQ4 : Expr := .add (.mul (.rat (-2)) (.inv (.add (.zpow .x 2) (.rat 1)))) (.neg (.mul yF (.inv ExF)))
def stQ4 : GCStored := { stF with num := [ofList [2, 0, -2], pC (-1), 0, 0], den := Ef }
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stQ4, CEq4)) eQ4) = "gc notElementary/0/1"
#guard (routeExpr6 pr0 pr20 prF0 (fun _ => some (stQ4, CEq4)) eQ4).verdict = some false
-- GI5b's refusal (no log part exhibited) gives the report back
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stF6, only5 CEf6)) eF6) = "base rootOverLog"
-- the right certificate for the wrong integrand: the source check refuses
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stYd, CEyd)) eF1) = "base rootOverLog"

/-! ## Conservativity: a verdict of `routeExpr5` is kept, whatever the producer -/

def eRat : Expr := .inv (.add (.zpow .x 2) (.rat 1))
#guard kind6 (routeExpr6 pr0 pr20 prF0 prGC eRat) = "base verdict true"
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stF1, only5 CEf1)) eRat) = "base verdict true"

end Risch.GCRoute.Tests

/-! # The review's guards (ADR 0045 review L-1 and a nit, `~/scratch/review-adr45/a/RevTail.lean`,
verbatim from its namespace line) -/

namespace Risch.GCRoute.Tests
open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.GC Risch.GCInt Risch.GCRoute CompPoly

/-- **A routed `notElementary` through GI5a's pass-through (ADR 0032's inconsistency vector):**
P8, `(1 + x⁴)^{−1/3} = y²/(1 + x⁴)` on the Picard curve `w³ = 1 + x⁴`. -/
def eP8 : Expr := rpow (.add (.rat 1) (.zpow .x 4)) (-1/3)
def stP8 : GCStored := ⟨[0, 0, 1], Ep, Ep, 1, 1, ofList [0, -1/4], 0, 1⟩
#guard (toXY eP8).any fun p => (curveOf p).low == C_pic5.low && checkSrcGC p stP8 && checkDegGC p stP8
#guard kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (stP8, only5 CEp8)) eP8) = "gc gi5a notElementary/0"
#guard (routeExpr6 pr0 pr20 prF0 (fun _ => some (stP8, only5 CEp8)) eP8).verdict = some false

/-- Route `sub log`: `√(1 + log x)`; its source is `y` alone, so only `kind = g0` refuses. -/
def eSubL : Expr := rpow (.add (.rat 1) (.log .x)) (1/2)
#guard (toXY eSubL).any fun p => p.kind != .g0 && checkDegGC p stSub && !checkSrcGC p stSub

end Risch.GCRoute.Tests
```
