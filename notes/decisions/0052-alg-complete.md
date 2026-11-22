# ADR 0052: the complete algebraic integrator over `ℚ(x)`: the target theorem, the `K`-generic curve stack, and F1 (factorization over `ℚ` with completeness)

**Status:** **signed off** (the lead, 2026-11-21), as draft v3 (`57e25d89`), unchanged.
- v1 (`ca7c266b`) was reviewed (`notes/reviews/2026-11-21-adr52.md`); v2 folded in the findings.
- v2 (`0dd3b166`) was re-reviewed (`notes/reviews/2026-11-21-adr52-rereview.md`); v3 resolved it.
- v3 had a targeted check (`notes/reviews/2026-11-21-adr52-check.md`): the five fixes landed, no
  blocker. Its one finding is the text scan's evasions (rule R2 (a)'s enforcement, not the ADR).
- **The sign-off (the lead, 2026-11-21), verbatim:**

> ADR 0052 is signed off. Copy ~/scratch/review-adr52v3/REPORT.md
> verbatim into notes/reviews/ with the provenance check; record the
> sign-off; merge the ADR docs-only under the lock. Don't merge
> preflight-no-implemented-by: the main session is replacing the scan
> with a Lean-side check. Start F1's build (computable factorization
> over ℚ with completeness), under its stop triggers; stop for
> trust-base sign-off before the gate.
- **Rule R2 (a)'s enforcement:** `preflight-no-implemented-by` is not merged. The main session is
  replacing the text scan with a Lean-side check (later obligations).
- **Number:** reserved on `main` (`e7d121e8`, rule 14b).
- **Branch:** `adr52-alg-complete` (`~/scratch/wt-adr52`).
- **Basis:**
  - the scoping report `~/scratch/scope-algcomplete/REPORT.md`, with its four audits;
  - the spike `~/scratch/spike-nfcheck/REPORT.md`;
  - the lead's decisions of 2026-11-21 (below).
- **Lean draft:** Appendix A (`~/scratch/adr52/v3/Draft.lean`, verbatim). It compiles: 0 errors,
  9 `sorry` (one per unproved statement). Proved in the draft: A-S4 (immediate since v3), B-S1 and
  B-S2 (from F1's instances), and B-S3 (in full).
- **Tests:** Appendix B (`~/scratch/adr52/v3/TestsBody.lean`, verbatim): 45 `#guard`s, 21
  `example`s and 3 test theorems, all passing.
- **Mutation spec:** `notes/decisions/0052-mutants.json` (a copy of
  `~/scratch/adr52/v3/mutants.json`).
- **Trust-base change (signed off by the lead, 2026-11-21):** `scripts/check_no_implemented_by.py`
  in pre-flight, on branch `preflight-no-implemented-by` (rule R2; §"Changes in draft v3").

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## F1 build status (2026-11-21, branch `f1-factor`)

**F1 is built: all six statements are proved**, with no `sorry`, and the axiom audit passes
(`propext`, `Classical.choice`, `Quot.sound`). It awaits the lead's sign-off of its trust-base
additions before the gate (the lead: "stop for trust-base sign-off before the gate").

- **The definitions are in the library, verbatim from Appendix A:**
  - A-D1–A-D6 and A-S4 in `Risch/AlgC/Spec.lean`;
  - B-D1–B-D3 and B-S3 in `Risch/AlgC/Interfaces.lean`;
  - F-D1–F-D7 in `Risch/Fac/Defs.lean`;
  - F-D8, B-S1 and B-S2 in `Risch/Fac/Instances.lean`.

  A-S1–A-S3 are W8's, as planned.
- **The proofs:**
  - F1a: F-S1 `berlekamp_spec` (`RRef.lean`, `BerlekampAlg.lean`, `BerlekampSplit.lean`), F-S2
    `rabinWit_complete` (`Rabin.lean`), F-S3 `henselAll_spec` (`Hensel.lean`, `ZList.lean`);
  - F1b: F-S4 `zcertOf_complete` (`ZCertComplete.lean`: Bertrand, the resultant's Bézout identity,
    ADR 0033's `checkLift_of`);
  - F1c: F-S5 `factorQ_spec` and F-S6 `factorQ_certified` (`Recombine.lean`: Zassenhaus
    recombination's completeness by minimality and exhaustion, ADR 0033's `eq_candidate` re-indexed;
    `FactorQ.lean`: unscaling as `scaleRoots (1/D)`, Yun's monicity corollary).
- **The later obligations met:** the resultant bridge and Bertrand's import (F1b), Yun's monicity
  (`yun_monic`, F1c), multi-factor Hensel uniqueness (through ADR 0033's `hensel_step`).
- **Size:** about 4,070 library lines (`Risch/AlgC` 283, `Risch/Fac` 3,786), inside the calibrated
  estimate (3,500–8,000); no stop trigger reached.
- **Tests:**
  - `Test/Adr52.lean`, Appendix B verbatim: 3.6 s, 4.5 GB in `run_tests.py`;
  - `Test/Adr52Statements.lean`, the statement check of item 14: every signed-off statement in the
    library verbatim (`type_of%`, `#same_binders`), and every definition pinned. 3.0 s, 4.5 GB.
- **For sign-off (trust base):**
  - `Test/Adr52Statements.lean`;
  - its negative control `scripts/test_adr52_statements.py` (23 perturbations fail, 2 honest copies
    pass);
  - their registration in `ci.yml`'s trust-base step and `fullsuite.sh`.

## The lead's decisions (2026-11-21), verbatim

On the scoping report:

> Decisions: (1) the target theorem works over the curve's actual constant field (no
> absolute-irreducibility assumption); a milestone may restrict its scope explicitly in its
> statements, with the general case scheduled; (2) the answer's constants from the splitting field
> of the residues, as Trager; (3) totality is semantic; untrusted fast paths stay as checked hints;
> (4) algebraic integrands only (mixed is S3–S7). Order agreed. Start with: (a) a short spike
> checking that the existing checkers can run over a number field, then an ADR signing off the
> target theorem and making the curve stack generic over number fields up front; (b) computable
> factorization over ℚ with completeness. Read the sources first (Trager pp. 43–48, Hess,
> Pohst–Zassenhaus, a Puiseux reference, all in ~/sources-local/ where available; implement from
> the papers, never from GPL code). Report after the spike; stop.

On the spike:

> Agreed: the curve stack generic over a computable field K (ℚ and number fields), with
> irreducibility certificates over K (today's ℚ certificates kept as a fast path), realizations
> carrying K's embedding, torsion via K ↪ ℚ_p; the constant field explicit. Leave the performance
> choice to the ADR (integer coordinates with a common denominator is the natural fit, as the flat
> field did; completeness comes first). Now: draft the target-theorem ADR (with the K-generic stack
> as its foundation and the spike's split-fibre finding as the reason irreducibility over K is
> load-bearing), and start computable factorization over ℚ with completeness, which
> K-factorization (Trager's norm method) will build on. Full checklist; stop for my review brief on
> the ADR.

## The lead's direction on the review (2026-11-21), verbatim

> ADR 0052 review: copy ~/scratch/review-adr52/REPORT.md verbatim into notes/reviews/ with the
> provenance check. v2: H-1 add 1 ≤ natDegree to F-S1, with the f = 1 degenerate row. M-1 require
> in the integral clause that a.μ is monic and irreducible over ℚ, certified by a ZCert in the
> answer checked by checkIrrZ, plus a proofs-on mutant and a failure-site row. M-2 a sign-off rule:
> a milestone's scope S is a predicate on the input alone, never referring to a run, producer or
> oracle; the run-defined scope as a negative example beside the empty scope. M-3 the headline and
> every milestone are about a specific computable def; the statement check enforces it
> (#eval/#guard on the run). M-4 IrrCertSystem carries produce : Poly K → W with check g (produce
> g) = true for monic irreducible g; B-S1 via zcertOf; state now that F2 supplies a factorization
> over K. L-1 nonzero denominators for v and the uᵢ in the integral clause. L-2 refusal reasons
> with a checked meaning (.reducible → ¬ Irreducible; .outOfScope only for valid inputs). L-3
> zcertAt uses the lifts as facs. L-4 the GCL citations (Theorem 6.4's role; Algorithm 8.6 on p.
> 356; the bound from Mignotte/ADR 0033). Record the informational items as later obligations (W4
> for Valid; Schur-type degree-1 primes; the resultant bridge and Bertrand's import; Yun's
> monicity; the semantic sanity test as a recorded stand-in). Fold in the interface principle sent
> earlier. Re-run the checklist; push; stop for a targeted re-review.

## The lead's interface principle (2026-11-21), verbatim

> The interface principle, to fold into ADR 0052 v2 before the re-review: every algorithmic
> service the algebraic case needs (factorization over a field, irreducibility certificates,
> integral bases, places, Riemann–Roch spaces, normal forms) is specified as a Lean interface
> stating its contract, correctness and completeness, with a computable producer where the service
> finds something; the Risch code depends only on these interfaces; our implementations are
> instances. So any other verified implementation (a future Mathlib one, a formalized port of
> another system's algorithms) can be swapped in, our implementations can be upstreamed, and
> untrusted accelerators can implement the same interface with checked output. IrrCertSystem and
> FactorSystem are already of this shape: state F1's factorQ through FactorSystem ℚ as the first
> instance, and record the principle as a decision governing all later services. Push, then stop:
> the targeted re-review will start.

## The lead's direction on the re-review (2026-11-21), verbatim

> ADR 0052 re-review: copy ~/scratch/review-adr52v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check. v3: H-1 .outOfScope
> means ¬ S inp (AlgRefuse.Meaning takes S; CompleteOn passes its own);
> the other meanings kept; completeOn_decides_irreducible restricted to
> S as a regression test; refuseComp satisfying the meanings on the
> empty scope; P11 and the W4 obligations row updated. M-1 (a) no
> declaration in Risch/ carries @[implemented_by] or @[extern], enforced
> by a preflight scan (trust-base change, signed off by me now;
> speed-ups only via @[csimp]); (b) the statement check runs the run on
> valid in-scope inputs with non-refused answers (an integral and a
> notElementary where the scope has them); the runIB bypass as a
> permanent control. M-2 R2 extended to interface instances (computable
> defs, #guarded through the interface on real inputs); F2's obligation
> stated as (P : PQ) → [Fact (Irreducible (toPoly P))] → FactorSystem
> (NF P), computable, likewise IrrCertSystem; note IrrCertSystem is
> derivable from FactorSystem; classicalIrr as a control. L-1 Holds
> requires (toPoly a.μ).Monic ∧ Irreducible (toPoly a.μ) directly; drop
> μcert from the meaning; A-S4 immediate. L-2 each milestone exhibits
> valid in-scope inputs its run answers. Re-run the checklist; push;
> stop for a short targeted check of these five items.

## Changes in draft v3

| finding | change | where |
|---|---|---|
| H-1 | `AlgRefuse.Meaning` takes the scope `S`: `.outOfScope` means `¬ S inp`, and `CompleteOn.refused_meaning` passes its own `S`. The other meanings are unchanged. So a milestone decides `Valid` only on its scope, and at `S = ⊤` `.outOfScope` is never true. Tests: `completeOn_decides_irreducible` restricted to `S inp` (the regression test); `refuseComp` saying `.outOfScope` on the reducible `y² = 0` (its other side); the computable `refuseComp` complete on the empty scope; the always-`.outOfScope` run refuted on `S = ⊤`. P11 re-anchored; new P14, P16 | A-D3, A-D6; decision 1; later obligations (W4 row); Appendix B |
| M-1 (a) | rule R2: no declaration in `Risch/` carries `@[implemented_by]` or `@[extern]`; speed-ups only by `@[csimp]`. Enforced by `scripts/check_no_implemented_by.py` in `scripts/ci_local/preflight.sh` (the trust-base change, signed off by the lead now), with self-test cases 10–12 in `scripts/test_preflight.sh`. Case 10, the re-review's `runIB` in a `Risch/` file, is the permanent control. The Lean bypass is also kept in Appendix B as a record | decision 1; A-D6's docstring; branch `preflight-no-implemented-by` |
| M-1 (b) | rule R2: the statement check `#guard`s the run on valid in-scope inputs with non-refused answers, an `integral` and a `notElementary` wherever the scope has them | decision 1; A-D6's docstring; item 14 |
| M-2 | rule R2 covers interface instances: each is a computable `def`, `#guard`ed through the interface on real inputs. New B-D3: F2's obligation as a computable family, `FactorDeliverable := (P : ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → FactorSystem (NF P)`, likewise `IrrCertDeliverable`. New B-S3: `IrrCertSystem` is derivable from `FactorSystem` (`FactorSystem.toIrrCert`, proved in full; `irrCert_of_factorSystem`; 3 guards on ℚ; mutant M19). `classicalIrr` as a control (`N5.lean`: `#guard` through it is refused) | decision 1, 2, 5; B-D3, B-S3; Appendix B |
| L-1 | `Holds` requires `(toPoly a.μ).Monic ∧ Irreducible (toPoly a.μ)` directly. `μcert` is dropped from `AlgAntider`, so the answer type depends on no implementation, and `checkIrrZ_zero` goes with it. A-S4 is now proved, as `⟨h.1, h.2.1⟩`; the `μ = 0` example is "0 is not irreducible". P7 re-anchored; new P15 | A-D2, A-D5, A-S4 |
| L-2 | rule R1: a milestone's scope contains valid inputs that its run answers, and its statement check exhibits them. The disjoint scope `fun inp => inp.den = 0` is an `example` (the computable `refuseComp` is "complete" on it) | decision 1; A-D6's docstring; Appendix B |

**One adaptation in B-D3:** the lead's text indexes F2's family by `P : PQ` with `Fact (Irreducible
(toPoly P))`. `NF` is indexed by CompPoly's `ExtensionParams ℚ` (ADR 0033 E1/E2), so the stated type
is `(P : ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → …`. For `μ : PQ` of degree `≥ 2` it is
`nfParams μ hd`, whose `Fact` comes from a passing `checkIrrZ` (`fact_irreducible_of_checkIrrZ`). A
degree-1 `μ` is ℚ itself (`factorSystemQ`).

Unchanged: A-D1, A-D4, A-S1–A-S3, B-D1, B-D2, B-S1, B-S2, all of part C (F-D1–F-D8, F-S1–F-S6), the
estimate and the stop triggers.

## Changes in draft v2

| finding | change | where |
|---|---|---|
| H-1 | F-S1 gains `(hdeg : 1 ≤ f.natDegree)`; the `f = 1` case is a degenerate row, `#guard berlekamp 5 1 == [1]` | F-S1; item 2; Appendix B |
| M-1 | `AlgAntider` carries `μcert : ZCert`; `integral`'s meaning starts with `checkIrrZ a.μ a.μcert = true`. New A-S4 `holds_integral_explicit` (`μ` monic irreducible); `μ = 0` is refuted for every certificate (`checkIrrZ_zero`, an `example`); proofs-on mutant P7; failure-site row | A-D2, A-D5, A-S4; item 7; item 8 |
| M-2 | sign-off rule R1 (a scope is a predicate on the input alone, never referring to a run, producer or oracle); the run-defined scope as an `example` beside the empty scope | decision 1; A-D6's docstring; Appendix B |
| M-3 | sign-off rule R2 (the headline and every milestone are about a specific computable `def`; the statement check `#guard`s or `#eval`s the run). Machine-checked control: both are refused on the noncomputable `refuseAll` (`AdrNeg3`, `AdrNeg4`, exit 1) | decision 1; A-D6's docstring; item 14 |
| M-4 | `IrrCertSystem` carries `produce`, and `complete` is `check g (produce g) = true` for monic irreducible `g`. B-S1 pins `check = checkIrrZ`, `produce = zcertOf` (by F-S4, stated after F1). New B-D2 `FactorSystem K` (what F2 must supply: a factorization over `K`), and B-S2 (`factorQ` is ℚ's, by F-S5); proofs-on mutant P12 | B-D1, B-D2, B-S1, B-S2; decision 2 |
| L-1 | `integral`'s meaning requires `v`'s and every `uᵢ`'s denominator nonzero at `ρ`; proofs-on mutants P8, P9 | A-D5 |
| L-2 | `AlgRefuse.Meaning` (`invalidCurve`: `C.Valid = false`; `reducible`: `¬ Irreducible toPolyK`; `zeroDenominator`: `den = 0`; `outOfScope`: `Valid`), and `CompleteOn.refused_meaning`. The v1 refuse-all run (always `.outOfScope`) is now refuted (an `example`); the empty-scope example uses a run with true reasons. Proofs-on mutants P10, P11 | A-D3, A-D6; Appendix B |
| L-3 | `zcertAt`'s pattern factorization lists the Hensel lifts as its `facs` (they reduce to Berlekamp's factors mod `p`, so the Rabin witnesses stand), as `checkLift_of` expects; a guard pins it, mutant M17 | F-D5 |
| L-4 | GCL citations: Theorem 6.4 is the "Hensel factors are the true factors once `p^l > 2B`" theorem (F-S5), not the bound; Algorithm 8.6 is on p. 356; the bound is Mignotte's, through ADR 0033 and Mathlib's Mahler measure | "Sources read"; F-D4's docstring; F-S5's sketch |
| informational | recorded as later obligations | §"Later obligations" |
| the interface principle | decision 5 (governs every later service). F-D8: F1's implementations as the first instances, `factorSystemQ : FactorSystem ℚ` (`factor := factorQ`, `spec := factorQ_spec`) and `irrCertSystemQ : IrrCertSystem ℚ ZCert` (`checkIrrZ`, `zcertOf`); B-S1 and B-S2 now proved from them. Tests run F1 through the interfaces (3 guards, 2 `example`s); mutants M18, P13 | decision 5; F-D8; B-S1, B-S2; Appendix B |

(The interface principle's text arrived after the first v2 push, `f7445b4e`, and is folded in
by the second.)

Unchanged: A-D1, A-D4, A-S1–A-S3, F-D1–F-D4, F-D6–F-D7, F-S2–F-S6, the estimate and the stop
triggers.

## Summary

**The goal:** a run `integrateAlg` on algebraic integrands over `ℚ(x)` that finds every witness in
Lean and never refuses a valid input. It answers `integral` with an antiderivative or a proved
`notElementary`.

This ADR signs off three things:

- **A. The target theorem,** as a specification on runs (`CompleteOn S run`). Every later milestone
  proves `CompleteOn S run` for its own explicit scope `S` and its own computable run, and the last
  proves it for `S = fun _ => True` (sign-off rules R1–R2).
  - The specification is fixed now, so the milestones aim at one statement.
  - It follows the lead's decisions: the constant field explicit (no absolute irreducibility; a
    realization picks a component), constants in `ℚ[z]/(μ)` from the residues' splitting field,
    semantic totality, algebraic integrands only.
- **B. The foundation, the curve stack generic over a computable field `K`** (ℚ and `NF P`).
  - **Measured by the spike:** the executable checkers port mechanically.
  - **The one piece that does not port is irreducibility.** Over `K` it is load-bearing for
    soundness: with it stubbed, the checkers accepted a Picard-curve fibre whose residue polynomial
    splits over `ℚ(√−3)` (and another over `ℚ(∛2)`).
  - B signs off what an irreducibility certificate system over `K` must satisfy (`IrrCertSystem`:
    sound, with a computable complete producer), and the factorization over `K` that F2 supplies
    (`FactorSystem`); ℚ has both (`checkIrrZ` with `zcertOf`; `factorQ`).
  - F2's deliverable is stated now as a computable family over number fields (B-D3). An
    irreducibility system follows from any factorization system (B-S3, proved).
  - The refactor itself is milestone K0, and `K`'s certificates (Trager's norm method) are F2.
    Both come in later ADRs.
- **C. Milestone F1: computable factorization over `ℚ`, with completeness.** It is the first
  dependency of everything else: residues, places, irreducibility over `K`.
  - **The design:** a computable producer of ADR 0033's `ZCert` (Berlekamp mod `p` with Rabin
    witnesses, multi-factor Hensel lifting, the Mignotte precision), and Zassenhaus recombination.
    Its output is checked by `checkIrrZ`, already proved sound (ADR 0033 S1).
  - **What F1 proves is completeness:** the producer's certificate always passes (`zcertOf_complete`,
    the computable counterpart of `checkIrrZ_complete`), and `factorQ` returns the factorization
    (`factorQ_spec`).
  - **It already runs:** 45 guards in all, including `x⁴ + 1` and `x⁴ − 10x² + 1` (irreducible but
    split mod every prime), multiplicities, rational coefficients, and negative controls.

**Estimate for F1's build:** ≈ 3,500–8,000 calibrated Lean lines, 4–6 days (§"Stages").

## Context

**The scoping report** (`~/scratch/scope-algcomplete/REPORT.md`, 2026-11-21, read-only):
- **Today no witness on a curve is found in Lean.** Every run checks witnesses from untrusted
  Python. The exceptions are JacK's prime search and the residue reading.
- **Two completeness theorems exist, both narrow:** `rischK_total` (genus 2–3, odd degree, given
  Python residue witnesses) and `rischG5_total_enum` (superelliptic, a classical decoder).
- **The full theorem is ≈ 65,000–160,000 calibrated lines.**
- **The order the lead agreed:**
  1. the target theorem and number-field genericity (this ADR, and K0);
  2. computable factorization over ℚ (F1, this ADR);
  3. milestone 1: complete on G5's scope with rational residues;
  4. number-field residues and constant fields;
  5. hyperelliptic curves in every degree;
  6. general plane curves;
  7. the front end and the headline theorem.

**The spike** (`~/scratch/spike-nfcheck/REPORT.md`):
- **The checkers port.** ADR 0025/0029's executable checkers (about 1,100 lines) compile over
  `NF P` with `PQ := Poly KK`. ADR 0029's 134 guards give the same verdicts over ℚ(i), ℚ(√−3) and
  ℚ(∛2), on its data base-changed (0 errors).
- **The irreducibility checks (Rabin, `ZCert`) are ℚ-only and were stubbed.** The stub accepted
  wrong data: over ℚ(√−3), `z² + z + 1` splits (and over ℚ(∛2), `z³ − 2`), so a Picard fibre
  listed too few places.
- **Cost:** about 9–10× slower (interpreted). The worst case is a field inverse, about 1,000×,
  because `NF.inv` runs an extended gcd each time.

**Sources read for this ADR:**
- **Trager 1984, thesis, pp. 43–48** (Hermite on algebraic functions; notes in the spike report).
  Its relevance here: Hermite runs over any constant field given an integral basis over `K[z]`. Its
  completeness (the system (11) is solvable mod `V`) rests on places and ramification indices
  (Lemma [2], `v_p u′ = v_p u − r`).
- **Geddes, Czapor, Labahn, *Algorithms for Computer Algebra*** (`~/sources-local/`; text layer,
  printed page numbers from its running heads):
  - Hensel's lemma, Theorem 6.2 (p. 230), and its uniqueness corollary;
  - the univariate Hensel lifting algorithm, Algorithm 6.1 (p. 233);
  - Theorem 6.4 (p. 242): Hensel-computed factors are associates of the true factors once
    `p^l > 2B`, for a coefficient bound `B` that it assumes (F-S5's "candidate equals the factor");
  - the coefficient bound itself: Mignotte's, to which GCL refers (p. 237); F1 uses ADR 0033's
    `checkLift` bound `C(n/2, n/4)·‖f‖₂`, proved there through Mathlib's
    `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff` and the Mahler measure;
  - Yun's square-free factorization, Algorithm 8.2 (p. 342);
  - Berlekamp's algorithm, §8.4 (p. 347): Algorithm 8.4 (p. 352), the Q matrix, Algorithm 8.5
    (p. 353), the null-space basis, Algorithm 8.6 (p. 356);
  - Trager's factorization over algebraic number fields, Algorithm 8.10 (p. 383), F2's basis.

  F1's statements were checked against these; the algorithms are written from them.
- **Hess 2002:** local; not needed by F1. It will be read before the Riemann–Roch milestone.
- **Pohst–Zassenhaus, Duval 1989 and Walker ch. IV:** local since 2026-11-21 (catalogued on
  `main`, `1746bf7e`). F1 does not need them; they are read before the integral-basis and places
  stages.

## Decisions proposed

1. **The target theorem is a specification on runs** (A-D6 `CompleteOn S run`).
   - **Its four fields:**
     - `sound`: every answer holds in every realization over every algebraically closed `Ck` of
       characteristic 0;
     - `total`: no valid input in scope is refused;
     - `refused_of_invalid`: invalid input is refused;
     - `refused_meaning`: every refusal's reason is true of the input (`AlgRefuse.Meaning S`).
       `outOfScope` claims the input is **outside `S`** (re-review H-1). With v2's meaning (`Valid`),
       every complete run had to decide `ℚ(x)`-irreducibility on all inputs for every `S`, which
       would have put W4 before milestone 1. At `S = ⊤`, `.outOfScope` is never true.
   - **Sign-off rules** (review M-2, M-3; re-review M-1, M-2, L-2). `CompleteOn` alone is
     satisfied by useless runs. Appendix B machine-checks the first three:
     - the empty scope;
     - a scope defined through the run (from the empty scope, every sound run is "complete on its
       own success set");
     - a scope disjoint from `Valid`, such as `den = 0`;
     - a noncomputable run answering by choice, possibly behind `@[implemented_by]`.

     So:
     - **R1.** A milestone's scope `S` is a predicate on the input alone, stated without reference
       to any run, producer or oracle (for example: superelliptic, rational residues). It
       **contains valid inputs that the run answers**, and the statement check exhibits them (R2).
       Each milestone's review checks that `S` contains the class it names.
     - **R2.** The headline and every milestone are `CompleteOn S run` for a specific
       **computable** `def run`:
       - **(a) the compiled code is the logical run.** No declaration in `Risch/` carries
         `@[implemented_by]` or `@[extern]`; speed-ups go only through `@[csimp]`, which needs a
         proof. This is enforced by `scripts/check_no_implemented_by.py` in pre-flight, a trust-base
         change signed off by the lead (2026-11-21). Its permanent control is the re-review's
         `runIB`: a classical body behind `@[implemented_by fakeImpl]`, whose `#guard` tests
         `fakeImpl` while `CompleteOn` is proved of the body (Appendix B; `test_preflight.sh`
         case 10).
       - **(b) the statement check runs the run on valid in-scope inputs with non-refused
         answers:** an `integral` and a `notElementary` wherever the scope has them. A guard on an
         invalid or refused input does not count. Lean refuses `#guard` and `#eval` for a
         `noncomputable` def (machine-checked: `N3`, `N4`).
       - **(c) R2 covers every interface instance the run uses** (decision 5): each is a
         computable `def`, `#guard`ed through the interface on real inputs, as Appendix B does for
         `irrCertSystemQ`, `factorSystemQ` and `factorSystemQ.toIrrCert`. A classical instance
         exists for every field (`classicalIrr`), and a guard through it is refused (`N5`).
   - **Milestones restrict `S` in their own statements** (decision (1)). The final ADR proves
     `CompleteOn (fun _ => True) integrateAlg`. A run with internal untrusted hints must still be
     sound as a whole, so hints cannot weaken it (decision (3)).
   - **The input carries no witnesses** (rule 9c): a curve `f = yⁿ + Σ lowᵢ(x) yⁱ` over `ℚ[x]`
     and an integrand `Σ numᵢ yⁱ / den`. Plane curves enter after `y ↦ y / lc_y(f)`, done by the
     front end (W8).
   - **`Valid`:** a curve, `f` irreducible over `ℚ(x)`, `den ≠ 0`. **Not** absolute
     irreducibility.
   - **A realization (`AlgReal`) has no degree field.** When `f` splits over `Ck(x)`, `y` is a root
     of one component. The meaning then holds component by component, and the constant field is
     whatever the curve's is (decision (1)). `GReal.deg` (ADR 0032 A1) is not imposed.
   - **`integral` carries `v + Σ cᵢ log uᵢ` over `ℚ[z]/(μ)`,** with `μ` from the residues'
     splitting field (decision (2)).
     - The meaning requires `μ` monic and irreducible over ℚ, so the constant field is the
       explicit number field `ℚ[z]/(μ)` (A-S4; review M-1: with `μ = 0` every constant would be a
       "root").
     - The requirement is stated semantically since v3 (re-review L-1), so the target depends on
       no implementation. The answer carries no certificate; a computable run establishes `μ`'s
       irreducibility through `IrrCertSystem ℚ`.
     - The meaning also requires the denominators of `v` and the `uᵢ` nonzero at `ρ` (review L-1).
     - The meaning reads it at **some** root `ρ` of `μ` in `Ck`: the embedding is chosen per
       realization, as in ADR 0027's `∃ σ, EmbAgrees`.
     - Over a non-absolutely-irreducible curve the right embedding depends on the component, which
       is why `∃ ρ` and not `∀ ρ`.
   - **`notElementary`:** no elementary integral, new constants allowed.
2. **The foundation: the curve stack generic over a computable field `K`** (the lead,
   2026-11-21).
   - **The executable checkers become generic** (`[Field K] [BEq K] [LawfulBEq K]`), instantiated
     at ℚ and `NF P`. The spike measured the mechanical change.
   - **Irreducibility over `K` is a certificate system** (B-D1 `IrrCertSystem K W`: a checker,
     sound, and a computable producer whose witness passes for every monic irreducible `g`, so
     `check g (produce g)` decides irreducibility). `checkPlace`, `checkFibre` and `checkIrr` take
     one.
     - ℚ's existing certificates (Rabin, `ZCert`) are ℚ's fast path; B-S1 records ℚ's system:
       `checkIrrZ` with the producer `zcertOf`.
     - **F2 supplies a factorization over `K`** (B-D2 `FactorSystem K`), not only certificates:
       places and fibres need the factors. ℚ's is `factorQ` (B-S2). `K`'s is Trager's norm
       method (GCL Algorithm 8.10), built on F1.
     - **F2's deliverable is a family** (B-D3, re-review M-2): one computable
       `def : FactorDeliverable`, i.e. `(P : ExtensionParams ℚ) → [Fact (Irreducible P.poly)] →
       FactorSystem (NF P)`, `#guard`ed through the interface on real inputs (rule R2 (c)). The
       constant fields come from the runs' `μ`, so a single instance is not enough.
     - **Its irreducibility half follows** (B-S3, proved): `FactorSystem.toIrrCert` passes `g` iff
       `g ≠ 0` and `factor g = [(g, 1)]`. So F2's one hard obligation is `FactorSystem`;
       `IrrCertSystem`s with real witnesses are for checked accelerators.
   - **Realizations of the `K`-stack carry an embedding `σ : K →+* Ck`,** as HypK's do.
   - **Torsion goes through `K ↪ ℚ_p` at a degree-1 prime,** as ADR 0020's `sigmaQF` does for
     `ℚ(√d)`. G5's ℚ_p theory is reused.
   - **Performance is left to K0** (the lead: completeness first). Integer coordinates with a common
     denominator (as ADR 0047's flat field) is the natural fit.
3. **F1: computable factorization over `ℚ` with completeness,** as a `ZCert` producer plus
   recombination.
   - **The producer `zcertOf`:**
     - the scale `D` (the lcm of the denominators);
     - a good prime `p`: the least prime with `f mod p` squarefree, searched up to
       `2·|Res(f, f′)| + 3`, which suffices by Bertrand;
     - Berlekamp's factorization mod `p` (deterministic), with Rabin witnesses from `normXgcd`;
     - the precision `k` (ADR 0033's `checkLift` bound);
     - multi-factor linear Hensel lifting (balanced splitting).
   - **`checkIrrZ`, unchanged and proved sound, checks the output.** So F1's proof obligations are
     completeness only.
   - **`factorQ`:**
     - Yun (existing, proved complete: `Risch/Rational/YunComplete.lean`);
     - on each squarefree part, Zassenhaus recombination: candidates of degree `≤ deg/2`, smallest
       first;
     - unscaling `G(Dz)/D^(deg G)`.
   - **Deterministic and total.** Every loop is fuelled with a fuel the statements show suffices.
     The searches are lazy (`findNat`): materializing `List.range` of the bound hung on `x⁸ − 2`.
   - **The producer principle** (the lead, 2026-11-21; `notes/2026-11-21-roadmap.md`): F1 is the
     simple, total, proved-complete reference version. The existing `scripts/zcert.py` (SymPy)
     may stay as an optional accelerator only if its certificate passes `checkIrrZ`, falling back
     to `zcertOf`; efficient versions later are proved equal (`@[csimp]`) or checked.
4. **Order after this ADR:**
   - **F1's build** (this ADR's stages).
   - **F2 (an ADR):** factorization over `NF P`, then `IrrCertSystem (NF P)`.
   - **K0 (an ADR):** the `K`-generic refactor of ADR 0025/0029's layer on F2, with the spike's
     134 guards as its regression tests over three fields. Performance is decided there.
   - **Then milestone 1 of the scoping report:** complete on G5's scope, rational residues, with
     its own `S`.
5. **The interface principle** (the lead, 2026-11-21; it governs every later service).
   - **Every algorithmic service the algebraic case needs is a Lean interface** stating its
     contract, correctness and completeness, with a computable producer where the service finds
     something. That covers factorization over a field, irreducibility certificates, integral
     bases, places, Riemann–Roch spaces and normal forms.
   - **The Risch code depends only on these interfaces; our implementations are instances.** So:
     - another verified implementation (a future Mathlib one, a formalized port of another
       system's algorithms) can be swapped in;
     - ours can be upstreamed;
     - an untrusted accelerator can implement the same interface with checked output (the
       producer principle's accelerators, decision 3).
   - **This ADR's interfaces:** B-D1 `IrrCertSystem K W` and B-D2 `FactorSystem K`, with F2's
     obligation over them (B-D3) and the derivation of the first from the second (B-S3). F1's
     implementations are their first instances (F-D8: `irrCertSystemQ`, `factorSystemQ`), and
     B-S1/B-S2 follow from them.
   - **Instances are computable** (rule R2 (c)). The structures alone do not ensure it: a classical
     instance exists for every field.
   - **Each later service's ADR** (F2, K0, integral bases, places, Hermite on curves, Riemann–Roch,
     torsion) states its interface first, then its implementation as an instance. Its consumers
     take the interface as a parameter, never the implementation; the `K`-generic stack takes a
     `FactorSystem K` and an `IrrCertSystem K W`. Each review checks this. No script does yet
     (re-review M-2.3; a later obligation).

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| A-D1 | `AlgInput`, `AlgInput.Valid` | the curve (ADR 0025's `Curve`) and the integrand `(num, den)`; no witness. Valid: `C.Valid`, `f` irreducible over `ℚ(x)`, `den ≠ 0` |
| A-D2 | `AElt`, `AlgAntider` | elements `Σ numᵢ yⁱ / den` over `ℚ[z]/(μ)` (coefficients: polynomials in `x` with coefficients in `ℚ[z]`); the antiderivative `(μ, v, [(cᵢ, uᵢ)])` (no certificate since v3) |
| A-D3 | `AlgRefuse`, `AlgRefuse.Meaning S`, `AlgResult` | `invalidCurve`, `reducible`, `zeroDenominator`, `outOfScope`, meaning respectively `C.Valid = false`, `¬ Irreducible toPolyK`, `den = 0`, `¬ S inp`; `integral a`, `notElementary`, `refused why` |
| A-D4 | `AlgReal` | `x′ = 1`, `f(x, y) = 0`, constants exactly `Ck`, `L = Ck(x, y)`; **no degree field** |
| A-D5 | `AlgResult.Holds` (with `vx`, `gVal`, `cval`, `kx`, `eval`) | `integral`: `μ monic ∧ Irreducible μ ∧ ∃ ρ, μ(ρ) = 0 ∧ den v(ρ) ≠ 0 ∧ (den uᵢ(ρ) ≠ 0 ∧ uᵢ(ρ) ≠ 0) ∧ g = v(ρ)′ + Σ cᵢ(ρ)·uᵢ(ρ)′/uᵢ(ρ)`; `notElementary`: `¬ HasElementaryIntegralAnyConstants L g`; `refused`: `True` |
| A-D6 | `CompleteOn S run` | `sound` (every realization), `total` (valid and in scope ⇒ not refused), `refused_of_invalid`, `refused_meaning` (for `S`); with sign-off rules R1–R2 (decision 1) |
| B-D1 | `IrrCertSystem K W` | a checker on witnesses for monic polynomials over `K`, sound, with a producer: `check g (produce g) = true` for monic irreducible `g` |
| B-D2 | `FactorSystem K` | `factor : Poly K → List (Poly K × ℕ)` with `g = lc(g)·Π qᵉ`, the `q` monic irreducible and distinct, `e ≥ 1` (what F2 supplies) |
| B-D3 | `FactorDeliverable`, `IrrCertDeliverable W` | F2's obligation: `(P : ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → FactorSystem (NF P)` (resp. `IrrCertSystem (NF P) (W P)`), delivered as a computable `def` (rule R2 (c)) |
| F-D1 | `rref`, `nullspace`, `berlekampAt`, `berlekamp` (with `toFp`, `ofFp`, `fmonic`, `fgcd`) | Berlekamp over `𝔽_p`: the null space of `Q − I` (GCL Alg. 8.5–8.6), splitting by `gcd(g, v − s)` until the count is the null space's dimension (GCL Alg. 8.4) |
| F-D2 | `rabinWit`, `modFacOf` | Rabin witnesses (Bézout pairs of `X^(p^(d/r)) − X mod g` and `g`), the `ModFac` |
| F-D3 | `henselStep`, `hensel2`, `henselAll` (with the `ℤ[x]` list helpers `ztrim` … `zquotMonic`) | linear Hensel lifting (GCL Thm 6.2, Alg. 6.1), two factors then balanced multi-factor |
| F-D4 | `findNat`, `precision`, `goodPrime`, `scaleD` | the lazy search; the precision of ADR 0033's bound; the least prime with `f mod p` squarefree; the scale |
| F-D5 | `zcertAt`, `zcertOf` | the `ZCert` producer (the pattern's factors are the Hensel lifts) |
| F-D6 | `recombine`, `unscale`, `factorAt`, `factorSqf` | Zassenhaus recombination; the factors of a squarefree `m` |
| F-D7 | `factorQ`, `expandF` | Yun, then `factorSqf` per part, with multiplicities |
| F-D8 | `irrCertSystemQ`, `factorSystemQ` | F1 as the first instances of B-D1 and B-D2 (decision 5): `checkIrrZ`/`zcertOf` with soundness `irreducible_of_checkIrrZ` and completeness F-S4; `factorQ` with F-S5 |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| A-S1 | `exists_algReal` | a valid input has a realization over every algebraically closed `Ck` of characteristic 0 (non-vacuity; one component of `f`) | W8 (scoping report) |
| A-S2 | `holds_integral_elementary` | a holding `integral` answer gives an elementary integral (any constants) | W8 |
| A-S3 | `elementary_iff_of_completeOn` | for a run complete on `S`, on valid inputs in `S`: elementary iff the run answers `integral` (in every realization) | W8 |
| A-S4 | `holds_integral_explicit` | in a holding `integral` answer, `μ` is monic irreducible over ℚ | **proved in the draft** (immediate since v3: `⟨h.1, h.2.1⟩`) |
| B-S1 | `irrCertSystem_rat` | ℚ has an irreducibility certificate system with `check = checkIrrZ`, `produce = zcertOf` (ADR 0033 S1; F-S4) | **proved in the draft** from `irrCertSystemQ` (so it rests on F-S4, F1b) |
| B-S2 | `factorSystem_rat` | ℚ has a factorization system with `factor = factorQ` (F-S5) | **proved in the draft** from `factorSystemQ` (rests on F-S5, F1c) |
| B-S3 | `irrCert_of_factorSystem` (construction `FactorSystem.toIrrCert`) | every factorization system gives an irreducibility certificate system whose check is "`g ≠ 0` and `factor g = [(g, 1)]`" | **proved in the draft** (soundness from `spec`; completeness: for monic irreducible `g`, the product `Π qᵉ = g` of non-units forces one factor, `e = 1`, `q = g`) |
| F-S1 | `berlekamp_spec` | for `p` prime and `f` monic squarefree of degree `≥ 1` over `𝔽_p`: the product is `f`, the factors are monic irreducible and pairwise distinct | F1a |
| F-S2 | `rabinWit_complete` | every monic irreducible `g` over `𝔽_p` passes `rabinCheck` with `rabinWit` | F1a |
| F-S3 | `henselAll_spec` | for pairwise coprime monic factors of `f mod p` with product `f mod p`: the lifts are monic, reduce to the factors, and multiply to `f mod p^k` | F1a |
| F-S4 | `zcertOf_complete` | every monic irreducible `m ∈ ℚ[z]` gets a passing certificate: `checkIrrZ m (zcertOf m) = true` | F1b |
| F-S5 | `factorQ_spec` | for `g ≠ 0`: `g = lc(g)·Π qᵉ`, every `q` monic irreducible, the `q` distinct, `e ≥ 1` | F1c |
| F-S6 | `factorQ_certified` | every factor's `ZCert` passes | F1c |

**Proof sketches** (*our reading*):
- **A-S1.** As ADR 0032's `exists_gReal`, with an irreducible factor of `f` over `Ck(x)` in place of
  `f`. There is no degree field to meet.
- **A-S2.** `L ⊇ Ck(x, y)`; adjoin `log uᵢ(ρ)` for each `i`: an elementary tower whose last
  element's derivative is `g`.
- **A-S3.**
  - (⇐) is A-S2, through `sound`.
  - (⇒): `total` excludes `refused`, so the run answers `notElementary` or `integral`. Its
    `notElementary` would contradict the hypothesis through `sound`.
- **A-S4.** The first two conjuncts of the meaning (proved).
- **B-S1, B-S2.** Proved in the draft: `⟨irrCertSystemQ, rfl, rfl⟩` and `⟨factorSystemQ, rfl⟩`.
  The instances' fields are `irreducible_of_checkIrrZ`, F-S4 and F-S5 (`expandF c l` is
  `C c * Π qᵉ` by definition, so `factorQ_spec` is B-D2's `spec` as it stands).
- **F-S1 (GCL §8.4).**
  - **The Berlekamp subalgebra.** `{v : vᵖ ≡ v mod f}` is `≅ 𝔽_p^r` by the Chinese remainder
    theorem (`f` squarefree, `r` irreducible factors), so the null space of `Q − I` has dimension
    `r`. `rref`/`nullspace` correctness is linear algebra.
  - **Separation.** For distinct factors `gᵢ ≠ gⱼ`, some basis vector `v` and some `s ∈ 𝔽_p` have
    `gᵢ | v − s` and `gⱼ ∤ v − s`: the basis spans the subalgebra, so its elements separate the CRT
    components. So the loop over all `(v, s)` reaches `r` factors.
  - **The parts:** every split factor is monic (`fgcd` is `normXgcd`'s monic gcd, and `fmonic`), and
    the product is preserved.
- **F-S2.** `g` irreducible of degree `d` over `𝔽_p`:
  - `g | X^(p^d) − X` and `g ∤ X^(p^(d/r)) − X`, by Mathlib's
    `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X` (checked);
  - so `gcd(X^(p^(d/r)) − X mod g, g) = 1`, and `normXgcd_bezout` gives the pair;
  - `ofFp`/`ofIntList` round trip.
- **F-S3 (GCL Thm 6.2, Alg. 6.1).** One linear step keeps `g·h ≡ f (mod p^(j+1))`, monic, by the
  Bézout pair mod `p`, with `deg τ < deg h` because `deg e < n`. Balanced recursion: the products of
  the halves are coprime mod `p` (pairwise coprimality).
- **F-S4.**
  - A good prime exists in the searched range: `|Res(f, f′)| ≠ 0` because `f` is squarefree over ℚ,
    and Mathlib's `Nat.exists_prime_lt_and_le_two_mul` (checked) gives a prime above it, which does
    not divide it.
  - The precision exists by monotonicity.
  - F-S1–F-S3 give the `ModFac` and the lifts.
  - The recombination clause of `checkLift` holds for irreducible `m`: a dividing candidate of degree
    `≤ n/2` would be a proper factor. This is the argument inside `checkIrrZ_complete`'s
    recombination half, now for the computed lifts. **Reuse:** `Risch/NumField/Complete.lean`'s
    `checkLift_of`, which concludes for a certificate whose pattern factors **are** the lifts:
    v2's `zcertAt` builds exactly that shape (review L-3). The Rabin witnesses are those of
    Berlekamp's factors, which the lifts reduce to mod `p` (F-S3).
- **F-S5.**
  - Yun's completeness (`YunComplete.lean`) gives the squarefree parts.
  - On each, Zassenhaus's argument: every irreducible factor over `ℤ` corresponds to a unique subset
    of the lifts (unique factorization mod `p^k` by Hensel uniqueness; GCL Thm 6.2's corollary),
    with candidate equal to the factor once `p^k > 2B` (GCL Thm 6.4, for ADR 0033's bound `B`).
  - The smallest-first search therefore splits off irreducible factors, and the remainder at the end
    is irreducible.
  - The fuel (the number of lifts) bounds the number of splits.
- **F-S6.** F-S4 on each factor of F-S5.

## Stages, timeboxes, stop triggers (F1)

| stage | content | raw | factor | calibrated | timebox |
|---|---|---|---|---|---|
| F1a | F-D1–F-D3 verbatim (`Risch/Fac/`); F-S1 (Berlekamp: CRT subalgebra, separation, `rref`/`nullspace` correctness), F-S2 (Rabin, through Mathlib's finite-field lemma), F-S3 (Hensel) | 1,400–2,900 | 0.85 | 1,200–2,500 | 2 days |
| F1b | F-D4–F-D5; F-S4 (good prime by Bertrand; precision; reuse of `checkIrrZ_complete`'s recombination half for the computed lifts) | 600–1,500 | 2× (bridge to ADR 0033's proof) | 1,200–3,000 | 1.5 days |
| F1c | F-D6–F-D7; F-S5 (Yun's completeness; Zassenhaus with Hensel uniqueness and the coefficient bound), F-S6 (A-S4, B-S1–B-S3 are proved in the draft); `Test/` (Appendix B), the statement check, the lemma map | 900–2,000 | 0.85; recombination 2× | 1,100–2,500 | 2 days |
| **F1** | | **2,900–6,400** | | **≈ 3,500–8,000** | **4–6 days** |

A-S1–A-S3 are proved with the headline (W8 of the scoping report). B's refactor is K0, and `K`'s
factorization and certificate systems are F2: separate ADRs. A-S4, B-S1, B-S2 and B-S3 are proved
in the draft and move into F1c verbatim.

## Later obligations (the review's informational items, recorded; the lead, 2026-11-21)

| item | obligation | owner |
|---|---|---|
| W4 for `Valid` | within its scope a milestone's run decides `Valid`: an invalid input in `S` needs a true validity reason, since `.outOfScope` means `¬ S inp` (re-review H-1; `completeOn_decides_irreducible`, restricted to `S`). Outside `S` the run may refuse anything as `.outOfScope`. For `yⁿ = T` that is Capelli's theorem; at `S = ⊤` (`.outOfScope` never true) it is W4 of the scoping report (a total curve-irreducibility certificate, 3,500–9,000 lines; Hilbert irreducibility is not in Mathlib), as scheduled, not before milestone 1 | each milestone; W4 |
| Schur-type degree-1 primes | torsion through `K ↪ ℚ_p` needs a degree-1 prime of `K` to exist and a terminating search to find it (Schur: infinitely many `p` with a root of `μ` mod `p`). No Schur or Chebotarev result is in the pinned Mathlib | K0 or the torsion ADR |
| the resultant bridge; Bertrand's import | F-S4's good-prime bound needs `q ∤ Res(f, f′)` over ℤ ⇒ `f mod q` squarefree: `Risch.Poly.toPoly_resultant`, Mathlib's `Polynomial.resultant_map_map`, `Polynomial.exists_mul_add_mul_eq_C_resultant`, `resultant_eq_zero_iff`. `Nat.exists_prime_lt_and_le_two_mul` is in `Mathlib/NumberTheory/Bertrand.lean`, not imported by `Risch`: F1b adds the import | F1b |
| Yun's monicity | F-S5 needs Yun's parts monic: the public `squarefreeFactor_eq_some` does not say so, the internal `yunLoop_spec` does; F1c adds the corollary (not an edit of `Risch/Rational/`'s signed-off Yun: T4) | F1c |
| multi-factor Hensel uniqueness | F-S5 needs uniqueness of factorizations mod `p^k`; Mathlib's `hensels_lemma` lifts roots only | F1c (inside its 2×) |
| rule R2 (a)'s enforcement | the targeted check found evasions of the text scan (char literals, raw strings, attribute macros). The lead: `preflight-no-implemented-by` is not merged; a Lean-side check (`Lean.Compiler.getImplementedBy?`, `Lean.isExtern` over `Risch.*` constants) replaces it, before any milestone's statement check relies on R2 (a) | the main session |
| the interface principle's enforcement | consumers taking the interface, not the implementation, is checked by review only (re-review M-2.3). A check script (for example, no import of an implementation module from a consumer) can come with K0, the first consumer | K0 |
| the semantic sanity test | no realization yet, so no example where `integral` holds or `notElementary` fails: the proofs-on pins catch any edit, not a change of meaning. Recorded as a stand-in (item 6) | W8 (with A-S1) |

**Merges:** F1a–F1c at the milestone, through `gate_merge.sh`.

**Stop triggers:**
- **T0:** no library code before sign-off.
- **T1:** a false statement means stop and report the counterexample (and add it as a test).
- **T2:** F1 exceeds 2× its calibrated upper bound (16,000 lines), or any stage exceeds 2× its
  timebox: stop with options.
- **T3:** F-S4 cannot reuse `checkIrrZ_complete`'s recombination argument and needs its own
  coefficient-bound theory beyond 2,000 lines: stop.
- **T4:** no edits to ADR 0033's `checkIrrZ` or `ZCert`, ADR 0025's `rabinCheck`, or
  `Risch/Rational/`'s Yun (all signed off).
- **T5:** time and peak memory for each test file, against the 6,144 MB cap.

## Pre-sign-off checklist

### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `inp : AlgInput` (`C`, `num`, `den`) | A: any run | problem data | — |
| `S` (scope) | `CompleteOn` | part of the statement, not an input of the run | — |
| `g : PQ` | `factorQ` | problem data | — |
| `m : PQ` | `zcertOf` | problem data | — |
| the `ZCert` (`D`, `pats`, `k`, `lifts`) | `checkIrrZ` | witness | **computed** by `zcertOf` from `m` (no producer) |
| `p`, `k`, Berlekamp's basis, Bézout pairs, lifts | F1's runs | — | computed (`goodPrime`, `precision`, `nullspace`, `normXgcd`, `henselAll`) |
| `F : FactorSystem K` | `FactorSystem.toIrrCert` (B-S3) | an interface instance (a parameter of the construction, not an input of a run; computable by rule R2 (c)) | — |
| the irreducibility of an answer's `μ` | A-D5 | neither: since v3 a semantic clause of the meaning, with no certificate in the answer | established by the run through `IrrCertSystem ℚ` |

F1 takes no witness and no producer. Its only checked output, the `ZCert`, is computed. The
target's runs take only `inp`; any internal hint must pass inside `sound`.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `g = 0`; `g` constant | `factorQ` returns `[]` (F-S5 needs `g ≠ 0`; a constant's factorization is empty) | 1 guard |
| `f = 1` in Berlekamp (constant, monic, squarefree) | `berlekamp p 1 = [1]`, and `1` is not irreducible: F-S1 needs `1 ≤ natDegree` (review H-1; the callers pass degree `≥ 1`) | 1 guard |
| a degree with two prime factors | Φ₉ (degree 6) is factored, certified, and Rabin-checked mod 5 with two witnesses | 3 guards |
| degree 1 | the factor is itself | (inside `checkF` on `(x − 1)(x − 2)(x − 3)`) |
| repeated factors | multiplicities from Yun: `(x − 1)²(x + 2)` gives `[1, 2]`; `(x² + 1)²` gives `[2]` | 4 guards |
| non-monic, rational coefficients | `2x² − 1/2 = 2(x − 1/2)(x + 1/2)`; `x³ + 1/4` (scale `D = 4`) | 2 guards |
| splits mod every prime (recombination needed) | `x⁴ + 1` and `x⁴ − 10x² + 1` irreducible, certified | 4 guards |
| `p = 2` bad (`x⁴ + 1 ≡ (x + 1)⁴`) | `goodPrime` skips it (mutant M8 shows the squarefree test matters) | (M8) |
| reducible input to `zcertOf` | `checkIrrZ` rejects: `x² − 1`, `(x² − 2)(x² − 3)`, `x⁴ + 4` (Sophie Germain: two quadratic factors, no rational root) | 3 guards |
| non-monic input to Berlekamp; `fmonic` | monic factors; `fmonic` direct | 2 guards |
| Rabin on a reducible polynomial | `rabinCheck` with `rabinWit` fails | 1 guard |
| the empty scope `S = ∅` | the **computable** `refuseComp` (true reasons where it can tell without deciding irreducibility, else `.outOfScope`) is `CompleteOn ∅`, and so is the classical `refuseAll`: why rule R1 and the target `S = ⊤` | 2 `example`s (+ `refuseAll_meaning`) |
| a scope defined through the run | from `CompleteOn ∅ run`, `CompleteOn (fun inp => run inp is not refused) run`: why rule R1 | 1 `example` |
| a scope disjoint from `Valid` (re-review L-2) | `refuseComp` is `CompleteOn (fun inp => inp.den = 0)`: why R1 requires valid in-scope inputs that the run answers | 1 `example` |
| a refusal with a false reason | the always-`.outOfScope` run is refuted on `S = ⊤`, where `.outOfScope` is never true | 2 `example`s |
| deciding `Valid` outside the scope (re-review H-1) | within `S`, a complete run says `.reducible` exactly on reducible curves (`completeOn_decides_irreducible`, with `S inp`); outside `S` it need not: `refuseComp` says `.outOfScope` on `y² = 0`, reducible (`ySq_reducible`) | 2 theorems, 1 `example` |
| `integral` with `μ = 0` | `0` is not irreducible, so the answer never holds | 1 `example` |
| a noncomputable run | `#guard`/`#eval` on it fail to compile: rule R2's enforcement | `N3`, `N4` (exit 1) |
| a classical body behind `@[implemented_by]` (re-review M-1) | the guard tests the implementation, the kernel the body: `runIB`'s guard sees `.notElementary`, and `runIB default = .refused .invalidCurve` is proved. Excluded by rule R2 (a), the pre-flight scan | 1 guard, 1 `example`; `test_preflight.sh` case 10 |
| a noncomputable interface instance (re-review M-2) | `classicalIrr K : IrrCertSystem K Unit` exists for every field; `#guard` through it fails to compile (rule R2 (c)) | `N5` (exit 1) |
| `toIrrCert` on `0`, a square, a reducible | rejected: `0`, `(x² + 1)²`, `x⁴ + 4` | 2 guards |
| characteristic `p`, zero derivation | out of scope: `AlgReal` has `x′ = 1`, `CharZero L` | — |
| a curve not absolutely irreducible | `Valid` holds; a realization picks a component (no degree field); `integral`'s `∃ ρ` | (A-D4, A-D5; tested at W8) |

**Statements more general than their call site (item 2):**
- **F-S1:** stated for any monic squarefree `f` over `𝔽_p`. The guards include `x⁶ − 1` mod 7
  (fully split) and a non-monic input (the spec needs monic; the guard shows the output is monic
  anyway).
- **F-S3:** stated for any coprime monic factorization, not only Berlekamp's output.

### 3. Honest-input controls

| exit | honest input that is not rejected |
|---|---|
| `checkIrrZ` on `zcertOf` | `x⁴ + 1`, `x⁴ − 10x² + 1`, `x³ + 1/4`, an answer's `μ = z² − 2`, and every factor of 13 factorizations (`checkF`) |
| `refused_meaning` | the classical `refuseAll` satisfies it with all four reasons; the computable `refuseComp` with three, on the empty scope |
| `FactorSystem.toIrrCert`'s check | `x⁴ + 1` passes (through `factorSystemQ`) |
| `rabinCheck` with `rabinWit` | Berlekamp's factors of `x⁴ + 1` mod 5 |
| `CompleteOn`'s `total` | (no run yet; the refuse-everything run shows `total` is the content) |

### 4. No unstated signatures

Every stage has a stated lemma:
- F1a: F-S1–F-S3;
- F1b: F-S4;
- F1c: F-S5, F-S6 (A-S4 and B-S3 are proved; B-S1, B-S2 follow from the instances F-D8);
- the headline (W8): A-S1–A-S3.

No producer.

### 5. Path coverage

`factorQ`'s path on `x⁶ − 1`: Yun (one part), `factorSqf`, `goodPrime`, `berlekamp`,
`henselAll`, `recombine` (four factors), `unscale`. Each factor's `zcertOf` goes through
`modFacOf`, `rabinWit`, `precision` and `henselAll`, then `checkIrrZ`. Guarded end to end by
`checkF`.
- Repeated factors exercise Yun's later parts: `(x − 1)²(x + 2)`.
- Non-integral coefficients exercise the scale: `2x² − 1/2`.
- `x⁴ + 1` exercises a recombination of two lifts into one factor.

### 6. Stand-ins

- **The meaning's semantic sanity test** (review, informational). There is no realization yet, so
  no test where an `integral` answer holds or a `notElementary` answer fails. The proofs-on pins
  restate A-D5/A-D6, catching any edit but not a change of meaning. Replaced at W8, with A-S1, by
  semantic examples on a real curve. No stand-in in F1: its guards run the computed outputs.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| Berlekamp returns a reducible or wrong factor | a false certificate claim, a wrong factorization | `berlekamp_spec` |
| a Rabin witness fails for an irreducible factor | `zcertOf` fails on an irreducible input (incompleteness) | `rabinWit_complete` |
| the lifts do not lift | the recombination check fails | `henselAll_spec` |
| no good prime or precision in range | `zcertOf` falls back and fails | `zcertOf_complete` |
| the producer's certificate fails on an irreducible polynomial | incompleteness downstream (places, `IrrCertSystem`) | `zcertOf_complete` |
| `factorQ` misses a factor or returns a reducible one | wrong residue fields, places, splitting fields | `factorQ_spec` |
| a factor comes without a passing certificate | an unchecked irreducibility claim | `factorQ_certified` |
| ℚ has no complete irreducibility system | the `K`-stack's ℚ instance fails | `irrCertSystem_rat` |
| no realization exists | vacuous answers (item 10) | `exists_algReal` |
| an `integral` answer that holds is not an elementary integral | the meaning disagrees with "elementary" | `holds_integral_elementary` |
| an `integral` answer with non-explicit constants (`μ = 0`, reducible or non-monic `μ`) | constants not in the number field `ℚ[z]/(μ)`; an unconstrained `ρ` | `holds_integral_explicit` |
| Berlekamp on a constant (`f = 1`) | a non-irreducible "factor" | `berlekamp_spec` (its `1 ≤ natDegree`) |
| ℚ has no factorization system | F2's interface has no ℚ instance | `factorSystem_rat` |
| a factorization service with no irreducibility service (F2's second half unmet) | the `K`-stack's `checkPlace` has no `IrrCertSystem (NF P)` | `irrCert_of_factorSystem` |
| a complete run does not decide elementarity | the specification is not the decision procedure | `elementary_iff_of_completeOn` |

The output of `check_failure_sites.py` is under "Commands run".

### 8. Mutation table (`scripts/mutate_common.py`, `--strict-listings`)

The spec is `notes/decisions/0052-mutants.json`, a copy of `~/scratch/adr52/v3/mutants.json`.
- **Proved helpers:** none are listed. The proved B-S3 construction keeps its proofs in the base,
  and mutant M19 replaces them with `sorry` in its own text.
- **19 executable mutants** (`#guard`s):
  - M1–M18 on F1 (M17 is v2's L-3; M18 the `FactorSystem ℚ` instance);
  - M19 on v3's `FactorSystem.toIrrCert` (B-S3).
- **16 proofs-on mutants** on the meaning A-D3/A-D5, `Valid`, A-D6, B-D1 and F-D8:
  - P7–P13 are v2's;
  - v3 re-anchors P7 (now `μ`'s irreducibility dropped), P10 and P11 to v3's text;
  - v3 adds P14 (v2's `.outOfScope ⇒ Valid` back, re-review H-1), P15 (`μ` monic dropped, L-1)
    and P16 (`refused_meaning` for the empty scope instead of `S`, H-1).

  They are caught by the tests' `rfl` pins and by the tests' uses of the structures' fields
  (harness rule 8).
- **On v2's first run, M15 survived** (`fmonic` without its inverse), because its call sites only
  see monic input. It is caught by a direct guard (rule 9b).

```
$ nice -n 19 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue \
    python3 scripts/mutate_common.py ~/scratch/adr52/v3/mutants.json --root . --strict-listings --timeout 600
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (5.2 s, peak 5271 MB)
M1 berlekamp: one null-space vector too few: 19 #guard failures, 0 other errors -> caught
M2 rref: no elimination in the other rows: 10 #guard failures, 0 other errors -> caught
M3 berlekampAt: Q, not Q - I: 20 #guard failures, 0 other errors -> caught
M4 rabinWit: d in place of d / r: 17 #guard failures, 0 other errors -> caught
M5 henselStep: sigma from t: 15 #guard failures, 0 other errors -> caught
M6 hensel2: one step skipped: 15 #guard failures, 0 other errors -> caught
M7 precision: c dropped: 8 #guard failures, 0 other errors -> caught
M8 goodPrime: no squarefree test: 17 #guard failures, 0 other errors -> caught
M9 scaleD: fold from 0: 20 #guard failures, 0 other errors -> caught
M10 recombine: no division test: 6 #guard failures, 0 other errors -> caught
M11 factorQ: multiplicity i, not i + 1: 16 #guard failures, 0 other errors -> caught
M12 unscale: D^i and D^d swapped: 1 #guard failures, 0 other errors -> caught
M13 zquotMonic: the quotient term dropped: 5 #guard failures, 0 other errors -> caught
M14 modFacOf: Rabin witnesses of f, not of the factors: 9 #guard failures, 0 other errors -> caught
M15 fmonic: no inverse: 2 #guard failures, 0 other errors -> caught
M16 factorSqf: degree ≤ 1 test widened to ≤ 2: 1 #guard failures, 0 other errors -> caught
M17 zcertAt: the pattern's factors are Berlekamp's, not the lifts (L-3): 1 #guard failures, 0 other errors -> caught
M18 factorSystemQ: factor through Yun only (decision 5's instance): 2 #guard failures, 2 other errors -> caught
M19 toIrrCert: no factorization test (B-S3): 2 #guard failures, 1 other errors -> caught
summary: 19 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (5.2 s, peak 5274 MB)
P1 Holds: notElementary reads True: 0 #guard failures, 1 other errors -> caught (proofs on)
P2 Holds: integral without the nonvanishing of the u_i: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 Holds: integral without the root of mu: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 Valid: irreducibility dropped: 0 #guard failures, 3 other errors -> caught (proofs on)
P5 CompleteOn: total without the scope: 0 #guard failures, 5 other errors -> caught (proofs on)
P6 CompleteOn: refused_of_invalid dropped: 0 #guard failures, 9 other errors -> caught (proofs on)
P7 Holds: integral without mu's irreducibility (M-1; semantic since v3, L-1): 0 #guard failures, 4 other errors -> caught (proofs on)
P8 Holds: integral without v's nonzero denominator (L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
P9 Holds: integral without the u_i's nonzero denominators (L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
P10 CompleteOn: refused_meaning dropped (L-2): 0 #guard failures, 11 other errors -> caught (proofs on)
P11 Meaning: outOfScope claims nothing (L-2; v3: H-1): 0 #guard failures, 5 other errors -> caught (proofs on)
P12 IrrCertSystem: completeness existential again (M-4): 0 #guard failures, 4 other errors -> caught (proofs on)
P13 irrCertSystemQ: a different producer (decision 5's instance): 0 #guard failures, 8 other errors -> caught (proofs on)
P14 Meaning: outOfScope claims Valid again (v2's meaning; re-review H-1): 0 #guard failures, 8 other errors -> caught (proofs on)
P15 Holds: integral without mu monic (L-1): 0 #guard failures, 5 other errors -> caught (proofs on)
P16 CompleteOn: refused_meaning for the empty scope, not S (H-1): 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 16 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
202.92 s
exit 0
```

### 9–14.

- **9 (corpus reach):** no corpus claim in this ADR.
- **10 (non-vacuity):** A-S1, with its failure-site row.
- **11 (routing):** no routing change.
- **12 (non-vacuous negative controls):**
  - `x⁴ + 4` is reducible with no rational root (two quadratic factors), so a root test alone would
    pass it.
  - The Rabin control uses the very polynomial whose factors pass.
  - Each mutant's failing guard is a real mis-factorization.
- **13 (`ImplSound`/`ImplDecides`):** not applicable. This ADR implements no level question
  (ADR 0034). F1's completeness is about factorization, and the target's totality will be stated
  through `CompleteOn` at W8.
- **14 (statement check):** `Test/Adr52Statements.lean` with its negative-control script joins
  `fullsuite.sh` and `ci.yml` in the F1 build merge.
  - **Under rule R2 (b), (c)** it also `#guard`s on real inputs the runs it is about: `factorQ`
    and `zcertOf`, and, through the interfaces, `factorSystemQ`, `irrCertSystemQ` and
    `factorSystemQ.toIrrCert`. The check fails to compile if one is made `noncomputable`, and
    rule R2 (a)'s scan rejects `@[implemented_by]`.
  - **Every later milestone's statement check** does the same for its run, on valid in-scope
    inputs with non-refused answers: an `integral` and a `notElementary` wherever the scope has
    them (rules R1, R2 (b)).

## Commands run (2026-11-21)

In worktree `~/scratch/wt-adr52` (from `origin/main` `bd6c054a`; `.lake/build` copied from the
route S build worktree, then `lake build Risch`: `Build completed successfully (4844 jobs)`).
Every Lean run was under `nice -n 19 systemd-run --user --scope -p MemoryMax=16G
-p MemorySwapMax=0`, without the gate lock.

**Draft v3:**
- **The draft and its tests:** `cat Draft.lean TestsBody.lean > Compiled.lean; /usr/bin/time
  lake env lean Compiled.lean` (in `~/scratch/adr52/v3/`): exit 0, 0 errors, 9 `sorry` warnings
  (the unproved statements), 45 `#guard`s, 21 `example`s and 3 test theorems; 5.40 s, 4.59 GB.
- **Controls** (each is `Compiled.lean` with one line added before the final `end`):
  - `N3.lean` (`#guard` on the noncomputable `refuseAll`), `N4.lean` (`#eval` on it), and
    `N5.lean` (`#guard` through the classical instance `classicalIrr ℚ`): exit 1 each,
    `error(lean.dependsOnNoncomputable): failed to compile definition`;
  - `AdrNegG.lean` (a false guard, `berlekamp 5 1 == [X]`): exit 1, "Expression … did not
    evaluate to `true`".
- **Mutation:** the command and output under item 8: exit 0 (3 min 24 s on the first v3 run).
  The final run, after B-S3's theorem was added, gives the same verdicts.
- **Failure sites:** `python3 scripts/check_failure_sites.py notes/decisions/0052-alg-complete.md
  --section "7. Failure-site table" --draft ~/scratch/adr52/v3/Draft.lean`: `failure-site check
  passed (15 rows, …)`, exit 0. The negative controls `AdrNeg1.md` and `AdrNeg2.md`, run against
  the v3 draft, exit 1 each ("undeclared: zcertOf_complete_bogus"; "names no theorem/lemma of the
  draft").
- **The pre-flight scan** (branch `preflight-no-implemented-by`, worktree `~/scratch/wt-noimpl`):
  - `python3 scripts/check_no_implemented_by.py` on `main`'s `Risch/`: "no implemented_by/extern
    in Risch/", exit 0. `Risch/FF/Poly.lean`'s docstring mention is not a hit.
  - `scripts/ci_local/preflight.sh`: `preflight: passed`.
  - `scripts/test_preflight.sh`: all cases ok, including the new cases:
    - `implemented-by` (`runIB` in a `Risch/` file): exit 1;
    - `implemented-by-names`, which reports `Risch/PreflightIB.lean:6`;
    - `extern-list` and `attribute-form`: exit 1;
    - `implemented-by-comments`: exit 0.
  - The rule-12 self-tests after a change to `scripts/ci_local*`: `test_ci_local.sh` (84 ok,
    0 FAIL), `test_docs_only.sh` and `test_gate_merge.sh`, all cases ok.
- **The review note's provenance check:** `~/scratch/adr52/v3/prov52.py` (in the note).

**Draft v2 (kept):**
- **The draft and its tests:** `cat Draft.lean TestsBody.lean > Compiled.lean; /usr/bin/time
  lake env lean Compiled.lean` (in `~/scratch/adr52/v2/`): exit 0, 0 errors, 10 `sorry` warnings
  (the unproved statements), 40 `#guard`s, 16 `example`s and 2 test theorems; 5.12 s, 4.58 GB.
- **Controls:**
  - `N3.lean` (`#guard` on the noncomputable `refuseAll`) and `N4.lean` (`#eval` on it), on the
    final draft (first run as `AdrNeg3`/`AdrNeg4` on the first v2 push): exit 1 each, `error(lean.dependsOnNoncomputable): failed to compile definition … depends on
    'refuseAll', which is 'noncomputable'`;
  - `AdrNegG.lean` (a false guard, `berlekamp 5 1 == [X]`): exit 1, "Expression … did not
    evaluate to `true`".
- **Mutation:** the command and output under item 8: exit 0.
- **Failure sites:** `python3 scripts/check_failure_sites.py notes/decisions/0052-alg-complete.md
  --section "7. Failure-site table" --draft ~/scratch/adr52/v2/Draft.lean`: `failure-site check passed (14 rows, …)`, exit 0. Negative
  controls (`~/scratch/adr52/AdrNeg1.md`, a bogus `zcertOf_complete_bogus`; `AdrNeg2.md`, a row
  citing only the library's `checkIrrZ`), re-run against the v2 draft: exit 1 each (`AdrNeg1`: "undeclared: zcertOf_complete_bogus"; `AdrNeg2`: "names no theorem/lemma of the draft").
- **The review note's provenance check:** `~/scratch/adr52/v2/prov52.py` (in the note).

**Draft v1 (kept):**
- **The draft and its tests:** exit 0, 10 `sorry` warnings, 31 `#guard`s and 7 `example`s; 3.50 s,
  4.56 GB. Two false guards appended: both errors.
- **Mathlib names `#check`ed:** `Nat.exists_prime_lt_and_le_two_mul`,
  `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, `hensels_lemma`,
  `Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff` (`~/scratch/adr52/Checks.lean`, under
  `import Mathlib`; the review found that the first is not imported by `Risch`: a later obligation).
  Two guessed names (`Polynomial.roots_X_pow_card_sub_X`,
  `Polynomial.squarefree_iff_coprime_derivative`) do not exist and are not cited.
- **Sources:** Trager's thesis pp. 43–48 read as page images. GCL's text layer was searched with
  `pdftotext`, and printed page numbers taken from its running heads.
- **Reservation:** `RESERVED.md` row 0052, merged to `main` documentation-only under the gate lock
  (`e7d121e8`; `docs_only.sh`: `docs-only`).

## Appendix A: the Lean draft (`~/scratch/adr52/v3/Draft.lean`, verbatim; draft v3)

```lean
import Risch

/-!
# ADR 0052 draft v3: the complete algebraic integrator over `ℚ(x)`

**Draft for sign-off; statements are `sorry`.** Three parts.

* **A. The target theorem, as a specification on runs** (decisions (1)–(4) of the lead,
  2026-11-21). An input is a curve `f(x, y) = yⁿ + Σ lowᵢ(x) yⁱ` over `ℚ[x]` and an integrand
  `g = (Σ numᵢ(x) yⁱ)/den(x)`; no witness. A run answers `integral` (an antiderivative
  `v + Σ cᵢ log uᵢ` with constants in `ℚ[z]/(μ)`, read through a root of `μ` in the constants),
  `notElementary`, or `refused`. `CompleteOn S run`: the run is sound in every realization,
  never refuses a valid input in the scope `S`, refuses every invalid input, and every refusal's
  reason is true of the input. The final target is `CompleteOn (fun _ => True) integrateAlg` for
  a specific **computable** `def integrateAlg`; a milestone signs off its own `S` and its own
  computable run (sign-off rules R1–R2 in the ADR: `S` is a predicate on the input alone, never
  referring to a run, producer or oracle, and contains valid inputs the run answers; the run is a
  computable `def` with no `@[implemented_by]`/`@[extern]`, which the milestone's statement check
  `#guard`s on valid in-scope inputs with non-refused answers).
  Realizations have **no degree field** (`GReal.deg` is dropped): the constant field is whatever
  it is (decision (1)), and a realization picks one component of `f` over the constants.
* **B. Irreducibility and factorization over `K`** (the foundation's one non-mechanical piece):
  the obligations a certificate system over a computable field `K` must meet (sound, with a
  computable producer that is complete), and the factorization F2 must supply over `K`. Load-bearing for
  the `K`-generic stack: with the check stubbed, the spike (`~/scratch/spike-nfcheck/REPORT.md`)
  accepted a Picard-curve fibre whose residue polynomial splits over `ℚ(√−3)` (resp. `ℚ(∛2)`).
* **C. Milestone F1: computable factorization over `ℚ` with completeness.** A producer of ADR
  0033's `ZCert` (Berlekamp's factorization mod `p` with Rabin witnesses, multi-factor Hensel
  lifting, the Mignotte precision) and Zassenhaus recombination, giving `factorQ`. Soundness is
  checkable (`checkIrrZ`, ADR 0033's S1); the statements here are the completeness ones.
-/

universe u

namespace Risch.AlgC

open CompPoly Risch.GC Risch.NumField
open scoped Differential

/-! ## A. The target theorem -/

/-- **A-D1. The input:** the curve and the integrand, no witness (rule 9c). -/
structure AlgInput where
  C : Curve
  num : List PQ
  den : PQ
deriving Inhabited

/-- **A-D1. Valid input:** a curve (`n ≥ 2`, `n` lower coefficients), `f` irreducible over `ℚ(x)`,
a nonzero denominator. Absolute irreducibility is **not** required (decision (1)). -/
def AlgInput.Valid (inp : AlgInput) : Prop :=
  inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0

/-- **A-D2. Elements of `k(x, y)` over a constant field `k = ℚ[z]/(μ)`:** `Σᵢ numᵢ yⁱ / den`,
each coefficient a polynomial in `x` whose coefficients are polynomials in `z` (read mod `μ`). -/
structure AElt where
  num : List (List PQ)
  den : List PQ
deriving Inhabited

/-- **A-D2. An antiderivative** `v + Σ cᵢ log uᵢ` over `ℚ[z]/(μ)` (Trager: `μ` from the residues'
splitting field, decision (2)). The meaning (A-D5) requires `μ` monic irreducible over `ℚ`
(review M-1, stated semantically since v3, re-review L-1): the constant field is the explicit
`ℚ[z]/(μ)`. No certificate field: a computable run finds `μ`'s irreducibility through
`IrrCertSystem ℚ` (decision 5), and the answer type depends on no implementation. -/
structure AlgAntider where
  μ : PQ
  v : AElt
  logs : List (PQ × AElt)
deriving Inhabited

/-- **A-D3. Why a run refused.** Each reason has a meaning (`AlgRefuse.Meaning`) that
`CompleteOn` requires to be true of the input (review L-2). -/
inductive AlgRefuse where
  | invalidCurve
  | reducible
  | zeroDenominator
  | outOfScope
deriving DecidableEq, Repr, Inhabited

/-- **A-D3. What a refusal reason claims about the input**, for a run complete on the scope `S`
(no realization needed): an invalid curve, `f` reducible over `ℚ(x)`, a zero denominator, or
(`outOfScope`) an input **outside `S`** (re-review H-1: with v2's `Valid` here, every complete
run decided irreducibility over `ℚ(x)` on all inputs, for every `S`). At `S = fun _ => True`,
`.outOfScope` is never true: the final run decides `Valid` everywhere. -/
def AlgRefuse.Meaning (S : AlgInput → Prop) (inp : AlgInput) : AlgRefuse → Prop
  | .invalidCurve => inp.C.Valid = false
  | .reducible => ¬ Irreducible inp.C.toPolyK
  | .zeroDenominator => inp.den = 0
  | .outOfScope => ¬ S inp

/-- **A-D3. Answers.** `notElementary` carries no data the meaning reads (provenance only). -/
inductive AlgResult (inp : AlgInput) where
  | integral (a : AlgAntider)
  | notElementary
  | refused (why : AlgRefuse)
deriving Inhabited

/-- **A-D4. A realization** of the curve over the constants `Ck`: `x′ = 1`, `f(x, y) = 0`, the
constants are exactly `Ck`, `L = Ck(x, y)`. No degree field: when `f` is not absolutely
irreducible, `y` is a root of one component (decision (1)). -/
structure AlgReal (inp : AlgInput) (Ck L : Type u) [Field Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] where
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ L) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤

variable {inp : AlgInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `p(x)` in `L`. -/
noncomputable def AlgReal.vx (R : AlgReal inp Ck L) (p : PQ) : L :=
  (CPolynomial.toPoly p).eval₂ (algebraMap ℚ L) R.x

/-- The integrand's value `(Σ numᵢ(x) yⁱ)/den(x)`. -/
noncomputable def AlgReal.gVal (R : AlgReal inp Ck L) : L :=
  (∑ i ∈ Finset.range inp.num.length, R.vx (inp.num.getD i 0) * R.y ^ i) / R.vx inp.den

/-- A constant `c(z) ∈ ℚ[z]` at `z = ρ`. -/
noncomputable def cval (ρ : Ck) (c : PQ) : Ck := (CPolynomial.toPoly c).eval₂ (algebraMap ℚ Ck) ρ

/-- A polynomial in `x` with coefficients in `ℚ[z]`, at `z = ρ`, in `L`. -/
noncomputable def AlgReal.kx (R : AlgReal inp Ck L) (ρ : Ck) (a : List PQ) : L :=
  ∑ j ∈ Finset.range a.length, algebraMap Ck L (cval ρ (a.getD j 0)) * R.x ^ j

/-- An `AElt` at `z = ρ`, in `L`. -/
noncomputable def AlgReal.eval (R : AlgReal inp Ck L) (ρ : Ck) (e : AElt) : L :=
  (∑ i ∈ Finset.range e.num.length, R.kx ρ (e.num.getD i []) * R.y ^ i) / R.kx ρ e.den

/-- **A-D5. What an answer means.** `integral`: `μ` is monic and irreducible over `ℚ` (review
M-1; semantic since v3, re-review L-1), and for some root `ρ` of `μ` in `Ck` the denominators of `v` and of
every `uᵢ` are nonzero at `z = ρ` (review L-1), every `uᵢ ≠ 0`, and the integrand is
`(v)′ + Σ cᵢ (uᵢ)′/uᵢ` at `z = ρ`. `notElementary`: no elementary integral, new constants
allowed. Refusals claim nothing here; their reasons' meaning is `CompleteOn.refused_meaning`. -/
def AlgResult.Holds (R : AlgReal inp Ck L) : AlgResult inp → Prop
  | .integral a => (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) ∧
      ∃ ρ : Ck, cval ρ a.μ = 0 ∧
      R.kx ρ a.v.den ≠ 0 ∧ (∀ cu ∈ a.logs, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
      R.gVal = (R.eval ρ a.v)′ +
        (a.logs.map fun cu => algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum
  | .notElementary => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-- **A-D6. The specification** (decision (3): totality is semantic; runtime is unbounded).
`CompleteOn S run`: sound in every realization; never refuses a valid input in scope `S`; refuses
every invalid input; every refusal's reason is true of the input for the scope `S` (review L-2,
re-review H-1).

**Sign-off rules (ADR 0052 R1–R2; review M-2, M-3; re-review M-1, M-2, L-2).** `CompleteOn` alone
does not make a run a decision procedure: the empty scope, a scope defined through the run or
disjoint from `Valid`, and a noncomputable run answering by choice all satisfy it (Appendix B).
So every milestone's statement, and the headline, are `CompleteOn S run` for
(R1) a scope `S` that is a predicate on the input alone, never referring to a run, producer or
oracle, and containing valid inputs that the run answers (the statement check exhibits them), and
(R2) a specific **computable** `def run`: no declaration in `Risch/` carries `@[implemented_by]`
or `@[extern]` (a pre-flight scan; speed-ups only by `@[csimp]`), and the statement check
`#guard`s the run on valid in-scope inputs with non-refused answers, an `integral` and a
`notElementary` wherever the scope has them (Lean refuses `#guard`/`#eval` on a `noncomputable`
def). R2 covers every interface instance the run uses: a computable `def`, `#guard`ed through
the interface on real inputs. -/
structure CompleteOn (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) : Prop where
  sound : ∀ (inp : AlgInput) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (run inp).Holds R
  total : ∀ inp, inp.Valid → S inp → ∀ why, run inp ≠ .refused why
  refused_of_invalid : ∀ inp, ¬ inp.Valid → ∃ why, run inp = .refused why
  refused_meaning : ∀ inp why, run inp = .refused why → why.Meaning S inp

/-- **A-S1 (non-vacuity).** Every valid input has a realization over every algebraically closed
`Ck` of characteristic 0 (one component of `f`). -/
theorem exists_algReal (inp : AlgInput) (h : inp.Valid) (Ck : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra Ck L) (_ : CharZero L),
      Nonempty (AlgReal inp Ck L) := by
  sorry

/-- **A-S2 (an `integral` answer is elementary).** -/
theorem holds_integral_elementary (R : AlgReal inp Ck L) (a : AlgAntider)
    (h : (AlgResult.integral a : AlgResult inp).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  sorry

/-- **A-S3 (the decision, as an iff).** A run complete on `S` decides elementarity on valid
inputs in scope, in every realization. -/
theorem elementary_iff_of_completeOn {S : AlgInput → Prop}
    {run : (inp : AlgInput) → AlgResult inp} (hc : CompleteOn S run) {inp : AlgInput}
    (hv : inp.Valid) (hs : S inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ a, run inp = .integral a := by
  sorry

/-- **A-S4 (the answer's constant field is explicit; review M-1).** In an `integral` answer that
holds, `μ` is monic and irreducible over `ℚ`: the constants are `ℚ[z]/(μ)`, a number field.
Immediate since v3 (re-review L-1). -/
theorem holds_integral_explicit (R : AlgReal inp Ck L) (a : AlgAntider)
    (h : (AlgResult.integral a : AlgResult inp).Holds R) :
    (CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) :=
  ⟨h.1, h.2.1⟩

/-! ## B. Irreducibility and factorization over a computable field `K` -/

/-- **B-D1. A certificate system** for irreducibility of monic polynomials over `K`: a checker
on witnesses, sound, and a computable producer that is complete (its witness passes for every
monic irreducible polynomial; review M-4), so `check g (produce g)` decides irreducibility of a
monic `g`. The `K`-generic curve stack's `checkPlace`/`checkFibre`/`checkIrr` take one (today's
ℚ checks `checkIrrQZ` are its ℚ fast path). -/
structure IrrCertSystem (K : Type) [Field K] [BEq K] [LawfulBEq K] (W : Type) where
  check : Poly K → W → Bool
  produce : Poly K → W
  sound : ∀ g w, check g w = true → Irreducible (CPolynomial.toPoly g)
  complete : ∀ g : Poly K, g.leadingCoeff = 1 → Irreducible (CPolynomial.toPoly g) →
    check g (produce g) = true

/-- **B-D2. A factorization system over `K`** (what F2 must supply; review M-4): every nonzero
`g` is `lc(g) · Π qᵉ` with the `q` monic irreducible and pairwise distinct, every `e ≥ 1`. Places
and fibres need the factors, not only certificates for given ones. -/
structure FactorSystem (K : Type) [Field K] [BEq K] [LawfulBEq K] where
  factor : Poly K → List (Poly K × ℕ)
  spec : ∀ g : Poly K, g ≠ 0 →
    CPolynomial.C g.leadingCoeff * ((factor g).map fun qe => qe.1 ^ qe.2).prod = g ∧
      ((factor g).map (·.1)).Nodup ∧
      ∀ qe ∈ factor g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧ 1 ≤ qe.2

/-- **B-S3's construction (an irreducibility service from a factorization service; re-review
M-2, informational).** A computable `IrrCertSystem K Unit` from any `FactorSystem K`: `g` passes iff it
is nonzero and its own factorization is `[(g, 1)]`. So F2's one hard obligation is
`FactorSystem`; certificate systems with real witnesses are for checked accelerators. -/
def FactorSystem.toIrrCert {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq (Poly K)]
    (F : FactorSystem K) : IrrCertSystem K Unit where
  check g _ := decide (g ≠ 0 ∧ F.factor g = [(g, 1)])
  produce _ := ()
  sound g _ h := by
    obtain ⟨hg, hf⟩ := of_decide_eq_true h
    have := ((F.spec g hg).2.2 (g, 1) (by rw [hf]; exact List.mem_singleton_self _)).2.1
    exact this
  complete g hlc hi := by
    have hg : g ≠ 0 := by
      rintro rfl; simp [CPolynomial.toPoly_zero] at hi
    refine decide_eq_true ⟨hg, ?_⟩
    obtain ⟨hprod, -, hfac⟩ := F.spec g hg
    have hp := congrArg CPolynomial.toPoly hprod
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, hlc, Polynomial.C_1, one_mul] at hp
    have hprodT : ∀ l : List (Poly K × ℕ),
        CPolynomial.toPoly ((l.map fun qe => qe.1 ^ qe.2).prod) =
          (l.map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod := by
      intro l; induction l with
      | nil => simp [CPolynomial.toPoly_one]
      | cons a l ih => simp [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, ih]
    rw [hprodT] at hp
    have hnu : ∀ qe ∈ F.factor g, ¬ IsUnit (CPolynomial.toPoly qe.1 ^ qe.2) := fun qe hq hu' =>
      (hfac qe hq).2.1.not_isUnit ((isUnit_pow_iff (by have := (hfac qe hq).2.2; omega)).1 hu')
    have hi' : Irreducible (((F.factor g).map fun qe => CPolynomial.toPoly qe.1 ^ qe.2).prod) := by
      rwa [← hp] at hi
    match hl : F.factor g, hi', hnu, hfac, hp with
    | [], hi', _, _, _ => exact absurd hi' (by simp)
    | (q, e) :: rest, hi', hnu, hfac, hp =>
      have hrest : rest = [] := by
        rcases rest with _ | ⟨qe', rest'⟩
        · rfl
        · rw [List.map_cons, List.prod_cons] at hi'
          rcases hi'.isUnit_or_isUnit rfl with h1 | h1
          · exact absurd h1 (hnu _ (List.mem_cons_self ..))
          · rw [List.map_cons, List.prod_cons] at h1
            exact absurd (isUnit_of_mul_isUnit_left h1)
              (hnu _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      subst hrest
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hi' hp
      have he : e = 1 := by
        obtain ⟨-, hq, he1⟩ := hfac (q, e) (List.mem_cons_self ..)
        rcases Nat.exists_eq_add_of_le he1 with ⟨k, rfl⟩
        rcases k with _ | k
        · rfl
        · rw [show 1 + (k + 1) = (k + 1) + 1 by omega, pow_succ] at hi'
          rcases hi'.isUnit_or_isUnit rfl with h1 | h1
          · exact absurd ((isUnit_pow_iff (by omega)).1 h1) hq.not_isUnit
          · exact absurd h1 hq.not_isUnit
      subst he
      have hq : q = g := CPolynomial.toPoly_injective (by rw [← hp, pow_one])
      rw [hq]

/-- **B-S3.** Every factorization system gives an irreducibility certificate system (proved:
`FactorSystem.toIrrCert`, sound by `spec`, complete by unique factorization of a monic irreducible
`g`), whose check is "`g ≠ 0` and `factor g = [(g, 1)]`". -/
theorem irrCert_of_factorSystem {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq (Poly K)]
    (F : FactorSystem K) :
    ∃ S : IrrCertSystem K Unit, ∀ g w, S.check g w = decide (g ≠ 0 ∧ F.factor g = [(g, 1)]) :=
  ⟨F.toIrrCert, fun _ _ => rfl⟩

/-- **B-D3. F2's obligation, stated now (re-review M-2).** Constant fields come from the runs'
`μ`, so F2 delivers a **family**: for every number field `NF P` it is handed (its `Field`
instance from `Fact (Irreducible P.poly)`, which a passing `checkIrrZ` gives:
`fact_irreducible_of_checkIrrZ`), a factorization system over it, as one computable `def` of this
type, `#guard`ed through the interface on real inputs (rule R2). Its irreducibility service then
follows by B-S3 (`IrrCertDeliverable`). -/
abbrev FactorDeliverable : Type :=
  (P : CompPoly.Extension.ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → FactorSystem (NF P)

/-- **B-D3.** The irreducibility half of F2's obligation (met from `FactorDeliverable` by B-S3,
or directly by a checked accelerator with its own witnesses). -/
abbrev IrrCertDeliverable (W : CompPoly.Extension.ExtensionParams ℚ → Type) : Type :=
  (P : CompPoly.Extension.ExtensionParams ℚ) → [Fact (Irreducible P.poly)] → IrrCertSystem (NF P) (W P)

-- B-S1 and B-S2 (ℚ's systems, from F1's producer and factorization) are stated after F1's
-- definitions, at the end of part C, where F1's `irrCertSystemQ` and `factorSystemQ` are the first
-- instances of these interfaces (the interface principle: the Risch code depends only on
-- interfaces stating a service's contract, correctness and completeness; implementations are
-- instances, so another verified implementation or a checked accelerator can be swapped in).

/-! ## C. Milestone F1: computable factorization over `ℚ` with completeness -/

section IntPoly

/-- Integer polynomials as ascending coefficient lists (trailing zeros trimmed by `ztrim`). -/
def ztrim (f : List ℤ) : List ℤ := (f.reverse.dropWhile (· == 0)).reverse
def zadd (f g : List ℤ) : List ℤ :=
  ztrim ((List.range (max f.length g.length)).map fun i => f.getD i 0 + g.getD i 0)
def zneg (f : List ℤ) : List ℤ := f.map (- ·)
def zsub (f g : List ℤ) : List ℤ := zadd f (zneg g)
def zmul (f g : List ℤ) : List ℤ :=
  if f.isEmpty || g.isEmpty then [] else
  ztrim ((List.range (f.length + g.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => f.getD i 0 * g.getD (k - i) 0).sum)
def zscale (c : ℤ) (f : List ℤ) : List ℤ := ztrim (f.map (c * ·))
/-- Exact division of the coefficients by `N` (used where they are divisible). -/
def zdivN (N : ℤ) (f : List ℤ) : List ℤ := ztrim (f.map (· / N))
/-- Quotient by a monic `g` (long division over `ℤ`). -/
def zquotMonic (f g : List ℤ) : List ℤ :=
  let dg := g.length - 1
  let steps := f.length - dg
  let (q, _) := (List.range steps).foldl (fun (qr : List ℤ × List ℤ) _ =>
      let (q, r) := qr
      let d := r.length - 1
      if d < dg then (q, r) else
      let c := r.getD d 0
      let sh := List.replicate (d - dg) 0 ++ g.map (c * ·)
      (zadd q (List.replicate (d - dg) 0 ++ [c]),
       ztrim ((List.range d).map fun i => r.getD i 0 - sh.getD i 0))) ([], f)
  q

end IntPoly

section ModP

variable (p : ℕ) [Fact p.Prime]

instance : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩

/-- `f mod p`. -/
def toFp (f : List ℤ) : Poly (ZMod p) := polyZ p f
/-- Coefficients `0 … p−1` of a polynomial over `𝔽_p`, as integers. -/
def ofFp (g : Poly (ZMod p)) : List ℤ :=
  ztrim ((List.range (g.natDegree + 1)).map fun i => ((g.coeff i).val : ℤ))
/-- The monic associate. -/
def fmonic (g : Poly (ZMod p)) : Poly (ZMod p) := CPolynomial.C (g.leadingCoeff)⁻¹ * g
/-- The monic gcd (CompPoly's normalized extended gcd). -/
def fgcd (a b : Poly (ZMod p)) : Poly (ZMod p) := (CPolynomial.normXgcd a b).1

/-- **F-D1.** Reduced row echelon form over `𝔽_p`, returning the pivot columns. -/
def rref (A : List (List (ZMod p))) (ncols : ℕ) : List (List (ZMod p)) × List ℕ :=
  (List.range ncols).foldl (fun (st : List (List (ZMod p)) × List ℕ) c =>
    let (M, piv) := st
    let r := piv.length
    match ((List.range M.length).filter (r ≤ ·)).find? (fun i => (M.getD i []).getD c 0 != 0) with
    | none => (M, piv)
    | some i =>
      let rowI := M.getD i []
      let inv := (rowI.getD c 0)⁻¹
      let rowN := rowI.map (inv * ·)
      let M1 := (M.set i (M.getD r [])).set r rowN
      let M2 := (List.range M1.length).map fun j =>
        if j = r then rowN else
          let rj := M1.getD j []
          let f := rj.getD c 0
          (List.range ncols).map fun k => rj.getD k 0 - f * rowN.getD k 0
      (M2, piv ++ [c])) (A, [])

/-- **F-D1.** A basis of the null space `{v : A v = 0}` (`A` with `ncols` columns). -/
def nullspace (A : List (List (ZMod p))) (ncols : ℕ) : List (List (ZMod p)) :=
  let (M, piv) := rref p A ncols
  ((List.range ncols).filter (fun j => !piv.contains j)).map fun j =>
    (List.range ncols).map fun k =>
      if k = j then 1 else
      match piv.idxOf? k with
      | some i => -((M.getD i []).getD j 0)
      | none => 0

/-- **F-D1.** Berlekamp's matrix `Q − I` transposed: column `i` holds `X^{ip} mod f − Xⁱ`. -/
def berlekampAt (f : Poly (ZMod p)) : List (List (ZMod p)) :=
  let n := f.natDegree
  let xp := powMod p f CPolynomial.X p
  let rows := (List.range n).map fun i =>
    let q := (List.range i).foldl (fun acc _ => (acc * xp) % f) (1 % f)
    (List.range n).map fun j => q.coeff j - (if i = j then 1 else 0)
  (List.range n).map fun j => (List.range n).map fun i => (rows.getD i []).getD j 0

/-- **F-D1. Berlekamp's factorization** of a monic squarefree `f` over `𝔽_p` into monic
irreducibles: split by `gcd(g, v − s)` over the null-space basis `v` and `s ∈ 𝔽_p`, until the
number of factors is the null space's dimension. Deterministic. -/
def berlekamp (f : Poly (ZMod p)) : List (Poly (ZMod p)) :=
  let n := f.natDegree
  if n ≤ 1 then [fmonic p f] else
  let basis := (nullspace p (berlekampAt p f) n).map fun v =>
    ((List.range n).map fun i => CPolynomial.C (v.getD i 0) * CPolynomial.X ^ i).sum
  let r := basis.length
  basis.foldl (fun facs v =>
    (List.range p).foldl (fun facs s =>
      if r ≤ facs.length then facs else
      facs.flatMap fun g =>
        if g.natDegree ≤ 1 then [g] else
        let h := fgcd p g (v - CPolynomial.C (s : ZMod p))
        if 0 < h.natDegree && h.natDegree < g.natDegree then [h, fmonic p (g / h)] else [g])
      facs) [fmonic p f]

/-- **F-D2. Rabin witnesses** for a monic irreducible `g` of degree `d` over `𝔽_p`: for each prime
`r ∣ d` (deduplicated, in `primeFactorsList` order), the Bézout pair of
`X^(p^(d/r)) − X mod g` and `g`, as integer lists (ADR 0025's `IrrCert.rabin` format). -/
def rabinWit (g : Poly (ZMod p)) : List (List ℤ × List ℤ) :=
  let d := g.natDegree
  d.primeFactorsList.dedup.map fun r =>
    let w := frob p g (d / r) - CPolynomial.X % g
    let (_, s, t) := CPolynomial.normXgcd w g
    (ofFp p s, ofFp p t)

/-- **F-D2.** The certified factorization of `f mod p` (ADR 0033's `ModFac`). -/
def modFacOf (f : List ℤ) : ModFac :=
  let gs := berlekamp p (toFp p f)
  ⟨p, gs.map (ofFp p), gs.map (rabinWit p)⟩

/-- **F-D3.** One linear Hensel step `p^j → p^(j+1)` for `f ≡ g·h` (all monic over `ℤ`), with
`s·h + t·g ≡ 1 (mod p)`. -/
def henselStep (j : ℕ) (f g h : List ℤ) (s t : Poly (ZMod p)) : List ℤ × List ℤ :=
  let pj : ℤ := (p : ℤ) ^ j
  let e := toFp p (zdivN pj (zsub f (zmul g h)))
  let gb := toFp p g
  let hb := toFp p h
  let es := e * s
  let σ := es % gb
  let q := es / gb
  let τ := e * t + q * hb
  (zadd g (zscale pj (ofFp p σ)), zadd h (zscale pj (ofFp p τ)))

/-- **F-D3.** Two-factor lift to `p^k`. -/
def hensel2 (k : ℕ) (f : List ℤ) (g h : Poly (ZMod p)) : List ℤ × List ℤ :=
  let (_, s, t) := CPolynomial.normXgcd h g
  (List.range k).foldl (fun gh j => if j = 0 then gh else henselStep p j f gh.1 gh.2 s t)
    (ofFp p g, ofFp p h)

/-- **F-D3. Multi-factor Hensel lifting** of a factorization of `f mod p` into pairwise coprime
monic factors, to `p^k` (balanced splitting; `fuel` = the number of factors). -/
def henselAll (k : ℕ) : ℕ → List ℤ → List (Poly (ZMod p)) → List (List ℤ)
  | 0, _, _ => []
  | _, _, [] => []
  | _, f, [_] => [f]
  | fuel + 1, f, gs =>
    let m := gs.length / 2
    let (F1, F2) := hensel2 p k f (gs.take m).prod (gs.drop m).prod
    henselAll k fuel F1 (gs.take m) ++ henselAll k fuel F2 (gs.drop m)

end ModP

/-- **F-D4.** The least `n ≥ start` with `P n` among the next `fuel` naturals (lazy: stops at the
first hit; `List.range` would build the whole range). -/
def findNat (P : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, n => if P n then some n else findNat P fuel (n + 1)

/-- **F-D4.** The precision: the least `k ≥ 1` with `4 c² ‖f‖² < p^(2k)`, `c = C(n/2, n/4)`:
ADR 0033's `checkLift` bound (Mignotte's bound through the Mahler measure,
`Polynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`; GCL p. 237 refers to Mignotte for it). -/
def precision (p n : ℕ) (fz : List ℤ) : ℕ :=
  let c := Nat.choose (n / 2) (n / 4)
  let normSq : ℕ := (fz.map fun a => a.natAbs ^ 2).sum
  (findNat (fun k => 4 * c ^ 2 * normSq < (p ^ k) ^ 2) (4 * c ^ 2 * normSq + 2) 1).getD 1

/-- **F-D4.** A good prime: the least prime `p` with `f mod p` squarefree (degree kept: `f` is
monic), searched up to `2·|Res(f, f′)| + 3` (Bertrand: a prime above `|Res|` exists there). -/
def goodPrime (fz : List ℤ) : ℕ :=
  let fq : PQ := ((List.range fz.length).map fun i =>
    CPolynomial.C ((fz.getD i 0 : ℤ) : ℚ) * CPolynomial.X ^ i).sum
  let B := (Risch.Poly.resultant fq (CPolynomial.derivative fq)).num.natAbs
  (findNat (fun q =>
    if h : q.Prime then
      haveI : Fact q.Prime := ⟨h⟩
      let fb := toFp q fz
      fb.natDegree == fz.length - 1 && (fgcd q fb (CPolynomial.derivative fb)).natDegree == 0
    else false) (2 * B + 4) 0).getD 2

/-- **F-D4.** The scale `D`: the lcm of the coefficients' denominators (so `scaled m D` is
integral: `mᵢ·D^(n−i)` with `n − i ≥ 1` for `i < n`, and `mₙ = 1`). -/
def scaleD (m : PQ) : ℕ :=
  (List.range (m.natDegree + 1)).foldl (fun a i => Nat.lcm a (m.coeff i).den) 1

/-- **F-D5.** The certificate at a given prime `p`. The pattern factorization lists the Hensel
lifts themselves as its factors (they reduce to Berlekamp's factors mod `p`, so the Rabin
witnesses stand), as ADR 0033's `checkLift_of` expects (review L-3). -/
def zcertAt (m : PQ) (p : ℕ) [Fact p.Prime] : ZCert :=
  let fz := (scaled m (scaleD m)).map (·.num)
  let mf := modFacOf p fz
  let k := precision p m.natDegree fz
  let gs := mf.facs.map (toFp p)
  let ls := henselAll p k gs.length fz gs
  ⟨scaleD m, [⟨p, ls, mf.rabin⟩], k, ls⟩

/-- **F-D5. The `ZCert` producer** (computable): scale, a good prime, Berlekamp with Rabin
witnesses, the Mignotte precision, multi-factor Hensel lifts. -/
def zcertOf (m : PQ) : ZCert :=
  if h : (goodPrime ((scaled m (scaleD m)).map (·.num))).Prime then
    haveI := Fact.mk h
    zcertAt m (goodPrime ((scaled m (scaleD m)).map (·.num)))
  else ⟨scaleD m, [], 1, []⟩

/-- **F-D6. Zassenhaus recombination** over `ℤ` for a monic squarefree `fz`: from the lifts at
`N = p^k`, the subsets `S` of the remaining lifts with `deg ≤ deg(f_cur)/2`, smallest first; a
candidate that divides is a true factor. -/
def recombine (N : ℕ) [Fact (1 < N)] (fz : List ℤ) (lifts : List (List ℤ)) : List (List ℤ) :=
  let ls := lifts.map (polyZ N)
  let idx := List.range lifts.length
  let step (st : List ℤ × List ℕ × List (List ℤ)) : List ℤ × List ℕ × List (List ℤ) :=
    let (f, rem, out) := st
    let df := f.length - 1
    let cands := (rem.sublists.filter fun S => !S.isEmpty && S.length < rem.length).filter fun S =>
      2 * (S.map fun j => (ls.getD j 0).natDegree).sum ≤ df
    let sorted := cands.mergeSort fun a b => a.length ≤ b.length
    match sorted.find? (fun S => (remMonic f (candidate N ls S)).all (· == 0)) with
    | none => (f, rem, out)
    | some S =>
      let G := candidate N ls S
      (zquotMonic f G, rem.filter (fun j => !S.contains j), out ++ [G])
  let (f, _, out) := (List.range lifts.length).foldl (fun st _ => step st) (fz, idx, [])
  out ++ [f]

/-- **F-D6.** Unscale an integer factor: `G(Dz)/D^(deg G)`. -/
def unscale (D : ℕ) (G : List ℤ) : PQ :=
  let d := G.length - 1
  ((List.range (d + 1)).map fun i =>
    CPolynomial.C (((G.getD i 0 : ℤ) : ℚ) * (D : ℚ) ^ i / (D : ℚ) ^ d) * CPolynomial.X ^ i).sum

/-- **F-D6.** The factors at a given prime `p` and precision `k` (`1 < p^k`). -/
def factorAt (m : PQ) (p : ℕ) [Fact p.Prime] (k : ℕ) [Fact (1 < p ^ k)] : List PQ :=
  let fz := (scaled m (scaleD m)).map (·.num)
  let gs := berlekamp p (toFp p fz)
  (recombine (p ^ k) fz (henselAll p k gs.length fz gs)).map (unscale (scaleD m))

/-- **F-D6.** The monic irreducible factors over `ℚ` of a monic squarefree `m` (scaled to `ℤ`,
recombined, unscaled). -/
def factorSqf (m : PQ) : List PQ :=
  if m.natDegree ≤ 1 then [m] else
  let fz := (scaled m (scaleD m)).map (·.num)
  if h : (goodPrime fz).Prime then
    haveI := Fact.mk h
    if hN : 1 < goodPrime fz ^ precision (goodPrime fz) m.natDegree fz then
      haveI := Fact.mk hN
      factorAt m (goodPrime fz) (precision (goodPrime fz) m.natDegree fz)
    else [m]
  else [m]

/-- **F-D7. Factorization over `ℚ`:** `g ≠ 0` ↦ the monic irreducible factors with their
multiplicities (Yun, then `factorSqf` on each squarefree part); `[]` for `g = 0`. -/
def factorQ (g : PQ) : List (PQ × ℕ) :=
  if g = 0 then [] else
  ((Risch.Poly.yun g).mapIdx fun i a => (a, i + 1)).flatMap fun ae =>
    if ae.1.natDegree = 0 then [] else (factorSqf ae.1).map fun q => (q, ae.2)

/-- `lc · Π qᵉ`. -/
def expandF (c : ℚ) (l : List (PQ × ℕ)) : PQ := CPolynomial.C c * (l.map fun qe => qe.1 ^ qe.2).prod

/-! ### F1's statements (completeness; soundness of `checkIrrZ` is ADR 0033's S1) -/

/-- **F-S1.** Berlekamp is correct: for `p` prime and `f` monic squarefree of degree `≥ 1` over
`𝔽_p`, the factors are monic irreducible, pairwise distinct, with product `f`. (`1 ≤ deg f` is
needed: `berlekamp p 1 = [1]`, and `1` is not irreducible; review H-1.) -/
theorem berlekamp_spec (p : ℕ) [Fact p.Prime] (f : Poly (ZMod p)) (hf : f.leadingCoeff = 1)
    (hdeg : 1 ≤ f.natDegree) (hsq : Squarefree (CPolynomial.toPoly f)) :
    (berlekamp p f).prod = f ∧ (berlekamp p f).Nodup ∧
      ∀ g ∈ berlekamp p f, g.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly g) := by
  sorry

/-- **F-S2.** The Rabin witnesses pass for every monic irreducible `g` over `𝔽_p`. -/
theorem rabinWit_complete (p : ℕ) [Fact p.Prime] (g : Poly (ZMod p)) (hg : g.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly g)) :
    rabinCheck p g g.natDegree (rabinWit p g) = true := by
  sorry

/-- **F-S3.** Hensel lifting is correct: for pairwise coprime monic factors `gs` of `f mod p`
with product `f mod p` (`f ∈ ℤ[x]` monic), the lifts are monic, reduce to `gs` mod `p`, and have
product `f` mod `p^k`. -/
theorem henselAll_spec (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (fz : List ℤ)
    (hmon : fz.getLast? = some 1) (gs : List (Poly (ZMod p)))
    (hprod : gs.prod = toFp p fz) (hmonic : ∀ g ∈ gs, g.leadingCoeff = 1)
    (hcop : gs.Pairwise fun a b => IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b))
    [Fact (1 < p ^ k)] :
    let ls := henselAll p k gs.length fz gs
    ls.length = gs.length ∧ (ls.map (polyZ (p ^ k))).prod = polyZ (p ^ k) fz ∧
      (ls.zip gs).all (fun lg => polyZ p lg.1 == lg.2) = true ∧
      (ls.map (polyZ (p ^ k))).all (·.leadingCoeff == 1) = true := by
  sorry

/-- **F-S4 (the producer's completeness).** Every monic irreducible `m ∈ ℚ[z]` gets a passing
certificate from `zcertOf` (the computable counterpart of ADR 0033's `checkIrrZ_complete`). -/
theorem zcertOf_complete (m : PQ) (hm : m.leadingCoeff = 1)
    (hirr : Irreducible (CPolynomial.toPoly m)) : checkIrrZ m (zcertOf m) = true := by
  sorry

/-- **F-S5 (factorization: correct and total).** For `g ≠ 0`: `g = lc(g) · Π qᵉ`, every `q`
monic irreducible, the `q` pairwise distinct, every `e ≥ 1`. -/
theorem factorQ_spec (g : PQ) (hg : g ≠ 0) :
    expandF g.leadingCoeff (factorQ g) = g ∧ ((factorQ g).map (·.1)).Nodup ∧
      ∀ qe ∈ factorQ g, qe.1.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly qe.1) ∧ 1 ≤ qe.2 := by
  sorry

/-- **F-S6 (certified output).** Every factor comes with a passing `ZCert` (F-S4 and F-S5). -/
theorem factorQ_certified (g : PQ) (hg : g ≠ 0) :
    ∀ qe ∈ factorQ g, checkIrrZ qe.1 (zcertOf qe.1) = true := by
  sorry

/-! ### F1 as the first instances of B's interfaces (the interface principle, decision 5) -/

/-- **F-D8. ℚ's irreducibility certificate system** (the first `IrrCertSystem` instance):
`checkIrrZ` (ADR 0033), sound by `irreducible_of_checkIrrZ`, with the producer `zcertOf`, complete
by F-S4 (review M-4). Code depending on irreducibility over ℚ takes it through this interface. -/
def irrCertSystemQ : IrrCertSystem ℚ ZCert where
  check := checkIrrZ
  produce := zcertOf
  sound := irreducible_of_checkIrrZ
  complete := zcertOf_complete

/-- **F-D8. ℚ's factorization system** (the first `FactorSystem` instance): `factorQ`, by F-S5
(`expandF c l` is `C c * Π qᵉ` by definition). -/
def factorSystemQ : FactorSystem ℚ where
  factor := factorQ
  spec := factorQ_spec

/-- **B-S1. ℚ's certificate system** is `checkIrrZ` with the producer `zcertOf`. -/
theorem irrCertSystem_rat :
    ∃ S : IrrCertSystem ℚ ZCert, S.check = checkIrrZ ∧ S.produce = zcertOf :=
  ⟨irrCertSystemQ, rfl, rfl⟩

/-- **B-S2. ℚ's factorization system** is `factorQ`. -/
theorem factorSystem_rat : ∃ F : FactorSystem ℚ, F.factor = factorQ := ⟨factorSystemQ, rfl⟩

end Risch.AlgC
```

## Appendix B: the tests (`~/scratch/adr52/v3/TestsBody.lean`, verbatim; compiled appended to Appendix A)

```lean

/-! # ADR 0052 draft v3: tests (appended to the draft by the harness) -/

namespace Risch.AlgC.T52
open CompPoly Risch.GC Risch.NumField Risch.AlgC
open scoped Differential

/-! ## A. The specification: sanity (the scope `S` and the run are not vacuous decoration) -/

-- refusal meanings depend on the scope (re-review H-1): `.outOfScope` claims `¬ S inp`
example (S : AlgInput → Prop) (inp : AlgInput) :
    (AlgRefuse.invalidCurve.Meaning S inp = (inp.C.Valid = false)) ∧
    (AlgRefuse.reducible.Meaning S inp = ¬ Irreducible inp.C.toPolyK) ∧
    (AlgRefuse.zeroDenominator.Meaning S inp = (inp.den = 0)) ∧
    (AlgRefuse.outOfScope.Meaning S inp = ¬ S inp) := ⟨rfl, rfl, rfl, rfl⟩

-- the run that refuses everything with `.outOfScope` is refuted on the full scope: there
-- `.outOfScope` is never true, so the final run must give true validity reasons
example : (default : AlgInput).C.Valid = false := by decide
example : ¬ CompleteOn (fun _ => True) (fun _ => .refused .outOfScope) := fun h =>
  h.refused_meaning default .outOfScope rfl trivial

/-- The computable refuse-everything run (re-review H-1's fix probe): true reasons where it can
tell without deciding irreducibility, `.outOfScope` otherwise. -/
def refuseComp (inp : AlgInput) : AlgResult inp :=
  if inp.C.Valid = false then .refused .invalidCurve
  else if inp.den = 0 then .refused .zeroDenominator
  else .refused .outOfScope
#guard match refuseComp default with | .refused .invalidCurve => true | _ => false

-- under v3's meanings it is complete on the empty scope with no irreducibility decision (under
-- v2's it was refuted there, on `y² = 0`): the empty scope is excluded by rule R1, not by meanings
example : CompleteOn (fun _ => False) refuseComp where
  sound := fun inp _ _ _ _ _ _ _ _ _ _ => by unfold refuseComp; split_ifs <;> trivial
  total := fun _ _ hs => hs.elim
  refused_of_invalid := fun inp _ => by unfold refuseComp; split_ifs <;> exact ⟨_, rfl⟩
  refused_meaning := fun inp why h => by
    unfold refuseComp at h
    split_ifs at h <;> cases h <;> simp_all [AlgRefuse.Meaning]

-- a scope disjoint from `Valid` (re-review L-2) obeys R1 and is the empty scope in disguise:
-- the same run is "complete" on it. R1 requires valid in-scope inputs the run answers
example : CompleteOn (fun inp => inp.den = 0) refuseComp where
  sound := fun inp _ _ _ _ _ _ _ _ _ _ => by unfold refuseComp; split_ifs <;> trivial
  total := fun _ hv hs => absurd hs hv.2.2
  refused_of_invalid := fun inp _ => by unfold refuseComp; split_ifs <;> exact ⟨_, rfl⟩
  refused_meaning := fun inp why h => by
    unfold refuseComp at h
    split_ifs at h <;> cases h <;> simp_all [AlgRefuse.Meaning]

/-- Does the answer say "reducible"? -/
def saysReducible {inp : AlgInput} : AlgResult inp → Bool
  | .refused .reducible => true
  | _ => false

/-- **Regression test for re-review H-1.** Within its scope, a complete run decides
irreducibility of `f` over `ℚ(x)` on inputs with a valid curve shape and a nonzero denominator
(as the later-obligations row says: a milestone decides `Valid` on its scope). Under v2 this held
without `S inp`, for every `S`. -/
theorem completeOn_decides_irreducible (S : AlgInput → Prop)
    (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run) (inp : AlgInput)
    (hs : S inp) (hc : inp.C.Valid = true) (hd : inp.den ≠ 0) :
    saysReducible (run inp) = true ↔ ¬ Irreducible inp.C.toPolyK := by
  constructor
  · intro hr
    have hr : run inp = .refused .reducible := by
      revert hr; generalize run inp = r; intro hr
      match r, hr with
      | .refused .reducible, _ => rfl
    exact h.refused_meaning inp _ hr
  · intro hn
    have hinv : ¬ inp.Valid := fun hv => hn hv.2.1
    obtain ⟨why, hw⟩ := h.refused_of_invalid inp hinv
    have hm := h.refused_meaning inp why hw
    rw [hw]
    cases why with
    | invalidCurve => simp [AlgRefuse.Meaning, hc] at hm
    | reducible => rfl
    | zeroDenominator => exact absurd hm hd
    | outOfScope => exact absurd hs hm

-- outside the scope nothing is decided: `y² = 0` (a valid curve shape, reducible over `ℚ(x)`)
-- gets `.outOfScope` from `refuseComp`, complete on the empty scope (the regression's other side)
def ySq : AlgInput := ⟨⟨2, [0, 0]⟩, [1], 1⟩
theorem ySq_reducible : ¬ Irreducible ySq.C.toPolyK := by
  have h : ySq.C.toPolyK = Polynomial.X * Polynomial.X := by
    simp [ySq, Curve.toPolyK, Curve.toPoly, Finset.sum_range_succ, pow_two]
  rw [h]
  exact fun hi => (hi.isUnit_or_isUnit rfl).elim Polynomial.not_isUnit_X Polynomial.not_isUnit_X
example : ySq.C.Valid = true ∧ ySq.den ≠ 0 ∧ saysReducible (refuseComp ySq) = false ∧
    ¬ Irreducible ySq.C.toPolyK := ⟨by decide, by decide, by decide, ySq_reducible⟩

open Classical in
/-- A run that refuses everything, each time with a true reason (classical, hence noncomputable). -/
noncomputable def refuseAll (inp : AlgInput) : AlgResult inp :=
  if inp.C.Valid = false then .refused .invalidCurve
  else if ¬ Irreducible inp.C.toPolyK then .refused .reducible
  else if inp.den = 0 then .refused .zeroDenominator
  else .refused .outOfScope

-- noncomputable: `#guard`/`#eval` on it are refused (rule R2; `N3.lean`, `N4.lean`)
theorem refuseAll_meaning (inp : AlgInput) (why : AlgRefuse) (h : refuseAll inp = .refused why) :
    why.Meaning (fun _ => False) inp := by
  unfold refuseAll at h
  split_ifs at h <;> cases h <;> simp_all [AlgRefuse.Meaning]
example : CompleteOn (fun _ => False) refuseAll where
  sound := fun inp _ _ _ _ _ _ _ _ _ _ => by
    unfold refuseAll; split_ifs <;> trivial
  total := fun _ _ hs => hs.elim
  refused_of_invalid := fun inp _ => by
    unfold refuseAll; split_ifs <;> exact ⟨_, rfl⟩
  refused_meaning := refuseAll_meaning

-- the run-defined scope (review M-2): from the empty scope, every sound run that refuses invalid
-- input with true reasons is "complete on its own success set". Rule R1 forbids such scopes
example (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn (fun _ => False) run) :
    CompleteOn (fun inp => ∀ why, run inp ≠ .refused why) run :=
  { h with
    total := fun _ _ hs => hs
    refused_meaning := fun inp why hr => by
      cases why with
      | outOfScope => exact fun hs => hs _ hr
      | _ => exact h.refused_meaning inp _ hr }

-- the permanent record of re-review M-1: `@[implemented_by]` makes `#guard` test other code than
-- the theorems are about (the guard sees `fakeImpl`, the kernel sees the classical body). Rule R2
-- forbids both attributes in `Risch/` (`scripts/check_no_implemented_by.py`, whose self-test
-- `scripts/test_preflight.sh` case 10 is this run)
noncomputable def choiceBody (inp : AlgInput) : AlgResult inp := refuseAll inp
def fakeImpl (inp : AlgInput) : AlgResult inp := .notElementary
@[implemented_by fakeImpl] def runIB (inp : AlgInput) : AlgResult inp := choiceBody inp
#guard match runIB default with | .notElementary => true | _ => false
example : runIB default = .refused .invalidCurve := by
  have : (default : AlgInput).C.Valid = false := by decide
  unfold runIB choiceBody refuseAll; simp [this]

-- an explicit constant field (review M-1, semantic since v3: re-review L-1): `μ = 0` (every `ρ` a
-- root) is not irreducible, so an `integral` answer with `μ = 0` never holds
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (v : AElt)
    (logs : List (PQ × AElt)) : ¬ (AlgResult.integral ⟨0, v, logs⟩ : AlgResult inp).Holds R :=
  fun h => (not_irreducible_zero (M := Polynomial ℚ))
    (by have := h.2.1; rwa [CPolynomial.toPoly_zero] at this)

-- refusals hold vacuously in a realization (their meaning is `CompleteOn.refused_meaning`)
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (AlgResult.refused .outOfScope : AlgResult inp).Holds R := trivial

-- the meaning, pinned (a change to A-D3, A-D5 or A-D6 stops these compiling: the proofs-on mutants)
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) :
    (AlgResult.notElementary : AlgResult inp).Holds R =
      ¬ Risch.HasElementaryIntegralAnyConstants L R.gVal := rfl
example {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
    [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (a : AlgAntider) :
    (AlgResult.integral a : AlgResult inp).Holds R =
      ((CPolynomial.toPoly a.μ).Monic ∧ Irreducible (CPolynomial.toPoly a.μ) ∧
        ∃ ρ : Ck, cval ρ a.μ = 0 ∧ R.kx ρ a.v.den ≠ 0 ∧
        (∀ cu ∈ a.logs, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) ∧
        R.gVal = (R.eval ρ a.v)′ + (a.logs.map fun cu =>
          algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum) := rfl
example (inp : AlgInput) : inp.Valid = (inp.C.Valid = true ∧ Irreducible inp.C.toPolyK ∧ inp.den ≠ 0) := rfl
example (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run)
    (inp : AlgInput) (hv : inp.Valid) (hs : S inp) (why : AlgRefuse) : run inp ≠ .refused why :=
  h.total inp hv hs why
example (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run)
    (inp : AlgInput) (hv : ¬ inp.Valid) : ∃ why, run inp = .refused why :=
  h.refused_of_invalid inp hv
example (S : AlgInput → Prop) (run : (inp : AlgInput) → AlgResult inp) (h : CompleteOn S run)
    (inp : AlgInput) (why : AlgRefuse) (hr : run inp = .refused why) : why.Meaning S inp :=
  h.refused_meaning inp why hr

/-! ## B. The systems' shapes, pinned -/

-- the producer's witness decides irreducibility of a monic `g` (review M-4)
example {K W : Type} [Field K] [BEq K] [LawfulBEq K] (S : IrrCertSystem K W) (g : Poly K)
    (hg : g.leadingCoeff = 1) :
    S.check g (S.produce g) = true ↔ Irreducible (CPolynomial.toPoly g) :=
  ⟨S.sound g _, S.complete g hg⟩

-- the structures alone do not make a service computable (re-review M-2): a classical instance
-- exists for every field. Rule R2 covers instances: `#guard` through this one is refused
-- (`N5.lean`), so it cannot pass a statement check
open Classical in
noncomputable def classicalIrr (K : Type) [Field K] [BEq K] [LawfulBEq K] :
    IrrCertSystem K Unit where
  check g _ := decide (Irreducible (CPolynomial.toPoly g))
  produce _ := ()
  sound _ _ h := of_decide_eq_true h
  complete _ _ h := decide_eq_true h

-- F2's obligation is a family over number fields (B-D3), and its irreducibility half follows
example (F : FactorDeliverable) : IrrCertDeliverable (fun _ => Unit) := fun P _ => (F P).toIrrCert

-- F1's implementations are instances of the interfaces (decision 5), and run through them
example : irrCertSystemQ.check = checkIrrZ ∧ irrCertSystemQ.produce = zcertOf := ⟨rfl, rfl⟩
example : factorSystemQ.factor = factorQ := rfl

/-! ## C. F1: factorization over `ℚ` -/

def x : PQ := pX
def q (cs : List ℚ) : PQ := ofList cs

-- through the interfaces (decision 5): F1 run as `FactorSystem ℚ` and `IrrCertSystem ℚ ZCert`
#guard (factorSystemQ.factor (q [6, 0, -5, 0, 1])).length == 2
#guard irrCertSystemQ.check (q [1, 0, 0, 0, 1]) (irrCertSystemQ.produce (q [1, 0, 0, 0, 1]))
#guard !irrCertSystemQ.check (q [4, 0, 0, 0, 1]) (irrCertSystemQ.produce (q [4, 0, 0, 0, 1]))
-- B-S3 on ℚ: irreducibility from the factorization service (x⁴ + 1 passes; x⁴ + 4, 0, a
-- square do not)
#guard factorSystemQ.toIrrCert.check (q [1, 0, 0, 0, 1]) ()
#guard !factorSystemQ.toIrrCert.check (q [4, 0, 0, 0, 1]) ()
#guard !factorSystemQ.toIrrCert.check 0 () && !factorSystemQ.toIrrCert.check (q [1, 0, 2, 0, 1]) ()

-- count, product and certificates
def checkF (g : PQ) (nfac : ℕ) : Bool :=
  let fs := factorQ g
  fs.length == nfac && expandF g.leadingCoeff fs == g &&
  fs.all (fun qe => qe.1.leadingCoeff == 1 && checkIrrZ qe.1 (zcertOf qe.1))

#guard checkF (q [-2, 0, 1]) 1                                   -- x² − 2
#guard checkF (q [1, 0, 0, 0, 1]) 1                              -- x⁴ + 1: splits mod every p
#guard checkF (q [1, 0, -10, 0, 1]) 1                            -- x⁴ − 10x² + 1 (Swinnerton-Dyer)
#guard checkF (q [6, 0, -5, 0, 1]) 2                             -- (x² − 2)(x² − 3)
#guard checkF (q [-1, 0, 0, 0, 0, 0, 1]) 4                       -- x⁶ − 1
#guard checkF (q [-2, 0, 0, 0, 0, 0, 0, 0, 1]) 1                 -- x⁸ − 2 (Eisenstein)
#guard checkF (q [1, -1, 0, 1, -1, 1, 0, -1, 1]) 1               -- Φ₁₅
#guard checkF (q [-1/2, 0, 2]) 2                                 -- 2x² − 1/2 = 2(x − 1/2)(x + 1/2)
#guard checkF (q [2, -3, 0, 1]) 2                                -- (x − 1)²(x + 2)
#guard (factorQ (q [2, -3, 0, 1])).map (·.2) == [1, 2]          -- multiplicities from Yun
#guard checkF (q [1, 0, 2, 0, 1]) 1                              -- (x² + 1)²: one factor, e = 2
#guard (factorQ (q [1, 0, 2, 0, 1])).map (·.2) == [2]
#guard checkF (q [-6, 11, -6, 1]) 3                              -- (x − 1)(x − 2)(x − 3)
#guard checkF (q [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]) 2           -- x¹⁰ + 1 = (x² + 1)·Φ₂₀
#guard factorQ 0 == [] && factorQ (q [5]) == []                  -- zero; a constant
#guard checkF (q [1, 0, 0, 1, 0, 0, 1]) 1                        -- Φ₉: degree 6 = 2·3

-- the producer's certificate passes on irreducibles (F-S4) ...
#guard checkIrrZ (q [1, 0, 0, 0, 1]) (zcertOf (q [1, 0, 0, 0, 1]))
#guard checkIrrZ (q [1, 0, -10, 0, 1]) (zcertOf (q [1, 0, -10, 0, 1]))
#guard checkIrrZ (q [1/4, 0, 0, 1]) (zcertOf (q [1/4, 0, 0, 1]))   -- x³ + 1/4 (scale D = 4)
#guard checkIrrZ (q [-2, 0, 1]) (zcertOf (q [-2, 0, 1]))           -- an answer's μ = z² − 2 (M-1)
-- the pattern factorization's factors are the lifts (review L-3)
#guard let c := zcertOf (q [1, 0, -10, 0, 1]); c.pats.map (·.facs) == [c.lifts] && 2 ≤ c.lifts.length
-- ... and fails on reducibles (negative controls: the producer cannot certify a false claim)
#guard !checkIrrZ (q [-1, 0, 1]) (zcertOf (q [-1, 0, 1]))
#guard !checkIrrZ (q [6, 0, -5, 0, 1]) (zcertOf (q [6, 0, -5, 0, 1]))
#guard !checkIrrZ (q [4, 0, 0, 0, 1]) (zcertOf (q [4, 0, 0, 0, 1]))   -- x⁴ + 4 = (x²+2x+2)(x²−2x+2)

-- Berlekamp mod 5 and 7, and its Rabin witnesses (F-S1, F-S2)
section
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])).length == 2            -- x⁴ + 1 ≡ (x² + 2)(x² + 3)
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])).prod == toFp 5 [1, 0, 0, 0, 1]
#guard (berlekamp 7 (toFp 7 [1, 0, 0, 0, 1])).length == 2
#guard (berlekamp 7 (toFp 7 [-1, 0, 0, 0, 0, 0, 1])).length == 6      -- x⁶ − 1 splits over 𝔽₇
#guard (berlekamp 5 (toFp 5 [2, 0, 1])).length == 1                  -- x² + 2 irreducible mod 5
-- F-S1's degenerate case `f = 1` (review H-1): excluded by `1 ≤ natDegree`, since `1` is no product
-- of irreducibles in the statement's sense
#guard berlekamp 5 1 == [1]
-- Rabin witnesses for a degree with two prime factors (Φ₉ is irreducible mod 5, degree 6)
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 1, 0, 0, 1])).length == 1
#guard rabinCheck 5 (toFp 5 [1, 0, 0, 1, 0, 0, 1]) 6 (rabinWit 5 (toFp 5 [1, 0, 0, 1, 0, 0, 1]))
#guard (berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])).all fun g => rabinCheck 5 g g.natDegree (rabinWit 5 g)
-- `fmonic` makes monic (a direct test: its call sites only see monic input, so mutant M15 is
-- invisible to the factorization guards); Berlekamp on a non-monic input returns monic factors
#guard (fmonic 5 (toFp 5 [1, 2])).leadingCoeff == 1 && fmonic 5 (toFp 5 [1, 2]) == toFp 5 [3, 1]
#guard (berlekamp 5 (toFp 5 [2, 0, 0, 0, 2])).all fun g => g.leadingCoeff == 1
-- control: a reducible polynomial has no passing Rabin witness from `rabinWit`
#guard !rabinCheck 5 (toFp 5 [1, 0, 0, 0, 1]) 4 (rabinWit 5 (toFp 5 [1, 0, 0, 0, 1]))
-- Hensel to 5³: lifts reduce to the factors and multiply to f mod 125 (F-S3)
instance : Fact (1 < 5 ^ 3) := ⟨by norm_num⟩
#guard let gs := berlekamp 5 (toFp 5 [1, 0, 0, 0, 1])
  let ls := henselAll 5 3 gs.length [1, 0, 0, 0, 1] gs
  (ls.map (polyZ (5 ^ 3))).prod == polyZ (5 ^ 3) [1, 0, 0, 0, 1] &&
    (ls.zip gs).all fun lg => polyZ 5 lg.1 == lg.2
end

end Risch.AlgC.T52
```
