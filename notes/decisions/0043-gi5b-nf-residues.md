# ADR 0043: GI5b, number-field residues on general curves

**Status: signed off by the lead as draft v2 (2026-11-20)**, after the independent review
(`notes/reviews/2026-11-20-adr43.md`): GI5b-D1–D4 and GI5b-S1–S9 as in Appendix A, with the review's
M-1, L-1–L-3 and nits applied (§Changes in v2). The build runs under T1–T9.
- Branch `adr43-gi5b` (`~/scratch/wt-adr43`, off `origin/main` `e41e9424`). Documentation only on
  the branch: this ADR, its mutation spec `notes/decisions/0043-mutants.json` and the review note.
- Lean draft `~/scratch/adr43/Draft.lean` (Appendix A, verbatim): `import Risch`; definitions in
  full and computable; statements `sorry`, except GI5b-S4, GI5b-S9 (from S3), and the sanity and
  helper lemmas, which are proved.
- Tests `~/scratch/adr43/Tests.lean` (Appendix B, verbatim).
- Mutation spec `~/scratch/adr43/mutants.json` (= `notes/decisions/0043-mutants.json`).

**Base.** ADR 0035 (GI5a; signed off as draft v4, built on `main`, `Risch/GCInt5/`), which this ADR
extends **beside**, never edits. ADR 0035's §Follow-ups: "**GI5b** (number-field residues, `NF`) and
**G5** (torsion) as recorded; GI5b after the generic integrator's constants stage (the lead,
2026-11-16)." Scoping report: `~/scratch/gi5b-scope/SCOPE.md` (2026-11-19).

## The lead's sign-off (2026-11-20), verbatim

> ADR 0043 review: copy ~/scratch/review-adr43/REPORT.md verbatim into notes/reviews/ with the
> provenance check. Then: - M-1: add the reviewer's guards (a/RevTail.lean: RTy, RTy2, the forged
> twin, RTlin) to Appendix B and X1, X2, X4 to the spec; add a stop trigger: if a root term whose
> Σ α·log u(α) is genuinely y-dependent can't be produced for the tests by the start of S1's proof,
> stop. - L-1: relabel RTc/RTe0 as degenerate-witness rejections; list M2, M3 as equivalent
> (rev_deg0_harmless, rev_e0_harmless) or say the conjuncts are a definitional choice; reword or drop
> the "deg R = 0" failure-site row. - L-2: the estimate as ≈ 2,280–4,200 calibrated, 2,750–4,700 raw.
> - L-3: replace open question 1's Q6 sketch with the reviewer's answer 4 (the equivariant section).
> - Nits: S9 stated for IsIntegral answers (GI5a and GI5b); cite powerSumsC_eq; say plainly that
> logPartUnproved doesn't distinguish a producer failure from a non-existent log part; the rest.
> Re-run the checklist (--strict-listings). Record ADR 0043 as signed off by the lead, merge it
> (docs-only, under the lock), and build it under T1–T8 plus the new trigger, stopping for
> trust-base sign-off before the gate.

## Changes in v2 (the review's findings; `notes/reviews/2026-11-20-adr43.md`)

| finding | change |
|---|---|
| M-1 | The review's 10 guards (`a/RevTail.lean`: `RTy`, `RTy2`, `RTy`'s forged twin, `RTlin`, the trace zeros for `deg R = 0` and `e = 0`) appended to Appendix B verbatim from its namespace line. X1, X2, X4 added to the spec (§8). New stop trigger T9 (a genuinely `y`-dependent root term by the start of S1's proof). §9, §12 and §5 updated. |
| L-1 | The conjuncts `1 ≤ deg R` and `e ≠ 0` kept as a **definitional choice**: `RTc` and `RTe0` relabelled as degenerate-witness rejections (Appendix B's header, §2, §12). The review's `rev_rootsZ_deg0`, `rev_deg0_harmless`, `rev_e0_harmless` adopted, proved, as `rootsZ_deg0`, `deg0_harmless`, `e0_harmless`. M2, M3 stay caught (the guards pin the choice), not listed as equivalent: `--strict-listings` makes a caught mutant listed as equivalent a stale listing. The "`deg R = 0`" failure-site row reworded as a non-failure, citing the two lemmas. |
| L-2 | Estimate ≈ 2,280–4,200 calibrated (the table's low end, 2,282), 2,750–4,700 raw, in the Summary and the table. T6 unchanged (≈ 6,300). |
| L-3 | Open question 1 replaced by the review's answer 4 (the equivariant section, Maschke, Hilbert 90, CRT). |
| nit: S9 | GI5b-S9 stated for any two `IsIntegral` answers (GI5a's or GI5b's), through a new D4 definition `GResult5b.logPartVal` (an answer's log part; `0` for non-`integral` results). Proved in the draft from S3 with `GResult5b.logPartVal_of_holds` (the review's `rev_S9_of_S3`, generalized). |
| nit: row H, T5 | Row H noted as generous (S9 is ≈ 25 lines); T5 noted as able to fire only if S3 is not proved. |
| nit: `RTlin` | Added (with M-1's guards): a degree-1 root term on Q3, `integral/0/2`. |
| nit: `powerSumsC_eq` | §Context, S2's sketch and §Reuse cite the `ℚ` chain `powerSumsC_eq` → `powerSumsQ_spec` + `esymmQ_eq`, not ADR 0039's `K₀` versions. |
| nit: `logPartUnproved` | The Summary and decision 5 say plainly that it does not distinguish a producer failure from a log part that does not exist. |
| nit: `RTsq` | §12: the product conjunct is guarded; the others hold by inspection. |

No other statement or definition changed. `ZCert` completeness is now on `main` (milestone W,
`353872ed`), so T8 no longer waits.

## The lead's answers to the scoping questions (2026-11-19), verbatim

> Q1 implicit root sums; Q2 (c), a second residue witness; Q3 residue-level canonicity; Q4 a
> wrapper around rischGC5; Q5 R squarefree; Q6 coefficients z/e only (the review may say if
> completeness needs a general c); Q7 GI5a's corpus with irrational residues plus constructed cases,
> not waiting for ZCert completeness (T8 guards it); Q8 no. … draft GI5b's ADR (an amendment to ADR
> 0035, or a new ADR: your recommendation) with GI5b-D1–D4 and its statements, T1–T8, the full
> checklist (--strict-listings); stop for my review brief.

**A new ADR (0043), not an amendment** (the coordinator's recommendation, adopted). GI5b has its own
certificate language, run and meaning, and ADR 0035's signed-off text stays untouched.

## Summary

- **What it answers.** GI5a refuses `residuesIrrational A` when a residue of `g dx` at a listed place
  is not rational. GI5b is a **wrapper** `rischGC5b` around `rischGC5` (Q4). It acts on that refusal
  only and passes every other GI5a result through unchanged (GI5b-S4, proved).
- **The log part.** On the irrational path the log part is GI5a's rational terms `a·log u` plus
  **root terms**, **implicit root sums** (Q1) with coefficients `z/e` only (Q6):
  `(1/e)·Σ_{α : R(α)=0} α·log u(α)`.
  - `R ∈ ℚ[z]` is squarefree by a Bézout pair `s·R + t·R′ = 1` (Q5).
  - `u ∈ FF C ⊗ ℚ[z]/(R)` is given by G1-basis coordinates over `ℚ[x][z]`.
- **What the run checks and computes:**
  - each root term by `checkRoot`: `deg R ≥ 1`, `e ≠ 0`, Bézout, shapes, and `u·u⁻¹ = δδ'` modulo
    `R`, so `u(α) ≠ 0` at every root;
  - the trace `(1/e)·Tr_{ℚ[z]/R}(z·u′/u)` **over `ℚ`**, from the power sums of `R` (`ldTrace`);
  - the remainder `g₁ = g − Σ a·u′/u − Σ (1/e)·Tr(z·u′/u)` (`remGB`), still in `FF C` over `ℚ`.
    ADR 0032's run decides it unchanged: its `integral`/`notElementary` are the answers.
- **No base change.** No order of `u(α)` at any place is checked, so no place or divisor check over
  a number field is needed. The spike's 4,000–8,000-line base change is off the answer path; this is
  the main scoping finding (SCOPE §0).
- **After the remainder's refusal (Q2(c)).** The run reads the **remainder's** residues with a second
  residue witness (`remZero`: the remainder's Hermite check, then GI5a's `readRes` on the remainder's
  certificate):
  - all `0` gives `remainder r`: the log part is complete (GI5b-S7);
  - otherwise `logPartUnproved A v`, citing GI5a's first irrational place `A` and the run's own
    reading `v` (computed; no minimal polynomial, Q8). It is characterized as `g`'s residues at every
    place through every listed witness (GI5b-S6).
  - A forger can only push a refusal toward `logPartUnproved`, never toward `remainder` (controls
    `CEhalfZ`, `CEhalfH`).
  - **`logPartUnproved` does not distinguish a producer failure from a log part that does not exist.**
    It is reported identically when a root term fails `checkRoot`, when the remainder has nonzero
    residues, and when `rw2` is missing; its characterization (GI5b-S6) is about `g`'s residues only
    (review answer 3).
- **Canonicity is residue-level** (Q3, GI5b-S9): the log parts of two `integral` answers (GI5a's or
  GI5b's, from any two producers) have the same residue at every place of every realization.
- **Evidence:**
  - the draft compiles: definitions complete, 9 statements `sorry`; GI5b-S4, GI5b-S9 (from S3) and the sanity and helper lemmas
    proved;
  - **76 `#guard`s pass** (v2: 66 plus the review's 10) on the Picard curve and `x⁴ + y⁴ = 1`:
    - 8 constructed answers: 7 `integral`, 1 `notElementary`;
    - GI5a's corpus cases with irrational residues (P6, F6), refused `logPartUnproved`;
    - conservativity guards on GI5a's corpus;
    - controls for every exit;
    - 15 forgeries and degenerate witnesses (rule 9b);
  - the shared mutation harness, `--strict-listings`: §8.
- **Estimate:** **≈ 2,280–4,200 calibrated Lean lines** (raw 2,750–4,700), tests included (§Estimate;
  v2: the table's own sums, review L-2).
  GI5a's actual size was 2,409 `Risch/` lines plus 985 test lines.

## Context and sources

- **ADR 0035** (GI5a, signed off v4; built `Risch/GCInt5/`, 2,409 lines; statements checked by
  `Test/Adr35Statements.lean`). Reused verbatim:
  - the run `rischGC5`;
  - the residue reading `readRes`/`resFinAt`/`resInfAt`, proved by GI5-S1a/S1b
    (`GReal.res_fin_read`, `GReal.res_inf_read`);
  - the log-term check `checkInv` and remainder `remG`, `bsub`, `toInput`, `GCert.withRem`, `RemW`,
    `GCert5`, `GResult5`;
  - the meaning `GReal.uVal`, `GReal.logPart`, `GReal.ThroughAt`, `GReal.Through`,
    `GReal.ListedEmb`.
- **ADR 0032** (GI1–GI4): `rischGC`, `checkCurveG`, `checkSrcG`, `checkHerm`, `dcoord`, `GReal`,
  `GReal.eVal`, `GReal.antider`, `rischGC_sound`, `exists_gReal`, `DPlace`, `DPlace.res`, `NN`.
- **ADR 0029** (G3–G4): `PCert`, `piPow`, `checkSupp`, `m3`, `MaxCert`, `prodCoords` (the pattern
  `prodZ` follows), `WSupp`.
- **ADR 0039** (S2), as recorded in SCOPE §2:
  - the root-sum design (D5 `RootSumC`, D6a `contribK`), and the Q4/Q5 answers: root sums stay
    implicit, no O0c (M3 is deferred to S2b and not needed here);
  - Newton/Vieta: `Risch.Run.powerSumsC` (computable). The proof needs only the `ℚ` chain:
    `powerSumsC_eq` (from `powerSumsC` to `powerSumsQ`), then `powerSumsQ_spec` and `esymmQ_eq`
    (v2, review nit; ADR 0039's `K₀` versions `powerSumsK_spec`/`esymmK_eq` are not needed);
  - `contribK_sound`/`contribG_sound` as the template for GI5b-S2;
  - `rootOkC`'s Bézout conjunct, which `checkRoot` mirrors.
  - S2's tower machinery (`TowerK`, `RealizationK`, `rischK₀`, `ConstSpan`) and the lawful reader
    are not used.
- **ADR 0033** (number fields): not needed by this draft.
  - `ℚ[z]/(R)` is represented as `List PQ` reduced by `rzRed`, not as `NF P`. The reasons:
    `nfParams` needs `deg ≥ 2` (GI5b allows `deg R = 1`), and the GI1–GI4 coordinate code is over
    `PQ`, so a `List PQ` keeps every existing lemma applicable coefficientwise.
  - GI5b depends on ZCert completeness (`checkIrrZ_complete`, on `main` since milestone W,
    `353872ed`) only for reach (T8): a corpus place witness whose `μ` needs a `ZCert`.
- **Papers.** None cited beyond ADR 0035's (Trager 1984, pp.55–58, read for ADRs 0032/0035). The
  Lazard–Rioboo–Trager form of the log part is our design (from the spike), not a cited theorem.
  *Not re-read for this ADR.*

## Scope

**In:**
- GI5a's inputs and certificates;
- on GI5a's `residuesIrrational` exit: root terms `(1/e)·Σ_{R(α)=0} α·log u(α)` with `R` squarefree
  over `ℚ`, `u` over `ℚ[x][z]/(R)` with a checked inverse, together with GI5a's rational terms;
- answers `integral`/`notElementary` (the log part exhibited in full; ADR 0032's run on the computed
  remainder);
- refusals `remainder r`, `logPartUnproved A v`;
- realizations as ADR 0032's `GReal`.

**Out:**
- explicit constants in `NF P` (Q1: implicit only; O0c is S2b's);
- coefficients other than `z/e` (Q6; the review may say whether completeness needs a general `c`);
- G5's question (torsion);
- full canonicity (Q3: residue level only);
- a producer that searches for `u`: the tests' `mk5b` builds witnesses for a given `u`;
- an entry point (as ADRs 0032, 0035);
- curves over a number field.

## Decisions proposed

1. **Wrapper (Q4).** `rischGC5b` runs `rischGC5` on `c5` and keeps every result except
   `residuesIrrational A` (`gi5a r`). Conservativity is by construction (GI5b-S4, proved).
2. **Root terms with implicit root sums (Q1, Q6).** `(1/e)·Σ_{α : R(α)=0} α·log u(α)`, the
   Lazard–Rioboo–Trager shape on the curve. `R` is a witness, not problem data. Soundness holds for
   any `R` that passes, because the remainder's run is the checker (contrast: ADR 0039's `rs.R` is a
   computed resultant).
3. **Squarefree by Bézout (Q5).** The trace counts roots with multiplicity, but the meaning sums the
   distinct roots. Bézout makes them agree. The forgery `RTsq` (`R = (z² + 1)²`, `e = 2`) passes
   every other conjunct and would give a false `integral` (§12; mutant M1).
4. **The remainder stays over `ℚ`.**
   - `ldZ` computes `u′/u` over `ℚ[x][z]/(R)`: `dcoord` per `z`-power (`z` is a constant), times
     `u⁻¹` by `prodZ`, which is ADR 0029's structure-constant product reduced modulo `R`.
   - `ldTrace` takes `(1/e)·Tr(z·_)` coefficientwise: reduce `z·a` modulo `R` and pair the result
     with the power sums.
   - `remGB` subtracts it with GI5a's `bsub`.
   - `rzRed` puts every element in a canonical form of exactly `deg R` coefficients
     (`rzRed_length`), so trailing zeros and unreduced encodings compare equal (tests Q5a, Q5b).
5. **Refusal routing (Q2(c)).** After a remainder refusal, `remZero` decides between `remainder` and
   `logPartUnproved`:
   - the remainder certificate's Hermite check (so its `r` has the remainder's residues);
   - GI5a's `readRes` with the second witness `rw2` (supported denominator, checked quotient series);
   - every value `≡ 0 mod μ`.

   A failed reading gives `logPartUnproved`. Its characterization (GI5b-S6) is about `g` alone, so
   it holds whatever the producer supplies. For the same reason it does not distinguish a producer
   failure (a wrong or missing root term or witness) from a log part that does not exist.
6. **Cited data (rule 9c, Q8).** `logPartUnproved A v` cites GI5a's first irrational place `A` and
   the reading `v`, both computed by the run from `f` and the witnesses. No residue polynomial is
   cited.
7. **Meaning (F3).** `integral c ts rts` means:
   - every `u ≠ 0` and every `u(α) ≠ 0` at every root;
   - `g = (antider c)′ + Σ a·u′/u + Σ_rt (1/e)·Σ_α α·u(α)′/u(α)` in every realization (`Ck` contains
     the roots).

   `notElementary` means `¬ HasElementaryIntegralAnyConstants`.

## Definitions for sign-off (Lean text: Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| GI5b-D1 | `ZX`, `rzGet`, `rzAdd`, `rzMul`, `rzStep`, `rzRed`, `rzL`, `prodZ`, `RootTerm`, `checkRoot`, `ldZ`, `trZ`, `ldTrace`, `remGB`, `remZero` | arithmetic over `ℚ[x][z]/(R)`; root terms and their check; the computed remainder; the second residue reading | certificate language; the sub-problem passed down (rule 9c) |
| GI5b-D2 | `GCert5b`, `GRefuse5b`, `GResult5b`, `GResult5b.IsIntegral`, `GResult5b.IsNotElementary` | certificate (witnesses only), refusals, answers | a headline's answer type |
| GI5b-D3 | `rischGC5b` | **the run, a provenance body** (CLAUDE.md "Definitions need human sign-off"): fixes the remainder, the cited data and which refusal is reported | provenance body |
| GI5b-D4 | `rootsZ`, `GReal.vz`, `GReal.eValZ`, `GReal.uValZ`, `GReal.rootPart`, `GResult5b.Holds`, `GResult5b.logPartVal` (v2) | values at a root `α ∈ Ck`; the meaning of answers; an answer's log part (GI5a's or GI5b's `integral`; `0` otherwise), for S9 | meaning |

Not touched: GI5-D1–D5 and `rischGC5` (ADR 0035), GI-D1–D5 (ADR 0032), ADR 0029's and ADR 0033's
definitions, `GReal`, every `Differential` instance, the trust-base scripts.

**Sanity tests** (Appendix B; "When proposing a definition"):
- `rzRed`:
  - `z² ≡ −1`;
  - trailing zeros dropped;
  - `[] ↦ [0, 0]`;
  - non-monic `R = 2z² + 2`;
  - `deg R = 0 ↦ []`;
  - top-down reduction: `z³ ≡ 1`, `z⁴ ≡ z` modulo `z² + z + 1` (added after the first mutation run, §8);
  - `R = 0 ↦ []`.
- `rzMul`: `(x − z)(x + z) = x² − z²`.
- `powerSumsC (z² + 1) = [2, 0]`.
- `trZ`: `Tr(z) = 0` and `Tr(z²) = −2` over `z² + 1`; `Tr(z·x) = 2x` over `z − 2`.
- `checkRoot`:
  - honest `RTi`, `RTd` (a denominator), `RTneg` pass;
  - `u = 0`, `R = 1`, `R = 0`, `(z² + 1)²` with a fake Bézout pair, `u` vanishing at a root, wrong
    shapes and a wrong inverse fail.
- `ldTrace`: `RTi`'s trace is `−2/(x² + 1)` (guarded); `remGB` of Q1 is `0` (guarded).
- `remZero`: true on `CEq1L` (honest, complete log part); false on half a log part (`CEhalf`), with
  forged zero quotient series (`CEhalfZ`), and with a fake Hermite witness that reads `0` (`CEhalfH`;
  the reading is guarded to be `0`).
- `rischGC5b`: every branch (§5).
- `Holds`, `rootPart`, `uValZ`, `eValZ`, `vz`, `rootsZ` are Prop- or `L`-valued, so they have no
  `#guard`. Non-vacuity: §10.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | status |
|---|---|---|---|
| GI5b-S1 | `GReal.ldZ_eval` | with `checkCurveG`, `checkDeriv`, `checkRoot`: at every root `α` of `R` in `Ck`, `u(α) ≠ 0` and `ldZ` evaluates to `u(α)′/u(α)` (the evaluation bridge) | `sorry` |
| GI5b-S2 | `GReal.ldTrace_eval` | the same hypotheses: `ldTrace` evaluates to `rootPart` (the trace bridge) | `sorry` |
| GI5b-S2b | `GReal.eVal_remGB` | with GI5a's base checks, every `checkInv` and every `checkRoot`: all `u ≠ 0`, `u(α) ≠ 0`, and `eVal(remGB) = g − logPart − Σ rootPart` | `sorry` |
| **GI5b-S3** | `rischGC5b_sound` | every answer holds in every realization, for every producer | `sorry` |
| GI5b-S3b | `GResult5b.Holds.elementary` | an `integral` answer's meaning gives `HasElementaryIntegralAnyConstants L R.gVal` | `sorry` |
| GI5b-S4 | `rischGC5b_conservative` | if GI5a's result is not `residuesIrrational`, GI5b's is `gi5a` of it | **proved** |
| GI5b-S5 | `rischGC5b_iff` | every exit (`gi5a`, `integral`, `notElementary`, `remainder`, `logPartUnproved`) occurs exactly when the checks say so, in the run's order | `sorry` |
| GI5b-S6 | `rischGC5b_unproved` | `logPartUnproved A v`: `v` is the run's reading, `A` listed and irrational, and in every realization `v(θ)` is `g`'s residue at every place through every listed witness; (ii′) none off the listed fibres; (ii″e) `ListedEmb` | `sorry` |
| GI5b-S7 | `rischGC5b_remainder` | `remainder r`: all `u ≠ 0`, `u(α) ≠ 0`, the remainder is `g` minus the log part, and it has no residue at places through listed witnesses nor off the listed fibres; `ListedEmb` | `sorry` |
| GI5b-S8 | `rischGC5b_consistent` | two producers never give `integral` (GI5a's or GI5b's) and `notElementary` on one input | `sorry` |
| GI5b-S9 | `rischGC5b_logPart_residues` | (Q3) the log parts (`logPartVal`) of two `integral` answers, GI5a's or GI5b's (`IsIntegral`), have equal residues at every `DPlace` (v2: was GI5b's only) | **proved from S3** (with `GResult5b.logPartVal_of_holds`, proved; the review's `rev_S9_of_S3`, generalized) |
| — | `rzRed_deg0`, `rzRed_length` | sanity: `deg R = 0` reduces to `[]`; the canonical form has `deg R` coefficients | **proved** |
| — | `rootsZ_deg0`, `deg0_harmless`, `e0_harmless` (v2, the review's `rev_` lemmas, renamed) | a root term with `deg R = 0` or `e = 0` contributes `0` to the trace and to the meaning, so `checkRoot`'s `1 ≤ deg R` and `e ≠ 0` reject degenerate witnesses and are needed by no statement (L-1) | **proved** |

**Proof sketches** (*our reading*):
- **S1.** Evaluation at `α` is a ring map `ℚ[x][z]/(R) → L` (`R(α) = 0`), so `rzRed` commutes with it
  and `prodZ` evaluates to the product: ADR 0029's structure constants coefficientwise, as in
  GI5a's `ldElt_val`.
  - `u·u⁻¹ = δδ'` at `α` gives `u(α) ≠ 0`.
  - `dcoord` per `z`-power is `u′` because `z ↦ α` is a constant (`GReal.const`, ADR 0032's
    `GReal.deriv_bL`).
  - **Risk:** the bridge (SCOPE row B).
- **S2.** `trZ`: with `b = rzRed R (z·a)`, `Σ_i b_i·p_i = Σ_{α with multiplicity} α·a(α)`
  (`powerSumsC_eq`, then `powerSumsQ_spec`). Bézout gives the roots distinct (as `contribG_sound`), so the sum is over
  `rootsZ`. Then S1 per root. **Risk:** the bridge (SCOPE row C).
- **S2b.** GI5a's `GReal.eVal_remG`, then S2 per root term, using `bsub`'s algebra with `a = 1`.
- **S3.**
  - `gi5a r`: GI5-S3 (`rischGC5_sound`).
  - `integral`/`notElementary`: GI5a's argument with S2b: `rischGC_sound` on the remainder's
    realization (GI5a's `GReal.toRem`). For `notElementary`, `hasElemAny_sub_finset` with the
    constant coefficients `α/e ∈ Ck` (`GReal.const`).
- **S3b.** As GI5-S3b; the root terms through `hasElemAny_sub_finset`.
- **S4.** Proved (unfold, split).
- **S5.** Definitional; the `none` branch is unreachable after GI5a's exit (mutant M28, §8).
- **S6.** GI5a's lemmas used inside `rischGC5_irrational`/`rischGC5_unproved` (`res_r_through`,
  GI5-S1a/b, the (ii′) argument, `GReal.listedEmb`) on the reading `v`, which the run recomputes
  from the same certificate.
- **S7.** `remZero`: the remainder certificate passes `checkHerm`, and its curve fields are the
  base's (`GCert.withRem`), so GI5-S1a/b apply to `g₁` (GI5a's `GReal.toRem`). A zero reading gives
  `res_p(g₁) = 0` at places through listed witnesses; (ii′) from `readRes`'s `supported` on the
  remainder; S2b for the value.
- **S8.** S3 and `exists_gReal`, as `rischGC5_consistent`.
- **S9.** Proved in the draft from S3 (v2): an `integral` answer that holds has
  `logPartVal = g − (antider c)′` (`GResult5b.logPartVal_of_holds`, both kinds), then `DPlace.res_sub`
  and `DPlace.res_deriv`.

## Statement-level controls

| statement | hypothesis | control (the statement without it is false or unprovable) |
|---|---|---|
| GI5b-S1 | `checkRoot` | **machine-checked data:** `RT0` (`u = 0`: `u(α) = 0`), `RTc` (`R = 1`: the product check passes in the zero ring, guarded; without `deg R ≥ 1` S1 is vacuous for it, but harmlessly: `deg0_harmless`; a degenerate-witness rejection, L-1), `RTv` (`u` vanishes at the root `1`), each refused by `checkRoot` (guarded) |
| GI5b-S2 | Bézout in `checkRoot` | **machine-checked:** `RTsq`, `R = (z² + 1)²`: every other conjunct holds (guarded), and `remGB` of Q1 with it is `0` (guarded). So without Bézout the trace equals `g` while `rootPart` is `g/2`: S2 fails |
| GI5b-S3 | (none: every producer) | the forgeries of §12, each refused at its exit |
| GI5b-S6, S7 | `[Fact (Irreducible inp.C.toPolyK)]` | needed for `ThroughAt` to typecheck, as GI5-S6/S7; reached only after `checkCurveG` (`checkCurveG_irr`) |
| GI5b-S7 | `remZero` (Hermite check, reading, zero test) | **machine-checked:** `CEhalf` (an honest reading, nonzero), `CEhalfZ` (forged zero quotient series), `CEhalfH` (a Hermite witness `r = 0` whose reading is `0`, guarded): each `logPartUnproved`, never `remainder`; M17–M19 caught |
| GI5b-S9 | `IsIntegral` of both answers | none needed beyond S3: residues of a derivative vanish at every `DPlace`; proved from S3 |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | stage | kind | how it is fixed |
|---|---|---|---|
| `inp` (`C`, `num`, `den`) | all | **problem data** | given |
| `cb.c5` (GI5a's certificate) | GI5a's run | witness | ADR 0035's table |
| `v` (residue values) | refusal, cited | **computed** (`readRes` on `cb.c5.rw`) | GI5b-S6 |
| `A` | refusal, cited | **computed** (GI5a's `firstIrr`) | GI5-S6 |
| `cb.rts` (`R`, `s`, `t`, `e`, `u`, `u⁻¹`, exponents) | `checkRoot`, `ldTrace` | witness | Bézout, `deg R ≥ 1`, `e ≠ 0`, shapes, product modulo `R` |
| `cb.c5.logs` (`a`, `pc`) | `checkInv` | witness | GI5a's check |
| `g₁` (the remainder) | remainder run | **computed** (`remGB`) | from `g`, the log terms and the root terms |
| `toInput g₁` | remainder run | computed | re-checked by ADR 0032's `checkSrcG` |
| `cb.rem` | remainder run | witness | ADR 0032's checks on `g₁` |
| `cb.rw2` (second residue witness) | `remZero` | witness | `checkHerm`, then `readRes` (checked quotient series, `supported`) |

No problem data is supplied. GI5b cites no question. Its one characterized refusal cites data the
run computes, characterized semantically (GI5b-S6). Which refusal is reported is a function of the
checks (GI5b-S5). A producer can only push a refusal toward `logPartUnproved` (a true statement
about `g`), never toward `remainder` (§12).

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | outcome | evidence |
|---|---|---|
| characteristic `p` | excluded: `ℚ` data, `CharZero Ck`/`L` | (hypothesis) |
| zero derivation | excluded: `GReal.x_deriv : x′ = 1` | (hypothesis) |
| no irrational residue | GI5a's result passed through (`gi5a`) | GI5b-S4 (proved); 7 conservativity guards |
| irrational residues, empty log part | `logPartUnproved` | **P6, F6** (both `mk5b` and `only5`) |
| `deg R = 0` (`R = 1`) | refused as a degenerate witness; the zero ring passes the product check (guarded); accepting it would be harmless (`deg0_harmless`) | **`RTc`** |
| `R = 0` | refused (Bézout `= 0`); `rzRed 0 _ = []` | **guards** |
| non-squarefree `R` | refused (Bézout) | **`RTsq`** |
| non-monic `R` | accepted, same answer | **Q6** |
| `e = 0` | refused as a degenerate witness; accepting it would be harmless (`e0_harmless`) | **`RTe0`** |
| `u = 0`, or `u` vanishing at a root | refused | **`RT0`, `RTv`** |
| a GI5a term with `u = 0` on GI5b's path | refused (`checkInv`) | **`PCzero`** |
| a root term with a denominator (`δ = x`) | accepted | **Q7 (`RTd`)** |
| trailing zeros, unreduced `u` | accepted, same answer (canonical `rzRed`) | **Q5a, Q5b** |
| a missing or short second residue witness | `logPartUnproved` | **`CEq1L` with `rw2 = ⟨[], []⟩`, with `inf := []`** |
| zero quotient series as the second witness | refused by the quotient check (`logPartUnproved`) | **`CEhalfZ`** |
| a zero Hermite remainder reading `0` | refused by `checkHerm` | **`CEhalfH`** |
| a wrong pairing of roots (`u = x + z`) | remainder `−4/(x² + 1)`: `logPartUnproved`, never `integral` | **`RTneg`** |
| root terms off GI5a's irrational exit | ignored (`gi5a`) | **F2 with `rts := [RTi]`** |
| **outside the call-site shape:** `remZero` on a remainder that passed ADR 0032's Hermite check but not `checkNil` | reads the residues regardless | **`CEhalf`** (the remainder run refuses `residueFinite`; `remZero` reads `±i/2`) |

### 3. Honest-input controls (every reject exit)

| exit | honest input not rejected there |
|---|---|
| `checkRoot` false | `RTi`, `RTh`, `RTd`, `RTnm`, `RTtz`, `RTur`, `RTneg` pass |
| `checkInv` false (GI5b path) | Q3's `log x` passes (`integral/1/1`) |
| `remZero` false | `CEq1L` (complete log part): `remainder linRejected` |
| the remainder run's refusal | Q1–Q7 reach `integral`/`notElementary` |
| `logPartUnproved` | Q1 (`integral/0/1`): the same input with the full log part |

### 4. No unstated signatures

Every stage has a stated lemma: `ldZ` (S1), `ldTrace` (S2), `remGB` (S2b), the run (S3, S5),
`remZero` (S7), the cited reading (S6), canonicity (S9).

### 5. Path coverage

`rischGC5b`'s branches, each reached by a test:

| branch | test |
|---|---|
| `gi5a r` (GI5a not irrational) | P1, P3b, P7, P8, F5, F7, F2+`RTi` |
| `gi5a (residuesIrrational A)` (`readRes = none`) | unreachable (M28, equivalent; S5's first clause) |
| checks fail → `logPartUnproved` | `RT0`, `RTc`, `RTe0`, `RTsq`, `PCzero`, `RTy`'s forged twin (`checkRoot` only) |
| remainder run `integral` | Q1, Q2, Q3, Q5a, Q5b, Q6, Q7; `RTy`, `RTy2` (curve-level), `RTlin` + `RTi` (v2) |
| remainder run `notElementary` | Q4 |
| refusal, `remZero` → `remainder` | `CEq1L` |
| refusal, `¬remZero` → `logPartUnproved` | P6, F6, `CEhalf`, `CEhalfZ`, `CEhalfH`, `RTneg`, `CEq1L` without `rw2` |

**End-to-end:** Q1 (`−2/(x² + 1)` on `x⁴ + y⁴ = 1`) flows through every stage:
1. GI5a's run refuses `residuesIrrational (false, (2, 0))` (guarded);
2. `readRes`, `checkRoot` and `remGB` give `g₁ = 0` (guarded);
3. ADR 0032's run on `g₁` answers `integral/0/1`.

### 6. Stand-ins

None. The tests' `mk5b`/`finishG`/`mkRW` are untrusted producers of witnesses; no stage's output is
hand-supplied.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a root term with `u(α) = 0` makes its log term vacuous (`logDeriv 0 = 0`) | `GReal.ldZ_eval`, `checkRoot` |
| a non-squarefree `R`: the trace counts roots with multiplicity, the meaning distinct roots (`RTsq`) | `GReal.ldTrace_eval`, `checkRoot` |
| a degenerate root term (`deg R = 0`, where the zero ring passes every product check, `RTc`; or `e = 0`, `RTe0`) cited as a log term (v2: not a failure; both contribute `0` to the trace and the meaning) | `deg0_harmless`, `e0_harmless`, `rzRed_deg0` |
| the remainder supplied instead of computed (rule 9c) | `GReal.eVal_remGB`, `remGB` |
| a false `integral` or `notElementary` | `rischGC5b_sound` |
| an `integral` meaning weaker than elementarity | `GResult5b.Holds.elementary` |
| GI5a's answers changed by the wrapper | `rischGC5b_conservative` |
| a refusal steered toward `remainder` by a forged second witness (`CEhalfZ`, `CEhalfH`) | `rischGC5b_iff`, `rischGC5b_remainder`, `remZero` |
| cited residues chosen by the producer, not computed | `rischGC5b_unproved`, `readRes` |
| a residue hidden off the listed fibres | `rischGC5b_unproved`, `rischGC5b_remainder` |
| two producers contradict each other | `rischGC5b_consistent` |
| two `integral` answers' log parts differ in residues | `rischGC5b_logPart_residues` |
| non-canonical encodings (trailing zeros, unreduced) compared literally | `rzRed_length`, `rzRed` |
| a vacuous meaning (no realization) | `rischGC5b_consistent`, `exists_gReal` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr43/mutants.json` (copied to `notes/decisions/0043-mutants.json`):
- 31 executable mutants on GI5b-D1–D3 in v2 (28 in v1, plus the review's X1, X2, X4), each a fresh
  copy of the draft, with the proved helpers `sorry`'d (v1: `rzRed_deg0`, `rzRed_length`,
  `rischGC5b_conservative`; v2 adds `rootsZ_deg0`, `deg0_harmless`, `e0_harmless`,
  `GResult5b.logPartVal_of_holds`, `rischGC5b_logPart_residues`);
- **no proofs-on mutants**: D4's meanings are Prop/`L`-valued, and the draft's statements about them
  are `sorry`, so nothing could catch one (as ADR 0035, whose spec had none either). D4 is pinned by
  the statement-level controls (§Statement-level controls), and by the statement check at the build
  (§14).

Command (in `~/scratch/wt-adr43`, `nice -n 19`, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr43/mutants.json --root ~/scratch/wt-adr43 --strict-listings`.

**Run 1** (2026-11-19): exit 1, one unexplained survivor, **M12** (`rzRed` reducing bottom-up). Every
test's `R` had zero middle coefficients, so bottom-up reduction happened to agree. **Fixed in the
tests**: two value-level guards modulo `z² + z + 1` (`z³ ≡ 1`, `z⁴ ≡ z`). Run 1's other 27 verdicts
were the same as run 2's.

**Run 2** (2026-11-19/20), the printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (98.3 s)
M1 checkRoot drops the Bezout pair: 2 #guard failures, 0 other errors -> caught
M2 checkRoot drops deg R >= 1: 2 #guard failures, 0 other errors -> caught
M3 checkRoot drops e != 0: 1 #guard failures, 0 other errors -> caught
M4 checkRoot drops the product check: 3 #guard failures, 0 other errors -> caught
M5 checkRoot drops checkSupp: 0 #guard failures, 0 other errors -> survives (equivalent: the run reaches checkRoot only after GI5a's run passed ADR 0032's checkCurveG on the same base certificate (rischGC5 calls rischGC first), and checkCurveG contains checkSupp C c.B c.mc c.Bi c.mci c.s (as ADR 0035's equivalent mutant K2); kept so that checkRoot is self-contained like GI5a's checkInv)
M6 checkRoot drops the u shapes: 1 #guard failures, 0 other errors -> caught
M7 checkRoot drops the exponent shapes: 1 #guard failures, 0 other errors -> caught
M8 trZ without the factor z: 16 #guard failures, 0 other errors -> caught
M9 trZ power sums shifted: 15 #guard failures, 0 other errors -> caught
M10 ldTrace drops 1/e: 4 #guard failures, 0 other errors -> caught
M11 rzStep ignores the leading coefficient: 2 #guard failures, 0 other errors -> caught
M12 rzRed reduces in ascending order: 2 #guard failures, 0 other errors -> caught
M13 ldZ differentiates the constant z-coefficient only: 13 #guard failures, 0 other errors -> caught
M14 remGB adds the root part: 13 #guard failures, 0 other errors -> caught
M15 run skips the root-term checks: 4 #guard failures, 0 other errors -> caught
M16 run skips GI5a's inverse checks: 1 #guard failures, 0 other errors -> caught
M17 remZero drops the Hermite check: 5 #guard failures, 0 other errors -> caught
M18 remZero drops the zero test: 1 #guard failures, 0 other errors -> caught
M19 remZero accepts a failed reading: 3 #guard failures, 0 other errors -> caught
M20 run replaces GI5a's other results: 7 #guard failures, 0 other errors -> caught
M21 run never reports remainder: 1 #guard failures, 0 other errors -> caught
M22 run drops GI5a's terms from integral: 1 #guard failures, 0 other errors -> caught
M23 run's remainder ignores the root terms: 9 #guard failures, 0 other errors -> caught
M24 prodZ without reduction: 14 #guard failures, 0 other errors -> caught
M25 rzMul wrong index: 14 #guard failures, 0 other errors -> caught
M26 ldZ denominator without delta squared: 1 #guard failures, 0 other errors -> caught
M27 rzRed keeps deg R = 0 inputs: 3 #guard failures, 0 other errors -> caught
M28 run reads the residue none branch as unproved: 0 #guard failures, 0 other errors -> survives (equivalent: unreachable: GI5a's residuesIrrational exit is taken only after readRes inp.C c c5.rw = some v (rischGC5's body), and rischGC5b re-reads the same certificate's witnesses, so the none branch never runs (GI5b-S5's first clause states it))
summary: 26 caught, 2 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []

real	49m58.528s
user	52m37.345s
sys	3m43.429s
exit 0
```

**Run 3 (v2, 2026-11-20)**, on the v2 spec: the review's X1, X2, X4 added (verbatim from
`~/scratch/review-adr43/spec_X_review.json`), and the v2 proved lemmas `rootsZ_deg0`,
`deg0_harmless`, `e0_harmless`, `GResult5b.logPartVal_of_holds` and `rischGC5b_logPart_residues`
added to the `sorry`'d helpers. The tests are Appendix B v2 (the review's guards included). The
harness is the branch base's (`e41e9424`); `main`'s later change (`66ba4048`, structure-instance
proofs cut at `where`) does not apply to this draft, which has none. The printed table and exit code,
verbatim (not timed; about an hour):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (122.5 s)
M1 checkRoot drops the Bezout pair: 2 #guard failures, 0 other errors -> caught
M2 checkRoot drops deg R >= 1: 2 #guard failures, 0 other errors -> caught
M3 checkRoot drops e != 0: 1 #guard failures, 0 other errors -> caught
M4 checkRoot drops the product check: 4 #guard failures, 0 other errors -> caught
M5 checkRoot drops checkSupp: 0 #guard failures, 0 other errors -> survives (equivalent: the run reaches checkRoot only after GI5a's run passed ADR 0032's checkCurveG on the same base certificate (rischGC5 calls rischGC first), and checkCurveG contains checkSupp C c.B c.mc c.Bi c.mci c.s (as ADR 0035's equivalent mutant K2); kept so that checkRoot is self-contained like GI5a's checkInv)
M6 checkRoot drops the u shapes: 1 #guard failures, 0 other errors -> caught
M7 checkRoot drops the exponent shapes: 1 #guard failures, 0 other errors -> caught
M8 trZ without the factor z: 19 #guard failures, 0 other errors -> caught
M9 trZ power sums shifted: 18 #guard failures, 0 other errors -> caught
M10 ldTrace drops 1/e: 5 #guard failures, 0 other errors -> caught
M11 rzStep ignores the leading coefficient: 2 #guard failures, 0 other errors -> caught
M12 rzRed reduces in ascending order: 2 #guard failures, 0 other errors -> caught
M13 ldZ differentiates the constant z-coefficient only: 16 #guard failures, 0 other errors -> caught
M14 remGB adds the root part: 16 #guard failures, 0 other errors -> caught
M15 run skips the root-term checks: 4 #guard failures, 0 other errors -> caught
M16 run skips GI5a's inverse checks: 1 #guard failures, 0 other errors -> caught
M17 remZero drops the Hermite check: 5 #guard failures, 0 other errors -> caught
M18 remZero drops the zero test: 1 #guard failures, 0 other errors -> caught
M19 remZero accepts a failed reading: 3 #guard failures, 0 other errors -> caught
M20 run replaces GI5a's other results: 7 #guard failures, 0 other errors -> caught
M21 run never reports remainder: 1 #guard failures, 0 other errors -> caught
M22 run drops GI5a's terms from integral: 1 #guard failures, 0 other errors -> caught
M23 run's remainder ignores the root terms: 12 #guard failures, 0 other errors -> caught
M24 prodZ without reduction: 19 #guard failures, 0 other errors -> caught
M25 rzMul wrong index: 19 #guard failures, 0 other errors -> caught
M26 ldZ denominator without delta squared: 1 #guard failures, 0 other errors -> caught
M27 rzRed keeps deg R = 0 inputs: 3 #guard failures, 0 other errors -> caught
M28 run reads the residue none branch as unproved: 0 #guard failures, 0 other errors -> survives (equivalent: unreachable: GI5a's residuesIrrational exit is taken only after readRes inp.C c c5.rw = some v (rischGC5's body), and rischGC5b re-reads the same certificate's witnesses, so the none branch never runs (GI5b-S5's first clause states it))
X1 ldZ differentiates basis coordinate 0 only: 2 #guard failures, 0 other errors -> caught
X2 prodZ ignores the structure constants (y-powers unreduced): 4 #guard failures, 0 other errors -> caught
X4 checkRoot compares coordinate 0 only: 1 #guard failures, 0 other errors -> caught
summary: 29 caught, 2 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

X1, X2 and X4, which survived the v1 tests (review M-1), are caught by the review's guards. M2 and
M3 stay caught by guards that pin a definitional choice (`deg0_harmless`, `e0_harmless`; review
L-1): they are not listed as equivalent, since `--strict-listings` makes a listed equivalent that
is caught a stale listing.

**Listed as equivalent:** M5 (the run reaches `checkRoot` only after `checkCurveG` passed, which
contains `checkSupp`; ADR 0035's K2) and M28 (the `none` branch is unreachable: GI5a's
`residuesIrrational` exit implies `readRes = some _` on the same witnesses). Neither is listed as
required by a statement. No stale or orphan listing.

### 9. Corpus reach

**None claimed** (no entry point routes to `rischGC5b`, as ADRs 0032 and 0035). The constructed
corpus is measured through `rischGC5b` itself:
- **GI5a's corpus with irrational residues** (Q7): P6 (Picard, `y/x`, residue `θ`, `θ² + θ + 1 = 0`)
  and F6 (`x⁴ + y⁴ = 1`, `y/x`, residue `i`). Both are `logPartUnproved`: no log part is exhibited.
  *Whether they are elementary is not known* (SCOPE §6.2 Q7).
- **Constructed** (Q7):
  - Q1, Q2, Q5a, Q5b, Q6, Q7 (`±2/(x² + 1)`, one root term over `z² + 1`, in six encodings):
    `integral`;
  - Q3 (mixed rational and irrational residues): `integral`;
  - Q4 (`−2/(x² + 1) − y/(x⁴ − 1)`): `notElementary`.
- **Curve-level root terms (v2):** `RTy`, `RTy2` (`u` involving `y`, review M-1) answer `integral`,
  but their `y`-part cancels (`Σα = 0`).
- **Not reached:** a root term whose `Σ α·log u(α)` is genuinely `y`-dependent (e.g. Fermat cuspidal
  divisors over `ℚ(ζ₈)`). It needs a producer for `u` (an inverse via a norm) and possibly place
  witnesses whose `μ` needs a `ZCert` (T8). The build must produce one for the tests by the start of
  S1's proof (T9).

### 10. Non-vacuity

- Every answer path passes `checkCurveG` (GI5a's base run), so ADR 0032's `exists_gReal` gives a
  realization over `ℚ̄`.
- `rootsZ Ck R` is non-empty for `deg R ≥ 1` (`Ck` algebraically closed), so a root term's
  conjuncts quantify over a non-empty set. *Argued, not machine-checked here.*
- The failure-site row "a vacuous meaning" cites GI5b-S8 and `exists_gReal`.

### 11. Routing conservativity

- No routing change (no entry point).
- The wrapper's conservativity over GI5a is **proved** (GI5b-S4) and guarded: P1, P3b, P7, P8, F5,
  F7, and F2 with root terms attached are passed through unchanged. GI5a's own conservativity over
  ADR 0032 (GI5-S4) is unchanged.

### 12. Negative controls are non-vacuous

Every forgery is beside an honest twin that the run accepts, and changes one thing:
- **`RTsq`** (adversarial, rule 9b): every `checkRoot` conjunct but Bézout holds (guarded), and its
  remainder is `0` (guarded). Only the Bézout pair stands between it and a false `integral`
  (mutant M1).
- **`RTsq`'s other conjuncts** (v2, review nit): the product conjunct is guarded; the others
  (`deg R = 4 ≥ 1`, `e = 2 ≠ 0`, the shapes) hold by inspection.
- **`RT0`**: beside the honest `RTi`, so the remainder is still `0` and only `checkRoot` refuses
  (M4).
- **Curve-level root terms** (v2, review M-1; the review's guards, verbatim): `RTy` (`u = y·(x − z)`)
  and `RTy2` (`u = y²·(x − z)`) on `x⁴ + y⁴ = 1` pass `checkRoot` and answer `integral/0/1`; the
  forged twin of `RTy` (an extra `y` term in `u⁻¹`, off in coordinate 2 only) is refused. They
  reach `m3 i j k` with `i, j ≥ 1`, `dcoord` on the `y`-coordinates and `checkRoot`'s coordinates
  `k ≥ 1` (mutants X1, X2, X4). In both, `Σ_α α·log y^k` cancels (`Σα = 0`); a root term whose
  `Σ α·log u(α)` is genuinely `y`-dependent needs an inverse via a norm, a producer task for the
  build (trigger T9).
- **`RTlin`** (v2, review nit): a degree-1 root term (`R = z − 1`, `u = x`) beside `RTi` on Q3,
  answering `integral/0/2`.

**Degenerate-witness rejections, not forgeries** (v2, review L-1): `RTc` (`R = 1` with a valid
Bézout pair; the product check passes in the zero ring, guarded) and `RTe0` (`e = 0`) are refused
only by `checkRoot`'s `1 ≤ deg R` and `e ≠ 0` (M2, M3). Nothing false stands behind them:
`deg0_harmless` and `e0_harmless` (proved) show such a root term contributes `0` to both the trace
and the meaning. The two conjuncts are a **definitional choice** (they reject degenerate
witnesses), and M2, M3 are caught only because the guards pin that choice.
- **`PCzero`**: GI5a's `log 0` beside an honest mixed log part (M16).
- **`CEhalfZ`, `CEhalfH`**: forged second witnesses for an incomplete log part. `CEhalfH`'s reading
  is `0` (guarded), so only `checkHerm` refuses it (M17).
- **`CEq1L` without `rw2`**: its honest twin is `remainder linRejected`, which shows the reading is
  consulted (M19).
- **`RTneg`**: passes `checkRoot` (guarded); the remainder's own checks refuse it.

### 13. `ImplSound` and `ImplDecides` (ADR 0034 §7.12)

As GI5a (ADR 0035 §13):
- GI5b's only negative answer is a checkable negative: ADR 0032's inconsistency vector on the
  computed remainder, with every root term checked. So `ImplSound` holds trivially; there is no
  explicit `.no`.
- No completeness, `unknown`-iff or never-`unknown` claim, so `ImplExact`/`ImplDecides` are not owed.
- `logPartUnproved` maps to `open`. S3 would cite a torsion question over `ℚ̄` (G5's) there.

### 14. Statement check in CI

At the build, `Test/Adr43Statements.lean` (copies, `type_of%`, `#same_binders`, as
`Test/Adr35Statements.lean`) and its negative-control script `scripts/test_adr43_statements.py`,
with a `fullsuite.sh` line. These are new trust-base files, proposed with the build. The lemma-map
gets row RISCH-0043-1.

## Reuse (every name verified by `git grep` on `origin/main` `e41e9424`, or compiled in the draft)

| name | where | use |
|---|---|---|
| `rischGC5`, `readRes`, `RVals.at`, `WSupp.idx`, `firstIrr`, `isRat`, `checkInv`, `remG`, `bsub`, `toInput`, `LogTerm`, `LogTerm.out`, `GCert5`, `GResult5`, `GRefuse5`, `RemW`, `GCert.withRem`, `ResW`, `GReal.uVal`, `GReal.logPart`, `GReal.ThroughAt`, `GReal.Through`, `GReal.ListedEmb`, `GResult5.Holds` | `Risch/GCInt5/Defs.lean` | the wrapped run, the reading, GI5a's terms, the meaning |
| `rischGC5_sound`, `rischGC5_irrational`, `rischGC5_unproved`, `rischGC5_consistent`, `GReal.eVal_remG`, `GReal.toRem`, `GReal.listedEmb`, `res_r_through`, `ldElt_val`, `GReal.res_fin_read`, `GReal.res_inf_read` | `Risch/GCInt5/` | proof route (S2b, S3, S6, S7) |
| `rischGC`, `GRefuse`, `GResult`, `checkCurveG`, `checkSrcG`, `checkHerm`, `checkDeriv`, `dcoord`, `BElt`, `GCert`, `GInput`, `GReal`, `GReal.vx`, `GReal.bL`, `GReal.eVal`, `GReal.antider`, `GReal.gVal` | `Risch/GCInt/Defs.lean` | the remainder's run, the meaning |
| `rischGC_sound`, `exists_gReal`, `checkCurveG_irr`, `GReal.deriv_bL`, `DPlace`, `DPlace.res`, `DPlace.res_deriv`, `DPlace.res_sub`, `NN` | `Risch/GCInt/` | proofs, non-vacuity |
| `PCert`, `piPow`, `checkSupp`, `MaxCert`, `m3`, `prodCoords`, `WSupp`, `lget`, `nred`, `pC`, `pX`, `ofList`, `PQ` | `Risch/GC/` | coordinates |
| `Risch.Run.powerSumsC`, `powerSumsC_eq`, `powerSumsQ_spec`, `esymmQ_eq`, `contribG_sound` | `Risch/Run/RootSum.lean`, `PowerSums.lean` | the trace and its proof |
| `powerSumsK_spec`, `contribK_sound`, `rootOkC`, `RootSumC`, `powerSumsK_ofQ` | `Risch/Const/` (ADR 0039) | design and template |
| `hasElemAny_sub_finset` | `Risch/Run/RischSound.lean` | S3, S3b |
| `HasElementaryIntegralAnyConstants`, `Differential.logDeriv` | repo / Mathlib, compiled in the draft | meaning |

Mathlib: `Polynomial.roots`, `Multiset.toFinset`, `Polynomial.map` (compiled in `rootsZ`). Earlier
`#check`s (SCOPE §7): `trace_eq_sum_embeddings`, `AdjoinRoot.lift`, `AdjoinRoot.equiv`,
`Polynomial.aroots`, `IsAlgClosed.splits`. None is used by the draft.

## Estimate (the refined calibration)

0.45× for reuse, ports, composition and bridges already built; 0.85× for new infrastructure; 2× for
a new bridge between representations and for bookkeeping over witnessed supports. SCOPE §5's table,
updated for the lead's answers: Q3 (residue-level canonicity) replaces row I. Q1, Q2(c), Q4, Q5, Q6
and Q8 match SCOPE's assumptions.

| # | piece | kind | raw | calibrated |
|---|---|---|---|---|
| A | definitions (Appendix A's, ≈ 240 lines with docstrings; the build adds `DecidableEq`/`Repr` and helpers) | port 0.45 / new 0.85 | 300–450 | 180–330 |
| B | GI5b-S1 evaluation bridge (`rzRed`, `prodZ` at a root; `dcoord` per `z`-power) | **bridge 2×** | 200–400 | 400–800 |
| C | GI5b-S2 trace bridge (`trZ`, power sums, Bézout ⇒ distinct roots) | **bridge 2×** | 150–300 | 300–600 |
| D | GI5b-S2b remainder algebra | port 0.45 | 100–200 | 45–90 |
| E | S3, S3b, S5, S8 (S4 proved in the draft) | port 0.45 | 350–550 | 158–248 |
| F | S6 (cited readings: GI5a's lemmas) | composition 0.45 | 150–300 | 68–135 |
| G1 | S7 (`remZero`: GI5-S1a/b on the remainder) | composition 0.45 | 200–400 | 90–180 |
| G2 | S7: the second witness against `c.s` (indices, shapes) | **bookkeeping 2×** | 100–250 | 200–500 |
| H | S9 residue-level canonicity (Q3); v2: proved in the draft from S3 (≈ 25 lines), so the row is generous (review nit) | composition 0.45 | 100–200 | 45–90 |
| J | non-vacuity glue (`rootsZ` non-empty) | new 0.85 | 50–100 | 43–85 |
| K | tests (Appendix B's new lines and 76 guards (v2), plus build-stage controls) | new 0.85 | 700–1,100 | 595–935 |
| L | statement check, negative-control script, lemma-map row | port 0.45 | 350–450 | 158–203 |
| | **total** | | **2,750–4,700** | **≈ 2,280–4,200** |

- **Against SCOPE:** 2,620–4,860 calibrated before the answers. Q3's residue-level canonicity saves
  210–505. The draft's definitions (≈ 240 lines) are near the low end of SCOPE's A1 + A2
  (400–600 raw).
- **Against GI5a:** estimated 2,550–4,550 proof lines; built at 2,409 `Risch/GCInt5/` lines plus 985
  test lines.
- **The draft's size does not suggest the estimate is off.** Definitions 240 lines; GI5b's new tests
  245 lines and 66 guards in v1 (76 with the review's, v2); compile 2–3 min, ≈ 4.5 GB.

## Stop triggers (the build)

- **T1:** any GI5b statement, or any signed-off GI/GI5 statement or definition (GI-D/GI-S,
  GI5-D1–D5, `rischGC5`'s body), needs a change. GI5b goes beside them.
- **T2 (bridges):** S1 + S2 exceed 700 raw lines. Stop and re-estimate from their actuals before
  S6/S7.
- **T3 (remainder over `ℚ`):** ADR 0032's `toInput`/`checkSrcG` refuses traced remainders for a
  structural reason (a `K`-valued remainder would need ADR 0032 over `K`).
- **T4 (Q2(c)):** GI5b-S7 does not follow from `remZero` as defined (e.g. it needs a witness beyond
  `rem` and `rw2`): a definition change.
- **T5 (canonicity):** GI5b-S9 needs more than `DPlace.res_deriv` and the residue's linearity.
  (v2: S9 is proved from S3 in the draft, so T5 can fire only if S3 itself is not proved; review nit.)
- **T6 (total):** the running total exceeds the calibrated upper bound by 50% (≈ 6,300).
- **T7 (tests):** a test file exceeds the parallel memory cap (6,144 MB) or its 300 s default budget.
  Appendix B's file: 2–3 min, ≈ 4.5 GB peak, mostly imports and GI5a's data.
- **T8 (reach):** a planned corpus case needs `checkIrrZ_complete`/W (ZCert completeness) before it
  is on `main`. Wait for W's merge rather than copying it (the lead's Q7).
- **T9 (curve-level test; the lead, 2026-11-20, review M-1):** if a root term whose `Σ α·log u(α)`
  is genuinely `y`-dependent cannot be produced for the tests by the start of S1's proof, stop.

## Open questions

1. **Q6: coefficients `z/e` suffice (answered by the review, answer 4; v2 replaces v1's sketch, L-3).**
   If `g` has an elementary integral, there is a root-term certificate of the shape
   `(1/e)·Σ_{R(α)=0} α·log u(α)`:
   1. **Set-up.** Let `ρ₁ … ρ_r` be the distinct nonzero residues, `G` the Galois group of their
      normal closure, and `V = span_ℚ{ρ}`. The residue divisor `Δ = Σ_P res_P·P ∈ V ⊗ Div` is
      `G`-invariant. Elementarity gives `Δ = Σ_j b_j δ_j`, with `(b_j)` a `ℚ`-basis of `V` and every
      `δ_j` torsion (`m_j δ_j = div v_j`).
   2. **An equivariant section.** `T : ℚ^{ρ} → V, (t_ρ) ↦ Σ t_ρ ρ` is a surjection of
      `ℚ[G]`-modules. By Maschke it has a `G`-equivariant section `s(v) = (λ_ρ(v))_ρ`, with
      `Σ_ρ ρ·λ_ρ = id_V` and `λ_{σρ} ∘ σ = λ_ρ`.
   3. **The divisors.** `D′_ρ = e·(λ_ρ ⊗ 1)(Δ) = e·Σ_j λ_ρ(b_j)·δ_j` is principal for a suitable
      `e ∈ ℕ` and supported on the residue places (so over listed fibres);
      `Σ_ρ (ρ/e)·D′_ρ = Δ`, and `σ D′_ρ = D′_{σρ}`.
   4. **The functions.** `D′_ρ` is `Stab(ρ)`-invariant, so by Hilbert 90 it is `div u_ρ` with
      `u_ρ ∈ FF C ⊗ ℚ(ρ)`. Transport by `σ` to the orbit, then the CRT over the irreducible factors
      of the squarefree `R = Π(z − ρ)` gives one `u ∈ FF C ⊗ ℚ[z]/(R)` with `u(ρ) = u_ρ`, with a
      checkable inverse and denominators over the listed fibres.
   5. **The remainder.** `g − (1/e)·Σ_ρ ρ·u(ρ)′/u(ρ)` has zero residues everywhere, so it is `h′`
      with `h ∈ FF C` over `ℚ` (average over `G`): ADR 0032's domain.

   Example: residues `±i` at `P₁`, `P₂` give `λ_{±i}(i) = ±1/2`, so `D′_i = (e/2)(P₁ − P₂)` and
   `D′_{−i} = −D′_i`. (v1's "`u` the orbit's function" cannot exist as described: the divisor of
   the places with residue `ρ` is effective and nonzero, so no multiple of it is principal.) So a
   general `c ∈ ℚ[z]/(R)` adds no completeness. GI5b claims no completeness (§13), so no statement
   depends on this; the step from "an elementary integral exists" to "the residue places are listed
   and `rw` reads them" is GI5a's domain.
2. **(Representation, for the review.)** The draft represents `ℚ[z]/(R)` as `List PQ` with `rzRed`,
   not ADR 0033's `NF P` (SCOPE §2.3 had both). Reasons: `deg R = 1` is allowed, no `Fact`, and the
   GI1–GI4 coordinate code is over `PQ`. If the lead prefers `NF P`, D1 changes and S1's bridge goes
   through `NF.equivAdjoinRoot`.

## Commands run (v2, 2026-11-20)

All in `~/scratch/wt-adr43` (branch `adr43-gi5b`, base `e41e9424`), `nice -n 19`, no lock:

| command | result |
|---|---|
| `python3 ~/scratch/adr43/prov/prov43.py <transcript>`, then the reviewer's in-place replacements applied to the replay; `md5sum` | see the review note's provenance check: replay and REPORT.md both `c0342d0da9f2a6f164cb89f32a4071c2` |
| `awk` extraction of the note's verbatim copy, `diff` with `~/scratch/review-adr43/REPORT.md` | empty (identical) |
| `lake env lean ~/scratch/adr43/Draft.lean` | **9 `sorry` warnings** (S1, S2, S2b, S3, S3b, S5, S6, S7, S8); no error. S4, S9 (from S3), `GResult5b.logPartVal_of_holds`, `rzRed_deg0`, `rzRed_length`, `rootsZ_deg0`, `deg0_harmless`, `e0_harmless` proved |
| `cat Draft.lean Tests.lean > All.lean; /usr/bin/time -v lake env lean ~/scratch/adr43/All.lean` | no error: **76 `#guard`s pass**; 2:04.02 wall, max RSS 4,630,888 kB = 4,522 MB |
| `python3 scripts/check_failure_sites.py notes/decisions/0043-gi5b-nf-residues.md --section "7. Failure-site table" --draft ~/scratch/adr43/Draft.lean` | `failure-site check passed (14 rows, draft /home/claude/scratch/adr43/Draft.lean)`, exit 0 (output below) |
| `python3 scripts/mutate_common.py ~/scratch/adr43/mutants.json --root ~/scratch/wt-adr43 --strict-listings` | **29 caught, 2 equivalent (M5, M28), 0 unexplained survivors, 0 stale listings, exit 0** (§8, run 3) |
| `git grep` on `origin/main` (`21a0ea7a`) | `powerSumsC_eq` (`Risch/Run/RootSum.lean`), `powerSumsQ_spec`, `esymmQ_eq` (`Risch/Run/PowerSums.lean`), `checkIrrZ_complete` (`Risch/NumField/Complete.lean`) |

`check_failure_sites.py` output (v2):

```
ok   row a root term with `u(α) = 0` makes its log term vacuous (`logDeriv 0 = 0`): GReal.ldZ_eval, checkRoot
ok   row a non-squarefree `R`: the trace counts roots with multiplicity, the meaning distinct roots (`RTsq`): GReal.ldTrace_eval, checkRoot
ok   row a degenerate root term (`deg R = 0`, where the zero ring passes every product check, `RTc`; or `e = 0`, `RTe0`) cited as a log term (v2: not a failure; both contribute `0` to the trace and the meaning): deg0_harmless, e0_harmless, rzRed_deg0
ok   row the remainder supplied instead of computed (rule 9c): GReal.eVal_remGB, remGB
ok   row a false `integral` or `notElementary`: rischGC5b_sound
ok   row an `integral` meaning weaker than elementarity: GResult5b.Holds.elementary
ok   row GI5a's answers changed by the wrapper: rischGC5b_conservative
ok   row a refusal steered toward `remainder` by a forged second witness (`CEhalfZ`, `CEhalfH`): rischGC5b_iff, rischGC5b_remainder, remZero
ok   row cited residues chosen by the producer, not computed: rischGC5b_unproved, readRes
ok   row a residue hidden off the listed fibres: rischGC5b_unproved, rischGC5b_remainder
ok   row two producers contradict each other: rischGC5b_consistent
ok   row two `integral` answers' log parts differ in residues: rischGC5b_logPart_residues
ok   row non-canonical encodings (trailing zeros, unreduced) compared literally: rzRed_length, rzRed
ok   row a vacuous meaning (no realization): rischGC5b_consistent, exists_gReal
failure-site check passed (14 rows, draft /home/claude/scratch/adr43/Draft.lean)
```

## Commands run (v1, 2026-11-19)

All in `~/scratch/wt-adr43` (branch `adr43-gi5b`, `origin/main` `e41e9424`), `nice -n 19`, no lock:

| command | result |
|---|---|
| `lake env lean ~/scratch/adr43/Draft.lean` | exit 0; **10 `sorry` warnings** (S1, S2, S2b, S3, S3b, S5, S6, S7, S8, S9); no error. S4, `rzRed_deg0`, `rzRed_length` proved |
| `cat Draft.lean Tests.lean > All.lean; /usr/bin/time -v lake env lean ~/scratch/adr43/All.lean` | exit 0, no error: **66 `#guard`s pass**; 1:39.86 wall, max RSS 4,584,388 kB = 4,477 MB |
| `python3 scripts/check_failure_sites.py notes/decisions/0043-gi5b-nf-residues.md --section "7. Failure-site table" --draft ~/scratch/adr43/Draft.lean` | `failure-site check passed (14 rows, draft /home/claude/scratch/adr43/Draft.lean)`, exit 0 (output below) |
| `python3 scripts/mutate_common.py ~/scratch/adr43/mutants.json --root ~/scratch/wt-adr43 --strict-listings` | run 1: exit 1 (M12); run 2: **26 caught, 2 equivalent, 0 survivors, exit 0** (§8), 49m58s |
| `git grep` on `origin/main` | every reused name (§Reuse) |

`check_failure_sites.py` output:

```
ok   row a root term with `u(α) = 0` makes its log term vacuous (`logDeriv 0 = 0`): GReal.ldZ_eval, checkRoot
ok   row a non-squarefree `R`: the trace counts roots with multiplicity, the meaning distinct roots (`RTsq`): GReal.ldTrace_eval, checkRoot
ok   row `deg R = 0`: the zero ring passes every product check (`RTc`): rzRed_deg0, GReal.ldZ_eval, checkRoot
ok   row the remainder supplied instead of computed (rule 9c): GReal.eVal_remGB, remGB
ok   row a false `integral` or `notElementary`: rischGC5b_sound
ok   row an `integral` meaning weaker than elementarity: GResult5b.Holds.elementary
ok   row GI5a's answers changed by the wrapper: rischGC5b_conservative
ok   row a refusal steered toward `remainder` by a forged second witness (`CEhalfZ`, `CEhalfH`): rischGC5b_iff, rischGC5b_remainder, remZero
ok   row cited residues chosen by the producer, not computed: rischGC5b_unproved, readRes
ok   row a residue hidden off the listed fibres: rischGC5b_unproved, rischGC5b_remainder
ok   row two producers contradict each other: rischGC5b_consistent
ok   row two `integral` answers' log parts differ in residues: rischGC5b_logPart_residues
ok   row non-canonical encodings (trailing zeros, unreduced) compared literally: rzRed_length, rzRed
ok   row a vacuous meaning (no realization): rischGC5b_consistent, exists_gReal
failure-site check passed (14 rows, draft /home/claude/scratch/adr43/Draft.lean)
```

## Appendix A: the Lean draft (`~/scratch/adr43/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0043 draft (GI5b): number-field residues on general curves

Draft v1 (2026-11-19), for the lead's review brief; nothing here is signed off. The base is
ADR 0035 (GI5a, `Risch/GCInt5/`), unchanged: GI5b is a **wrapper** around `rischGC5` (the lead's Q4)
that acts only on GI5a's `residuesIrrational` refusal.

* **GI5b-D1, the certificate language.** A root term `(R, s, t, e, u, u⁻¹)` stands for
  `(1/e)·Σ_{α : R(α)=0} α·log u(α)` (implicit root sums, Q1; coefficients `z/e` only, Q6), with
  `R ∈ ℚ[z]` squarefree by the Bézout pair `s·R + t·R′ = 1` (Q5), and `u ∈ FF C ⊗ ℚ[z]/(R)` given by
  basis coordinates over `ℚ[x][z]` (`ZX`: lists of `z`-coefficients in `ℚ[x]`). The run checks
  `u·u⁻¹ = δδ'` modulo `R` (`checkRoot`), so `u(α) ≠ 0` at every root. It computes the trace
  `Tr_{ℚ[z]/R}(z·u′/u)/e` over `ℚ` (`ldTrace`, from the power sums of `R`), and the remainder
  `g₁ = g − Σ a·u′/u − Σ ldTrace` (`remGB`) stays over `ℚ`, so ADR 0032's run decides it. The
  remainder's residues are read by a second residue witness (`remZero`, Q2(c)).
* **GI5b-D2, the certificate and answers:** `GCert5b`, `GRefuse5b`, `GResult5b`.
* **GI5b-D3, the run `rischGC5b`** (a provenance body): `rischGC5` first; every GI5a result other than
  `residuesIrrational` is passed through unchanged.
* **GI5b-D4, the meaning:** the root sums in a realization (`rootsZ`, `GReal.vz`, `GReal.uValZ`,
  `GReal.eValZ`, `GReal.rootPart`), `GResult5b.Holds`.
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

/-! ## GI5b-D1: arithmetic over `ℚ[x][z]/(R)` -/

/-- Polynomials in `z` with coefficients in `ℚ[x]` (index `i` is the coefficient of `zⁱ`). -/
abbrev ZX := List PQ

/-- The coefficient of `zⁱ` (`0` beyond the list). -/
def rzGet (a : ZX) (i : ℕ) : PQ := a.getD i 0

def rzAdd (a b : ZX) : ZX := (List.range (max a.length b.length)).map fun i => rzGet a i + rzGet b i

def rzMul (a b : ZX) : ZX :=
  (List.range (a.length + b.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => rzGet a i * rzGet b (k - i)).sum

/-- One reduction step: remove the `zᵏ` term (`k ≥ deg R`) with `R`'s monic multiple. -/
def rzStep (R : PQ) (a : ZX) (k : ℕ) : ZX :=
  let d := R.natDegree
  let c := rzGet a k
  (List.range (max a.length (k + 1))).map fun i =>
    if k - d ≤ i ∧ i ≤ k then rzGet a i - pC (R.coeff (i - (k - d)) / R.leadingCoeff) * c
    else rzGet a i

/-- **GI5b-D1.** Reduction modulo `R ∈ ℚ[z]`, to the canonical form of exactly `deg R`
coefficients (so trailing zeros and unreduced encodings compare equal). `[]` when `deg R = 0`. -/
def rzRed (R : PQ) (a : ZX) : ZX :=
  let d := R.natDegree
  if d = 0 then [] else
  let a' := ((List.range a.length).reverse.filter (d ≤ ·)).foldl (rzStep R) a
  (List.range d).map (rzGet a')

/-- Basis coordinates over `ℚ[x][z]` (one `ZX` per basis element). -/
def rzL (u : List ZX) (k : ℕ) : ZX := u.getD k []

/-- **GI5b-D1.** Coordinates of a product (structure constants of the checked basis, as ADR 0029's
`prodCoords`), reduced modulo `R`. -/
def prodZ (n : ℕ) (mc : MaxCert) (R : PQ) (u v : List ZX) : List ZX :=
  (List.range n).map fun k => rzRed R ((((List.range n).flatMap fun i => (List.range n).map fun j =>
    (rzMul (rzL u i) (rzL v j)).map (· * m3 mc i j k))).foldl rzAdd [])

/-- **GI5b-D1. A root term** `(1/e)·Σ_{α : R(α)=0} α·log u(α)`: `R` with its Bézout pair
`s·R + t·R′ = 1` (squarefree), `e ≠ 0`, and `u = δₐ⁻¹ Σ uₖ bₖ`, `u⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` over
`ℚ[x][z]/(R)` (denominators over the listed fibres). Witnesses only (rule 9c). -/
structure RootTerm where
  R : PQ
  s : PQ
  t : PQ
  e : ℚ
  u : List ZX
  aexp : List ℕ
  u' : List ZX
  aexp' : List ℕ
deriving Inhabited

/-- **GI5b-D1. The root term's check (in the run):** `deg R ≥ 1`, `e ≠ 0`, the Bézout pair, the
shapes, and the product `u·u⁻¹ = δδ'` coordinatewise modulo `R` (as GI5a's `checkInv`). -/
def checkRoot (C : Curve) (c : GCert) (rt : RootTerm) : Bool :=
  let n := C.n
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps rt.aexp
  let δ' := piPow ps rt.aexp'
  checkSupp C c.B c.mc c.Bi c.mci c.s &&
  decide (1 ≤ rt.R.natDegree) && rt.e != 0 &&
  rt.s * rt.R + rt.t * CPolynomial.derivative rt.R == 1 &&
  rt.u.length == n && rt.u'.length == n && rt.aexp.length == ps.length &&
  rt.aexp'.length == ps.length &&
  (List.range n).all fun k =>
    rzL (prodZ n c.mc rt.R rt.u rt.u') k == rzRed rt.R [lget c.mc.one k * (δ * δ')]

/-- **GI5b-D1.** `u′/u` over `ℚ[x][z]/(R)`: `u′` by the derivative matrix, one `z`-power at a time
(`z` is a constant), times `u⁻¹` (`prodZ`); coordinates over `δ²·E·δ'`. -/
def ldZ (n : ℕ) (c : GCert) (rt : RootTerm) : List ZX × PQ :=
  let ps := c.s.fins.map (·.π)
  let δ := piPow ps rt.aexp
  let δ' := piPow ps rt.aexp'
  let m := (rt.u.map List.length).foldl max 0
  let du : List ZX := (List.range n).map fun k => (List.range m).map fun i =>
    dcoord n c.dw ⟨(List.range n).map (fun j => rzGet (rzL rt.u j) i), δ⟩ k
  (prodZ n c.mc rt.R du rt.u', δ * δ * c.dw.E * δ')

/-- **GI5b-D1.** `Tr_{ℚ[z]/(R)}(z·a)` coefficientwise in `x`: reduce `z·a` modulo `R` and pair its
coefficients with the power sums `p₀ … p_{d−1}` of `R` (`Risch.Run.powerSumsC`). -/
def trZ (R : PQ) (a : ZX) : PQ :=
  let b := rzRed R (0 :: a)
  let p := Risch.Run.powerSumsC R
  ((List.range R.natDegree).map fun i => pC (p.getD i 0) * rzGet b i).sum

/-- **GI5b-D1.** The root term's contribution `(1/e)·Tr(z·u′/u)` in G1's basis, over `ℚ`. -/
def ldTrace (n : ℕ) (c : GCert) (rt : RootTerm) : BElt :=
  let nd := ldZ n c rt
  ⟨(List.range n).map fun k => pC (1 / rt.e) * trZ rt.R (rzL nd.1 k), nd.2⟩

/-- **GI5b-D1. The remainder** `g₁ = g − Σ a·u′/u − Σ (1/e)·Tr(z·u′/u)`, computed by the run (rule
9c), over `ℚ`. -/
def remGB (n : ℕ) (c : GCert) (ts : List LogTerm) (rts : List RootTerm) : BElt :=
  rts.foldl (fun g rt => bsub n g (ldTrace n c rt) 1) (remG n c ts)

/-- **GI5b-D1. The remainder's residues vanish** (Q2(c)): the remainder's Hermite check passes and
the second residue witness reads `0` (mod `μ`) at every listed place. -/
def remZero (C : Curve) (c₁ : GCert) (rw : ResW) : Bool :=
  checkHerm C c₁.B c₁.dw c₁.g c₁.hw &&
  match readRes C c₁ rw with
  | none => false
  | some v => c₁.s.idx.all fun A => nred (c₁.s.placeAt A).μ (v.at A) == 0

/-! ## GI5b-D2: the certificate and the answers -/

/-- **GI5b-D2. The certificate** (witnesses only): GI5a's certificate (its run goes first), the root
terms, the remainder's witnesses for ADR 0032's run, and the remainder's residue witness. -/
structure GCert5b where
  c5 : GCert5
  rts : List RootTerm
  rem : RemW
  rw2 : ResW
deriving Inhabited

/-- **GI5b-D2. Refusals.** `logPartUnproved A v`: the log part is not certified complete; `A` is
GI5a's first irrational place and `v` the residues the run reads (computed; no minimal polynomial,
Q8). `remainder r`: the remainder's residues read `0` (the log part is complete) and ADR 0032's run
refuses the remainder with `r`. -/
inductive GRefuse5b where
  | logPartUnproved (A : Bool × ℕ × ℕ) (v : RVals PQ)
  | remainder (r : GRefuse)
deriving Inhabited

/-- **GI5b-D2. Answers.** `gi5a r`: GI5a's result, passed through. `integral c ts rts`: the
antiderivative `antider c + Σ a·log u + Σ (1/e)·Σ_α α·log u(α)`. -/
inductive GResult5b (inp : GInput) where
  | gi5a (r : GResult5 inp)
  | integral (c : GCert) (ts : List (ℚ × PCert)) (rts : List RootTerm)
  | notElementary (c : GCert) (ts : List (ℚ × PCert)) (rts : List RootTerm)
  | refused (r : GRefuse5b)
deriving Inhabited

/-- An `integral` answer (GI5a's or GI5b's). -/
def GResult5b.IsIntegral {inp : GInput} : GResult5b inp → Prop
  | .gi5a (.integral _ _) => True
  | .integral _ _ _ => True
  | _ => False

/-- A `notElementary` answer (GI5a's or GI5b's). -/
def GResult5b.IsNotElementary {inp : GInput} : GResult5b inp → Prop
  | .gi5a (.notElementary _ _) => True
  | .notElementary _ _ _ => True
  | _ => False

/-! ## GI5b-D3: the run -/

/-- **GI5b-D3. The run** (a provenance body, rule 9c). GI5a's run on `c5`; every result other than
`residuesIrrational` is passed through. On `residuesIrrational A`: re-read the residues (computed),
check every GI5a log term's inverse and every root term, compute the remainder `g₁` over `ℚ`, and
run ADR 0032's run on it. Its `integral`/`notElementary` are the answers. On its refusal `r'`:
`remainder r'` if the remainder's residues read `0` (`remZero`), else `logPartUnproved A v`. -/
def rischGC5b (prod : GInput → GCert5b) (inp : GInput) : GResult5b inp :=
  let cb := prod inp
  let c := cb.c5.base
  let n := inp.C.n
  match rischGC5 (fun _ => cb.c5) inp with
  | .refused (.residuesIrrational A) =>
    match readRes inp.C c cb.c5.rw with
    | none => .gi5a (.refused (.residuesIrrational A))
    | some v =>
      let unproved : GResult5b inp := .refused (.logPartUnproved A v)
      if !(cb.c5.logs.all fun t => checkInv inp.C c t.pc) ||
          !(cb.rts.all fun rt => checkRoot inp.C c rt) then unproved
      else
        let g₁ := remGB n c cb.c5.logs cb.rts
        let c₁ := c.withRem g₁ cb.rem
        match rischGC (fun _ => c₁) (toInput inp.C c.B g₁) with
        | .integral c' => .integral c' (cb.c5.logs.map LogTerm.out) cb.rts
        | .notElementary c' => .notElementary c' (cb.c5.logs.map LogTerm.out) cb.rts
        | .refused r' => if remZero inp.C c₁ cb.rw2 then .refused (.remainder r') else unproved
  | r => .gi5a r

/-! ## GI5b-D4: meaning -/

open Classical in
/-- **GI5b-D4.** The distinct roots of `R` in `Ck`. -/
noncomputable def rootsZ (Ck : Type u) [Field Ck] [CharZero Ck] (R : PQ) : Finset Ck :=
  ((CPolynomial.toPoly R).map (algebraMap ℚ Ck)).roots.toFinset

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- **GI5b-D4.** `Σ aᵢ(x)·αⁱ` in `L`, for `a ∈ ℚ[x][z]` at `z = α`. -/
noncomputable def GReal.vz (R : GReal inp Ck L) (a : ZX) (α : Ck) : L :=
  ∑ i ∈ Finset.range a.length, R.vx (rzGet a i) * algebraMap Ck L α ^ i

/-- **GI5b-D4.** An element with coordinates over `ℚ[x][z]` and denominator `d`, at `z = α`. -/
noncomputable def GReal.eValZ (R : GReal inp Ck L) (B : OrderBasis) (e : List ZX × PQ) (α : Ck) :
    L :=
  (∑ k ∈ Finset.range inp.C.n, R.vz (rzL e.1 k) α * R.bL B k) / R.vx e.2

/-- **GI5b-D4.** `u(α)` in `L`. -/
noncomputable def GReal.uValZ (R : GReal inp Ck L) (B : OrderBasis) (s : WSupp) (rt : RootTerm)
    (α : Ck) : L :=
  R.eValZ B (rt.u, piPow (s.fins.map (·.π)) rt.aexp) α

/-- **GI5b-D4. A root term's value** `(1/e)·Σ_{α ∈ roots R} α·u(α)′/u(α)` in `L`. -/
noncomputable def GReal.rootPart (R : GReal inp Ck L) (c : GCert) (rt : RootTerm) : L :=
  (algebraMap ℚ L rt.e)⁻¹ * ∑ α ∈ rootsZ Ck rt.R,
    algebraMap Ck L α * Differential.logDeriv (R.uValZ c.B c.s rt α)

/-- **GI5b-D4. What an answer means.** `gi5a r`: GI5a's meaning. `integral c ts rts`: every `u ≠ 0`,
every `u(α) ≠ 0` at every root, and `g = (antider c)′ + Σ a·u′/u + Σ rootPart` (F3).
`notElementary`: no elementary integral, new constants allowed. Refusals claim nothing. -/
def GResult5b.Holds (R : GReal inp Ck L) : GResult5b inp → Prop
  | .gi5a r => r.Holds R
  | .integral c ts rts =>
      (∀ t ∈ ts, R.uVal c.B c.s t.2 ≠ 0) ∧
      (∀ rt ∈ rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B c.s rt α ≠ 0) ∧
      R.gVal = (R.antider c)′ + R.logPart c ts + (rts.map (R.rootPart c)).sum
  | .notElementary _ _ _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True

/-- **GI5b-D4. The log part of an answer** (for S9): GI5a's `Σ a·u′/u` for its `integral`, GI5b's
`Σ a·u′/u + Σ rootPart` for its own; `0` for every other result. -/
noncomputable def GResult5b.logPartVal (R : GReal inp Ck L) : GResult5b inp → L
  | .gi5a (.integral c ts) => R.logPart c ts
  | .integral c ts rts => R.logPart c ts + (rts.map (R.rootPart c)).sum
  | _ => 0

/-! ## Statements (GI5b-S1–S9) -/

/-- **GI5b-S1. The evaluation bridge:** with the root term's check, at every root `α` of `R`,
`u(α) ≠ 0` and `ldZ` evaluates to `u(α)′/u(α)` (cf. GI5-S2 `GReal.ldElt_eval`). -/
theorem GReal.ldZ_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true)
    {α : Ck} (hα : α ∈ rootsZ Ck rt.R) :
    R.uValZ c.B c.s rt α ≠ 0 ∧
      R.eValZ c.B (ldZ inp.C.n c rt) α = Differential.logDeriv (R.uValZ c.B c.s rt α) := by
  sorry

/-- **GI5b-S2. The trace bridge:** the run's `ℚ`-coordinates of `(1/e)·Tr(z·u′/u)` evaluate to the
root sum. -/
theorem GReal.ldTrace_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true) :
    R.eVal c.B (ldTrace inp.C.n c rt) = R.rootPart c rt := by
  sorry

/-- **GI5b-S2b. The remainder's value** (cf. `GReal.eVal_remG`). -/
theorem GReal.eVal_remGB (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hs : checkSrcG inp c = true) (hh : checkHerm inp.C c.B c.dw c.g c.hw = true)
    (ts : List LogTerm) (rts : List RootTerm)
    (hinv : (ts.all fun t => checkInv inp.C c t.pc) = true)
    (hroot : (rts.all fun rt => checkRoot inp.C c rt) = true) :
    (∀ t ∈ ts, R.uVal c.B c.s t.pc ≠ 0) ∧
      (∀ rt ∈ rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B c.s rt α ≠ 0) ∧
      R.eVal c.B (remGB inp.C.n c ts rts) =
        R.gVal - R.logPart c (ts.map LogTerm.out) - (rts.map (R.rootPart c)).sum := by
  sorry

/-- **GI5b-S3. Soundness:** every answer holds in every realization, for every producer. -/
theorem rischGC5b_sound (prod : GInput → GCert5b) (inp : GInput) (R : GReal inp Ck L) :
    (rischGC5b prod inp).Holds R := by
  sorry

/-- **GI5b-S3b. An `integral` answer is an elementary integral** (new constants allowed). -/
theorem GResult5b.Holds.elementary (R : GReal inp Ck L) {c : GCert} {ts : List (ℚ × PCert)}
    {rts : List RootTerm} (h : (GResult5b.integral (inp := inp) c ts rts).Holds R) :
    HasElementaryIntegralAnyConstants L R.gVal := by
  sorry

/-- **GI5b-S4. Conservativity over GI5a** (proved): every GI5a result other than
`residuesIrrational` is GI5b's, unchanged. -/
theorem rischGC5b_conservative (prod : GInput → GCert5b) (inp : GInput)
    (h : ∀ A, rischGC5 (fun i => (prod i).c5) inp ≠ .refused (.residuesIrrational A)) :
    rischGC5b prod inp = .gi5a (rischGC5 (fun i => (prod i).c5) inp) := by
  have e : rischGC5 (fun i => (prod i).c5) inp = rischGC5 (fun _ => (prod inp).c5) inp := rfl
  rw [e] at h ⊢
  unfold rischGC5b
  dsimp only
  split
  · next A hA => exact absurd hA (h A)
  · rfl

/-- **GI5b-S5. Every exit exactly** (the run's order). -/
theorem rischGC5b_iff (prod : GInput → GCert5b) (inp : GInput) :
    let cb := prod inp
    let c := cb.c5.base
    let g₁ := remGB inp.C.n c cb.c5.logs cb.rts
    let c₁ := c.withRem g₁ cb.rem
    let ok := (cb.c5.logs.all fun t => checkInv inp.C c t.pc) &&
      (cb.rts.all fun rt => checkRoot inp.C c rt)
    let run := rischGC (fun _ => c₁) (toInput inp.C c.B g₁)
    (∀ r, rischGC5b prod inp = .gi5a r ↔ rischGC5 (fun _ => cb.c5) inp = r ∧
        ∀ A, r = .refused (.residuesIrrational A) → readRes inp.C c cb.c5.rw = none) ∧
    (∀ c' ts rts, rischGC5b prod inp = .integral c' ts rts ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .integral c' ∧
        ts = cb.c5.logs.map LogTerm.out ∧ rts = cb.rts) ∧
    (∀ c' ts rts, rischGC5b prod inp = .notElementary c' ts rts ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .notElementary c' ∧
        ts = cb.c5.logs.map LogTerm.out ∧ rts = cb.rts) ∧
    (∀ r, rischGC5b prod inp = .refused (.remainder r) ↔
        (∃ A v, rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
          readRes inp.C c cb.c5.rw = some v) ∧ ok = true ∧ run = .refused r ∧
        remZero inp.C c₁ cb.rw2 = true) ∧
    (∀ A v, rischGC5b prod inp = .refused (.logPartUnproved A v) ↔
        rischGC5 (fun _ => cb.c5) inp = .refused (.residuesIrrational A) ∧
        readRes inp.C c cb.c5.rw = some v ∧
        (ok = false ∨ ∃ r, run = .refused r ∧ remZero inp.C c₁ cb.rw2 = false)) := by
  sorry

/-- **GI5b-S6. The cited residues** of `logPartUnproved A v`: `v` is the run's reading, `A` a listed
place where it is irrational, and in every realization `v` gives `g`'s residues at every place
through every listed witness, none over an unlisted fibre (cf. GI5-S6, GI5-S7 (ii′), (ii″e)). -/
theorem rischGC5b_unproved (prod : GInput → GCert5b) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (A : Bool × ℕ × ℕ) (v : RVals PQ)
    (h : rischGC5b prod inp = .refused (.logPartUnproved A v)) (R : GReal inp Ck L) :
    let c := (prod inp).c5.base
    let s := c.s
    readRes inp.C c (prod inp).c5.rw = some v ∧ A ∈ s.idx ∧
      isRat (s.placeAt A).μ (v.at A) = false ∧
      (∀ A' ∈ s.idx, ∀ (θ : Ck)
        (hθ : (CPolynomial.toPoly (s.placeAt A').μ).eval₂ (algebraMap ℚ Ck) θ = 0)
        (p : DPlace Ck L), R.ThroughAt s A' θ hθ p →
          p.res R.gVal = (CPolynomial.toPoly (v.at A')).eval₂ (algebraMap ℚ Ck) θ) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res R.gVal = 0) ∧
      R.ListedEmb s := by
  sorry

/-- **GI5b-S7. A `remainder r` refusal has a complete log part** (Q2(c)): every `u ≠ 0` and
`u(α) ≠ 0`; the remainder is `g` minus the log part; it has no residue at any place through a
listed witness, nor over an unlisted fibre (cf. GI5-S7b). -/
theorem rischGC5b_remainder (prod : GInput → GCert5b) (inp : GInput)
    [Fact (Irreducible inp.C.toPolyK)] (r : GRefuse)
    (h : rischGC5b prod inp = .refused (.remainder r)) (R : GReal inp Ck L) :
    let cb := prod inp
    let c := cb.c5.base
    let s := c.s
    let g₁ := remGB inp.C.n c cb.c5.logs cb.rts
    (∀ t ∈ cb.c5.logs, R.uVal c.B s t.pc ≠ 0) ∧
      (∀ rt ∈ cb.rts, ∀ α ∈ rootsZ Ck rt.R, R.uValZ c.B s rt α ≠ 0) ∧
      R.eVal c.B g₁ = R.gVal - R.logPart c (cb.c5.logs.map LogTerm.out) -
        (cb.rts.map (R.rootPart c)).sum ∧
      (∀ A ∈ s.idx, ∀ p : DPlace Ck L, R.Through s A p → p.res (R.eVal c.B g₁) = 0) ∧
      (∀ p : DPlace Ck L, NN (p.φ R.x) → (∀ fw ∈ s.fins, (p.φ (R.vx fw.π)).order = 0) →
        p.res (R.eVal c.B g₁) = 0) ∧
      R.ListedEmb s := by
  sorry

/-- **GI5b-S8. Consistency:** two producers never give `integral` and `notElementary` (GI5a's or
GI5b's) on one input. -/
theorem rischGC5b_consistent (p₁ p₂ : GInput → GCert5b) (inp : GInput)
    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsNotElementary) : False := by
  sorry

/-- An `integral` answer that holds has log part `g − (antider c)′` for some `c` (for S9). -/
theorem GResult5b.logPartVal_of_holds (R : GReal inp Ck L) {r : GResult5b inp} (hi : r.IsIntegral)
    (hr : r.Holds R) : ∃ c : GCert, r.logPartVal R = R.gVal - (R.antider c)′ := by
  match r, hi, hr with
  | .gi5a (.integral c ts), _, hr =>
    exact ⟨c, by rw [GResult5b.logPartVal, hr.2]; ring⟩
  | .integral c ts rts, _, hr =>
    exact ⟨c, by rw [GResult5b.logPartVal, hr.2.2]; ring⟩

/-- **GI5b-S9. Residue-level canonicity** (Q3): the log parts of two `integral` answers (GI5a's or
GI5b's, from any two producers) have the same residue at every place of every realization. -/
theorem rischGC5b_logPart_residues (p₁ p₂ : GInput → GCert5b) (inp : GInput)
    (h₁ : (rischGC5b p₁ inp).IsIntegral) (h₂ : (rischGC5b p₂ inp).IsIntegral)
    (R : GReal inp Ck L) (p : DPlace Ck L) :
    p.res ((rischGC5b p₁ inp).logPartVal R) = p.res ((rischGC5b p₂ inp).logPartVal R) := by
  obtain ⟨c₁, e₁⟩ := GResult5b.logPartVal_of_holds R h₁ (rischGC5b_sound p₁ inp R)
  obtain ⟨c₂, e₂⟩ := GResult5b.logPartVal_of_holds R h₂ (rischGC5b_sound p₂ inp R)
  rw [e₁, e₂, p.res_sub, p.res_sub, p.res_deriv, p.res_deriv]

/-! ## Sanity lemmas (proved) -/

/-- `deg R = 0` reduces everything to `[]` (the zero ring); harmless (`deg0_harmless`). -/
theorem rzRed_deg0 (R : PQ) (a : ZX) (h : R.natDegree = 0) : rzRed R a = [] := by
  simp [rzRed, h]

/-- A `deg R = 0` root term has no roots. -/
theorem rootsZ_deg0 (R : PQ) (h : R.natDegree = 0) : rootsZ Ck R = ∅ := by
  have h' : (CPolynomial.toPoly R).natDegree = 0 := by rw [← CPolynomial.natDegree_toPoly]; exact h
  unfold rootsZ
  rw [Polynomial.eq_C_of_natDegree_eq_zero h', Polynomial.map_C, Polynomial.roots_C]
  rfl

/-- **`deg R = 0`: both sides vanish** (the run's trace coordinates and the meaning), so
`checkRoot`'s `1 ≤ deg R` is needed by no statement: it rejects a degenerate witness (M2; adopted
from the review's `rev_deg0_harmless`). -/
theorem deg0_harmless (R : GReal inp Ck L) (n : ℕ) (c : GCert) (rt : RootTerm)
    (h : rt.R.natDegree = 0) :
    (∀ q ∈ (ldTrace n c rt).c, q = 0) ∧ R.rootPart c rt = 0 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [ldTrace, trZ, h, List.range_zero, List.map_nil, List.sum_nil, mul_zero,
      List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    rfl
  · rw [GReal.rootPart, rootsZ_deg0 _ h, Finset.sum_empty, mul_zero]

/-- **`e = 0`: both sides vanish** (`1/0 = 0` in `ℚ`, `0⁻¹ = 0` in `L`), so `checkRoot`'s `e ≠ 0` is
needed by no statement: it rejects a degenerate witness (M3; adopted from the review's
`rev_e0_harmless`). -/
theorem e0_harmless (R : GReal inp Ck L) (n : ℕ) (c : GCert) (rt : RootTerm) (h : rt.e = 0) :
    (∀ q ∈ (ldTrace n c rt).c, q = 0) ∧ R.rootPart c rt = 0 := by
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [ldTrace, h, div_zero, List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    simp [pC]
  · rw [GReal.rootPart, h, map_zero, inv_zero, zero_mul]

/-- The canonical form has exactly `deg R` coefficients. -/
theorem rzRed_length (R : PQ) (a : ZX) : (rzRed R a).length = R.natDegree := by
  unfold rzRed
  dsimp only
  split <;> simp_all

end Risch.GCInt
```

## Appendix B: the tests (`~/scratch/adr43/Tests.lean`, verbatim)

```lean
/-!
# ADR 0043 draft (GI5b), Appendix B: tests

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
```
