# ADR 0032 amendment B: an Eisenstein witness for the base place

**Status:** **accepted** (signed off by the lead, 2026-11-21, on draft v2). The review:
`notes/reviews/2026-11-21-adr32B.md` (REPORT.md verbatim, the provenance check, the resolutions).
Draft v2 changes no statement or definition: it adds the review's forgeries to Appendix B and X1 to
the spec (M-1, L-1), and wording (L-2, nits); §Changes in v2. Nothing here is on `main` as Lean yet.

**The lead's decision** (2026-11-21), verbatim:

> ADR 0032 amendment B review: copy ~/scratch/review-adr32B/REPORT.md verbatim into notes/reviews/
> with the provenance check. Signed off, with M-1: add Crm/RFm ((Y + x)² − 2(x + 1)²) to Appendix B
> and X1 to the spec. Fold in: L-1 the reviewer's forgery table (a/RevTail.lean: one per checkEis
> conjunct, all on curves reducible over ℚ̄(x)), plus the default-witness guard; adopt
> a/RevS14.lean's proofs (AB-S1, AB-S2, AB-S4, rev_default_fails) at the build; L-2 re-measure the
> 36 new and the 690 conservativity entries through the amended library at the build, and state that
> the draft's measurement used copies; note the two duplicate-integrand pairs (34 distinct). The
> nits. Record the sign-off, merge it (docs-only, under the lock), and build, stopping for
> trust-base sign-off before the gate. Then G5 over a number field, or the ADR 0020 route S
> comparison.

v1 (`c9de1ac6`) header, kept:
- Branch `adr32-amendB` (`~/scratch/wt-adr32b`, off `origin/main` `16426624`). Documentation only on
  the branch: this file and its mutation spec `notes/decisions/0032B-mutants.json`.
- Lean draft `~/scratch/adr32b/Draft.lean` (Appendix A, verbatim): `import Risch`. The definitions
  are complete. AB-S3 and AB-S5 are proved; AB-S1, AB-S2 and AB-S4 are `sorry` here, and proved by
  the review (`~/scratch/review-adr32B/a/RevS14.lean`, axiom-clean), adopted at the build.
- Tests `~/scratch/adr32b/Tests.lean` (Appendix B, verbatim).
- Scoping: `~/scratch/spike-baseplace/REPORT.md` (2026-11-21), with the prototype `proto/PROTO.md`
  and the measurement `amendB/AMENDB.md`.

## The lead's brief (2026-11-21), verbatim

> Change of plan: draft ADR 0032 amendment B now, as originally briefed (the Eisenstein witness as a
> disjunct of the rational-place conjunct; the chain to GI-S9 stated explicitly; no statement text
> changes; the forgeries as controls). Frame its value honestly: (1) independent cross-validation:
> the general route agreeing with Hyp/Super on all 152 entries, recorded as a corpus cross-check (any
> disagreement would be a finding about one route or the other); (2) generality: the route no longer
> needs a rational place on any curve; (3) consolidation toward S3. Reach: 0 new on today's corpus,
> 152 cross-validated, and the 70 that become reachable with the GI5b producer. Full checklist
> (--strict-listings); stop for my review brief. Then G5 over a number field.

The original brief (2026-11-21), also verbatim:

> Agreed: draft ADR 0032 amendment B (an Eisenstein witness as a disjunct of checkCurveG's
> rational-place conjunct: checkEis, the GCert.eis field with a default, GI-S1's proof gaining a
> branch; no statement text changes; ADR 0029 untouched), with the prototype's entries as tests and
> the forgeries as controls. State explicitly how GI-S1 via Eisenstein carries the chain to GI-S9
> (non-vacuity of notElementary) and the consistency statements. Measure reach through Lean,
> including how many of the 152 are already answered on main. Full checklist (--strict-listings);
> stop for my review brief.

## Facts from the lead (2026-11-21), verbatim

> Facts for ADR 0032 amendment B: the GI5b producer (merging now, corpus/GI5B_RESULTS.md) finds 36
> entries on 10 curves with no rational place (e.g. w⁴ = 3x² − 1) that it can answer once the
> rational-place requirement is relaxed. Include them in amendment B's reach measurement through
> Lean: they are genuinely new answers.

## Summary

- **What changes.** ADR 0032's curve check `checkCurveG` (GI-D2) requires a listed place of residue
  degree 1 (`GCert.A`). The amendment widens that one conjunct to **"residue degree 1, or an
  Eisenstein witness"**:
  - `GCert` gains `eis : EisW := default`;
  - `checkEis` checks a squarefree `π` with `a₀ = π·U`, `gcd(π, U) = 1`, and `π | aᵢ` for
    `1 ≤ i < n`, on `f = Yⁿ + Σ aᵢ(x) Yⁱ`.

  A certificate without a witness (`eis = default`, `π = 0`) is checked exactly as today. **ADR 0029
  is untouched**, and no statement text changes.
- **Why it is sound: the chain to non-vacuity.**
  - The rational place serves one chain only: D-S10 (the constant field is `ℚ`), then **GI-S1**
    (`checkCurveG_absIrr`: `f` irreducible over `ℚ̄(x)`), then **GI-S9** (`exists_gReal`: a
    realization exists, so a `notElementary` answer is not vacuously true), then the consistency
    statements GI-S8, GI5-S8, GI5b-S8.
  - `exists_gReal` uses `checkCurveG` **only** through `checkCurveG_absIrr` (`Risch/GCInt/GIS9.lean`,
    line 41). The consistency statements use `checkCurveG` only to call `exists_gReal`
    (`rischGC_consistent`, GIS7.lean line 173; GI5a's and GI5b's alike).
  - So it is enough that GI-S1 holds on the new branch. **AB-S1 gives it directly:** Eisenstein at a
    root `α` of `π` over `Ck[x]` (`π(α) = 0`, `π | aᵢ`; `a₀ = π·U ∉ (x − α)²` because `π` is
    squarefree and `U(α) ≠ 0`), then Gauss to `Ck(x)`.
  - With GI-S1, GI-S9 and the consistency statements follow by their existing proofs, unchanged.
- **Value, framed as the lead set it:**
  1. **Independent cross-validation.** On the 223 entries refused today for "no degree-1 place", the
     general route answers 152 (151 `notElementary`, 1 `integral`). All 152 are answered on `main`,
     by Hyp (ADR 0011) or Sup (ADR 0019), and **the two routes agree on every one**
     (Hyp 110: 109 `notElementary` and 1 `integral`; Sup 42: all `notElementary`; 0 disagreements). This is recorded as a corpus cross-check: any disagreement would be a
     finding about one route or the other.
  2. **Generality.** The general route no longer needs a rational place on any curve that has a
     totally ramified fibre (Eisenstein). That covers every curve in the measured corpus.
  3. **Consolidation toward S3.** The general-curve runs can carry the hyperelliptic and
     superelliptic entries that the special routes answer today.
- **Reach, measured through Lean:**
  - **36 new `integral` answers** (all Rubi-elementary, 0 disagreements): the 36 entries the GI5b root-term producer (another session,
    `corpus/GI5B_RESULTS.md`) can answer on 10 curves with no rational place (e.g. `w⁴ = 3x² − 1`),
    measured through the full chain with the amended check (GI5b's wrapper, then GI5a's, then ADR
    0032's run). **In the draft the chain is a copy** (`rischGC5B`/`rischGC5bB`, the library's
    bodies verbatim with the amended run; shown equal to the originals on 47 entries), since the
    library cannot be amended in a draft; the build re-measures the 36 through the amended library
    (L-2). Two pairs among the 36 are duplicate integrands in Rubi's suite (1.1.2.4:1674/1696,
    1706/1729): **36 entries, 34 distinct integrands**;
  - **0 new** among the route's own residue-free answers (the 152 below);
  - **152 cross-validated**;
  - **the 70 reachable with the GI5b producer** (the unanswered residue entries on curves with no
    rational place; 38 Rubi-elementary, 32 Rubi-special): the 36 above **are 36 of these 70** (34
    superelliptic, 2 hyperelliptic; all Rubi-elementary), so they are not counted twice. The other
    34 stay refused: 2 Rubi-elementary whose log parts the producer does not find, and the 32
    Rubi-special, which also need a `notElementary` consumer (G5 over a number field).
- **Conservativity (rule 14):** AB-S3, proved: every certificate accepted today is accepted with any
  witness. Measured: on the 690 rational-place entries, the amended run with the producer's witness, with the default witness, and today's run give the same answer on every one (324 `notElementary`, 91 `integral`, 275 residue refusals; 0 mismatches). On 47 GI5b entries the amended chain equals today's, with and without a witness.
- **Evidence:**
  - the draft compiles;
  - draft plus tests: **59 `#guard`s pass** (v2: 49 plus the review's 10; 29.7 s, 4.55 GB);
  - AB-S1, AB-S2, AB-S4 and `rev_default_fails` proved by the review, axiom-clean;
  - mutation (`--strict-listings`): §8;
  - failure sites: §7.
- **Estimate:** **≈ 395–720 calibrated Lean lines** (raw 600–1,090), tests included, plus ≈ 50–150
  Python for the producer to emit the witness.

## Context and sources

- **ADR 0032** (GI-D2 `checkCurveG`, `GCert`; GI-S1 `checkCurveG_absIrr` with its route through ADR
  0029's D-S10/D-S11 (`constField_eq_rat`, `irreducible_map_FF`, `checkCurveG_rational`); GI-S9
  `exists_gReal`; GI-S8 `rischGC_consistent`; amendment A1's `GReal.deg`).
- **ADR 0035 / ADR 0043** (GI5-S8, GI5b-S8: consistency through `exists_gReal`).
- **ADR 0045** (GC-S5 `irreducible_of_checkDegGC` and its lemma `irreducible_pow_sub_of_simple_root`,
  `Risch/GCRoute/Eisen.lean`): AB-S1 generalizes it from `Yⁿ − T` to `Yⁿ + Σ aᵢ Yⁱ`. Mathlib's
  `Polynomial.IsEisensteinAt.irreducible` and
  `Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`, both `#check`ed for GC-S5.
- **ADR 0029** is not changed: D-S10/D-S11 remain the rational branch's route.
- **The spike** `~/scratch/spike-baseplace/REPORT.md` (§1, the uses; §2, the alternatives; §7, the
  addendum and the lead's deferral, now reversed).

## Decisions proposed

1. **A disjunct, not a replacement.** The rational place stays (it covers curves without a totally
   ramified fibre); the witness is the second way through.
2. **The witness is general** (`Yⁿ + Σ aᵢ Yⁱ`, the quotients `qᵢ` for the middle coefficients), not
   only superelliptic.
3. **The A index stays checked** on both branches (an index into the listed places). The producer
   puts it at a listed place of minimal residue degree when no rational place exists. On the
   Eisenstein branch the index carries no meaning (nothing reads the place it names); it is checked
   only so that one certificate shape serves both branches, and the guards pin the check (M11).
4. **The default witness fails** (`π = 0`, degree 0), so every existing certificate and producer is
   unchanged until it emits a witness.

## Definitions for sign-off (Appendix A)

| # | names | what | kind |
|---|---|---|---|
| AB-D1 | `EisW`, `checkEis` | the Eisenstein witness and its check | checker |
| AB-D2 | `GCert.eis` (draft: `GCertB`), `checkCurveG`'s amended conjunct (draft: `checkCurveGB`) | the field (default `default`) and the widened conjunct | checker (a signed-off definition changes: GI-D2) |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | at the build | status |
|---|---|---|---|---|
| AB-S1 | `irreducible_of_checkEis` | with `checkEis`, `f` irreducible over `Ck(x)`, every algebraically closed `Ck` of characteristic `0` | new lemma | `sorry` (proved by the review) |
| AB-S2 | `checkCurveGB_absIrr` | GI-S1's text with the amended check | **GI-S1 itself** (text unchanged; the proof gains a branch) | `sorry` (proved by the review) |
| AB-S3 | `checkCurveGB_of_checkCurveG` | conservativity: every certificate accepted today is accepted, any witness | new lemma | **proved** |
| AB-S4 | `exists_gRealB` | GI-S9's text with the amended check | **GI-S9 itself** (text and proof unchanged: it uses GI-S1) | `sorry` (proved by the review: `exists_gReal`'s proof, 2 lines changed) |
| AB-S5 | `checkCurveGB_spec` | the other conjuncts are unchanged; one of the two certificates holds | new lemma | **proved** |

**Proof sketches:**
- **AB-S1.** As GC-S5:
  - `π` has a root `α ∈ Ck` (degree ≥ 1);
  - `π′(α) ≠ 0` from `s·π + t·π′ = 1`, and `U(α) ≠ 0` from `u·π + v·U = 1`;
  - so `a₀ = π·U` has a simple root at `α`, and `aᵢ(α) = 0` by `aᵢ = π·qᵢ`;
  - `f`, monic in `Y`, is Eisenstein at `(x − α)` over `Ck[x]`, hence irreducible there and, being
    primitive, over `Ck(x)`.
- **AB-S2.** On the degree-1 branch, GI-S1's existing proof. On the Eisenstein branch, AB-S1 at
  `Ck = ℚ̄`.
- **AB-S4.** `exists_gReal`'s proof verbatim, with GI-S1 (AB-S2) in place of `checkCurveG_absIrr`.

## Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| AB-S1 | `checkEis` | each forgery of §2 fails `checkEis`; without the squarefree pair, `π = (x² − 1)²` on 1598's curve is not Eisenstein; without `deg π ≥ 1`, `π = 1` passes both pairs trivially |
| AB-S2/AB-S4 | `checkCurveGB` | the 223 certificates with `eis := default` fail (`notCurve`, guarded): without a witness the residue-degree conjunct still rules |
| AB-S3 | `checkCurveG` | (none needed: an "or") |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | kind |
|---|---|
| `inp` (the curve, the integrand) | problem |
| `GCert`'s fields | witnesses (unchanged) |
| `GCert.eis : EisW` (`π`, `U`, `qs`, `s`, `t`, `u`, `v`) | **witnesses**, checked by `checkEis` against the curve's own coefficients `C.low` |

Nothing the check reads is supplied except witnesses. `aᵢ` is `C.low[i]`, the curve's.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p`, zero derivation | excluded (`ℚ` data; `CharZero Ck`) | (hypothesis) |
| no witness (`eis = default`, `π = 0`) | `checkEis` false; today's check unchanged | **guarded**: the 3 no-rational-place certificates refused (`notCurve`) with the default, by both runs |
| `π = 1` (degree 0) with trivially valid pairs | refused (`deg π ≥ 1`) | **guarded** (its other conjuncts shown true) |
| `U` with a valid coprime pair but `a₀ ≠ π·U` | refused | **guarded** (v1's mutation run, M2) |
| `π` not dividing a middle coefficient | refused | **guarded** on a built curve `Y³ + (x+1)Y + x` beside the honest `Y³ + xY + x` |
| `π` not squarefree (coprime pair valid) | refused | **guarded** on `w² = x²(x+1)` |
| `gcd(π, U) ≠ 1` (squarefree pair valid) | refused | **guarded** on `w² = x²(x+1)` |
| `qs` short | refused | **guarded** |
| `A` out of range, honest witness | refused (`notCurve`) | **guarded**, finite and at infinity (M11) |
| an invalid curve (`low` too long) | `checkEis` false (a definitional choice; the run's `checkIrr` asks the same) | **guarded** (M7) |
| **v2 (L-1, the review's table): curves irreducible over `ℚ(x)` (`checkIrr` passes, guarded) but reducible over `ℚ̄(x)`**, where each refused conjunct is all that stands between a certificate and a false GI-S1 | | |
| `Y² − 2x²`, `π = x`, `U := 1` | refused: only `a₀ = π·U` fails | **guarded** (conjunct vector `[T,T,F,T,T,T]`) |
| `Y² − 2x²`, `π = x`, `U = −2x` | refused: only the coprime pair fails | **guarded** (`[T,T,T,T,T,F]`) |
| `Y² − 2x²`, `π = x²`, `U = −2` | refused: only the squarefree pair fails | **guarded** (`[T,T,T,T,F,T]`) |
| `Y² − 2x²`, `π = 1`, `U = a₀` | refused: only `deg π ≥ 1` fails | **guarded** (`[F,T,T,T,T,T]`) |
| `(Y + x)² − 2(x + 1)²`, `π = x² + 4x + 2`, `U = −1` | refused: only `π ∣ a₁` (the top middle coefficient) fails | **guarded** (`[T,T,T,F,T,T]`; M-1, catches X1) |
| the default witness on any curve | `π = 0`, degree 0: refused | **guarded** (`(default : EisW).pi.natDegree == 0`); `rev_default_fails` proved at the build |
| a rational-place curve with a forged witness | accepted by the rational place (the "or") | **guarded** (3077: `integral` with the default, honest and forged witness) |

Only `checkEis` is guarded for the four built-curve forgeries, not the full run: no certificate
exists for those curves (no corpus curve has a repeated factor in `T` to build them on). On the
corpus curves the run's refusal is guarded (`notCurve`).

### 3. Honest-input controls

The honest witnesses pass `checkEis`, and the runs answer:
- 1190 and 1182 `notElementary`, 1236 `integral`, by the amended run;
- 3077 `integral` with every witness;
- the 36 GI5b entries `integral` through the amended chain (the measurement).

### 4. No unstated signatures

AB-S1–AB-S5 are stated in Appendix A.

### 5. Path coverage

| branch of the amended conjunct | test |
|---|---|
| degree 1 true (witness ignored) | 3077 with the default, honest and forged witness |
| degree 1 false, `checkEis` true | 1190, 1182, 1236 |
| degree 1 false, `checkEis` false | the same three with the default witness and with each forgery (`notCurve`) |

**End-to-end:** 1.1.2.2:1190 (on a curve with no rational place) flows through the amended check,
the source check, Hermite and the linear system to `notElementary`, matching Hyp's answer on `main`
(guarded).

### 6. Stand-ins

No certificate is hand-supplied: every one is a witness checked by the run. **One stand-in for the
measurement (v2, L-2):** the 36 GI5b entries went through copies of the GI5a/GI5b runs
(`amendB/gi5b/ChainB.lean`: `rischGC5`'s and `rischGC5b`'s bodies verbatim with the amended
`rischGC`), shown equal to the originals on 47 entries, because the library cannot be amended in a
draft. **At the build** the 36 and the 690 conservativity entries are re-measured through the
amended library itself, and recorded as such; T4 stops on any change.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a curve reducible over `ℚ̄(x)` accepted (a vacuous `notElementary`: no realization) | `checkEis`, `irreducible_of_checkEis`, `checkCurveGB_absIrr`, `exists_gRealB` |
| a forged witness accepted (π not dividing a coefficient, not squarefree, not coprime, degree 0) | `checkEis`, `irreducible_of_checkEis` |
| a certificate accepted today refused (rule 14) | `checkCurveGB_of_checkCurveG` |
| another conjunct of the curve check weakened | `checkCurveGB_spec` |
| the consistency statements losing their realization | `exists_gRealB`, `checkCurveGB_absIrr` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr32b/mutants.json` (= `notes/decisions/0032B-mutants.json`): 11 mutants on AB-D1
and AB-D2, with the proved helpers AB-S3 and AB-S5 `sorry`'d. Command:
`python3 scripts/mutate_common.py ~/scratch/adr32b/mutants.json --root ~/scratch/wt-adr32b --strict-listings`.

**Run 1** (42 guards): exit 1, 3 survivors, each fixed in the tests:
- **M2** (`a₀ = π·U` dropped; soundness-relevant): the "`U` off" forgery also broke the coprime
  pair. Fixed with `U := 1` and a valid pair.
- **M7** (`C.Valid` dropped): a definitional choice; pinned with an invalid-curve guard.
- **M11** (the `A` index check dropped): fixed with out-of-range `A` guards.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (26.3 s)
M1 checkEis drops deg pi >= 1: 1 #guard failures, 0 other errors -> caught
M2 checkEis drops a0 = pi*U: 0 #guard failures, 0 other errors -> SURVIVES
M3 checkEis drops the middle coefficients: 2 #guard failures, 0 other errors -> caught
M4 checkEis drops the squarefree pair: 2 #guard failures, 0 other errors -> caught
M5 checkEis drops the coprime pair: 2 #guard failures, 0 other errors -> caught
M6 checkEis skips a1 too: 2 #guard failures, 0 other errors -> caught
M7 checkEis drops C.Valid: 0 #guard failures, 0 other errors -> SURVIVES
M8 checkCurveGB: the widened conjunct always true: 7 #guard failures, 0 other errors -> caught
M9 checkCurveGB: degree 1 only (the witness ignored): 7 #guard failures, 0 other errors -> caught
M10 checkCurveGB: the witness only (degree 1 dropped): 2 #guard failures, 0 other errors -> caught
M11 checkCurveGB drops the A index check: 0 #guard failures, 0 other errors -> SURVIVES
summary: 8 caught, 0 equivalent, 0 required by a statement, 3 unexplained survivors ['M2', 'M7', 'M11'], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 1
```

**Run 2** (49 guards), verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (28.6 s)
M1 checkEis drops deg pi >= 1: 1 #guard failures, 0 other errors -> caught
M2 checkEis drops a0 = pi*U: 2 #guard failures, 0 other errors -> caught
M3 checkEis drops the middle coefficients: 2 #guard failures, 0 other errors -> caught
M4 checkEis drops the squarefree pair: 2 #guard failures, 0 other errors -> caught
M5 checkEis drops the coprime pair: 2 #guard failures, 0 other errors -> caught
M6 checkEis skips a1 too: 2 #guard failures, 0 other errors -> caught
M7 checkEis drops C.Valid: 1 #guard failures, 0 other errors -> caught
M8 checkCurveGB: the widened conjunct always true: 8 #guard failures, 0 other errors -> caught
M9 checkCurveGB: degree 1 only (the witness ignored): 7 #guard failures, 0 other errors -> caught
M10 checkCurveGB: the witness only (degree 1 dropped): 2 #guard failures, 0 other errors -> caught
M11 checkCurveGB drops the A index check: 2 #guard failures, 0 other errors -> caught
summary: 11 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

**Run 3 (v2: 59 guards, the review's `RevTail.lean` appended; X1 added to the spec)**, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (29.8 s)
M1 checkEis drops deg pi >= 1: 2 #guard failures, 0 other errors -> caught
M2 checkEis drops a0 = pi*U: 3 #guard failures, 0 other errors -> caught
M3 checkEis drops the middle coefficients: 3 #guard failures, 0 other errors -> caught
M4 checkEis drops the squarefree pair: 3 #guard failures, 0 other errors -> caught
M5 checkEis drops the coprime pair: 3 #guard failures, 0 other errors -> caught
M6 checkEis skips a1 too: 3 #guard failures, 0 other errors -> caught
M7 checkEis drops C.Valid: 1 #guard failures, 0 other errors -> caught
M8 checkCurveGB: the widened conjunct always true: 8 #guard failures, 0 other errors -> caught
M9 checkCurveGB: degree 1 only (the witness ignored): 7 #guard failures, 0 other errors -> caught
M10 checkCurveGB: the witness only (degree 1 dropped): 2 #guard failures, 0 other errors -> caught
M11 checkCurveGB drops the A index check: 2 #guard failures, 0 other errors -> caught
X1 checkEis skips the top middle coefficient a_{n-1}: 1 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

### 9. Corpus reach (through Lean; `~/scratch/spike-baseplace/amendB/AMENDB.md`)

| set | entries | amended run | on `main` |
|---|---|---|---|
| R1's 223 with no rational place | 223 | 151 `notElementary`, 1 `integral` (0 disagreements with Rubi); 71 residue refusals | the 152: all answered (Hyp 110: 109 `notElementary` and 1 `integral`; Sup 42: all `notElementary`), **all agreeing**; the 71: 70 unanswered |
| GI5b's 36 on 10 curves with no rational place (the lead's facts) | 36 | **36 `integral`** (0 disagreements; through copies of the GI5a/GI5b runs, re-measured through the library at the build; 34 distinct integrands) | **none answered: 36 new** |
| R1's 690 with a rational place | 690 | identical to today's run, with and without a witness | unchanged |

**Reach:**
- **36 new** (GI5b's, through the full chain): 36 of the 70 unanswered residue refusals;
- **152 cross-validated** against Hyp and Sup;
- the other 34 of the 70 stay refused: 2 Rubi-elementary, and 32 Rubi-special that also need a
  `notElementary` consumer.

### 10. Non-vacuity

AB-S4 (GI-S9 for the amended check) is the point of the amendment: GI-S1 via Eisenstein (AB-S1,
AB-S2) carries the existing proof of GI-S9 unchanged.

### 11. Routing conservativity

AB-S3 (proved) and the measured 690 entries: no verdict changes. The router (ADR 0045) is
unchanged: its `routeExpr6` simply stops refusing on these curves.

### 12. Negative controls are non-vacuous

Every forgery is beside an honest twin that passes. One vacuous Hermite forgery in the prototype
(`h + 1`, whose `h′` is unchanged) was caught and replaced. The `U := 1` forgery is adversarial
(rule 9b): every conjunct but `a₀ = π·U` holds (guarded). v1's forgeries were all on curves
irreducible over `ℚ̄(x)`, so a forged witness there does not make GI-S1 false; v2 adds the review's
table (L-1), where each forgery is on a curve reducible over `ℚ̄(x)` and fails exactly one conjunct.
With AB-S1 proved from exactly `checkEis`'s conjuncts, each conjunct is shown necessary on such
curves.

### 13. `ImplSound` and `ImplDecides`

Unchanged (a curve check, not an answer).

### 14. Statement check in CI

At the build:
- `Test/Adr32Statements.lean` keeps GI-S1 and GI-S9 verbatim (their texts do not change), and passes
  as is;
- AB-S1, AB-S3 and AB-S5 join it as new statements, with negative controls in
  `scripts/test_adr32_statements.py`;
- a lemma-map row.

These are trust base, proposed with the build.

## Estimate (the refined calibration)

| piece | kind | raw | calibrated |
|---|---|---|---|
| `EisW`, `checkEis`, `GCert.eis`, the disjunct (AB-D1, AB-D2) | new 0.85 | 60–120 | 50–100 |
| AB-S1: GC-S5's lemma generalized to `Yⁿ + Σ aᵢ Yⁱ`, moved to a shared module | port 0.45 | 150–250 | 70–115 |
| AB-S2: GI-S1's new branch | port 0.45 | 80–150 | 35–70 |
| tests: Appendix B, build controls | new 0.85 | 250–450 | 210–380 |
| statement check (AB-S1, AB-S3, AB-S5 new; GI-S1/GI-S9 unchanged), lemma map | port 0.45 | 60–120 | 30–55 |
| | **total** | **600–1,090** | **≈ 395–720** |

Python, not counted: the producer emits `EisW` and drops the no-rational-place refusal, ≈ 50–150.

The estimate is generous (the review's nit): the review's machine-checked AB-S1 is about 90 lines,
AB-S2's branch about 15, and AB-S4 needs no new proof text. The build adopts those proofs.

## Stop triggers (the build)

- **T1:** any signed-off statement's text needs a change.
- **T2:** GI-S1's or GI-S9's existing proof does not go through on the new branch with AB-S1 (another
  use of the rational place surfaces).
- **T3:** AB-S1 needs more than Eisenstein and Gauss.
- **T4:** a certificate accepted today is refused (conservativity), or any measured answer changes.
- **T5:** the total exceeds 1.5 × 720 ≈ 1,080.
- **T6:** a test file exceeds the 6,144 MB cap, or a solo time needing a BUDGET entry (the lead's
  4× rule) appears.

## The build (v2)

On branch `adr32b-build`, off `main` with this ADR:
1. AB-D1 in the library; `GCert.eis : EisW := default`; `checkCurveG`'s conjunct widened (AB-D2).
2. The review's proofs (`a/RevS14.lean`): AB-S1 (`irreducible_of_checkEis`), AB-S2 as GI-S1's new
   branch, AB-S4 as GI-S9 (proof unchanged), `rev_default_fails` (as `checkEis_default`); AB-S3,
   AB-S5 from the draft. The projection lemmas `checkCurveG_*` re-indexed where needed.
3. Appendix B's guards as a `Test/` file (the producers' data, the forgeries, the review's table).
4. Stage P: the producer (`scripts/gc/prodP.py`) emits the witness when no rational place exists.
5. Re-measure through the amended library (L-2): the 36 GI5b entries and the 690 conservativity
   entries, then the route's 223.
6. The statement check (§14) and lemma map: trust base, stop for the lead's sign-off before the gate.

## Changes in v2

| finding | resolution |
|---|---|
| **M-1** X1 (the top middle coefficient unchecked) survived | `Crm`/`RFm` in Appendix B; X1 in the spec, caught (§8, run 3) |
| **L-1** forgeries only on absolutely irreducible curves | the review's `a/RevTail.lean` appended verbatim to Appendix B (5 forgeries, one per refusable conjunct, on curves reducible over `ℚ̄(x)`, and the default-witness guard); §2's table, §12 |
| **L-2** the 36 measured through copies | stated in the Summary and §6; re-measured through the amended library at the build (§The build, step 5); 36 entries, 34 distinct integrands |
| nit: `A` on the Eisenstein branch | one sentence, decision 3 |
| nit: Hyp 109 + 1 vs 110 | written one way in both places |
| nit: lead with 36 | the Summary's reach bullet leads with the 36 |
| nit: the estimate is generous | noted under §Estimate |
| review proofs | AB-S1, AB-S2, AB-S4, `rev_default_fails` adopted at the build |

No statement, definition or stop trigger changed.

## Open questions

None.

## Build record (2026-11-21, branch `adr32b-build`)

**Library** (commits one per item):
- AB-D1 (`EisW`, `checkEis`) in `Risch/GCInt/Defs.lean`, Appendix A's text;
- AB-S1 (`irreducible_of_checkEis`) and `checkEis_default` in the new `Risch/GCInt/Eis.lean`, the
  review's proofs;
- AB-D2 (`GCert.eis := default`; the conjunct widened) with GI-S1's new branch
  (`checkCurveG_absIrr`, text unchanged; `checkCurveG_rational` now takes the degree-1 branch as a
  hypothesis). **The full `lake build` is green with no other change:** GI-S9 (`exists_gReal`,
  AB-S4) and the consistency statements compile with their proofs untouched;
- AB-S3 as `checkCurveG_eis_irrel` (a certificate accepted with `eis := default` is accepted with
  any witness) and AB-S5 as `checkCurveG_spec`, in `Eis.lean`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No stop trigger fired.

**Tests:** `Test/Adr32BChecks.lean` (Appendix B v2 against the library: `GCertB` → `GCert`,
`checkCurveGB` → `checkCurveG`, `rischGCB` → `rischGC`; 59 guards; 29.7 s, 4.56 GB, no BUDGET entry).
The ADR 0032, 0035, 0043, 0045 check and statement files and negative-control scripts pass.

**Statement check (trust base; signed off by the lead, 2026-11-21):** `Test/Adr32Statements.lean`
adds AB-S1, AB-S3, AB-S5, `rfl` pins of `checkEis` and the amended `checkCurveG`, and
`checkEis_default`; `scripts/test_adr32_statements.py` 9 new controls (2 positive, 31 negative).
Lemma map RISCH-0032-1.

**Stage P:** `prodP.py` emits the witness when no rational place is found (self-test 11 honest, 22
negative). The GI5b producer's PARI/GP handling was fixed for the re-measure (`corpus/GI5B_RESULTS.md`,
"Update").

**L-2, re-measured through the amended library:**
- the 914 (`corpus/GC_ROUTE_RESULTS.md`, "Update"): 690 previously produced, **0 answers changed**;
  the 223 with no rational place: 151 `notElementary`, 1 `integral`, 71 reports; 0 disagreements;
- the 36 (`corpus/GI5B_RESULTS.md`, "Update"): **36 `integral`**, 0 disagreements.

The draft's copies (`ChainB.lean`) are not needed any more: both measurements went through the
library.

## Commands run (2026-11-21)

All in `~/scratch/wt-adr32b` (off `origin/main` `16426624`) unless noted; Lean at `nice -n 19`, no
lock (correctness runs).

- `nice -n 19 timeout 900 lake env lean ~/scratch/adr32b/Draft.lean`: 0 errors; 3 `sorry` warnings
  (AB-S1, AB-S2, AB-S4).
- `/usr/bin/time -v nice -n 19 timeout 900 lake env lean ~/scratch/adr32b/All.lean` (draft plus
  tests): exit 0, 26.2 s, peak 4,511,024 kB; 49 `#guard`s pass; the same 3 `sorry` warnings.
- `python3 scripts/mutate_common.py ~/scratch/adr32b/mutants.json --root ~/scratch/wt-adr32b
  --strict-listings`: run 1 exit 1 (3 survivors, fixed), run 2 exit 0 (11 caught, 0 equivalent, 0
  survivors), §8.
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr32b/Draft.lean`: exit 0, "failure-site check passed (5 rows, draft
  /home/claude/scratch/adr32b/Draft.lean)".
- The reach measurement (a subagent; `~/scratch/spike-baseplace/amendB/AMENDB.md`, rows in
  `results.json`): 913 entries through Lean, the amended run, the default-witness run and today's
  run per entry; the 36 GI5b entries through copies of `rischGC5B`/`rischGC5bB` with the amended
  check (`amendB/gi5b/ChainB.lean`).
- The overlap of the 36 with the 71 refusals: a Python count over `results.json` (36 of 36 among the
  refusals; 34 superelliptic, 2 hyperelliptic).
- `scripts/ci_local/docs_only.sh $(git merge-base origin/main HEAD) HEAD` on the branch: `docs-only`
  (two files). Against `origin/main` itself (`105a8f85`, which has moved: the GI5b producer merged) it
  lists `main`'s own new files; a merge of `origin/main` comes before the docs-only merge.

## Commands run (v2, 2026-11-21)

In `~/scratch/wt-adr32b`; Lean at `nice -n 19`, no lock.
- The provenance check (`~/scratch/adr32b/prov/prov32B.py`): the review note.
- `/usr/bin/time nice -n 19 timeout 900 lake env lean ~/scratch/adr32b/All.lean` (draft plus v2
  tests): 0 errors, the 3 `sorry` warnings; 59 `#guard`s pass; 29.7 s, 4,553,872 kB.
- `nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr32b/mutants.json --root
  ~/scratch/wt-adr32b --strict-listings`: 12 caught, 0 survivors, exit 0 (§8, run 3).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr32b/Draft.lean`: exit 0, "failure-site check passed (5 rows, …)".
- `scripts/ci_local/docs_only.sh origin/main HEAD` on the branch (after merging `origin/main`): `docs-only`.

## Appendix A: the Lean draft (`~/scratch/adr32b/Draft.lean`), verbatim

```lean
import Risch

/-!
# ADR 0032 amendment B draft: an Eisenstein witness for the base place

Draft v1 (2026-11-21), for the lead's review brief; nothing here is signed off.

ADR 0032's `checkCurveG` (GI-D2) asks for a listed place of residue degree 1 (`GCert.A`), which
certifies that the constant field of `FF C` is exactly `ℚ` (ADR 0029 D-S10/D-S11) and so gives GI-S1
(`checkCurveG_absIrr`) and, through it, GI-S9 (`exists_gReal`, non-vacuity) and the consistency
statements. The amendment adds a second certificate as a **disjunct**: an Eisenstein witness
(`EisW`, `checkEis`), a squarefree `π` dividing every lower coefficient of `f = Yⁿ + Σ aᵢ Yⁱ` with
`a₀ = π·U`, `gcd(π, U) = 1`. Eisenstein at a root of `π` gives GI-S1 directly, for every
algebraically closed `Ck`.

**How the library changes (the build), and how this draft models it.** In the library, `GCert`
gains a field `eis : EisW := default` and `checkCurveG`'s conjunct
`(c.s.placeAt c.A).μ.natDegree == 1` becomes
`((c.s.placeAt c.A).μ.natDegree == 1 || checkEis inp.C c.eis)`. No statement text changes. Here,
where the library's `GCert` cannot be edited, `GCertB` (`GCert` with `eis`) and `checkCurveGB` (the
new body) stand in, and the statements are stated for them:
- AB-S2 is GI-S1's text with `checkCurveGB`;
- AB-S4 is GI-S9's text with `checkCurveGB`;
- AB-S3 says every certificate `checkCurveG` accepts today is still accepted.

* **AB-D1.** `EisW`, `checkEis`.
* **AB-D2.** `GCertB` (the `eis` field, default `default`), `checkCurveGB` (the amended body).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC

/-! ## AB-D1: the Eisenstein witness -/

/-- **AB-D1.** An Eisenstein witness for `f = Yⁿ + Σ_{i<n} aᵢ(x) Yⁱ` (`aᵢ = C.low[i]`): `a₀ = π·U`,
`aᵢ = π·qᵢ` for `1 ≤ i < n`, `s·π + t·π′ = 1` (`π` squarefree), `u·π + v·U = 1` (`gcd(π, U) = 1`).
Witnesses only (rule 9c). The default (`π = 0`) fails `checkEis`. -/
structure EisW where
  pi : PQ
  U : PQ
  qs : List PQ
  s : PQ
  t : PQ
  u : PQ
  v : PQ
deriving Inhabited

/-- **AB-D1. The Eisenstein check:** `deg π ≥ 1`, a valid curve, `a₀ = π·U`, `π | aᵢ` for
`1 ≤ i < n` (by the quotients), and the two Bézout pairs. -/
def checkEis (C : Curve) (w : EisW) : Bool :=
  decide (1 ≤ w.pi.natDegree) && C.Valid &&
  lget C.low 0 == w.pi * w.U &&
  (List.range C.n).all (fun i => decide (i = 0) || lget C.low i == w.pi * lget w.qs i) &&
  w.s * w.pi + w.t * CPolynomial.derivative w.pi == 1 &&
  w.u * w.pi + w.v * w.U == 1

/-! ## AB-D2: the amended certificate and curve check (the library's `GCert`, `checkCurveG`) -/

/-- **AB-D2.** ADR 0032's certificate with the new field `eis` (default `default`, which fails
`checkEis`, so a certificate without a witness is checked exactly as today). -/
structure GCertB extends GCert where
  eis : EisW := default

/-- **AB-D2. The amended curve check:** `checkCurveG`'s body with its residue-degree-1 conjunct
widened to "residue degree 1, or an Eisenstein witness". -/
def checkCurveGB (inp : GInput) (c : GCertB) : Bool :=
  checkIrr inp.C c.a c.irr && checkSupp inp.C c.B c.mc c.Bi c.mci c.s &&
  (if c.A.1 then c.A.2.2 < c.s.inf.places.length
   else c.A.2.1 < c.s.fins.length && c.A.2.2 < ((c.s.fins.getD c.A.2.1 default).places).length) &&
  ((c.s.placeAt c.A).μ.natDegree == 1 || checkEis inp.C c.eis) &&
  checkCover inp.C c.s c.cov

/-! ## Statements (AB-S1–AB-S5) -/

/-- **AB-S1 (Eisenstein).** With `checkEis`, `f` is irreducible over `Ck(x)` for every algebraically
closed `Ck` of characteristic `0`. -/
theorem irreducible_of_checkEis (C : Curve) (w : EisW) (h : checkEis C w = true)
    (Ck : Type u) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] :
    Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
      (Polynomial.mapRingHom (algebraMap ℚ Ck)))) := by
  sorry

/-- **AB-S2 (GI-S1 for the amended check).** A curve passing the amended check is irreducible over
`ℚ̄(x)` (GI-S1's text, `checkCurveG_absIrr`, with `checkCurveGB`). -/
theorem checkCurveGB_absIrr {inp : GInput} (c : GCertB) (h : checkCurveGB inp c = true) :
    Irreducible (inp.C.toPoly.map ((algebraMap (Polynomial (AlgebraicClosure ℚ))
      (RatFunc (AlgebraicClosure ℚ))).comp (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) := by
  sorry

/-- **AB-S3 (conservativity, rule 14).** Every certificate the current check accepts is accepted,
whatever its witness. -/
theorem checkCurveGB_of_checkCurveG {inp : GInput} (c : GCert) (w : EisW)
    (h : checkCurveG inp c = true) : checkCurveGB inp { c with eis := w } = true := by
  unfold checkCurveG at h
  unfold checkCurveGB
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, Or.inl h4⟩, h5⟩

/-- **AB-S4 (GI-S9 for the amended check: non-vacuity).** A curve passing the amended check has a
realization over `ℚ̄` (GI-S9's text, `exists_gReal`, with `checkCurveGB`). -/
theorem exists_gRealB {inp : GInput} (c : GCertB) (hc : checkCurveGB inp c = true) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra (AlgebraicClosure ℚ) L)
      (_ : CharZero L), Nonempty (GReal inp (AlgebraicClosure ℚ) L) := by
  sorry

/-- **AB-S5 (the other conjuncts are unchanged).** The amended check implies every conjunct of the
current one but the residue degree, and one of the two certificates. -/
theorem checkCurveGB_spec {inp : GInput} (c : GCertB) (h : checkCurveGB inp c = true) :
    checkIrr inp.C c.a c.irr = true ∧ checkSupp inp.C c.B c.mc c.Bi c.mci c.s = true ∧
      checkCover inp.C c.s c.cov = true ∧
      ((c.s.placeAt c.A).μ.natDegree = 1 ∨ checkEis inp.C c.eis = true) := by
  unfold checkCurveGB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h5, h4⟩

end Risch.GCInt
```

## Appendix B: the tests (`~/scratch/adr32b/Tests.lean`, v2), verbatim

```lean

/-! # ADR 0032 amendment B: Appendix B material (scratch, untrusted data; compiles after `Draft.lean`)

Untrusted Lean producers first (stage P's `PHelpers.lean`: `finishP`, `mkRW`, …), then `rischGCB`
(`rischGC`'s body verbatim with `checkCurveGB`), the data of three curves without a rational place
(Rubi 1.1.2.2:1190, 1182, 1.1.3.2:1236) and of 3077's curve (`spike-baseplace/amendB/prodP.py`,
`--no-rational`, with the Eisenstein witness), and the guards. -/

/-! # Stage P: untrusted Lean-side producers (ADR 0045), copied into every generated file.

`qProd5`, `invMod`, `qFin`, `solveLin5`, `mkRW`, `finishG`, `tag5`, `tag5b`, `only5`, `kind6`, `pr0`,
`pr20`, `prF0` are copied from `~/scratch/adr45/Tests.lean` (ADR 0035/0043/0045's test producers).
New here: `invQ` (Gauss–Jordan inverse of a band matrix), `fillL` (the left inverses of an `L(D)`
certificate, from the checker's own band matrices), `mkNil` (`Gᵏ = D₁·Q`), `finishP`, `run6`. -/

namespace StageP

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.GC Risch.GCInt Risch.GCRoute CompPoly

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
def tag5 {inp : GInput} : GResult5 inp → String
  | .integral _ ts => s!"integral/{ts.length}"
  | .notElementary _ ts => s!"notElementary/{ts.length}"
  | .refused (.base r) => s!"base {repr r}"
  | .refused .residueCheckFailed => "residueCheckFailed"
  | .refused (.residuesIrrational A) => s!"irrational {A}"
  | .refused (.logPartUnproved D) => s!"unproved {D.fin} {D.inf}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- A GI5b result's tag (for the guards). -/
def tag5b {inp : GInput} : GResult5b inp → String
  | .gi5a r => s!"gi5a {tag5 r}"
  | .integral _ ts rts => s!"integral/{ts.length}/{rts.length}"
  | .notElementary _ ts rts => s!"notElementary/{ts.length}/{rts.length}"
  | .refused (.logPartUnproved A _) => s!"unproved {A}"
  | .refused (.remainder r) => s!"remainder {repr r}"
/-- GI5a's certificate alone (no root terms). -/
def only5 (c5 : GCert5) : GCert5b := ⟨c5, [], default, default⟩

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def prF0 : ProducerF := fun _ => none

def kind6 {e : Expr} : Routed6 e → String
  | .base r => if gcTrigger r then "base rootOverLog" else
      match r.verdict with | some b => s!"base verdict {b}" | none => "base other"
  | .gc _ _ _ r => s!"gc {tag5b r}"

/-- `M⁻¹` for a square matrix given by its columns, by Gauss–Jordan; its rows are `L` with
`L·M = I` (`[]` rows if singular: the checker then refuses). -/
def invQ (cols : List (List ℚ)) : List (List ℚ) :=
  let c := cols.length
  let r := (cols.getD 0 []).length
  let rows : List (List ℚ) := (List.range r).map fun i =>
    (cols.map fun col => col.getD i 0) ++ (List.range r).map fun j => if i = j then 1 else 0
  let step := fun (st : List (List ℚ) × ℕ) (col : ℕ) =>
    let (rs, r0) := st
    match (List.range rs.length).find? (fun i => r0 ≤ i ∧ (rs.getD i []).getD col 0 ≠ 0) with
    | none => (rs, r0)
    | some i =>
      let ri := rs.getD i []
      let rs := (rs.set i (rs.getD r0 [])).set r0 ri
      let p := ri.getD col 0
      let rp := ri.map (· / p)
      let rs := (List.range rs.length).map fun j =>
        if j = r0 then rp else
          let rj := rs.getD j []
          let fct := rj.getD col 0
          if fct = 0 then rj else (List.range rj.length).map fun t => rj.getD t 0 - fct * rp.getD t 0
      (rs, r0 + 1)
  let (rs, _) := (List.range c).foldl step (rows, 0)
  (List.range c).map fun a => (rs.getD a []).drop c

/-- The left inverses of an `L(D)` certificate, from the checker's band matrices. -/
def fillL (C : Curve) (B : OrderBasis) (s : WSupp) (m : Mults) (lc : LCert) : LCert :=
  let δ := piPow (s.fins.map (·.π)) lc.dexp
  let Ls := (s.fins.zip m.fin).map fun fm => invQ (psiFin C B lc.N δ fm.1 fm.2)
  let (S, As) := infCoords C B lc.N δ lc.d
  { lc with L := Ls, Linf := invQ (psiInf C S As s.inf m.inf) }

/-- The nilpotency witness `Gᵏ = D₁·Q` (`k ≤ n + 1`), or `(1, [])`. -/
def mkNil (C : Curve) (mc : MaxCert) (R : BElt) : ℕ × List PQ :=
  match (List.range (C.n + 1)).find? (fun k => (cpow mc C.n R.c (k + 1)).all (fun p => p % R.d == 0)) with
  | some k => (k + 1, (cpow mc C.n R.c (k + 1)).map (· / R.d))
  | none => (1, [])

/-- Fill in the Lean-side witnesses: `k, Q`; `L` for the `D∞` the run computes; `qs`; `lin`. -/
def finishP (C : Curve) (c : GCert) : GCert :=
  let kq := mkNil C c.mc c.hw.r
  let c := { c with k := kq.1, Q := kq.2 }
  let c := match dInf C c with
    | some mD => { c with lc := fillL C c.B c.s mD c.lc }
    | none => c
  finishG C c

def mkPow (a : Sugar) (cs : String) (c : Sugar) : Sugar :=
  match parseNum cs with
  | some q => .pow a q
  | none => .powE a c

/-- The routed answer with the producer's stored part and certificate (the run's own `toXY`). -/
def run6 (id : String) (s : Sugar) (st : GCStored) (c : GCert) (diag : Bool := true) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q =>
    let e := q.expr
    match toXY e with
    | none => id ++ "\t" ++ kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => none) e) ++ "\ttoXY none"
    | some p =>
      let C := curveOf p
      let cf := finishP C c
      let cb := only5 ⟨cf, mkRW C cf, [], default⟩
      let r := routeExpr6 pr0 pr20 prF0 (fun _ => some (st, cb)) e
      let k := kind6 r
      let d := if diag && k == "base rootOverLog" then
          s!"\tsrc {checkSrcGC p st} deg {checkDegGC p st} curve {checkCurveG (inpOf p st) cf} " ++
          s!"run {tag5b (rischGC5b (fun _ => cb) (inpOf p st))}"
        else ""
      id ++ "\t" ++ k ++ d

def plq (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- Pass 1: `toXY`'s problem (route, n, radicand) of the desugared expression. -/
def probe (id : String) (s : Sugar) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q => match toXY q.expr with
    | none => id ++ "\tnone"
    | some p => id ++ s!"\t{if p.kind = .g0 then "g0" else "sub"}\t{p.n}\t{plq p.a.1.num}\t{plq p.a.1.den}"

/-- As `run6`, with a transformation of the finished certificate (negative controls). -/
def run6f (id : String) (s : Sugar) (st : GCStored) (c : GCert) (post : GCert → GCert) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q =>
    let e := q.expr
    match toXY e with
    | none => id ++ "\ttoXY none"
    | some p =>
      let C := curveOf p
      let cf := post (finishP C c)
      let cb := only5 ⟨cf, mkRW C cf, [], default⟩
      let k := kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (st, cb)) e)
      id ++ "\t" ++ k ++ s!"\tsrc {checkSrcGC p st} deg {checkDegGC p st} curve {checkCurveG (inpOf p st) cf} " ++
        s!"run {tag5b (rischGC5b (fun _ => cb) (inpOf p st))}"

/-- `routeExpr5`'s answer (empty producers), through `routeExpr6` with no GC producer. -/
def run5 (id : String) (s : Sugar) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q => id ++ "\t" ++ kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => none) q.expr) ++ "\tno GC producer"


/-! # Spike (baseplace): checkCurveG without the rational-place conjunct, and ADR 0032's run with it -/

/-- `checkCurveG` with exactly `(c.s.placeAt c.A).μ.natDegree == 1` dropped (index validity kept). -/
def checkCurveNoA (inp : GInput) (c : GCert) : Bool :=
  checkIrr inp.C c.a c.irr && checkSupp inp.C c.B c.mc c.Bi c.mci c.s &&
  (if c.A.1 then c.A.2.2 < c.s.inf.places.length
   else c.A.2.1 < c.s.fins.length && c.A.2.2 < ((c.s.fins.getD c.A.2.1 default).places).length) &&
  checkCover inp.C c.s c.cov

/-- `Risch.GCInt.rischGC`'s body verbatim (Risch/GCInt/Defs.lean:287), `checkCurveG` replaced by
`checkCurveNoA`. -/
def rischGCNoA (prod : GInput → GCert) (inp : GInput) : GResult inp :=
  let c := prod inp
  let n := inp.C.n
  if !checkCurveNoA inp c then .refused .notCurve
  else if !checkSrcG inp c then .refused .sourceMismatch
  else if !checkHerm inp.C c.B c.dw c.g c.hw then .refused .hermiteRejected
  else if !checkNil inp.C c.mc c.hw.r c.k c.Q then .refused .residueFinite
  else if !checkResInf inp.C c then .refused .residueAtInfinity
  else match dInf inp.C c with
    | none => .refused .boundRejected
    | some mD =>
      if !checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc then .refused .boundRejected
      else if !checkLinG n c then .refused .linRejected
      else match c.lin with
        | .sol _ => .integral c
        | .incons _ => .notElementary c

def tagNoA {inp : GInput} : GResult inp → String
  | .integral _ => "integral"
  | .notElementary _ => "notElementary"
  | .refused r => s!"refused {repr r}"

/-- The spike's run on the expression's own `toXY` problem: the checks and `rischGCNoA`'s answer;
`post` transforms the finished certificate, `stp` the stored part (negative controls). -/
def runNoA (id : String) (s : Sugar) (st : GCStored) (c : GCert) (post : GCert → GCert := fun c => c)
    (stp : GCStored → GCStored := fun s => s) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q =>
    match toXY q.expr with
    | none => id ++ "\ttoXY none"
    | some p =>
      let st := stp st
      let cf := post (finishP (curveOf p) c)
      let inp := inpOf p st
      id ++ s!"\tnoA {checkCurveNoA inp cf}\tcurveG {checkCurveG inp cf}\tdeg {checkDegGC p st}\tsrc {checkSrcGC p st}\tA {cf.A} deg {(cf.s.placeAt cf.A).μ.natDegree}\trun {tagNoA (rischGCNoA (fun _ => cf) inp)}"

open Risch.GCInt in
/-- `Risch.GCInt.rischGC`'s body verbatim (Risch/GCInt/Defs.lean:287), with `checkCurveG inp c`
replaced by `checkCurveGB inp c`; the rest reads `c.toGCert`. -/
def rischGCB (prod : GInput → GCertB) (inp : GInput) : GResult inp :=
  let cB := prod inp
  let c := cB.toGCert
  let n := inp.C.n
  if !checkCurveGB inp cB then .refused .notCurve
  else if !checkSrcG inp c then .refused .sourceMismatch
  else if !checkHerm inp.C c.B c.dw c.g c.hw then .refused .hermiteRejected
  else if !checkNil inp.C c.mc c.hw.r c.k c.Q then .refused .residueFinite
  else if !checkResInf inp.C c then .refused .residueAtInfinity
  else match dInf inp.C c with
    | none => .refused .boundRejected
    | some mD =>
      if !checkL inp.C c.B c.mc c.Bi c.mci c.s mD c.lc then .refused .boundRejected
      else if !checkLinG n c then .refused .linRejected
      else match c.lin with
        | .sol _ => .integral c
        | .incons _ => .notElementary c

def exprOf (s : Sugar) : Expr := match desugar s with | .ok q => q.expr | .error _ => .x
/-- The run's own problem (`toXY`) with a stored part. -/
def inpOfS (s : Sugar) (st : GCStored) : GInput :=
  match toXY (exprOf s) with | some p => inpOf p st | none => default

/-- Rubi 1.1.2.2:1190: `x^0/(2 - 3*x^2)^(1/4)` (n = 4, T = 2 - 3*x**2). -/
def Eis_u1190 : EisW := ⟨ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3 : ℚ)], [0, 0, 0, 0], ofList [(-3/2 : ℚ)], ofList [(0 : ℚ), (3/4 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]⟩

def St_u1190 : GCStored := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)]], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(0 : ℚ), (3/4 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)]⟩

def Ce_u1190 : GCert := { a := (0 : ℚ), irr := ⟨5, [([0, 0, 0, 1], [2])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mc := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ)]]], p := ofList [(-2 : ℚ), (0 : ℚ), (3 : ℚ)], e := 3, a := ofList [(-2048 : ℚ), (0 : ℚ), (9216 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (6912 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1/2 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/12 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/12 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/12 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-2 : ℚ), (0 : ℚ), (3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩, mci := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(6912 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (9216 : ℚ), (0 : ℚ), (-2048 : ℚ)], al' := ofList [(1/6912 : ℚ)], be' := ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-4/3 : ℚ), (0 : ℚ), (8/27 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)], ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)], ofList [(2 : ℚ)]], al := [(0 : PQ), ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (1/3 : ℚ)], ofList [(1/2 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (4/3 : ℚ)], ofList [(-1/6 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }, s := ⟨[⟨ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨7, [([0, 1], [2])]⟩, μ := ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 1], [2])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 4, c := ofList [(0 : ℚ), (-81/4 : ℚ)], cinv := ofList [(0 : ℚ), (-2/27 : ℚ)], ys := [(0 : PQ), ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(243/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(59049/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(11160261/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(9943792551/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(2416341589893/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(-1/108 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 1], [2])]⟩, α := (0 : PQ), e := 2, c := ofList [(0 : ℚ), (1 : ℚ)], cinv := ofList [(0 : ℚ), (-1/3 : ℚ)], ys := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (7/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (231/256 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1463/1024 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (4807/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-129789/32768 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (447051/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3129357/262144 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (11094993/524288 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-159028233/4194304 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (574948227/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-4188908511/33554432 : ℚ)], (0 : PQ)], M := 62, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (1/36 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], []⟩⟩, A := (true, 0, 0), cov := ⟨[1], [pC ((1/3 : ℚ))], [0, pC ((-1/12 : ℚ))]⟩, dw := ⟨ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (3/2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)]], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)]], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, ofList [(-3/2 : ℚ)], ofList [(0 : ℚ), (3/4 : ℚ)]⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [], Linf := [] }, lin := .sol [] }

def S_u1190 : Sugar := (mkPow (Sugar.add (Sugar.num "2") (Sugar.mul (Sugar.num "-1") (Sugar.mul (Sugar.num "3") (mkPow Sugar.x "2" (Sugar.num "2"))))) "-1/4" (Sugar.num "-1/4"))
def IN_u1190 : GInput := inpOfS S_u1190 St_u1190
def CF_u1190 : GCert := finishP IN_u1190.C Ce_u1190
def CB_u1190 : GCertB := { toGCert := CF_u1190, eis := Eis_u1190 }

/-- Rubi 1.1.2.2:1182: `x^0/(2 + 3*x^2)^(1/4)` (n = 4, T = 3*x**2 + 2). -/
def Eis_u1182 : EisW := ⟨ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3 : ℚ)], [0, 0, 0, 0], ofList [(3/2 : ℚ)], ofList [(0 : ℚ), (-3/4 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)]⟩

def St_u1182 : GCStored := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3 : ℚ)], ofList [(3/2 : ℚ)], ofList [(0 : ℚ), (-3/4 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]⟩

def Ce_u1182 : GCert := { a := (0 : ℚ), irr := ⟨5, [([0, 0, 0, 1], [2])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mc := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ)]]], p := ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], e := 3, a := ofList [(-2048 : ℚ), (0 : ℚ), (-9216 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (-6912 : ℚ)], a₂ := ofList [(-1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/2 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/12 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/12 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/12 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩, mci := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-6912 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (-9216 : ℚ), (0 : ℚ), (-2048 : ℚ)], al' := ofList [(-1/6912 : ℚ)], be' := ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (-4/3 : ℚ), (0 : ℚ), (-8/27 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)], ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)], ofList [(2 : ℚ)]], al := [(0 : PQ), ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (-1/3 : ℚ)], ofList [(1/2 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-4/3 : ℚ)], ofList [(1/6 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }, s := ⟨[⟨ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨13, [([0, 4], [8])]⟩, μ := ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 4], [8])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 4, c := ofList [(0 : ℚ), (-81/4 : ℚ)], cinv := ofList [(0 : ℚ), (2/27 : ℚ)], ys := [(0 : PQ), ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-243/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-59049/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11160261/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-9943792551/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2416341589893/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/108 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(-3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 4], [3])]⟩, α := (0 : PQ), e := 2, c := ofList [(0 : ℚ), (1 : ℚ)], cinv := ofList [(0 : ℚ), (1/3 : ℚ)], ys := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (7/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (231/256 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1463/1024 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (4807/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-129789/32768 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (447051/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3129357/262144 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (11094993/524288 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-159028233/4194304 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (574948227/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-4188908511/33554432 : ℚ)], (0 : PQ)], M := 62, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (1/36 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], []⟩⟩, A := (true, 0, 0), cov := ⟨[1], [pC ((-1/3 : ℚ))], [0, pC ((1/12 : ℚ))]⟩, dw := ⟨ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (3/2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, ofList [(3/2 : ℚ)], ofList [(0 : ℚ), (-3/4 : ℚ)]⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [], Linf := [] }, lin := .sol [] }

def S_u1182 : Sugar := (mkPow (Sugar.add (Sugar.mul (Sugar.num "3") (mkPow Sugar.x "2" (Sugar.num "2"))) (Sugar.num "2")) "-1/4" (Sugar.num "-1/4"))
def IN_u1182 : GInput := inpOfS S_u1182 St_u1182
def CF_u1182 : GCert := finishP IN_u1182.C Ce_u1182
def CB_u1182 : GCertB := { toGCert := CF_u1182, eis := Eis_u1182 }

/-- Rubi 1.1.3.2:1236: `x^7*Sqrt[5 + 3*x^4]` (n = 2, T = 3*x**4 + 5). -/
def Eis_u1236 : EisW := ⟨ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3 : ℚ)], [0, 0], ofList [(3/5 : ℚ)], ofList [(0 : ℚ), (-3/20 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)]⟩

def St_u1236 : GCStored := ⟨[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], ofList [(1 : ℚ)], ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3 : ℚ)], ofList [(3/5 : ℚ)], ofList [(0 : ℚ), (-3/20 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]⟩

def Ce_u1236 : GCert := { a := (0 : ℚ), irr := ⟨3, [([0, 2], [1])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mc := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ)]]], p := ofList [(5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ)], e := 1, a := ofList [(20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (12 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/5 : ℚ)], t := ofList [(0 : ℚ), (-1/20 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/6 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ)], ofList [(3 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mci := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(12 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (20 : ℚ)], al' := ofList [(1/12 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-5/3 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/10 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(3/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1/5 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (5 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1/3 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/5 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(15 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (25 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(5 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }, s := ⟨[⟨ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨13, [([0, 0, 0, 12], [11])]⟩, μ := ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 0, 0, 12], [11])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 2, c := ofList [(0 : ℚ), (-9/20 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4/3 : ℚ)], ys := [(0 : PQ), ofList [(3 : ℚ)], (0 : PQ), ofList [(-81/80 : ℚ)], (0 : PQ), ofList [(1701/12800 : ℚ)], (0 : PQ), ofList [(2187/204800 : ℚ)], (0 : PQ), ofList [(216513/327680000 : ℚ)], (0 : PQ), ofList [(-6554439/26214400000 : ℚ)], (0 : PQ), ofList [(-556418727/4194304000000 : ℚ)], (0 : PQ), ofList [(-12096128601/335544320000000 : ℚ)], (0 : PQ), ofList [(-1175304623463/214748364800000000 : ℚ)], (0 : PQ), ofList [(951892141473/3435973836800000000 : ℚ)], (0 : PQ), ofList [(1327805854529211/2748779069440000000000 : ℚ)], (0 : PQ), ofList [(36750766861874817/219902325555200000000000 : ℚ)]], M := 25, z0 := (0 : PQ), dinv := ofList [(1/6 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(-3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/6 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-25/72 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (125/432 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3125/10368 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (21875/62208 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-109375/248832 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (859375/1492992 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-55859375/71663616 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1396484375/1289945088 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-23740234375/15479341056 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (205029296875/92876046336 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7176025390625/2229025112064 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (63480224609375/13374150672384 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1133575439453125/160489808068608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1133575439453125/106993205379072 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-164368438720703125/10271347716390912 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1498653411865234375/61628086298345472 : ℚ)], (0 : PQ)], M := 70, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (1/6 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]], πZ := none, μZ := none }], []⟩⟩, A := (true, 0, 0), cov := ⟨[1], [pC ((-1/3 : ℚ))], [0, pC ((1/6 : ℚ))]⟩, dw := ⟨ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], ofList [(1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ⟨[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], ofList [(1 : ℚ)]⟩, ofList [(1 : ℚ)], (0 : PQ)⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(10 : ℤ), (8 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [], Linf := [] }, lin := .sol [] }

def S_u1236 : Sugar := (Sugar.mul (mkPow Sugar.x "7" (Sugar.num "7")) (mkPow (Sugar.add (Sugar.mul (Sugar.num "3") (mkPow Sugar.x "4" (Sugar.num "4"))) (Sugar.num "5")) "1/2" (Sugar.num "1/2")))
def IN_u1236 : GInput := inpOfS S_u1236 St_u1236
def CF_u1236 : GCert := finishP IN_u1236.C Ce_u1236
def CB_u1236 : GCertB := { toGCert := CF_u1236, eis := Eis_u1236 }

/-- Rubi 1.1.3.2:3077: `(1 + 1/x^2)^(1/3)/x^3` (n = 3, T = x**6 + x**4). -/
def Eis_r3077 : EisW := ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], [0, 0, 0], ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1/2 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]⟩

def St_r3077 : GCStored := ⟨[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1/2 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)]⟩

def Ce_r3077 : GCert := { a := (1 : ℚ), irr := ⟨7, [([0, 0, 6], [3])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]⟩, mc := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (-27 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mci := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }, s := ⟨[⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ)], M := 32, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩, ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/2 : ℚ)], cinv := ofList [(0 : ℚ), (2 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-3/4 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/48 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1152 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/4608 : ℚ)], (0 : PQ), (0 : PQ), ofList [(11/165888 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/221184 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), ofList [(-154/6561 : ℚ)], (0 : PQ), ofList [(374/19683 : ℚ)], (0 : PQ), ofList [(-935/59049 : ℚ)], (0 : PQ), ofList [(21505/1594323 : ℚ)], (0 : PQ), ofList [(-55913/4782969 : ℚ)], (0 : PQ), ofList [(147407/14348907 : ℚ)], (0 : PQ), ofList [(-1179256/129140163 : ℚ)], (0 : PQ), ofList [(3174920/387420489 : ℚ)], (0 : PQ), ofList [(-8617640/1162261467 : ℚ)], (0 : PQ), ofList [(70664648/10460353203 : ℚ)], (0 : PQ), ofList [(-194327782/31381059609 : ℚ)], (0 : PQ), ofList [(537259162/94143178827 : ℚ)], (0 : PQ), ofList [(-13431479050/2541865828329 : ℚ)], (0 : PQ), ofList [(37466757350/7625597484987 : ℚ)], (0 : PQ), ofList [(-104906920580/22876792454961 : ℚ)], (0 : PQ), ofList [(884215473460/205891132094649 : ℚ)], (0 : PQ), ofList [(-2491879970660/617673396283947 : ℚ)], (0 : PQ), ofList [(7042269482300/1853020188851841 : ℚ)], (0 : PQ)], M := 48, z0 := ofList [(-59859290599550/16677181699666569 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }, { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-154/6561 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (374/19683 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-935/59049 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (21505/1594323 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-55913/4782969 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (147407/14348907 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1179256/129140163 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (3174920/387420489 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-8617640/1162261467 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (70664648/10460353203 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-194327782/31381059609 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (537259162/94143178827 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-13431479050/2541865828329 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (37466757350/7625597484987 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-104906920580/22876792454961 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (884215473460/205891132094649 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-2491879970660/617673396283947 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (7042269482300/1853020188851841 : ℚ)], (0 : PQ)], M := 48, z0 := ofList [(0 : ℚ), (-59859290599550/16677181699666569 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩⟩, A := (true, 0, 0), cov := ⟨[4, 1], [pC ((-1 : ℚ))], [0, pC ((1/3 : ℚ))]⟩, dw := ⟨ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), ofList [(-3/8 : ℚ), (0 : ℚ), (-3/8 : ℚ)], (0 : PQ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, ⟨[(0 : PQ), (0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ofList [(1 : ℚ)], (0 : PQ)⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [], Linf := [] }, lin := .sol [] }

def S_r3077 : Sugar := (Sugar.mul (mkPow (Sugar.add (Sugar.num "1") (mkPow Sugar.x "-2" (Sugar.num "-2"))) "1/3" (Sugar.num "1/3")) (mkPow (mkPow Sugar.x "3" (Sugar.num "3")) "-1" (Sugar.num "-1")))
def IN_r3077 : GInput := inpOfS S_r3077 St_r3077
def CF_r3077 : GCert := finishP IN_r3077.C Ce_r3077
def CB_r3077 : GCertB := { toGCert := CF_r3077, eis := Eis_r3077 }

/-! ## Guards: amendment B's answers on curves with no rational place -/

-- each problem is `toXY`'s and its stored part passes the route's checks (Eisenstein included)
#guard (toXY (exprOf S_u1190)).any fun p => checkSrcGC p St_u1190 && checkDegGC p St_u1190
#guard (toXY (exprOf S_u1182)).any fun p => checkSrcGC p St_u1182 && checkDegGC p St_u1182
#guard (toXY (exprOf S_u1236)).any fun p => checkSrcGC p St_u1236 && checkDegGC p St_u1236
#guard (toXY (exprOf S_r3077)).any fun p => checkSrcGC p St_r3077 && checkDegGC p St_r3077
-- honest Eisenstein witnesses
#guard checkEis IN_u1190.C Eis_u1190
#guard checkEis IN_u1182.C Eis_u1182
#guard checkEis IN_u1236.C Eis_u1236
#guard checkEis IN_r3077.C Eis_r3077
-- no listed place of degree 1 (the current conjunct fails), the amended check passes
#guard (CF_u1190.s.placeAt CF_u1190.A).μ.natDegree == 2 && !checkCurveG IN_u1190 CF_u1190 && checkCurveGB IN_u1190 CB_u1190
#guard (CF_u1182.s.placeAt CF_u1182.A).μ.natDegree == 2 && !checkCurveG IN_u1182 CF_u1182 && checkCurveGB IN_u1182 CB_u1182
#guard (CF_u1236.s.placeAt CF_u1236.A).μ.natDegree == 2 && !checkCurveG IN_u1236 CF_u1236 && checkCurveGB IN_u1236 CB_u1236
-- the answers (Rubi: EllipticF, EllipticF, elementary)
#guard tagNoA (rischGCB (fun _ => CB_u1190) IN_u1190) = "notElementary"
#guard tagNoA (rischGCB (fun _ => CB_u1182) IN_u1182) = "notElementary"
#guard tagNoA (rischGCB (fun _ => CB_u1236) IN_u1236) = "integral"
-- without the witness: refused by the amended run and by today's run
#guard tagNoA (rischGCB (fun _ => { toGCert := CF_u1190 }) IN_u1190) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGCB (fun _ => { toGCert := CF_u1182 }) IN_u1182) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGCB (fun _ => { toGCert := CF_u1236 }) IN_u1236) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1190) IN_u1190) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1182) IN_u1182) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1236) IN_u1236) = "refused Risch.GCInt.GRefuse.notCurve"

/-! ## Forgeries of the witness on 1190's curve (`w⁴ = 2 − 3x²`), each beside the honest one -/

def forgeRun (w : EisW) : String := tagNoA (rischGCB (fun _ => { toGCert := CF_u1190, eis := w }) IN_u1190)
-- U wrong: `π ∤ a₀` as claimed (π·U ≠ a₀)
def EfU : EisW := { Eis_u1190 with U := Eis_u1190.U + 1 }
#guard !checkEis IN_u1190.C EfU && forgeRun EfU = "refused Risch.GCInt.GRefuse.notCurve"
-- the degenerate witness: π = 1, U = a₀, both pairs trivially valid; only deg π ≥ 1 fails
def Ef1 : EisW := ⟨1, lget IN_u1190.C.low 0, [0, 0, 0, 0], 1, 0, 1, 0⟩
#guard lget IN_u1190.C.low 0 == Ef1.pi * Ef1.U && Ef1.s * Ef1.pi + Ef1.t * CPolynomial.derivative Ef1.pi == 1 &&
  Ef1.u * Ef1.pi + Ef1.v * Ef1.U == 1
#guard !checkEis IN_u1190.C Ef1 && forgeRun Ef1 = "refused Risch.GCInt.GRefuse.notCurve"
-- a forged squarefree pair, a forged coprime pair
def EfS : EisW := { Eis_u1190 with s := Eis_u1190.s + 1 }
def EfC : EisW := { Eis_u1190 with u := Eis_u1190.u + 1 }
#guard !checkEis IN_u1190.C EfS && forgeRun EfS = "refused Risch.GCInt.GRefuse.notCurve"
#guard !checkEis IN_u1190.C EfC && forgeRun EfC = "refused Risch.GCInt.GRefuse.notCurve"
-- the default witness (π = 0)
#guard !checkEis IN_u1190.C default
-- the honest twin
#guard forgeRun Eis_u1190 = "notElementary"

/-! ## Forgeries isolated on small constructed curves -/

/-- `Y³ + x·Y + x` (nonzero middle coefficient), Eisenstein at `π = x`: `a₀ = x·1`, `a₁ = x·1`. -/
def Cmid : Curve := ⟨3, [pX, pX, 0]⟩
def Emid : EisW := ⟨pX, 1, [0, 1, 0], 0, 1, 0, 1⟩
#guard checkEis Cmid Emid
-- `π ∤ a₁`: `Y³ + (x + 1)·Y + x` with the same witness (only the a₁ conjunct fails)
def CmidF : Curve := ⟨3, [pX, pX + 1, 0]⟩
#guard !checkEis CmidF Emid
#guard lget CmidF.low 0 == Emid.pi * Emid.U && lget CmidF.low 1 != Emid.pi * lget Emid.qs 1
-- `qs` short: `a₁ = x` is read against `lget [0] 1 = 0`
#guard !checkEis Cmid { Emid with qs := [0] }
/-- `w² = x²(x + 1)` (`a₀ = −x²(x + 1)`): honest `π = x + 1`, `U = −x²`. -/
def Csq : Curve := ⟨2, [-(pX ^ 2 * (pX + 1)), 0]⟩
def Esq : EisW := ⟨pX + 1, -(pX ^ 2), [0, 0], 0, 1, 1 - pX, -1⟩
#guard checkEis Csq Esq
-- `π = x²(x + 1)` not squarefree (`U = −1`, the coprime pair valid, no `s, t` exist)
def EsqN : EisW := ⟨pX ^ 2 * (pX + 1), -1, [0, 0], 0, 0, 0, -1⟩
#guard lget Csq.low 0 == EsqN.pi * EsqN.U && EsqN.u * EsqN.pi + EsqN.v * EsqN.U == 1
#guard !checkEis Csq EsqN
-- `π = x(x + 1)`, `U = −x`: squarefree (pair valid), `gcd(π, U) = x` (no `u, v` exist)
def EsqG : EisW := ⟨pX * (pX + 1), -pX, [0, 0], pC (-4), pC 2 * pX + 1, 0, 0⟩
#guard lget Csq.low 0 == EsqG.pi * EsqG.U && EsqG.s * EsqG.pi + EsqG.t * CPolynomial.derivative EsqG.pi == 1
#guard !checkEis Csq EsqG

/-! ## Conservativity on a rational-place curve (3077) -/

#guard checkCurveG IN_r3077 CF_r3077
#guard tagNoA (rischGC (fun _ => CF_r3077) IN_r3077) = "integral"
#guard tagNoA (rischGCB (fun _ => { toGCert := CF_r3077 }) IN_r3077) = "integral"
#guard tagNoA (rischGCB (fun _ => CB_r3077) IN_r3077) = "integral"
#guard tagNoA (rischGCB (fun _ => { toGCert := CF_r3077, eis := { Eis_r3077 with U := Eis_r3077.U + 1 } }) IN_r3077) = "integral"
-- the forged witness is rejected by checkEis, but the rational place stands
#guard !checkEis IN_r3077.C { Eis_r3077 with U := Eis_r3077.U + 1 }

end StageP

/-! ## Guards from the draft's first mutation run (survivors M2, M7, M11) -/

namespace StageP

open Risch.GCInt Risch.GC CompPoly

-- M2 (soundness-relevant): `U := 1` with a valid coprime pair (`0·π + 1·1 = 1`); every conjunct but
-- `a₀ = π·U` holds, so only it refuses (beside the honest `Eis_u1190`)
#guard checkEis IN_u1190.C Eis_u1190
#guard !checkEis IN_u1190.C { Eis_u1190 with U := 1, u := 0, v := 1 }
#guard ({ Eis_u1190 with U := 1, u := 0, v := 1 } : EisW).u * Eis_u1190.pi +
  ({ Eis_u1190 with U := 1, u := 0, v := 1 } : EisW).v * 1 == 1
#guard tagNoA (rischGCB (fun _ => { toGCert := CF_u1190, eis := { Eis_u1190 with U := 1, u := 0, v := 1 } })
  IN_u1190) = "refused Risch.GCInt.GRefuse.notCurve"
-- M11: the A index out of range, with the honest witness: refused
#guard tagNoA (rischGCB (fun _ => { CB_u1190 with A := (true, 0, 99) }) IN_u1190) =
  "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGCB (fun _ => { CB_u1190 with A := (false, 99, 0) }) IN_u1190) =
  "refused Risch.GCInt.GRefuse.notCurve"
-- M7 (a definitional choice: `checkEis` asks a valid curve, which the run's `checkIrr` asks too): a
-- `low` list one too long, every other conjunct as for the honest curve
#guard !checkEis ⟨IN_u1190.C.n, IN_u1190.C.low ++ [0]⟩ Eis_u1190

end StageP


/-! # Review additions (ADR 0032 amendment B review, 2026-11-21; v2: M-1, L-1, copied verbatim from
the review's `a/RevTail.lean`): forgeries on curves that are
irreducible over `ℚ(x)` but reducible over `ℚ̄(x)` (the constant field is bigger than `ℚ`) -/

namespace Risch.GCInt
open Risch.GC CompPoly

/-- `checkEis`'s six conjuncts, in order. -/
def eisParts (C : Curve) (w : EisW) : List Bool :=
  [decide (1 ≤ w.pi.natDegree), C.Valid, lget C.low 0 == w.pi * w.U,
   (List.range C.n).all (fun i => decide (i = 0) || lget C.low i == w.pi * lget w.qs i),
   w.s * w.pi + w.t * CPolynomial.derivative w.pi == 1, w.u * w.pi + w.v * w.U == 1]

/-- `Y² − 2x² = (Y − √2·x)(Y + √2·x)`: irreducible over `ℚ(x)` (`checkIrr` passes at `a = 1`:
`y² − 2` is irreducible mod 3), reducible over `ℚ̄(x)`; constant field `ℚ(√2)`, no rational place. -/
def Crr : Curve := ⟨2, [ofList [0, 0, -2], 0]⟩
#guard checkIrr Crr 1 ⟨3, [([0, 2], [1])]⟩
-- each forgery fails exactly one conjunct, and only that conjunct stands between it and a false GI-S1
def RFa : EisW := ⟨pX, 1, [0, 0], 0, 1, 0, 1⟩                  -- a₀ ≠ π·U only (U := 1)
def RFc : EisW := ⟨pX, ofList [0, -2], [0, 0], 0, 1, 0, 0⟩      -- coprime pair only
def RFs : EisW := ⟨pX ^ 2, pC (-2), [0, 0], 0, 0, 0, pC (-1/2)⟩ -- squarefree pair only
def RF1 : EisW := ⟨1, ofList [0, 0, -2], [0, 0], 1, 0, 1, 0⟩    -- deg π ≥ 1 only
#guard eisParts Crr RFa == [true, true, false, true, true, true]
#guard eisParts Crr RFc == [true, true, true, true, true, false]
#guard eisParts Crr RFs == [true, true, true, true, false, true]
#guard eisParts Crr RF1 == [false, true, true, true, true, true]
#guard !checkEis Crr RFa && !checkEis Crr RFc && !checkEis Crr RFs && !checkEis Crr RF1

/-- `(Y + x)² − 2(x + 1)² = Y² + 2x·Y − (x² + 4x + 2)`: irreducible over `ℚ(x)` (at `a = 0`:
`y² − 2`), reducible over `ℚ̄(x)`. `π = x² + 4x + 2` is squarefree, coprime to `U = −1` and equals
`−a₀`, but does not divide `a₁ = 2x`: only the middle-coefficient conjunct refuses it. -/
def Crm : Curve := ⟨2, [ofList [-2, -4, -1], ofList [0, 2]]⟩
#guard checkIrr Crm 0 ⟨3, [([0, 2], [1])]⟩
def RFm : EisW := ⟨ofList [2, 4, 1], -1, [0, pC 7], pC (-1/2), ofList [1/2, 1/4], 0, -1⟩
#guard eisParts Crm RFm == [true, true, true, false, true, true]
#guard !checkEis Crm RFm

-- the default witness fails on every curve (`π = 0`)
#guard (default : EisW).pi.natDegree == 0

end Risch.GCInt
```
