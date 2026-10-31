# ADR 0005: Phase 3 design: the transcendental Risch algorithm on exp/log towers

**Date:** 2026-10-30
**Status:** **accepted** 2026-10-30, with the revisions after the
independent review (`notes/reviews/2026-10-30-adr0005.md`). Signed off:
S10–S15, S17 and the headline statements. **S16 is not signed off**; it is
redesigned in task P7.5, together with the `unknown` evidence (M-1
decision, below). History: Q1–Q4 decided ("Decisions of the lead"), P0
("P0 results"), conditional sign-off ("P0 review follow-ups"), review
("ADR review revisions"). P1 done 2026-10-30, results accepted ("P1 results
and the revised plan"): the reference algorithm stays on `Lvl n`, a fast
unverified producer works on the new flat representation, and certificates
are checked over it. P1b done 2026-10-30, **go with the Kronecker checker**;
CompPoly kernel checking is dropped ("P1b results"). **S18–S22 (integer
nested lists, their hom into `Lvl n`, the scaled derivation, the readable
integrand language, packed evidence and the end-to-end checker soundness
statements) are drafted and await an independent review and sign-off.** No
library code has been written.
**Deciders:** project lead

## Context

Phases 1 and 2 are done (`v0.3`). Phase 3 (`PLAN.md`) asks for a
transcendental Risch procedure on exp/log towers. It should return a
three-way result (integral / not elementary / unknown), and `unknown`
should be proved impossible for the advertised class. This ADR proposes:

- the input class and its semantics;
- the representation;
- the algorithmic pipeline;
- the certificates;
- the statements to sign off, the tasks, and the estimates.

It also records what Bronstein actually proves, because several pieces the
algorithm needs are incomplete there.

**What exists** (project names exist on `main` at `75e68e1`; Mathlib names
were `#check`ed on the pinned v4.35.0 on 2026-10-30):

- **Phase 2, the semantics.**
  - Definitions: `ElementaryTower`, `HasElementaryIntegral` (S7),
    `HasElementaryIntegralAnyConstants` (S8), `ConstantsAlgClosed` (S9),
    `IsElementaryMonomial`, `IsLogDerivRadical`, `MonomialExt K η`,
    `restrictDifferential`.
  - Theorems: H1 `exists_monomialExt_equiv`; H2a/H2b
    `noNewConstants_of_logarithm`, `noNewConstants_of_exponential`; H4
    `liouville`; H7 `liouville_anyConstants`; H8
    `hasElementaryIntegral_of_liouville`.
  - The valuation toolkit on `RatFunc K` with `monomialDerivation`
    (`valuationAt`, `valuation_deriv_of_pole`, `valuation_logDeriv_le`,
    `exists_sum_logDeriv_eq`, `eq_zero_of_valuation_sum_le_one`).
  - `Test/SqrtTwo.lean`: S8 is strictly weaker than S7 over `ℚ(x)`.
- **Phase 1, the executable side.**
  - `Risch.Poly K = CompPoly.CPolynomial K`. Its gcd/xgcd need
    `[Field K] [BEq K] [LawfulBEq K]`.
  - `Risch.RatFn K` (representational `=`), `RatFn.normalize`.
  - `IntegralCert` and `checkIntegral` with soundness and completeness.
  - `integrateRational`, sound and complete for rational residues.
  - The rule that kernel checks (`decide +kernel`) never compute gcds
    (ADR 0003 §6).
- **Mathlib.**
  - Has: `KaehlerDifferential`, `Polynomial.resultant`,
    `Polynomial.Splits`, `IsAlgClosed.splits`, `RatFunc.map`, and
    `Function.Injective.field` (for building a computable field from an
    injective map).
  - Missing: subresultants (`Polynomial.subresultant` does not exist), any
    computable field of rational functions, and anything on the Risch
    differential equation.

**Sources.** Bronstein, *Symbolic Integration I*, 2nd ed., Ch. 5, 6, 7, 8
and 9.
- The inventory below comes from three reading passes over the OCR text on
  2026-10-30. Those passes checked formulas against page images at:
  - Ch. 5: pp.136–138, 141, 148–149, 151, 153, 155–156, 158, 161;
  - Ch. 6: pp.187, 190, 193, 195–196, 198–200, 212–213;
  - Ch. 9: pp.283–285.
- I re-checked these passages against the text myself: p.136 (scope),
  p.214, p.251, p.253 and p.285.
- **Page numbering.**
  - Ch. 5–8: printed page = PDF page − 9, as for Ch. 5 in the Phase 2
    review.
  - Ch. 9: printed page = PDF page − 8, because the scan has no blank page
    before it. I checked this against the running heads at PDF pp.290–293.
- Raw reading notes are in `~/scratch/bronstein/`, not in the repository.
- Everything not checked in this way is marked *unverified*.

### Terminology

These follow ADR 0004:
- *monomial*: Bronstein Def. 3.4.1;
- *elementary monomial*: a regular logarithm or exponential;
- *regular*: transcendental with no new constants.

New in this ADR:
- an **exp/log tower** is `ℚ(x)(t₁)…(tₙ)` with each `tᵢ` a logarithm
  (`tᵢ′ = uᵢ′/uᵢ`) or an exponential (`tᵢ′ = bᵢ′·tᵢ`) of an element of the
  previous level. The descriptor is data; regularity is a property checked
  separately (D3).

## Inventory: what Bronstein Ch. 5–7 (and 8, 9) provide

Labels:
- **A**: complete algorithm and complete proof in the book;
- **B**: algorithm given, but the proof is in prose only, partial, an
  exercise, or the pseudocode is missing;
- **C**: gap, oracle or heuristic.

Only the exp/log path is listed. Hypertangents (§5.10, §6.2, §6.6, Ch. 8),
nonlinear monomials (§5.4, §5.11) and algebraic steps are out of scope.
Ch. 8 (the coupled system) is used only by the hypertangent case (p.258), so
**a pure exp/log tower needs nothing from Ch. 8**.

### Ch. 5: integration in `k(t)`

| Item | Where | Status | Notes |
|---|---|---|---|
| Scope claim | p.136 | **B** | Complete decision procedure "for … a purely transcendental elementary extension of (C(x), d/dx)", because for `t` elementary over `k`, integrability over `k(t)` equals integrability over `k`. Stated in one sentence, without proof (it is immediate from Def. 5.1.4). For towers with exponentials the claim is only as complete as §7.3: it rests on the Ch. 9 route and the unproved p.255 assertion (G1). This is why D7 claims totality only for log towers (review L-1). |
| No pseudocode for the top-level recursion | pp.136, 156–157 | **B** | Recursion down the tower is described only in prose. |
| Tower legitimacy | p.134 | **B/C** | Either integrate each log/exp argument recursively and apply Thms 5.1.1 or 5.1.2 (p.130), or use the Ch. 9 structure theorems, "in general more efficient". |
| Thms 5.1.1, 5.1.2 | p.130 | **A** | Primitive / hyperexponential is a monomial with no new constants ⇔ its derivative is not a derivative / not a log-derivative of a `k`-radical. The project has the forward directions as H2a, H2b (transcendence assumed). |
| HermiteReduce, Thm 5.3.1 | pp.138–139 | **A** | Any monomial; extended Euclid only. |
| Lemma 5.6.1 | p.147 | **A** | Residues equal `Σ cᵢ·ν_p(uᵢ)`. |
| Lemma 5.6.2 | p.148 | **A, with a slip** | Needs `Const(k)` algebraically closed. The proof cites Thm 5.5.1 where 5.5.2 fits, and writes `k` for `k(t)`. Our H7 fills the first point. |
| Thm 5.6.1, residue criterion | p.149 | **A** | (ii): an elementary integral forces `r_n ∈ k` and `f − g ∈ k[t]`. (iii): minimality of the constant extension, which also completes Thm 2.4.1(iii). |
| ResidueReduce (Rothstein–Trager) | p.151 | **A** + oracles | Needs factoring in `k[z]` and gcds over `k(α)`. |
| ResidueReduce (Lazard–Rioboo–Trager) | p.153 | **B** | Subresultants. Leading-coefficient invertibility is cited to Ex. 2.7(b). Mathlib has no subresultants. |
| Thm 5.7.1 (reduced integrands) | p.155 | **A** | Specialized Liouville: log terms come only from special polynomials. |
| Thm 5.8.1, IntegratePrimitivePolynomial; Thm 5.8.2, IntegratePrimitive | pp.157–160 | **A**, relative to limited integration in `k` | A failure of (5.13) `a = Db + (m+1)c·Dt` proves non-elementarity. |
| Thm 5.9.1, IntegrateHyperexponentialPolynomial; Thm 5.9.2 | pp.160–163 | **A**, relative to the RDE in `k` | One RDE `Dvᵢ + i·(Dt/t)·vᵢ = aᵢ` per power `i ≠ 0`. |
| In-field integration §5.12 (recognize derivatives, log-derivatives, log-derivatives of radicals) | pp.175–178 | **B/C** | "Outline". Ex. 4.1, 4.2, 5.4 carry the details. For hyperexponential `t`, it reduces to §7.3. "the structure Theorems of Chap. 9 provide … in some cases the only complete algorithms" (p.175). |

### Ch. 6: the Risch differential equation `Dy + f·y = g` in `k(t)`

Ch. 6 states no computability or algebraic-closure hypothesis. Its
primitive and exponential lemmas silently need no new constants (Thms 5.1.1,
5.1.2): the algorithm headers only say `Dt ∈ k` or `Dt/t ∈ k`. There is no
top-level `RischDE` pseudocode.

| Item | Where | Status | Calls |
|---|---|---|---|
| WeakNormalizer, Thm 6.1.1; RdeNormalDenominator, Thm 6.1.2, Cor. 6.1.1 | pp.181–185 | **A** | Positive-integer roots of a resultant in `k[z]` (unstated). |
| Special denominator, primitive | p.188 | **A** | Trivial: `k⟨t⟩ = k[t]`. |
| RdeSpecialDenomExp, Lemmas 6.2.2–6.2.3 | pp.188–190 | **A**, with an oracle | Decide `α = m·Dt/t + Dz/z` (`z ∈ k*`, `m ∈ ℤ`): the parametric log-derivative problem (§7.3). |
| Degree bound, base case `D = d/dx` (RdeBoundDegreeBase, Cor. 6.3.1) | p.199 | **A/B** | Fully computable. |
| RdeBoundDegreePrim, Lemmas 6.3.2–6.3.3 | pp.194–198 | **A**, with oracles | Limited integration in `k`; log-derivative recognition in `k`. |
| RdeBoundDegreeExp, Lemma 6.3.4 | p.200 | **A**, with an oracle | §7.3 again. |
| SPDE, Thm 6.4.1 | pp.202–203 | **A** | Needs a finite bound. |
| PolyRischDENoCancel1/2, Lemma 6.5.1 | pp.206–209 | **A** (prose) | NoCancel2 can hand an RDE in `k` back. |
| PolyRischDECancelPrim | pp.211–212 | **B** (prose proof) | Log-derivative recognition in `k`; integration in `k[t]`; RDE in `k`. |
| PolyRischDECancelExp | pp.212–213 | **B** (prose proof) | §7.3; integration in `k[t, t⁻¹]`; RDE in `k`. The free constant of integration must be searched. This is our observation; the book does not discuss it. |

### Ch. 7: parametric problems

| Item | Where | Status | Notes |
|---|---|---|---|
| Parametric RDE (`Dy + f·y = Σ cᵢ·gᵢ`, constant `cᵢ`) | pp.217–245 | **B** | No top-level `ParamRischDE` pseudocode and no overall theorem. |
| ParamRdeNormalDenominator, Thm 7.1.1, Cor. 7.1.1 | pp.218–219 | **A** | Only part (i) of Thm 6.1.2 generalizes. |
| LinearConstraints, Lemma 7.1.1 | p.223 | **A** | |
| ConstantSystem, Lemma 7.1.2 | pp.224–225 | **A** | Termination only asserted (easy: the first non-constant column moves right). |
| ParSPDE, Thm 7.1.2 | pp.230–231 | **A** | |
| Special denominators, degree bounds, NoCancel1/2 | pp.220–240 | **B** | Prose over the Ch. 6 lemmas. Same oracles as Ch. 6. |
| Liouvillian cancellation, `b ∈ k` | pp.240–242 | **B** | Coefficient by coefficient, a parametric RDE in `k`. Complete relative to that oracle. |
| Limited integration: Thm 7.2.1, Cor. 7.2.1, LimitedIntegrateReduce | pp.245–248 | **A** | |
| Limited integration: finishing step | pp.249–250 | **B** | Via the parametric RDE with `c₀ = 1`. No `LimitedIntegrate` pseudocode. |
| **Parametric logarithmic derivative §7.3** | pp.250–255 | **C** | "This method is not a complete algorithm since it may fail to determine m/n" (p.251). The algorithm is titled "Parametric Logarithmic Derivative Heuristic" and may return "failed" (p.253). The structure theorems "provide the only known complete solution" (p.251). The generalized Lemma 7.3.1 is Ex. 7.1, unproved. The structure-theorem route (p.255) needs `f = Dg` with `g` in a known elementary extension; that this "turns out always to be the case" is asserted, not proved (*unverified*). |

### Ch. 9: checking the tower

| Item | Where | Status | Notes |
|---|---|---|---|
| Rosenlicht Thm 9.2.1, Cor. 9.2.2 | p.280 | **A** | Kähler differentials (§9.1). Thm 9.1.1 is an exercise (routine). |
| Risch structure Thm 9.3.1 | p.283 | **A** | `K` elementary over `(C(x), d/dx)` with `Const(K) = C`: `Dv = Du/u` forces a ℚ-linear relation among the logs and exponents. |
| Cor. 9.3.1, (9.8) and (9.9) | p.284 | **A** | `Da/a` is a derivative in `K` ⇔ (9.8) has a solution in ℚ. `Db` is a log-derivative of a `K`-radical ⇔ (9.9) has a solution in ℚ. |
| The check for a new log/exp | p.285 | **A**, given oracles | It uses Thms 5.1.1–5.1.2 (iff). It needs a ℚ-basis of `C` containing 1 ("The integration algorithm requires an explicitly computable constant field", footnote, p.285). "Projecting that system on 1" gives only a necessary condition unless every basis coordinate is used. For us `C = ℚ`, so this does not arise. |

### Gaps that matter for us

- **G1. The parametric logarithmic derivative problem (§7.3) has no
  complete algorithm in the book.** The exponential case needs it three
  times:
  - RdeSpecialDenomExp (p.190);
  - RdeBoundDegreeExp (p.200);
  - PolyRischDECancelExp (p.213).

  So does log-derivative recognition for hyperexponential `t` (p.176). The
  structure-theorem route (Ch. 9) is complete for *its* question (is `Db` a
  log-derivative of a `K`-radical?). The RDE needs a different question:
  given an arbitrary `α ∈ k`, is `α = m·Dt/t + Dz/z`? Reducing that
  question to Ch. 9 rests on the unproved claim on p.255.

  Consequence: for towers containing exponentials, the book gives no proved
  complete RDE. **This ADR does not claim totality for exponentials**
  (D7, R1).
- **G2. No top-level pseudocode, no overall theorems** for `RischDE`,
  `ParamRischDE`, `LimitedIntegrate` and the tower recursion. The pieces are
  proved; assembling them is ours.
- **G3. Prose-only proofs** for CancelPrim, CancelExp, the parametric
  special-denominator and degree-bound routines, and NoCancel1/2. They are
  probably correct, but each becomes a real proof task.
- **G4. Small issues.**
  - Lemma 5.6.2 cites the wrong Liouville theorem.
  - Lemma 6.3.2 says `f ∈ k(t)` where `f ∈ k` is meant (*unverified*
    intent).
  - Lemma 6.1.1 assumes `f ≠ 0` but is used without it; the case `f = 0`
    follows from Thm 4.4.2.
  - ConstantSystem's termination is only asserted.
  - CancelExp leaves the free integration constant implicit.
  - Ch. 9 projects only on the basis element 1 (p.285).
  - The same projection on p.255 is said to give "the same rational
    solutions as (7.44)"; that holds only if every basis coordinate is used
    (review L-2). Harmless for `C = ℚ`.
- **G5. Subresultants.** Lazard–Rioboo–Trager (p.153) is the practical
  version, and Mathlib has no subresultant theory. D5 avoids needing it.

## Decisions

### D1. The input class and its two readings

The input is an exp/log tower *descriptor* over `ℚ(x)`, `x′ = 1`. Each step
is `log u` or `exp b`, with `u` or `b` an executable element of the previous
level. There are no algebraic steps, no tangents and no nonlinear
monomials; complex exponentials cover `tan` and `arctan`.

The descriptor has two readings, as in Phase 1 (ADR 0002, formal-spec §3.4):
- **Computation**, over `ℚ` (decidable equality).
- **Meaning**, in every *realization* (D2) over an algebraically closed `C`
  of characteristic 0. `AlgebraicClosure ℚ` and `ℂ` are corollaries.

Why not state results over the `ℚ`-tower:
- S7 over `ℚ(x)` is the wrong notion. `Test/SqrtTwo.lean`:
  `1/(x² − 2)` is S8 but not S7.
- Over `C`, the constants of a regular tower are `C`, hence algebraically
  closed. So H7 and H8 give the plain meaning, S7 ⇔ S8.

### D2. Realizations, not a recursive model type

A **realization** of a descriptor `T` in a differential field `L` with
`[Algebra C L]` consists of (as elaborated in P0):
- a ring hom `ρ` from the top level `Lvl n` into `L` with `ρ (D a) = (ρ a)′`
  (`ρ` fixes `ℚ` automatically, being a ring hom);
- `C` consists of constants, and **every constant of `L` is in `C`**;
- generation: `IntermediateField.adjoin C (range ρ) = ⊤`.

The constants fields were missing from the first draft; see "P0 results".
`ρ` is a field hom, hence injective. On a regular tower, algebraic
independence of `ρ x, ρ t₁, …, ρ tₙ` over `C` is a lemma
(`Realization.algebraicIndependent`), not a field; see "P0 review
follow-ups", item 2.

Headline statements quantify over all realizations, as Phase 2's statements
quantify over abstract `E` (ADR 0004 D3). Non-vacuity is a separate theorem:
every regular descriptor has a realization. It is built by iterating
`MonomialExt` over `RatFunc C` and transported by H1.

This avoids a dependent recursive type with recursively defined
`Differential` instances. Those instances are global and would need
sign-off one by one.

The promise of no new instance concerns **global** instances only. Local
instances inside a proof (`letI : Differential (Lvl n) := ⟨T.D⟩`,
`letI := ρ.toAlgebra`), used to apply library lemmas stated for
`[Differential F]`, are approved (lead, 2026-10-30). They do not escape the
proof and change no statement's meaning.

### D3. The executable representation

Level `n` is a computable field `Lvl n` (named `Elem T n` in the first
draft; the carrier does not depend on `T`, see "P0 results"):
- `Lvl 0` is reduced fractions over `Risch.Poly ℚ`;
- `Lvl (n+1)` is reduced fractions over `Risch.Poly (Lvl n)`;
- "reduced" means a monic denominator, coprime to the numerator.

The tower fixes only the derivation `T.D : Derivation ℤ (Lvl n) (Lvl n)`, a
value and not a `Differential` instance.

Each level carries:
- computable `Field`, `BEq` and `LawfulBEq` instances. *Revised after P1:*
  the field axioms are proved one by one through the injective map to the
  noncomputable model. `Function.Injective.field` is unusable here: it takes
  that map as data, so the instance is not computable, and elaboration took
  over 5 minutes;
- a computable derivation;
- a ring equivalence to `RatFunc (model of level n)` that commutes with the
  derivation.

Uniqueness of reduced forms makes `=` semantic at every level. This avoids
`RatFn`'s representational equality (CLAUDE.md), so no `Equiv` is needed
above level 0.

**Role after P1 (lead, 2026-10-30).** `Lvl n` is the representation of the
*verified reference algorithm* and of all specifications. It must run only
on small examples. Real use goes through a separate fast, unverified
producer on the flat representation (integer polynomials `IPoly n`, S18–S22,
after P1b), whose answers are checked by the verified Kronecker checker over
the same data. No equivalence between
producer and reference is needed for soundness. P1's measurements are in
"P1 results and the revised plan".

### D4. The tower check is part of the algorithm (Cor. 9.3.1)

`checkTower T` runs Bronstein's p.285 procedure, level by level:
- for a new `log u`, decide (9.8): is `u′/u` a ℚ-combination of the earlier
  logs' derivatives and the earlier exponents' derivatives, up to a
  derivative?
- for a new `exp b`, decide (9.9).

Over `C = ℚ`, each test is a linear system over `ℚ`: Lemma 7.1.2, then
linear algebra. The outcomes:
- If the check passes, it returns a proof object `IsRegular` for every step,
  in every realization.
- If it fails, it returns the relation found. The descriptor is then
  rejected: `invalidTower` with a witness that some step adds a constant or
  is algebraic. This is never a statement about the integrand.

The realization's constants are `C`, not `ℚ`. Over `C` the relevant (9.8)
and (9.9) systems have the same coefficients, which lie in `ℚ`, so their
solvability in `ℚ` is unchanged. Thm 9.3.1 holds for any `C`, so one ℚ-run
certifies every realization.

Proving Thm 9.3.1 (p.283) needs either:
- Rosenlicht's Thm 9.2.1 via Kähler differentials (Mathlib has
  `KaehlerDifferential`), or
- a direct Liouville-style argument (*unverified* that one exists in the
  sources).

**Decided (Q3):** the Phase 3 exit takes `IsRegularTower T` as a
hypothesis; `checkTower` (P7) is a separate milestone after the exit. Since
P0, `IsRegularTower` is defined over `ℚ`, on the executable top level ("no
new constants"; transcendence holds by construction). The transfer to `C`
described above moves into `exists_realization` (P3), via Kolchin II.1
Cor. 2 (p.88); see "P0 review follow-ups", item 3. The completeness
hypotheses are then those PLAN.md's exit already names: decidable constants,
regular tower.

### D5. Algebraic residues: root-sum results with carried evidence

Phase 1 returned `needsAlgebraicExtension` for algebraic residues. A tower
integrator cannot stop there: `∫ 1/(x² − 2)` is elementary (over `C`), and
totality would fail on the simplest inputs. Proposal:
- **Output.** The positive result may contain *root sums* `(R, S)` with
  `R ∈ ℚ[z]` and `S ∈ Lvl n[z]` (coefficients in the top level, which contains `t`). They
  mean `Σ_{α ∈ C, R(α) = 0} α·log S(α)`.
- **Production.** Producer code may compute them however it likes
  (Lazard–Rioboo–Trager in `#eval`).
- **Soundness evidence** (revised after review H-2, and again after P1b).
  Everything is integer polynomials (S18). Each root sum carries:
  - `R ∈ ℤ[z]`;
  - `S, A ∈ ℤ[x, t…][z]` and `B ∈ ℤ[x, t…]` with `S·A − B = R·Q`, so
    `A(α)/B` inverts `S(α)` at every root (and `B ≠ 0`);
  - the **reduction** `e·z·δS·A = g + R·H` with `g` of `z`-degree `< deg R`
    (`δ` the scaled derivation, `e ∈ ℤ`), *given* by the producer.

  The trace is then `Tr_R(z·D S·S⁻¹) = (Σᵢ pᵢ·gᵢ)/(e·σ·B)`, with `pᵢ` the
  power sums of `R`, computed in the kernel from `R` (Newton; a small
  rational computation). All three conditions are integer polynomial
  identities checked by Kronecker evaluation (S22). The kernel does no
  polynomial division and no gcd.
- **Soundness proof.** `ρ` and `z ↦ α` transport the identity to any
  realization, because a trace is the sum over the roots of `R` with
  multiplicity, and `α` is a constant. This needs **no regularity** and does
  **not** use the Rothstein–Trager theorem in the realization. (That route
  needs `ρ(tₙ)` to be a monomial over `C·ρ(Lvl (n−1))`, i.e. regularity.)
- **Completeness evidence**, for display and for totality: polynomial
  identities modulo `R` showing `S(α, ·) = gcd(a − α·Dd, d)` for every root:
  - divisibility quotients;
  - a Bézout identity `A·(a − z·Dd) + B·d ≡ S (mod R)`.
- **Completeness proof.** The Rothstein–Trager theorem in `k(t)` shows the
  producer always finds such a certificate on class A. That theorem is
  Thm 5.6.1 together with the Thm 2.4.1 argument; it is Phase 2's optional
  task 12, now required for totality.

The kernel only multiplies and compares (ADR 0003 §6). No subresultant
theory is needed (G5).

### D6. Results and certificates

```lean
inductive RischResult {n : ℕ} (T : Tower n) (f : Lvl n) where   -- as elaborated in P0
  | integral (c : TowerIntegralCert T f) (h : checkTowerIntegral T f c = true)
  | notElementary (c : NonElemCert n T f) (h : checkNonElem c = true)
  | unknown (r : UnknownReason T)
  | invalidTower (w : TowerRelation T)           -- D4; from P7 on

inductive UnknownReason {n : ℕ} (T : Tower n) where   -- revised, review M-1
  | parametricLogDeriv (m : ℕ) (hm : m + 1 ≤ n) (f w : Lvl (m + 1))
      -- G1: the §7.3 heuristic (p.253) returned "failed" on (f, w = Dθ/θ)
      -- over level m + 1 = k(t)
  | internalError          -- producer bug; proved impossible, as in Phase 1
```

- **Positive certificate:** the rational part `v`, rational logs
  `(cᵢ, uᵢ)` and root sums (D5). It is checked by one derivative identity
  in the tower, by cross-multiplication and without gcds, generalizing
  `checkIntegral`. Its soundness gives the Liouville form in every
  realization, and H8 turns that into `HasElementaryIntegral`.
- **Negative certificate:** a tree that mirrors the decision steps, with
  local evidence at each node:
  - the residue criterion: a coefficient of the monic resultant factor with
    nonzero derivative (Thm 5.6.1(ii));
  - (5.13) or an RDE with no solution in the degree bound: the bound
    computation, plus an inconsistency vector for the bounded linear
    system;
  - "recursively not elementary in `k`": a subtree.

  `checkNonElem` has a soundness theorem proved once. Per-example negative
  theorems are then `checkNonElem c = true` by `decide +kernel`, plus that
  lemma.
- **Phase 4 boundary.** PLAN.md places the certificate language there. This
  ADR moves the *formats and checkers* into Phase 3, because the soundness
  proofs and the checkers are the same work. The *paper, benchmarks and
  release* stay in Phase 4.

### D7. Totality: proved for log towers, not claimed for exponentials

- **Class A (log towers).** Every step is a logarithm. The path needs:
  - Hermite (A);
  - the residue criterion (A);
  - IntegratePrimitive (A, given limited integration in `k`);
  - limited integration (A/B, via the parametric RDE);
  - RDE, primitive cases (A/B). Its oracles are limited integration,
    log-derivative recognition and integration in `k`. For primitive `t`
    these recurse down the tower, with no §7.3 (p.176).

  So `unknown` is provably impossible on class A, after the B items are
  proved (G3).
- **Class B (towers with exponentials).** The algorithm is sound, and it
  returns `unknown (.parametricLogDeriv m hm g w)` only with an instance on
  which the §7.3 heuristic fails (`risch_unknown_spec`; review M-1). We
  claim no totality. Closing G1 is research item R1.

This **changes the PLAN.md Phase 3 exit**: "the full exp/log tower class"
becomes class A for totality and class B for soundness. Accepted by the lead
(Q1); PLAN.md updated.

## Definitions needing sign-off

None of these is in `Risch/DifferentialAlgebra/`. But S10–S13 fix what the
headline theorems mean, and S14–S16 are certificate language
(`Risch/Certificate/`). So all need sign-off. **No new global
`Differential` instance is proposed** (D2): executable levels have a
computable derivation *function*, and models use the existing `MonomialExt`
instances. Local `letI` instances inside proofs are approved (D2).

| # | Definition | Sanity tests (negative controls in bold) |
|---|---|---|
| S10 | `Step n` (`log u` with a proof `u ≠ 0`, or `exp b`; `u, b : Lvl n`); `Tower : ℕ → Type` (`base`, `snoc T s`); `Tower.IsLogTower` | `log x`; `exp(x²)`; `log log x`; **`log 0` rejected by construction**; `logX.IsLogTower` by `trivial`, **`¬ gauss.IsLogTower`** |
| S11 | `Frac K` (reduced `RatFn K`, a subtype), `Lvl n`, `Lvl.up`, `Lvl.x`, `Lvl.t`, `Lvl.gens`; `Model n` (iterated `RatFunc`), `toModel : Lvl n ≃+* Model n`; `Tower.D` | `x′ = 1`; `(log x)′ = 1/x`; `(exp(x²))′ = 2x·exp(x²)`; `(log log x)′ = 1/(x log x)`; **`(log x)′ ≠ 0`**; **`1/2 ≠ 2/4` cannot occur (reduced)**; `toModel` commutes with `D` on random tests; `Lvl (n+1) = Frac (Lvl n)` and its `Field` instance hold by `rfl` (**`Lvl (n+1) = Lvl n` by `rfl` is rejected**). P2 must also provide `CharZero (Lvl n)` (instance search does not find it) and a `ratCast` passed to `Function.Injective.field` that agrees with `toModel` (review L-3) |
| S12 | `Realization T C L` (D2, with the P0 fields; no independence field) | exists for regular towers (`exists_realization`); generators independent over `C` on regular towers (`Realization.algebraicIndependent`); two realizations of `log x` are isomorphic; **over `C` algebraic over `ℚ`, a realization forces regularity** (`isRegularTower_of_realization`; so `log x, log(x²)` has none over `AlgebraicClosure ℚ`; exercises the `constants` field); **over `C = AlgebraicClosure (RatFunc ℚ)`, the irregular `log x, log(x²)` has a realization (`t₂ − 2t₁ ↦ X`), so regularity must be a hypothesis** (review H-1, L-4; replaces the false `√2` test and the weak "`t` not sent to a constant" test) |
| S13 | `IsRegularTower T` (every `a : Lvl n` with `T.D a = 0` is rational); `TowerRelation T` (a new constant, with proofs); `checkTower` (P7) | `log x`, `log log x` regular; **`log x`, `log(x²)`: `t₂ − 2t₁` is a new constant**; **`exp(log x)`: `t₂/x` is a new constant**; **`log(exp x)` irregular** |
| S14 | `TowerIntegralCert T f` (`v`, rational logs `(cᵢ, uᵢ)`, root sums), `checkTowerIntegral` | `∫ 1/(x log x)`; `∫ exp(x)·(1 + x)`; **wrong `v` rejected**; **the "`c = 0` hack" rejected**: a log term `(0, u)` or `(c, 0)` (both contribute 0, since `logDeriv 0 = 0`) is refused, so every displayed term means what it shows (review L-5). Checker soundness needs no regularity (D5) |
| S15 | `RootSum n` (`R : Poly ℚ`, `S : Poly (Lvl n)` in `z`, evidence) and `RootSum.eval` (sum over the roots of `R` in `C`, with multiplicity) | `∫ 1/(x² − 2)` with `R = 8z² − 1`; **evidence for the wrong `S` rejected**; **an `R` with a root that is not a residue rejected**; **a non-squarefree `R` rejected** (`eval` counts multiplicity); **`R = 0` rejected** (no roots, value 0); **`S` not invertible mod `R` rejected** (`S(α) = 0` would contribute 0) (review L-5) |
| S16 | **Not signed off** (review M-2). P0 placeholder: `NonElemCert n T f` (`residue`, `rde`, `down` to the prefix tower), `checkNonElem`, soundness with `IsRegularTower T`. Redesign in task P7.5, with its own sign-off | `exp(x²)` (Gaussian, agrees with H6c); `1/log x`; `exp(x)/x`; **`¬∫ log(log x)`**, where (5.13) fails in `ℚ(x)(log x)` (needs a node above level 0); **the certificate tree for an integrable `f` cannot check** (mutation tests) |
| S17 | `RischResult T f` (constructors carry the checker's `= true` proof), `UnknownReason T` (`parametricLogDeriv` carries the failing instance), `PLDOutcome`, the spec `paramLogDerivHeuristic`, `TowerRelation` | `unknown` is never returned on class-A corpus inputs; **`internalError` unreachable on regular towers** (proved); **every `unknown` on an exp tower cites an instance on which the p.253 heuristic fails** (`risch_unknown_spec`) |
| S18 | **Draft (after P1b), not signed off.** `IPoly n`: integer polynomials in `x, t₁, …, tₙ` as nested lists (`IPoly 0 = List Int`, `IPoly (n+1) = List (IPoly n)`), lowest degree first, not canonical; `IExpr n`: expressions `p | add | sub | mul` over them, with evaluation `ev`, 1-norm bound `nm` (`‖ab‖ ≤ ‖a‖‖b‖`) and degree bounds `dg` | `(x+1)(x−1) = x²−1` and `(t+x)² = t² + 2xt + x²` by `ident`, decided by the kernel; **`IPoly 1 = Lvl 1` by `rfl` rejected** |
| S19 | **Draft, not signed off.** `IPoly.toLvl n : IPoly n → Lvl n` (`x ↦ Lvl.x`, `tᵢ ↦` the `i`-th generator); `IExpr.denote` compositional (`+ − *` in `Lvl n`). Not a ring hom: lists are not a ring | `oneOverX.denote = 1 / Lvl.x 1` |
| S20 | **Draft, not signed off.** `ScaledI T`: `σ` with `toLvl σ ≠ 0`, `δ : IPoly n → IPoly n` with `toLvl (δ p) = toLvl σ · T.D (toLvl p)`; `Tower.scaledI` computable from the tower (denominators cleared to integers); `IExpr.δ` by linearity and Leibniz, with `denote (e.δ S) = toLvl σ · T.D (denote e)` | as for the earlier S20: `log x`: `σ = x`, `δ t = 1`; Gaussian: `δ θ = 2xθ`; **`δ t ≠ T.D t` on `log x`** |
| S21 | **Draft, not signed off.** The readable integrand language `FExpr n`: `x`, `t i`, integer constants, `+ − * /`, `^ k`; `denote : FExpr n → Lvl n`; `numDen` (numerator and denominator as `IExpr`s, nothing expanded); `wellDefined` (every denominator nonzero, by evaluation) | **a zero denominator (`1/(x − x)`) is rejected** |
| S22 | **Draft, not signed off.** The Kronecker check `ident lhs rhs` (its own bound computation: `M = nm lhs + nm rhs`, `N = 2^(log₂ M + 2)`, points from `dg`); `nonzero`; `Packed` evidence (one `Nat`; format fixed in P12); `RootSumK` (D5 data with `g`, `H`); `checkDerivK`, `checkRootK`, `checkTowerIntegralK`, and the **end-to-end soundness theorems**: check `= true` → the identity in `Lvl n`, and in every realization (`checkDerivK_sound(_real)`, `checkRootK_sound(_real)`, `checkTowerIntegralK_sound(_real)`, `checkTowerIntegralK_hasElementaryIntegral`). Internal lemmas (not for sign-off): `ident_sound`, `nonzero_sound`, `IExpr.denote_δ` | **`x = 2` rejected by `ident`, though naive evaluation at `x = 2` agrees** (shows the bound computation matters); **zero polynomial with trailing zeros is not `nonzero`**; `∫ 1/x = t` and `= t + 1` accepted, **`= 2t` rejected**; the P1b root sum for `∫ 1/(x(t² − 2))` accepted, **perturbed `B`, perturbed `g`, wrong integrand rejected**; **the integrand cannot be packed** (type error); **`RootSumK.eval` needs `CharZero C`** |

S18–S22 are elaborated with `sorry` in `~/scratch/p2k/FlatK.lean`
(appendix B): no errors, 67 `sorry` warnings; the six Kronecker tests that need
no tower are decided by the kernel. Negative controls
(`~/scratch/p2k/FlatKNeg.lean`): five, each rejected at its own line. **S14
and S15 are revised by S22** (certificate data are integer polynomials and
packed evidence) and need sign-off again with S22. The earlier
CompPoly-based draft of S18–S20 is superseded.

The evidence records inside `RootSum`, `ResidueEvidence` and `RdeEvidence`
are placeholders in P0. Sign-off covers the shape of S15 only; its exact
fields come back for sign-off with P5. S16 is not signed off (P7.5).

## Headline statements (sign-off)

**Elaborated in P0** (2026-10-30) with `sorry` proofs, against the pinned
Mathlib and the current library; the full scratch file is in the appendix.
Names are proposals.

```lean
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

theorem checkTowerIntegral_sound {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    (h : checkTowerIntegral T f c = true) (ρ : Realization T C L) :
    ρ.ρ f = (ρ.ρ c.v)′ + (c.logs.map fun p => (p.1 : L) * Differential.logDeriv (ρ.ρ p.2)).sum
      + (c.roots.map (RootSum.eval ρ)).sum

-- review H-2: regularity needed
theorem checkNonElem_sound {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {f : Lvl n}
    {c : NonElemCert n T f} (h : checkNonElem c = true) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)

-- review H-1
theorem isRegularTower_of_realization {n : ℕ} {T : Tower n} {C L : Type u} [Field C]
    [CharZero C] [Algebra.IsAlgebraic ℚ C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) : IsRegularTower T

def RischResult.Holds {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L) :
    RischResult T f → Prop
  | .integral _ _ => HasElementaryIntegral L (ρ.ρ f)
  | .notElementary _ _ => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  | .invalidTower _ => ¬ IsRegularTower T
  | .unknown _ => True

theorem risch_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch T f).Holds ρ

theorem Realization.algebraicIndependent {n : ℕ} {T : Tower n} (hreg : IsRegularTower T)
    (ρ : Realization T C L) : AlgebraicIndependent C (fun i => ρ.ρ (Lvl.gens n i))

theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r

-- review M-1, class B
theorem risch_unknown_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (r : UnknownReason T) (h : risch T f = .unknown r) :
    ∃ m hm g w, r = .parametricLogDeriv m hm g w ∧
      paramLogDerivHeuristic (T.prefix (m + 1) hm) g w = .failed

theorem risch_ne_internalError {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch T f ≠ .unknown .internalError

theorem exists_realization {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)

/-- Combined headline (lead, 2026-10-30). Proof in P0: the two above. -/
theorem risch_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ

/-- Headline for log towers (review M-1). Proof in P0: the three above. -/
theorem risch_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r

-- P7, separate milestone (Q3)
theorem checkTower_eq_none_iff {n : ℕ} (T : Tower n) :
    checkTower T = none ↔ IsRegularTower T
```

How to read them:
- **Log towers: `risch_correct_logTower` is the headline.** On a regular
  log tower, realizations exist (non-vacuity), the answer is correct in
  every one, and it is never `unknown`. `risch_correct` alone has no
  completeness content: a constant-`unknown` algorithm satisfies it (review
  M-1).
- **Exp towers: `risch_correct` plus `risch_unknown_spec`.** Every
  `unknown` cites an instance `(m, g, w)` on which the spec of Bronstein's
  heuristic (p.253) returns `failed`. *Residual gap:* the theorem does not
  say the instance arose from `f`. An algorithm that always cites one fixed
  failing instance would satisfy it. *Lead's decision (2026-10-30):* close
  it in P7.5 with a checked reduction chain from `f` to the instance, so that
  `∫ f` is elementary iff the instance is solvable (`risch_unknown_sound`,
  "Acceptance and the M-1 decision"). The fallback, if that proves
  disproportionate, is the per-example caveat.
- `risch_sound` takes `IsRegularTower T`. Without it, an irregular tower can
  have realizations when `C` has transcendentals (S12), and until P7
  `risch` does not detect them. Over `C` algebraic over `ℚ`, a realization
  already forces regularity (`isRegularTower_of_realization`).
- Which side needs regularity (review H-2): `checkNonElem_sound` does,
  because a negative certificate is about the abstract tower and the
  transfer to `L` needs `C ⊗_ℚ ρ(Lvl n) → L` injective.
  `checkTowerIntegral_sound` does not, by the trace route of D5.
- The `invalidTower` case is immediate, because `TowerRelation` carries its
  proofs. Until P7, `risch` does not return `invalidTower`.
- `.integral` gives S7 (same constants) because `L`'s constants are `C`,
  which is algebraically closed (H8). `.notElementary` gives ¬S8, the
  stronger negative.

**Supporting statements** (these fix the interfaces):

- Thm 5.6.1(ii) in `k(t)`.
- Rothstein–Trager in `k(t)` (S15).
- Thm 5.7.1.
- Thm 5.8.1 relative to a limited-integration *specification*.
- Thm 5.9.1 relative to an RDE specification.
- Cor. 9.3.1.
- Correctness of each RDE stage, as a spec over the model `RatFunc K`.

Each algorithm is a spec-level noncomputable function or relation on the
model, plus an executable twin and an agreement lemma (CLAUDE.md:
executable code and specifications are separate).

## Exit criteria

**Milestone `v0.4` (log towers).** P0–P6, P8–P10 and P12–P13 restricted
to class A (P7 is after the exit, per Q3; P11, exp-case RDE, is not
needed):
- `risch_correct_logTower` (hence `risch_sound`, `exists_realization`
  (P3) and `risch_ne_unknown_of_logTower`), with `IsRegularTower T` as a
  hypothesis;
- the class-A corpus passes;
- positive and negative per-example theorems: `∫ 1/(x log x)`, `∫ log x`,
  `¬ ∫ 1/log x` (with `log x` the only step; via `li`);
- no `sorry`; three axioms only.

**Phase 3 exit (proposed).**
- `v0.4`;
- `risch_correct` on all regular exp/log towers, including
  `exists_realization` (P3) (lead, 2026-10-30);
- the exponential pipeline P11, sound, with `risch_unknown_sound`: every
  `unknown` carries a checked reduction chain from `f` to an instance on
  which the p.253 heuristic fails, and `∫ f` is elementary iff that
  instance is solvable (lead, 2026-10-30; fallback per the M-1 decision);
- per-example theorems through the algorithm: the Gaussian (agreeing with
  H6c), `exp(x)/x`, and `exp(x)(1 + x)` positive. `sin x / x` is optional
  and not in the exit (Q4): it needs `i` in the base;
- the full corpus has no `internalError`, and every `unknown` is logged.
- **The practical tool (lead, 2026-10-30, option 1).** The headline
  theorems above are about the *reference* algorithm `risch` on `Lvl n`.
  The practical tool is the fast producer (P14) plus the verified checker
  over integer data (`IPoly n`, S18–S22; P12). It is documented as **sound**: every answer it
  returns passed the checker. Its **completeness is measured on the
  corpus, not proved**. The README keeps the two distinct.

R1 (closing G1) is not an exit requirement.

**Milestone after the exit: tower check.** P7: `checkTower`,
`checkTower_eq_none_iff`, and `risch` returning `invalidTower`, which drops
the `IsRegularTower` hypothesis from the totality theorems.

## Ordered tasks

"Weeks" means focused person-weeks, as in ADRs 0003 and 0004. Each task
ends with:
- `lake build` green;
- the axiom audit and import check passing;
- `Test/` sanity tests with negative controls;
- lemma-map rows.

| # | Task | Depends on | Exit criterion | Size | Weeks |
|---|---|---|---|---|---|
| P0 | Elaborate the statements with `sorry` in scratch; sign-off on S10–S17 and the headlines; Q1–Q5 answered | — | approved | — | — (elaborated 2026-10-30; Q1–Q4 decided; sign-off pending) |
| P1 | **Spike:** `Lvl` for two levels (`ℚ(x)(log x)`); computable field; compiled timing of normalization | P0 | **done 2026-10-30**; see "P1 results" | ~600 | 2–3 |
| P1b | **Kernel spike:** `decide +kernel` timing of the flat derivative check and a root-sum check at levels 1 and 2, at producer sizes; growth of unreduced flat data | P1 | **done 2026-10-30: go with the Kronecker checker**; see "P1b results" | ~400 | 1–2 |
| P2 | `Tower`, `Lvl n` for all `n`, derivation, `toModel`, `CharZero (Lvl n)` and a compatible `ratCast` (S10, S11; review L-3). The reference representation, run only on small examples: normalization uses the remainder-only division (`CompPoly.CPolynomial.modByMonicRemainderOnly`, with its agreement lemma `modByMonicRemainderOnly_eq_modByMonic`) and an exact-division routine, not `CPolynomial.mod`/`div`, which compute full quotients by general multiplication (P1). Tests above level 1 are proofs, not evaluations. Note (review L-7): stating lemmas on `Model` through the `RatFunc` API may meet the `Algebra ℤ (RatFunc K)` diamond (`notes/mathlib-diamond.md`), though instance search on `Model (n+1)` does not | P1 | S11 tests | ~1,200 | 4–6 |
| P2f | **Integer flat representation and checker core (S18–S22, sign-off first):** `IPoly`, `IExpr`, `IPoly.toLvl`, `Tower.scaledI` and `IExpr.denote_δ`, `FExpr` and `numDen`; the Kronecker lemmas (`ident_sound`: balanced base-`N` digits, covering the checker's own bounds; `nonzero_sound`); `checkDerivK` and `checkRootK` with end-to-end soundness | P2, P1b | proved; S18–S22 tests | ~1,200 | 4–5 |
| P3 | `Realization`, `exists_realization` (iterated `MonomialExt`, H1 transport), including the base change: no new constants over `ℚ` implies none over `C`; `Realization.algebraicIndependent`. Both rebuilt on Phase 2's `eq_zero_of_sum_const_mul` (T14; Kolchin II.1 Cor. 1), no Wronskian; see follow-ups, item 3 (S12) | P2 | proved; S12 tests | ~1,200 | 4–6 |
| P4 | Hermite reduction in `k(t)` (Thm 5.3.1): spec, executable, agreement | P2 | proved; tests on `ℚ(x)(log x)` | ~900 | 3–5 |
| P5 | Rothstein–Trager in `k(t)`, Thm 2.4.1 (task 12), root-sum evidence (D5, S15); residue criterion Thm 5.6.1, Lemmas 5.6.1–5.6.2, Thm 5.7.1 | P4 | proved; S15 tests | ~1,800 | 6–9 |
| P6 | Linear algebra over `ℚ` with certificates (rank/inconsistency vectors); ConstantSystem (Lemma 7.1.2) | P2 | proved; tests | ~700 | 2–4 |
| P7 | *After the exit (Q3).* Structure-theorem check: Thm 9.3.1 (via 9.2.1 / Kähler, or direct), Cor. 9.3.1, `checkTower` (D4, S13); converses of H2a/H2b (Thms 5.1.1–5.1.2) | P3, P6 | proved; S13 tests | ~2,000 | 8–14 |
| P7.5 | **Redesign the negative certificate tree (S16), before P8** (review M-2). Node kinds for: (a) RDE and parametric-RDE non-existence in `k`, including PolyRischDECancelPrim's recursive `RischDE(b, lc(c))` (p.212) and NoCancel2's hand-back; (b) limited-integration non-existence, e.g. IntegratePrimitive's (5.13) failure (p.158); (c) negative answers of recognition oracles inside degree bounds (RdeBoundDegreePrim, ParamRdeBoundDegreePrim, pp.198, 228); coefficients in `k`, with ConstantSystem (pp.224–225) only as the last step; every node tied to `f` by its evidence (normal denominator, bound, SPDE data with Bézout evidence, ADR 0003 §6). Sanity test above level 0: `¬∫ log(log x)`. **Also (M-1 decision):** the `unknown` evidence, a checked reduction chain from `f` to the cited parametric-log-derivative instance, reusing the reduction nodes, with `risch_unknown_sound` elaborated. The task must produce an implementation estimate for this chain; if disproportionate, report (fallback: the per-example caveat) | P0 | design written; statements elaborated; estimate; **its own sign-off** | — | 2–3 (design only) |
| P8 | RDE, shared stages: weak normalization, normal denominator, SPDE, NoCancel1/2, base-case bound (Thms 6.1.1–6.1.2, 6.4.1, Lemma 6.5.1, Cor. 6.3.1) | P4, P6 | proved; tests over `ℚ(x)` | ~1,800 | 6–9 |
| P9 | Parametric RDE, limited integration (Thm/Cor. 7.2.1, LinearConstraints, ParSPDE), primitive cancellation, primitive bounds (Lemmas 6.3.2–6.3.3); CancelPrim (G3) | P8 | proved; tests | ~2,200 | 8–12 |
| P10 | IntegratePrimitive (Thms 5.8.1–5.8.2); top-level recursion with termination; `risch_correct_logTower` | P5, P9 | `v0.4` headlines | ~1,200 | 4–6 |
| P11 | Exponential case: special denominator, bound, CancelExp, the §7.3 heuristic (sound "failed"), IntegrateHyperexponential (Thms 5.9.1–5.9.2) | P10 | sound, as in the exit | ~2,000 | 7–11 |
| P12 | **Moved earlier (after P2f and P1b).** The full positive certificate over integer data (`checkTowerIntegralK`, S22), `NonElemCert` as redesigned in P7.5, checkers, end-to-end soundness. **Compact encoding** of the evidence (`Packed`, one `Nat`, decoded in the kernel); measured on the P1b sizes, including level 2 at `k = 13`, where nested literals took over 120 s to elaborate. The integrand stays readable (`FExpr`). Per-example theorems through the reference algorithm wait for P10/P11 | P2f, P7.5 (negative part) | proved; mutation tests; encoding measured | ~1,800 | 6–8 |
| P13 | Corpus: exp/log smoke set (SymPy's `risch` tests, Bronstein's examples), with licences recorded; run through the practical tool (P14 + checker), completeness measured and logged | P12, P14 | runs; results logged | ~400 | 1–2 |
| P14 | **Fast producer (unverified):** integration on integer flat data (`IPoly n`) with fraction-free gcds (pseudo-remainders, content and primitive part) instead of nested-field arithmetic; emits certificates for the P12 checkers; in the corpus executable. Not part of any proof obligation | P12 | corpus runs; every answer checked | ~2,500 | 4–8 |
| R1 | *Research, not an exit item:* close G1. Step 1 (lead, 2026-10-30): a literature search on the parametric logarithmic derivative problem since Bronstein, starting from `sources/` (Raab–Singer, Du–Gao–Li–Li), reporting what is there before proposing anything. Options from Bronstein alone: (a) prove Ex. 7.1's generalized Lemma 7.3.1 and the recursive completion (p.253); (b) prove Bronstein's p.255 claim and use Cor. 9.3.1 | P11 | either totality on class B, or a documented obstruction | ? | 6–20+ |

## Estimates

- **Focused person-weeks** (P1–P13): about 70–105 weeks and 17,000 lines,
  twice Phase 2's estimate. *After P0 and its review:* P3 grows from 3–4 to
  4–6 weeks (~1,200 lines: the base change and the independence lemma, on
  top of T14), so P1–P13 is about 71–107 weeks. P7 (8–14 weeks) now falls
  after the exit (Q3), so the exit itself needs about 63–93. *After P1
  (revised plan):* P1b (1–2), P2f (3–4) and P14 (4–8) add 8–14 weeks and
  ~3,800 lines: P1–P14 about 79–121 weeks, the exit about 71–107. The largest items:
  - P7 (structure theorem): no source proof is formalized anywhere, and it
    needs Kähler differentials or a new argument;
  - P5 and P9: proof-heavy, with many prose-only proofs to complete (G3);
  - P2/P1: instance and performance engineering, which is new.
- **Calibration, honestly bad.**

  | Phase | Estimate | Actual wall-clock (AI-assisted) | Library lines |
  |---|---|---|---|
  | Phase 1 | 18–30 weeks | about 20 hours | ~4,400 |
  | Phase 2 | 33–50 weeks, "2–4 weeks calendar" | about 13 hours (00:42–13:42 on 2026-10-30) | ~3,400 (plus ~3,600 test lines across Phases 1–2) |

  The ratio is not stable. Phase 3 differs in kind: it adds performance
  engineering (D3), and the source proofs are thinner (G2, G3).
- **AI-assisted guess:** 1–4 weeks of calendar time to `v0.4`, and 2–6 to
  the Phase 3 exit, excluding R1 and human review. Treat this as a guess,
  not a commitment.

## Risks

1. **Performance of nested exact arithmetic (D3).** *Realized in P1:*
   nested reduced fractions are too slow beyond level 1. *Mitigation
   adopted:* the reference stays on `Lvl n` for small examples only; real
   use goes through the flat producer and checker (P2f, P12, P14). The
   kernel cost of flat checks is P1b. If P1b fails, the fallback is
   per-example `field_simp` proofs for the gallery only. *After P1b:* the
   Kronecker checker passes. The new top-end bottleneck is **elaborating
   certificate literals**, which P12's compact encoding must fix.
2. **P7 has no formal precedent.** *Fallback:* `IsRegularTower` as a
   hypothesis, checked per example by hand-written proofs (H2a, H2b), as
   in Phase 2's tests. This would miss the exit (ADR 0004 Risk 1:
   restricted notions get new names).
3. **G3 hides errors.** Prose proofs in the book may have gaps, as Lemma
   5.6.2 does. *Mitigation:* each B item gets its own lemma statement
   before its proof, and an independent review at `v0.4`.
4. **Scope creep toward Ch. 8, hypertangents, nonlinear monomials or
   algebraic steps.** These are out of scope by D1.
5. **Totality on class B (G1)** may need research, not engineering; hence
   R1 and D7.

## Questions for the lead

As first asked:

- **Q1.** Accept D7: totality on log towers, and soundness only (with
  `unknown`) for exponentials, changing the PLAN.md Phase 3 exit?
- **Q2.** Accept D5 (root sums with carried evidence), which brings Phase 2
  task 12 (Thm 2.4.1) into Phase 3? The alternative keeps Phase 1's
  `needsAlgebraicExtension` and gives up totality even on class A.
- **Q3.** D4: structure-theorem check in the exit (recommended), or the
  hypothesis fallback?
- **Q4.** `sin x / x` needs `i`. Base `ℚ(i)(x)` (computation over `ℚ(i)`,
  so `Elem 0` changes) or out of the Phase 3 exit?
- **Q5.** formal-spec §7 Q5 (field vs function statements) and Q6
  (certificate formats beyond rational integration). This ADR answers Q6
  as D6 and leaves Q5 open.

### Decisions of the lead (2026-10-30)

- **Q1: accepted.** Totality for log towers; exponentials sound, with
  `unknown`. PLAN.md's Phase 3 exit is updated.
- **Q2: accepted.** Root sums with evidence (D5); task 12 is in Phase 3.
- **Q3: hypothesis for the exit.** P7, the tower check, is a separate
  milestone after the exit.
- **Q4: optional, not in the exit.**
- **Q5: stays open.**
- **R1** starts with a literature search (see the task table).

### Acceptance and the M-1 decision (2026-10-30)

- **Accepted** with the review revisions. Sign-off on S10–S15 and S17; S16
  stays pending until P7.5.
- **M-1 (the gap in `risch_unknown_spec`).** Neither accept the gap nor
  write a full run-level spec. Instead, in P7.5, design the `unknown`
  evidence as a **checked reduction chain** from `f` to the cited
  parametric-log-derivative instance, reusing the S16 reduction nodes.
  `unknown` then means:
  - `∫ f` is elementary iff the cited instance is solvable; and
  - the §7.3 heuristic failed on that instance.

  This is **part of the exit**. If P7.5's estimate shows it is
  disproportionate, report to the lead. The fallback is the per-example
  caveat (the residual gap as recorded in "How to read them").
- Sketch of the exit statement, to be elaborated and signed off in P7.5. It
  replaces `risch_unknown_spec`. `PLDSolvable` is the existence of
  `n ≠ 0`, `m` and `v ≠ 0` with `n·g = Dv/v + m·w` (7.37, p.250). Whether
  solvability is stated over `Lvl (m+1)` or in realizations is fixed in
  P7.5.

  ```lean
  theorem risch_unknown_sound (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
      (r : UnknownReason T) (h : risch T f = .unknown r) :
      ∃ m hm g w, r = .parametricLogDeriv m hm g w ∧   -- with a checked chain
        paramLogDerivHeuristic (T.prefix (m + 1) hm) g w = .failed ∧
        ∀ C L ρ, (HasElementaryIntegral L (ρ.ρ f) ↔ PLDSolvable … g w)
  ```

## P1 results and the revised plan (2026-10-30)

**Setup.** A native executable compiled from the spike source with the
toolchain's `clang` and linked against the object files already built for
`lake exe corpus` (no repository file changed; `~/scratch/p1/exe/`). Caps
60–120 s per run. Interpreter timings (`#eval`) were discarded as
unrepresentative. Two builds:
- **A:** the library's verified `RatFn.normalize`, which uses CompPoly's
  `gcdMonic` and `div`;
- **B:** an unverified schoolbook division and Euclidean gcd, doing only
  the necessary coefficient operations (proofs `sorry`; scratch only).

**Results.**
- The computable field on reduced fractions works. Its axioms are proved
  through `toRF_injective`; it elaborates in about 5 s.
  `Function.Injective.field` was unusable: >5 min to elaborate, and the
  instance kept noncomputable data.
- Sanity (compiled): `x′ = 1`, `(log x)′ = 1/x`, `(log log x)′ = 1/(x log x)`
  and `(exp x²)′ = 2x·exp x²` hold. Four perturbed versions are rejected.
  `1/2 = 2/4` holds semantically.

  | Build A | time | result: degrees (t, x), largest coefficient |
  |---|---|---|
  | level 1: sum of 5 reciprocals | 129 ms | [5, 4], 7 bits |
  | level 1: `((t+x)/(xt−1))^5` | 915 ms | [5, 5], 4 bits |
  | level 1: derivative of that, power 2 | 33.5 s | [3, 4], 2 bits |
  | of which: one gcd, two degree-4 polynomials over `ℚ(x)` | 33.4 s | — |
  | level-0 gcd, degrees 20 and 10 | 2 ms | — |

- **The cost is CompPoly's `mod`/`div`, not data size.** They compute the
  full quotient with a general multiplication `q·X^k` at every step, and
  over `ℚ(x)` each coefficient operation is a reduced field operation with
  its own gcd. Build B does the same gcd in 171 ms (about 200 times faster)
  and level-1 derivatives in about 2 ms.
- **Level 2 is out of reach even in build B.** The derivative of
  `(s² + ts + x)/(xs + t)` (`s = log log x`) did not finish in 120 s. The
  unreduced derivative is computed in milliseconds (degrees ≤ 3, 2-bit
  coefficients); the time is in the level-2 gcd. Not isolated further.
- **Flat data is cheap.** Unreduced common-denominator arithmetic over
  `ℚ[x][t][s]` with a scaled derivation computed the level-2 power in under
  1 ms (nested: 485 ms). One final reduction through the nested field took
  827 ms.
- **Not done:** the full benchmark matrix with sizes, the strategy
  comparison at growing sizes, the comparison of build A against B results,
  and any kernel timing (now P1b).

**Decision of the lead (2026-10-30), option 1.**
- The headline theorems are about the reference algorithm on `Lvl n`.
- The practical tool (fast producer + verified checker over `Flat n`) is
  documented as sound, with completeness measured on the corpus, not
  proved.
- The README keeps the two distinct.

**Revised plan.**
- P1b (kernel spike) before P2f.
- P2 uses the remainder-only division.
- P2f, new: the flat representation, its hom into `Lvl n`, and the scaled
  derivation. *After P1b:* integer nested lists and the Kronecker checker
  (S18–S22).
- P12 moves earlier and states certificates over `Flat n`.
- P14, new: the fast producer.
- P13 measures completeness through the practical tool.

## P1b results (2026-10-30): go with the Kronecker checker

**Setup.**
- Every timed run used `scripts/proclimit.py` (it kills the whole process
  group), sequentially, with no other `lean` process.
- Kernel time is the run with `decide +kernel` minus a baseline with the
  same data and no check. The noise is about ±0.1 s.
- Data come from the gcd-free flat producer of P1. Scratch:
  `~/scratch/p1b/`; log: `series.log`.

**Two checkers.**
- **CompPoly:** CompPoly polynomial arithmetic in the kernel, rational
  coefficients.
- **Kronecker:**
  - integer nested lists; the scaled derivation is applied symbolically;
  - the checker computes degree and coefficient bounds itself and evaluates
    every polynomial at `x = 2^B`, `t = x^(deg+1)`, …;
  - it compares big integers, which the kernel multiplies with GMP;
  - root sums carry the reduction `g, H` (D5).

| Case | CompPoly | Kronecker |
|---|---|---|
| level 1, `D((t+x)/(xt−1))^k`, k = 1 / 2 / 3 / 4 / 6 | 1.5 / 9.1 / 29.0 / 86.6 s / >120 s | 0.08 / 0.08 / 0.14 / 0.07 / 0.19 s |
| level 1, sum of k reciprocals, k = 2 / 4 / 8 | 1.9 / 27.4 s / >120 s | <0.1 / 0.07 / 0.27 s |
| level 2 (`log log x`), k = 1 / 2 / 3 | 9.8 / 79.1 s / killed at 77 s, 13.7 GB | 0.12 / 0.13 / 0.25 s |
| level-1 root sum, `deg R` = 4 / 8 / 16 / 32 | 1.3 / 3.2 / 12.3 / 71.7 s | 0.17 / 0.19 / 0.61 / 2.9 s |
| level-2 root sum, `deg R` = 2 / 4 / 8 / 16 | 1.1 / 1.8 / 3.8 / 13.4 s | 0.13 / <0.1 / 0.26 / 0.61 s |
| negative controls (perturbed data) | rejected | 4 of 4 rejected |
| Kronecker only, larger | — | level 1 k = 10 / 13: 0.35 / 0.8 s; sums k = 13: 0.75 s; level 2 k = 6 / 10: 0.95 / 6.3 s; level-1 root `deg R = 64`: 22 s; level-2 root `deg R = 32`: 3.2 s |

**Growth of unreduced flat data** (gcd-free): polynomial, no explosion.
- Level 1, k = 13: the derivative has degrees `[26, 27]` and 391 terms; the
  check's left side has 1,092 terms and 48-bit coefficients.
- Sum of reciprocals, k = 13: 129-bit coefficients in the check.
- Level 2, k = 13: 9,411 terms in the check, degrees `[65, 53, 53]`.

**Limits.**
- Elaborating the data as nested list literals is the new bottleneck. The
  55 KB level-2 case at k = 13 exceeded the heartbeat limit and, with the
  limit lifted, took over 120 s before the kernel ran. Hence P12's compact
  encoding of the evidence.
- The bounds are crude (1-norm products), so kernel time grows with the
  evaluated integers: 22 s for a level-1 root sum with `deg R = 64`.

**Decision of the lead (2026-10-30).**
- Go with the Kronecker checker; CompPoly kernel checking is dropped.
- S18 becomes integer nested lists with a hom into `Lvl n` and the scaled
  derivation.
- D5's root-sum evidence carries `g` and `H`.
- P12 adds a compact certificate encoding: evidence only; the integrand stays
  readable.
- S18–S22 drafted (see the sign-off table), with end-to-end soundness
  covering the checker's own bound computation. They go to an independent
  review before sign-off.

## P0 results (2026-10-30)

The definitions S10–S17 and every headline statement were written in
`~/scratch/p0/P0.lean` with `sorry` bodies and proofs and checked with
`lake env lean` against the pinned toolchain and the current library
(appendix). The file elaborates with no errors; the only warnings are
`declaration uses 'sorry'`. Negative control: two deliberately false
`example`s added to a copy (`Lvl (n + 1) = Lvl n := rfl`,
`gauss.IsLogTower := trivial`) were rejected, two errors.

What did not elaborate, or turned out wrong, and what changed:

1. **`Elem T n` cannot be defined as drafted.** The draft makes the tower
   and its elements mutually dependent (each step's argument is an element
   of the previous level), which needs induction-recursion; Lean 4 does
   not have it. *Fix:* the carrier `Lvl n` depends only on `n`, the tower
   is `Tower : ℕ → Type` with steps over `Lvl n`, and the tower fixes only
   the derivation `T.D`. This also makes `Lvl` reusable across towers.
2. **Instances on a recursively defined type.** `Field (Lvl n)` for variable
   `n` needs the type and its instances defined together. *Fix:* a bundled
   `LevelData` (carrier, `Field`, `DecidableEq`) defined by recursion;
   `Lvl (n+1) = Frac (Lvl n)` and the `Field` instance agree by `rfl`.
   `Model n` is bundled the same way. Whether this is fast enough is P1.
3. **The realization was too weak.** Without "every constant of `L` is in
   `C`", `HasElementaryIntegral L` is S7 over the wrong constants. Without
   algebraic independence of `ρ x, ρ tᵢ` over `C`, a realization could
   collapse the tower (send `t` to an element algebraic over `C(x)`), and
   no ℚ-computation would transfer. Both were made fields. *Revised after
   review:* the independence field is dropped and proved as a lemma on
   regular towers (follow-ups, item 2).
4. **Regularity is now intrinsic, over `ℚ`.** `IsRegularTower T`: every
   `a : Lvl n` with `T.D a = 0` is rational. Transcendence is automatic in
   `Lvl`. The ℚ-to-`C` transfer that D4 argued informally becomes a proof
   obligation of `exists_realization` (P3, re-estimated). Source: Kolchin
   II.1 Cor. 2 (follow-ups, item 3).
5. **`RootSum.eval` needs `CharZero C`** (for `algebraMap ℚ C`). It sums
   over the roots of `R` in `C` with multiplicity, so the checker must also
   verify that `R` is squarefree (new S15 negative control).
6. **Regularity hypotheses (Q3).** `risch_ne_unknown_of_logTower`,
   `risch_ne_internalError` and (after review) `risch_sound` take
   `IsRegularTower T`.

## P0 review follow-ups (2026-10-30)

The lead signed off S10–S17 (shape) on three conditions.

**1. Vacuity.** `exists_realization` (P3) is now in the `v0.4` list and the
Phase 3 exit. The combined headline `risch_correct` states, for a regular
`T`: realizations exist, and in every realization `risch`'s answer holds
(`RischResult.Holds`). It elaborates; in the scratch file its proof is the
pair `⟨exists_realization …, risch_sound …⟩`. README now says that answers
will be meaningful only for regular towers until P7.

**2. The independence field.** Yes: a realization includes a field hom
`ρ : Lvl n →+* L` (a ring hom out of a field, so injective; Mathlib
`RingHom.injective`). But injectivity alone gives independence only over
`ℚ`, not over `C`. The step to `C` needs regularity plus Kolchin II.1
Cor. 1 (below):
- `ρ(Lvl n)` is a differential subfield of `L` whose constants are
  `ρ(ℚ) = ℚ`, because the tower is regular and `ρ` is an injective
  differential hom;
- by Cor. 1, `ρ(Lvl n)` and the constants of `L` (which are `C`) are
  linearly disjoint over `ℚ`;
- the monomials in `x, t₁, …, tₙ` are ℚ-linearly independent in `Lvl n`
  (each level is a field of fractions), so their images are C-linearly
  independent: `AlgebraicIndependent C`.

So the field is dropped, and independence is the lemma
`Realization.algebraicIndependent (hreg)`. Consequence: an irregular tower
can now have a realization. *Corrected after review (H-1):* the example
first given here, `log x, log(x²)` over `AlgebraicClosure ℚ` with
`t₂ − 2t₁ ↦ √2`, is false. Over a `C` algebraic over `ℚ` a realization
forces regularity. A valid example needs a transcendental constant:
`C = AlgebraicClosure (RatFunc ℚ)` with `t₂ − 2t₁ ↦ X`. So `isEmpty_realization` is false and is removed, and
`risch_sound` takes `IsRegularTower T`, as `risch_correct` does anyway.
Re-elaborated: no errors; the two negative-control `example`s are still
rejected (2 errors).

**3. The ℚ → C transfer: sources.** Both fit, read against the page images.
- **Kolchin, *Differential Algebra and Algebraic Groups* (1973), Ch. II §1**
  ("Linear dependence over constants"):
  - Thm 1 (pp.86–87): elements are linearly dependent over the constants
    iff the generalized Wronskians vanish.
  - **Cor. 1 (p.87):** "Let 𝒜 be a differential algebra over ℱ with ring
    of constants 𝒜₀. Then ℱ and 𝒜₀ are linearly disjoint over 𝒞" (𝒞 the
    constants of ℱ). This is item 2.
  - **Cor. 2 (p.88):** for 𝒟 the field of constants of an extension of ℱ,
    `𝒟₀ ↦ ℱ𝒟₀` and `𝒢 ↦ 𝒢 ∩ 𝒟` are inverse bijections between fields
    `𝒞 ⊆ 𝒟₀ ⊆ 𝒟` and differential fields `ℱ ⊆ 𝒢 ⊆ ℱ𝒟`. In particular,
    the constants of `ℱ𝒟₀` are `(ℱ𝒟₀) ∩ 𝒟 = 𝒟₀`.

  Kolchin allows several commuting derivations and any characteristic; we
  need one derivation in characteristic 0.
- **van der Put–Singer** (authors' manuscript, July 2002; page numbers
  differ from the published book, SOURCES.md):
  - Lemma 1.12 (p.9): `y₁, …, yₙ ∈ k` are linearly dependent over `C` iff
    their Wronskian is 0;
  - **Cor. 1.13 (p.10):** for `k₁ ⊂ k₂` with constants `C₁ ⊂ C₂`,
    elements of `k₁` are linearly independent over `C₁` iff they are over
    `C₂`.

  Cor. 1.13 is the linear-disjointness statement (Cor. 1) for fields. §1.2
  assumes only a differential field `k` with constants `C`, not `C`
  algebraically closed.

**Revised (2026-10-30, agreed by the lead): reuse T14, not Kolchin's
Thm 1.** Phase 2 already proved Kolchin's Cor. 1 for differential fields:
- `Risch.eq_zero_of_sum_const_mul` (`Risch/Monomial/Specialize.lean`;
  lemma-map LIO-9a; Bronstein Cor. 3.3.2, p.89). For `F ⊆ L` with
  `DifferentialAlgebra F L`, a family in `F` that is linearly independent
  over `Constants F` stays independent over the constants of `L`.
- Its proof, `exists_const_dependence`, is an induction on the support, with
  no Wronskian.

This is van der Put–Singer Cor. 1.13 as stated. It is also the basis form of
Kolchin's Cor. 1, linear disjointness of `F` and `Const(L)` over
`Const(F)`. Kolchin is more general (a differential algebra in place of `L`,
several derivations), but P3 needs only fields and one derivation. Neither
use below needs Mathlib's `IntermediateField.LinearDisjoint` form;
`IntermediateField.LinearDisjoint.of_basis_left` would give it if wanted.

The two P3 arguments, rebuilt on it:
1. **`Realization.algebraicIndependent`.** A relation over `C` among
   `ρ x, ρ t₁, …, ρ tₙ` reads `Σ pₘ·ρ(μₘ) = 0`, with `pₘ ∈ C` and `μₘ` the
   monomials in the generators of `Lvl n`.
   - The `algebraMap C L pₘ` are constants of `L` (field `const`).
   - The `μₘ` are linearly independent over `Constants (Lvl n)`, which is
     `ℚ` by regularity.
   - So `eq_zero_of_sum_const_mul` gives `algebraMap C L pₘ = 0`, hence
     `pₘ = 0`.
2. **The constants of the C-model `M` are `C`** (inside
   `exists_realization`; replaces Kolchin's Cor. 2). Embed `Lvl n` into `M`
   (iterated `MonomialExt` over `RatFunc C`, with the images of the step
   arguments). Building this embedding needs no regularity; the constants
   statement below does, through `Constants (Lvl n) = ℚ` (review, answer
   2). Let `y` be a constant of `M`.
   - `M` is generated over `C` by the image of `Lvl n`. Mathlib's
     `IntermediateField.mem_adjoin_iff_div` and `Algebra.adjoin_eq_span`
     give `y = a/b`, with `a, b` combinations over `C` of images of
     elements of `Lvl n`.
   - Rewrite those elements in a finite ℚ-basis `(eₗ)` of their span, by
     the same `Module.finBasis` step as T14's `exists_const_specialization`:
     `a = Σ αₗ·eₗ` and `b = Σ βₗ·eₗ`, with `αₗ, βₗ ∈ C`.
   - Then `y·b − a = Σ (y·βₗ − αₗ)·eₗ = 0`, and every coefficient is a
     constant. So `y·βₗ = αₗ` for each `l`.
   - Since `b ≠ 0`, some `βₗ ≠ 0`, and `y = αₗ / βₗ ∈ C`.

Plumbing, all small:
- the local instances `letI : Differential (Lvl n) := ⟨T.D⟩` and
  `letI := ρ.toAlgebra`, with `DifferentialAlgebra` from `ρ.deriv`
  (approved, D2);
- regularity restated as `Constants (Lvl n) = ⊥`, and ℚ-linear independence
  transferred to independence over that subfield;
- ℚ-algebraic independence of the generators in `Lvl n`, via `toModel`.
  P2/P3 need it anyway.

Kolchin's Thm 1 and Cors. 1–2 remain the cited mathematical sources. They
are not formalized. Estimate: about 150–250 lines on top of T14, instead of
300–500 for Thm 1 and Cors. 1–2. P3 is ~1,200 lines, 4–6 weeks. These are
estimates; nothing has been implemented. The Mathlib names above were
checked with `#check`.

## ADR review revisions (2026-10-30)

Independent review: `notes/reviews/2026-10-30-adr0005.md` (verbatim, with
resolutions). Changes, as directed by the lead:

- **H-1.** The false `√2` sanity test is replaced by
  `C = AlgebraicClosure (RatFunc ℚ)`, `t₂ − 2t₁ ↦ X`. New lemma
  `isRegularTower_of_realization`: over `C` algebraic over `ℚ`, a
  realization forces `IsRegularTower T`. It replaces the weak S12 control
  (L-4).
- **H-2.**
  - `checkNonElem_sound` takes `IsRegularTower T`.
  - `checkTowerIntegral_sound` does not, because its proof goes through a
    trace identity checked in `Lvl n[z]/(R)` and transported by
    `z ↦ α`, not through Rothstein–Trager in the realization (D5).
  - **Counterexample on record.** Take the irregular `log x, log(x²)` over
    `ℂ`, realized with `ρ(t₂) = 2t₁ + π`, and `f = 1/(x·(t₂ − 2t₁))`. Then
    `ρ f = 1/(πx)`, whose integral `(1/π)·log x` is elementary. But
    Bronstein's primitive-case pipeline assumes every denominator is
    normal (Thm 5.1.1, which needs no new constants), so it gets
    `res_t(1/x − z·D(t₂ − 2t₁), t₂ − 2t₁) = 1/x`, with no `z`. It finds no
    residues, gets `f ∉ k[t]`, and concludes "not elementary" (Thm
    5.6.1(ii)). So a negative answer on an irregular tower can be false in
    a realization.
- **M-1.**
  - Log towers: the headline is now `risch_correct_logTower`
    (realizations exist, every answer correct, never `unknown`).
  - Exp towers: `UnknownReason.parametricLogDeriv` carries the failing
    instance, and `risch_unknown_spec` says every `unknown` on a regular
    tower is a failure of the p.253 heuristic spec on that instance.
  - Residual gap: the instance is not tied to `f` (see "How to read
    them").
- **M-2.** S16 is not signed off. New task P7.5 (before P8) redesigns the
  negative certificate tree, with its own sign-off; P12 depends on it.
- **Lows.**
  - L-1: p.136 row.
  - L-2: G4.
  - L-3: S11 row and P2.
  - L-4: S12 row.
  - L-5: S14 and S15 rows; the "`c = 0` hack" is now defined.
  - L-6: the scratch docstring now cites T14.
  - L-7: note in P2.
- **Also fixed:** P10 listed P7 as a dependency, which contradicts Q3. It
  now depends on P5 and P9 only, and its exit is `risch_correct_logTower`.

**Elaboration and probes.** The revised statements are in the appendix
(`~/scratch/p0r/P0.lean`): `lake env lean` gives no errors, only 41
"declaration uses `sorry`" warnings.

The reviewer's probes, appended verbatim (`~/scratch/p0r/Reprobe.lean`):
- **V1** (`rischTriv := .unknown .parametricLogDeriv`) no longer typechecks:
  the reason now needs an instance.
- **V2** (`risch_sound` without regularity) fails at its `notElementary`
  step: `checkNonElem_sound` now expects `IsRegularTower`.
- **V3** (no realization of `log x, log(x²)` over `AlgebraicClosure ℚ`) still
  proves, as it should. It is now a special case of
  `isRegularTower_of_realization`.

Adapted probes (`~/scratch/p0r/Adapted.lean`), all elaborating:
- a trivial `.unknown .internalError` algorithm provably violates
  `risch_unknown_spec`'s conclusion;
- a trivial algorithm citing a fixed instance violates the log-tower
  totality conjunct;
- with `hreg` added, the V2 reduction goes through. This is consistent:
  `risch_sound` follows from the two checker lemmas;
- V3 follows from the new lemma.

Negative controls (`~/scratch/p0r/AdaptedNeg.lean`): 6 controls, 6 errors.
Each of the following is rejected:
- class-A totality for each trivial algorithm;
- V2's step without `hreg`;
- `isRegularTower_of_realization` over `AlgebraicClosure (RatFunc ℚ)` (no
  `Algebra.IsAlgebraic` instance);
- the ADR's two original controls.

## Consequences (if accepted)

- **PLAN.md:** Phase 3's task list becomes P0–P13; the exit changes per
  D7. The certificate checkers move from Phase 4 to Phase 3 (D6).
- **formal-spec.**
  - §2.3 is refined by D1/D4: the descriptor plus a regularity check.
  - §4.1/§4.2 by D6/D7. `risch_total` becomes `risch_ne_unknown_of_logTower`.
  - §4.2's `notElementary` meaning becomes S8 in every realization.
  - §5.2's negative certificates become the D6 tree.
- **lemma-map:** rows for each Bronstein item in the inventory as it is
  formalized.
- **Phase 1/2:** nothing changes. Phase 2's optional T16 (`exp(x)/x`,
  `sin x / x`) is subsumed by the Phase 3 exit examples.

## Appendix A: the P0 scratch file

`~/scratch/p0r/P0.lean` (revised after the review), verbatim, as elaborated
on 2026-10-30. Scratch only:
it contains `sorry` and is not part of the build.

```lean
import Risch

/-!
# ADR 0005, task P0: S10–S17 and the headline statements, elaborated with `sorry`

Revised 2026-10-30 after the independent review (`notes/reviews/2026-10-30-adr0005.md`):
H-1, H-2, M-1, M-2, L-3–L-6.

Scratch only. Every `sorry` here is either a definition body (P1/P2 work) or a
proof. The point is that the *statements* typecheck against the pinned Mathlib
and the existing library.
-/

open scoped Differential
open CompPoly CPolynomial

namespace Risch.P0

universe u

/-! ## S11. Executable levels -/

/-- Reduced fractions over `Poly K`: monic denominator, coprime to the numerator. -/
def Frac (K : Type) [Field K] [DecidableEq K] : Type := {f : RatFn K // f.IsReduced}

instance (K : Type) [Field K] [DecidableEq K] : DecidableEq (Frac K) :=
  inferInstanceAs (DecidableEq {f : RatFn K // f.IsReduced})

/-- Field instance for reduced fractions. P1: `Function.Injective.field` along
`toRatFunc`. -/
instance (K : Type) [Field K] [DecidableEq K] : Field (Frac K) := sorry

/-- A level: the carrier with its instances, bundled so that `Lvl n` can be
defined by recursion on `n` with instances available for variable `n`. -/
structure LevelData where
  carrier : Type
  [field : Field carrier]
  [deq : DecidableEq carrier]

/-- Level `0` is `ℚ(x)`; level `n+1` is reduced fractions over level `n`. -/
def levelData : ℕ → LevelData
  | 0 => ⟨Frac ℚ⟩
  | n + 1 =>
    letI := (levelData n).field
    letI := (levelData n).deq
    ⟨Frac (levelData n).carrier⟩

/-- **S11.** The executable field at level `n`. It does not depend on the tower:
the tower only fixes the derivation. -/
abbrev Lvl (n : ℕ) : Type := (levelData n).carrier

instance (n : ℕ) : Field (Lvl n) := (levelData n).field
instance (n : ℕ) : DecidableEq (Lvl n) := (levelData n).deq

/-- Review L-3: not found by instance search; P2 provides it, together with a
`ratCast` passed to `Function.Injective.field` that agrees with `toModel`. -/
instance (n : ℕ) : CharZero (Lvl n) := sorry

/-- The inclusion of level `n` into level `n+1` (constant polynomials). -/
def Lvl.up {n : ℕ} : Lvl n →+* Lvl (n + 1) := sorry

/-- `x` at every level. -/
def Lvl.x : (n : ℕ) → Lvl n
  | 0 => sorry
  | n + 1 => Lvl.up (Lvl.x n)

/-- The newest generator `tₙ₊₁` at level `n+1`. -/
def Lvl.t (n : ℕ) : Lvl (n + 1) := sorry

/-- The noncomputable model: iterated `RatFunc`, bundled as for `Lvl`. -/
structure ModelData where
  carrier : Type
  [field : Field carrier]

noncomputable def modelData : ℕ → ModelData
  | 0 => ⟨RatFunc ℚ⟩
  | n + 1 =>
    letI := (modelData n).field
    ⟨RatFunc (modelData n).carrier⟩

abbrev Model (n : ℕ) : Type := (modelData n).carrier

noncomputable instance (n : ℕ) : Field (Model n) := (modelData n).field

/-- **S11.** The executable level is the model, as a ring. -/
noncomputable def toModel (n : ℕ) : Lvl n ≃+* Model n := sorry

/-! ## S10. Tower descriptors -/

/-- One step over level `n`. `log 0` is rejected by construction. -/
inductive Step (n : ℕ) where
  | log (u : Lvl n) (hu : u ≠ 0)
  | exp (b : Lvl n)

/-- **S10.** A tower descriptor with `n` steps over `ℚ(x)`. -/
inductive Tower : ℕ → Type where
  | base : Tower 0
  | snoc {n : ℕ} (T : Tower n) (s : Step n) : Tower (n + 1)

/-- **S11.** The derivation of the tower on its top level. A value, not a
`Differential` instance (D2). `x′ = 1`; `t′ = u′/u` or `t′ = b′·t`. -/
def Tower.D : {n : ℕ} → Tower n → Derivation ℤ (Lvl n) (Lvl n) := sorry

/-- The tower of the first `m` steps. -/
def Tower.prefix {n : ℕ} (T : Tower n) (m : ℕ) (hm : m ≤ n) : Tower m := sorry

/-- Every step is a logarithm (class A, D7). -/
def Tower.IsLogTower : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc _ (.exp _) => False

/-! ## S13. Regularity -/

/-- **S13.** No new constants: every constant of the top level is rational.
Transcendence of each `tᵢ` holds by construction (each level is a field of
fractions), so this is all of "regular" over `ℚ`. -/
def IsRegularTower {n : ℕ} (T : Tower n) : Prop :=
  ∀ a : Lvl n, T.D a = 0 → ∃ q : ℚ, a = (q : Lvl n)

/-- **S17.** A witness that the tower is not regular: a new constant. -/
structure TowerRelation {n : ℕ} (T : Tower n) where
  a : Lvl n
  deriv_eq : T.D a = 0
  not_rat : ∀ q : ℚ, a ≠ (q : Lvl n)

/-- P7 (separate milestone, Q3): the Cor. 9.3.1 check. -/
def checkTower {n : ℕ} (T : Tower n) : Option (TowerRelation T) := sorry

/-- The generators `x, t₁, …, tₙ` of the top level. -/
def Lvl.gens : (n : ℕ) → Fin (n + 1) → Lvl n
  | 0 => fun _ => Lvl.x 0
  | n + 1 => Fin.lastCases (Lvl.t n) (fun i => Lvl.up (Lvl.gens n i))

/-! ## S12. Realizations -/

/-- **S12.** A realization of `T` over the constants `C` in `L`: a differential
embedding of the top level, generating `L` over `C`, with constants exactly `C`.
`ρ` is a ring hom from a field, hence injective. Algebraic independence of
`x, t₁, …, tₙ` over `C` is a lemma on regular towers
(`Realization.algebraicIndependent`), not a field. -/
structure Realization {n : ℕ} (T : Tower n) (C L : Type u) [Field C] [Field L]
    [Differential L] [Algebra C L] where
  ρ : Lvl n →+* L
  deriv : ∀ a, ρ (T.D a) = (ρ a)′
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- Review H-1: over constants algebraic over `ℚ`, a realization forces
regularity (a non-rational constant of `Lvl n` is transcendental over `ℚ`,
`ρ` is injective, and `C` has no transcendentals). -/
theorem isRegularTower_of_realization {n : ℕ} {T : Tower n} {C L : Type u} [Field C]
    [CharZero C] [Algebra.IsAlgebraic ℚ C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) : IsRegularTower T := sorry

/-! ## S15. Root sums -/

/-- **S15.** `Σ_{R(α) = 0} α·log S(α)`, with `S ∈ (top level)[z]`. Soundness
evidence (review H-2): an inverse of `S` modulo `R`, so `S(α) ≠ 0` at every
root; the root-sum term is then checked as a trace identity in `Lvl n[z]/(R)`.
The gcd evidence (`a`, `d`, Bézout, quotients) is for completeness and display
(`S(α) = gcd(a − α·Dd, d)`). Evidence fields: P5. -/
structure RootSum (n : ℕ) where
  R : Poly ℚ
  S : Poly (Lvl n)
  Sinv : Poly (Lvl n)
  invQuot : Poly (Lvl n)
  a : Poly (Lvl n)
  d : Poly (Lvl n)
  bezoutA : Poly (Poly (Lvl n))
  bezoutB : Poly (Poly (Lvl n))
  quotients : List (Poly (Poly (Lvl n)))

/-- The value of a root sum in a realization, as an element of the Liouville form. -/
noncomputable def RootSum.eval {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (ρ : Realization T C L) (r : RootSum n) : L :=
  (((r.R.toPoly.map (algebraMap ℚ C)).roots).map fun α =>
    algebraMap C L α *
      Differential.logDeriv ((r.S.toPoly.map ρ.ρ).eval (algebraMap C L α))).sum

/-! ## S14. Positive certificates -/

/-- **S14.** `∫ f = v + Σ cᵢ log uᵢ + Σ root sums`. -/
structure TowerIntegralCert {n : ℕ} (T : Tower n) (f : Lvl n) where
  v : Lvl n
  logs : List (ℚ × Lvl n)
  roots : List (RootSum n)

def checkTowerIntegral {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) :
    Bool := sorry

/-! ## S16. Negative certificates -/

/-- Thm 5.6.1(ii): a coefficient of the monic resultant factor with nonzero derivative. -/
structure ResidueEvidence (n : ℕ) where
  factor : Poly (Lvl n)
  index : ℕ

/-- (5.13) or an RDE with no solution: the degree bound and an inconsistency vector. -/
structure RdeEvidence (n : ℕ) where
  bound : ℤ
  system : List (List ℚ)
  inconsistency : List ℚ

/-- **S16 (not signed off; review M-2).** A placeholder tree: local evidence, or a
reduction to the level below. To be redesigned in task P7.5. -/
inductive NonElemCert : (n : ℕ) → Tower n → Lvl n → Type where
  | residue {n : ℕ} {T : Tower n} {f : Lvl n} (ev : ResidueEvidence n) : NonElemCert n T f
  | rde {n : ℕ} {T : Tower n} {f : Lvl n} (ev : RdeEvidence n) : NonElemCert n T f
  | down {n : ℕ} {T : Tower n} {s : Step n} {f : Lvl (n + 1)} (g : Lvl n)
      (link : List (Lvl (n + 1))) (sub : NonElemCert n T g) : NonElemCert (n + 1) (T.snoc s) f

def checkNonElem {n : ℕ} {T : Tower n} {f : Lvl n} (c : NonElemCert n T f) : Bool := sorry

/-! ## S17. Results -/

/-- Outcome of Bronstein's ParametricLogarithmicDerivative heuristic (p.253). -/
inductive PLDOutcome (m : ℕ) where
  | failed
  | noSolution
  | solution (n k : ℤ) (v : Lvl m)

/-- Spec of the heuristic (p.253) over `K = Lvl (m+1) = k(t)`: given `f` and
`w = Dθ/θ` for a hyperexponential `θ` over `K`. -/
noncomputable def paramLogDerivHeuristic {m : ℕ} (T : Tower (m + 1)) (f w : Lvl (m + 1)) :
    PLDOutcome (m + 1) := sorry

/-- Review M-1: `parametricLogDeriv` carries the failing instance. -/
inductive UnknownReason {n : ℕ} (T : Tower n) where
  | parametricLogDeriv (m : ℕ) (hm : m + 1 ≤ n) (f w : Lvl (m + 1))
  | internalError

inductive RischResult {n : ℕ} (T : Tower n) (f : Lvl n) where
  | integral (c : TowerIntegralCert T f) (h : checkTowerIntegral T f c = true)
  | notElementary (c : NonElemCert n T f) (h : checkNonElem c = true)
  | unknown (r : UnknownReason T)
  | invalidTower (w : TowerRelation T)

def risch {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f := sorry

/-! ## Headline statements -/

section Headlines

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- Positive checker soundness: the Liouville form in every realization. No
regularity (review H-2): the checker verifies `f = Dv + Σ cᵢ·Duᵢ/uᵢ +
Σ Tr_R(z·(D S)·Sinv)` in `Lvl n` and `Lvl n[z]/(R)`, which `ρ` and `z ↦ α`
transport to any realization. It does not go through Rothstein–Trager in the
realization. The checker also rejects `cᵢ = 0`, `uᵢ = 0`, `R = 0` and
non-squarefree `R` (review L-5). -/
theorem checkTowerIntegral_sound {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    (h : checkTowerIntegral T f c = true) (ρ : Realization T C L) :
    ρ.ρ f = (ρ.ρ c.v)′ + (c.logs.map fun p => (p.1 : L) * Differential.logDeriv (ρ.ρ p.2)).sum
      + (c.roots.map (RootSum.eval ρ)).sum := sorry

/-- Negative checker soundness. Needs regularity (review H-2): the certificate
is about the abstract tower, and the transfer to `L` needs
`C ⊗_ℚ ρ(Lvl n) → L` injective. -/
theorem checkNonElem_sound {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {f : Lvl n}
    {c : NonElemCert n T f} (h : checkNonElem c = true) (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- What an answer means in a realization. -/
def RischResult.Holds {n : ℕ} {T : Tower n} {f : Lvl n} (ρ : Realization T C L) :
    RischResult T f → Prop
  | .integral _ _ => HasElementaryIntegral L (ρ.ρ f)
  | .notElementary _ _ => ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f)
  | .invalidTower _ => ¬ IsRegularTower T
  | .unknown _ => True

/-- **Soundness** on regular towers. -/
theorem risch_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch T f).Holds ρ := sorry

/-- Independence of the generators over `C`: from regularity and Phase 2's
`eq_zero_of_sum_const_mul` (T14; Kolchin II.1 Cor. 1, p.87). -/
theorem Realization.algebraicIndependent {n : ℕ} {T : Tower n} (hreg : IsRegularTower T)
    (ρ : Realization T C L) : AlgebraicIndependent C (fun i => ρ.ρ (Lvl.gens n i)) := sorry

end Headlines

/-- **Totality on regular log towers** (class A; Q3: regularity is a hypothesis). -/
theorem risch_ne_unknown_of_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := sorry

/-- Review M-1, class B: on a regular tower every `unknown` is a failure of the
§7.3 heuristic, on the instance it carries. -/
theorem risch_unknown_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (r : UnknownReason T) (h : risch T f = .unknown r) :
    ∃ m hm g w, r = .parametricLogDeriv m hm g w ∧
      paramLogDerivHeuristic (T.prefix (m + 1) hm) g w = .failed := sorry

/-- `internalError` never occurs on regular towers. -/
theorem risch_ne_internalError {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch T f ≠ .unknown .internalError := sorry

/-- Non-vacuity: every regular tower has a realization over every such `C`. -/
theorem exists_realization {n : ℕ} (T : Tower n) (hT : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L) := sorry

/-- **Combined headline** (lead, 2026-10-30): on a regular tower, realizations
exist, and in every realization `risch`'s answer is correct. -/
theorem risch_correct {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    ∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ :=
  ⟨exists_realization T hreg C, fun _ _ _ _ ρ => risch_sound T hreg f ρ⟩

/-- **Headline for log towers** (review M-1): realizations exist, every answer is
correct, and the answer is never `unknown`. -/
theorem risch_correct_logTower {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r :=
  ⟨(risch_correct T hreg f C).1, (risch_correct T hreg f C).2,
    risch_ne_unknown_of_logTower T hT hreg f⟩

/-- P7: the tower check is sound and complete (Cor. 9.3.1). -/
theorem checkTower_eq_none_iff {n : ℕ} (T : Tower n) :
    checkTower T = none ↔ IsRegularTower T := sorry

/-! ## Sanity tests (statements only; proofs are P2–P12) -/

section Tests

/-- The recursion unfolds definitionally, instances included. -/
example (n : ℕ) : Lvl (n + 1) = Frac (Lvl n) := rfl
example (n : ℕ) : (inferInstance : Field (Lvl (n + 1))) = (inferInstance : Field (Frac (Lvl n))) :=
  rfl
example (n : ℕ) : Model (n + 1) = RatFunc (Model n) := rfl

/-- `ℚ(x)(log x)`. -/
def x0 : Lvl 0 := Lvl.x 0
theorem x0_ne_zero : x0 ≠ 0 := sorry
def logX : Tower 1 := .snoc .base (.log x0 x0_ne_zero)
/-- `ℚ(x)(exp(x²))`. -/
def gauss : Tower 1 := .snoc .base (.exp (x0 ^ 2))
/-- `ℚ(x)(log x)(log log x)`. -/
def logLogX : Tower 2 := .snoc logX (.log (Lvl.t 0) sorry)
/-- `log x` and `log (x²)`: not regular. -/
def logXlogX2 : Tower 2 := .snoc logX (.log (Lvl.up (x0 ^ 2)) sorry)
/-- `exp (log x)`: not regular (`t/x` is constant). -/
def expLogX : Tower 2 := .snoc logX (.exp (Lvl.t 0))

example : Tower.base.D x0 = 1 := sorry
example : logX.D (Lvl.t 0) = 1 / Lvl.up x0 := sorry
example : gauss.D (Lvl.t 0) = 2 * Lvl.up x0 * Lvl.t 0 := sorry
example : logX.D (Lvl.t 0) ≠ 0 := sorry
example : logLogX.D (Lvl.t 1) = 1 / (Lvl.up (Lvl.up x0) * Lvl.t 1) := sorry
example : IsRegularTower logX := sorry
example : IsRegularTower logLogX := sorry
example : ¬ IsRegularTower logXlogX2 := sorry
example : logXlogX2.D (Lvl.t 1 - 2 * Lvl.up (Lvl.t 0)) = 0 := sorry
example : ¬ IsRegularTower expLogX := sorry
example : expLogX.D (Lvl.t 1 / Lvl.up (Lvl.up x0)) = 0 := sorry
example : logX.IsLogTower := trivial
example : ¬ gauss.IsLogTower := id
/-- Review H-1, L-4: over `AlgebraicClosure ℚ` the irregular `log x, log(x²)` has
no realization (exercises the `constants` field). -/
example (L : Type) [Field L] [Differential L] [Algebra (AlgebraicClosure ℚ) L]
    (hnot : ¬ IsRegularTower logXlogX2) :
    IsEmpty (Realization logXlogX2 (AlgebraicClosure ℚ) L) :=
  ⟨fun ρ => hnot (isRegularTower_of_realization ρ)⟩
/-- Review H-1: with a transcendental constant, the irregular `log x, log(x²)` has a
realization (`t₂ − 2t₁ ↦ X`); hence the `IsRegularTower` hypotheses. -/
example : ∃ (L : Type) (_ : Field L) (_ : Differential L)
    (_ : Algebra (AlgebraicClosure (RatFunc ℚ)) L),
    Nonempty (Realization logXlogX2 (AlgebraicClosure (RatFunc ℚ)) L) := sorry
/-- Gaussian: agrees with H6c. -/
example : ∃ c h, risch gauss (Lvl.t 0) = .notElementary c h := sorry

end Tests

end Risch.P0
```

## Appendix B: S18–S22 draft (`~/scratch/p2k/FlatK.lean`, the part after the P0 file)

Scratch only; contains `sorry`. Elaborated 2026-10-30 against the P0
statements of appendix A. Supersedes the CompPoly-based S18–S20 draft.

```lean
/-! ## S18–S22 (draft after P1b; supersedes the CompPoly-based draft of S18–S20)

The checker works on **integer nested lists**: polynomials in `x, t₁, …, tₙ` with
integer coefficients, lowest degree first, outermost variable first. Identities are
checked by **Kronecker evaluation** at a point the checker computes from degree and
coefficient bounds (P1b). Meanings go into the reference level `Lvl n`, and from there
into every realization. The integrand is written in a small readable language
(`FExpr`); only the producer's evidence is packed (`Packed`). -/

/-- **S18.** Integer polynomials in `x, t₁, …, tₙ`, nested lists, lowest degree
first. Not canonical: trailing zeros are allowed, and equality of lists is not
equality of polynomials. -/
def IPoly : ℕ → Type
  | 0 => List Int
  | n + 1 => List (IPoly n)

namespace IPoly

/-- Evaluation at points `[v_outer, …, v_x]` (Horner). -/
def ev : (n : ℕ) → List Int → IPoly n → Int
  | 0, pts, p => (p : List Int).foldr (fun c acc => c + pts.headD 0 * acc) 0
  | n + 1, pts, p => (p : List (IPoly n)).foldr
      (fun a acc => ev n pts.tail a + pts.headD 0 * acc) 0

/-- 1-norm. -/
def nm : (n : ℕ) → IPoly n → Nat
  | 0, p => (p : List Int).foldl (fun s c => s + c.natAbs) 0
  | n + 1, p => (p : List (IPoly n)).foldl (fun s a => s + nm n a) 0

def zipMax : List Nat → List Nat → List Nat
  | a :: as, b :: bs => max a b :: zipMax as bs
  | [], bs => bs
  | as, [] => as

/-- Degree bounds per variable, outermost first (`length − 1`). -/
def dg : (n : ℕ) → IPoly n → List Nat
  | 0, p => [(p : List Int).length - 1]
  | n + 1, p => ((p : List (IPoly n)).length - 1) ::
      (p : List (IPoly n)).foldl (fun m a => zipMax m (dg n a)) []

def const : (n : ℕ) → Int → IPoly n
  | 0, k => ([k] : List Int)
  | n + 1, k => ([const n k] : List (IPoly n))

def x : (n : ℕ) → IPoly n
  | 0 => ([0, 1] : List Int)
  | n + 1 => ([x n] : List (IPoly n))

/-- The generator `tᵢ` (`i : Fin n`, `t₁` is `i = 0`). -/
def gen : (n : ℕ) → Fin n → IPoly n := sorry

end IPoly

/-- **S19.** The meaning of an integer polynomial in the reference level: substitute
`x ↦ Lvl.x n`, `tᵢ ↦` the `i`-th generator. Not a ring hom (lists are not a
ring); its compatibility with the checker's operations is stated on `IExpr`. -/
noncomputable def IPoly.toLvl : (n : ℕ) → IPoly n → Lvl n := sorry

/-- **S18.** Expressions over integer polynomials: what identities are stated in. -/
inductive IExpr (n : ℕ) where
  | p (a : IPoly n)
  | add (a b : IExpr n)
  | sub (a b : IExpr n)
  | mul (a b : IExpr n)

namespace IExpr
variable {n : ℕ}
def ev (pts : List Int) : IExpr n → Int
  | p a => IPoly.ev n pts a
  | add a b => a.ev pts + b.ev pts
  | sub a b => a.ev pts - b.ev pts
  | mul a b => a.ev pts * b.ev pts
/-- Bound on the 1-norm of the expanded polynomial (`‖ab‖₁ ≤ ‖a‖₁‖b‖₁`). -/
def nm : IExpr n → Nat
  | p a => IPoly.nm n a
  | add a b => a.nm + b.nm
  | sub a b => a.nm + b.nm
  | mul a b => a.nm * b.nm
def zipAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: zipAdd as bs
  | [], bs => bs
  | as, [] => as
/-- Degree bounds per variable. -/
def dg : IExpr n → List Nat
  | p a => IPoly.dg n a
  | add a b => IPoly.zipMax a.dg b.dg
  | sub a b => IPoly.zipMax a.dg b.dg
  | mul a b => zipAdd a.dg b.dg
/-- **S19.** Meaning in `Lvl n`, compositionally. -/
noncomputable def denote : IExpr n → Lvl n
  | p a => IPoly.toLvl n a
  | add a b => a.denote + b.denote
  | sub a b => a.denote - b.denote
  | mul a b => a.denote * b.denote
end IExpr

/-- Kronecker points, outermost first: `x = N`, then each variable gets the previous
point raised to `(degree bound + 1)`. -/
def kpoints (N : Nat) (D : List Nat) : List Int :=
  (D.foldr (fun d (acc : List Int × Nat) => ((acc.2 : Int) :: acc.1, acc.2 ^ (d + 1)))
    ([], N)).1

/-- The Kronecker identity check, including its own bound computation. -/
def ident {n : ℕ} (lhs rhs : IExpr n) : Bool :=
  let M := lhs.nm + rhs.nm
  let B := Nat.log2 M + 2
  let pts := kpoints (2 ^ B) (IPoly.zipMax lhs.dg rhs.dg)
  lhs.ev pts == rhs.ev pts

/-- A nonzero test: a polynomial that evaluates to a nonzero integer is nonzero. -/
def nonzero {n : ℕ} (e : IExpr n) : Bool :=
  e.ev (kpoints 2 e.dg) != 0

/-- *Internal.* Kronecker injectivity with the checker's bounds: equal values at the
computed point mean equal meanings. -/
theorem ident_sound {n : ℕ} {lhs rhs : IExpr n} (h : ident lhs rhs = true) :
    lhs.denote = rhs.denote := sorry

/-- *Internal.* A nonzero value means a nonzero meaning. -/
theorem nonzero_sound {n : ℕ} {e : IExpr n} (h : nonzero e = true) : e.denote ≠ 0 := sorry

/-- **S20.** The scaled derivation of a tower on integer polynomials: `σ` and `δ`
with `toLvl (δ p) = toLvl σ · D (toLvl p)` and `σ ≠ 0`. It extends to `IExpr` by
linearity and Leibniz (`IExpr.δ`). -/
structure ScaledI {n : ℕ} (T : Tower n) where
  σ : IPoly n
  δ : IPoly n → IPoly n
  σ_ne_zero : IPoly.toLvl n σ ≠ 0
  spec : ∀ p, IPoly.toLvl n (δ p) = IPoly.toLvl n σ * T.D (IPoly.toLvl n p)

/-- **S20.** Computable, from the tower's steps (denominators cleared to integers). -/
def Tower.scaledI {n : ℕ} (T : Tower n) : ScaledI T := sorry

def IExpr.δ {n : ℕ} {T : Tower n} (S : ScaledI T) : IExpr n → IExpr n
  | p a => p (S.δ a)
  | add a b => add (a.δ S) (b.δ S)
  | sub a b => sub (a.δ S) (b.δ S)
  | mul a b => add (mul (a.δ S) b) (mul a (b.δ S))

theorem IExpr.denote_δ {n : ℕ} {T : Tower n} (S : ScaledI T) (e : IExpr n) :
    (e.δ S).denote = IPoly.toLvl n S.σ * T.D e.denote := sorry

/-- **S21.** The readable integrand language. -/
inductive FExpr (n : ℕ) where
  | x
  | t (i : Fin n)
  | int (k : Int)
  | add (a b : FExpr n)
  | sub (a b : FExpr n)
  | mul (a b : FExpr n)
  | div (a b : FExpr n)
  | pow (a : FExpr n) (k : ℕ)

namespace FExpr
variable {n : ℕ}
/-- **S21.** Meaning in `Lvl n` (field operations; `a / 0 = 0` as in any field). -/
noncomputable def denote : FExpr n → Lvl n
  | x => Lvl.x n
  | t i => Lvl.gens n i.succ
  | int k => (k : Lvl n)
  | add a b => a.denote + b.denote
  | sub a b => a.denote - b.denote
  | mul a b => a.denote * b.denote
  | div a b => a.denote / b.denote
  | pow a k => a.denote ^ k
/-- Numerator and denominator as expressions, without expanding anything. -/
def numDen : FExpr n → IExpr n × IExpr n
  | x => (.p (IPoly.x n), .p (IPoly.const n 1))
  | t i => (.p (IPoly.gen n i), .p (IPoly.const n 1))
  | int k => (.p (IPoly.const n k), .p (IPoly.const n 1))
  | add a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.add (.mul p s) (.mul r q), .mul q s)
  | sub a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.sub (.mul p s) (.mul r q), .mul q s)
  | mul a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.mul p r, .mul q s)
  | div a b => let (p, q) := a.numDen; let (r, s) := b.numDen; (.mul p s, .mul q r)
  | pow a k => let (p, q) := a.numDen; ((List.replicate k p).foldl .mul (.p (IPoly.const n 1)),
      (List.replicate k q).foldl .mul (.p (IPoly.const n 1)))
/-- Every denominator that occurs is nonzero (so `denote` never divides by zero). -/
def wellDefined : FExpr n → Bool
  | div a b => a.wellDefined && b.wellDefined && nonzero b.numDen.1 && nonzero b.numDen.2
  | add a b | sub a b | mul a b => a.wellDefined && b.wellDefined
  | pow a _ => a.wellDefined
  | _ => true
end FExpr

/-! **S22.** Packed evidence: a single `Nat` (format fixed in P12: a stream of
zigzag-encoded integers in base `2^64`, with length prefixes for the nesting). -/

structure Packed where
  data : Nat

/-- A root sum (D5): `R ∈ ℤ[z]`, `S, A, Q, g, H ∈ (ℤ[x, t…])[z]`, `B ∈ ℤ[x, t…]`,
`e ∈ ℤ`, with `S·A − B = R·Q` and `e·z·δS·A = g + R·H`. -/
structure RootSumK (n : ℕ) where
  R : List Int
  S : List (IPoly n)
  A : List (IPoly n)
  Q : List (IPoly n)
  g : List (IPoly n)
  H : List (IPoly n)
  B : IPoly n
  e : Int

/-- The decoded positive certificate: `v = vnum/vden`, logs `(p/q)·log(un/ud)`, and
root sums. -/
structure IntegralDataK (n : ℕ) where
  vnum : IPoly n
  vden : IPoly n
  logs : List (Int × Nat × IPoly n × IPoly n)
  roots : List (RootSumK n)

def decodeIntegral (n : ℕ) (c : Packed) : Option (IntegralDataK n) := sorry

/-- The trace term of a root sum in `Lvl n`: `Tr_R(z·D S·S⁻¹)`, with `S⁻¹ = A/B`
modulo `R` (spec level). -/
noncomputable def RootSumK.traceLvl {n : ℕ} (T : Tower n) (r : RootSumK n) : Lvl n := sorry

/-- The value of a root sum in a realization: `Σ_{R(α)=0} α·logDeriv(S(α))`. -/
noncomputable def RootSumK.eval {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L) (r : RootSumK n) : L :=
  ((((r.R.map (fun k : Int => (k : ℚ))).foldr (fun c p => Polynomial.C c + Polynomial.X * p) 0 :
      Polynomial ℚ).map (algebraMap ℚ C)).roots.map fun α =>
    algebraMap C L α * Differential.logDeriv
      ((r.S.map fun s => ρ.ρ (IPoly.toLvl n s)).foldr
        (fun c acc => c + algebraMap C L α * acc) 0)).sum

/-- The positive checker. It also rejects junk that would contribute `0` silently
(review L-5): a log term with `p = 0`, `q = 0` or `un/ud = 0`, `R = 0`, and a
non-squarefree `R`. -/
def checkTowerIntegralK {n : ℕ} (T : Tower n) (f : FExpr n) (c : Packed) : Bool := sorry

/-- The derivative check alone: `∫ f = vnum/vden`. -/
def checkDerivK {n : ℕ} (T : Tower n) (f : FExpr n) (vnum vden : IPoly n) : Bool :=
  let S := T.scaledI
  let (fn, fd) := f.numDen
  let vn : IExpr n := .p vnum
  let vd : IExpr n := .p vden
  f.wellDefined && nonzero vd && nonzero fd &&
    ident (.mul (.mul (.mul (.p S.σ) fn) vd) vd)
      (.mul (.sub (.mul (vn.δ S) vd) (.mul vn (vd.δ S))) fd)

/-- The root-sum check alone: `∫ f = Σ_{R(α)=0} α·log S(α)`. -/
def checkRootK {n : ℕ} (T : Tower n) (f : FExpr n) (r : RootSumK n) : Bool := sorry

/-! ### End-to-end soundness (the statements to sign off) -/

section EndToEnd
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- Derivative check, in `Lvl n`. Covers the checker's own bound computation. -/
theorem checkDerivK_sound {n : ℕ} (T : Tower n) (f : FExpr n) (vnum vden : IPoly n)
    (h : checkDerivK T f vnum vden = true) :
    f.denote = T.D (IPoly.toLvl n vnum / IPoly.toLvl n vden) := sorry

/-- Derivative check, in every realization. -/
theorem checkDerivK_sound_real {n : ℕ} (T : Tower n) (f : FExpr n) (vnum vden : IPoly n)
    (h : checkDerivK T f vnum vden = true) (ρ : Realization T C L) :
    ρ.ρ f.denote = (ρ.ρ (IPoly.toLvl n vnum / IPoly.toLvl n vden))′ := sorry

/-- Root-sum check, in `Lvl n` (trace form). -/
theorem checkRootK_sound {n : ℕ} (T : Tower n) (f : FExpr n) (r : RootSumK n)
    (h : checkRootK T f r = true) : f.denote = r.traceLvl T := sorry

/-- Root-sum check, in every realization (sum over the roots of `R` in `C`). -/
theorem checkRootK_sound_real {n : ℕ} (T : Tower n) (f : FExpr n) (r : RootSumK n)
    (h : checkRootK T f r = true) (ρ : Realization T C L) :
    ρ.ρ f.denote = r.eval ρ := sorry

/-- The whole positive certificate, in `Lvl n`. -/
theorem checkTowerIntegralK_sound {n : ℕ} (T : Tower n) (f : FExpr n) (c : Packed)
    (h : checkTowerIntegralK T f c = true) :
    ∃ d, decodeIntegral n c = some d ∧
      f.denote = T.D (IPoly.toLvl n d.vnum / IPoly.toLvl n d.vden) +
        (d.logs.map fun l => ((l.1 : Lvl n) / (l.2.1 : Lvl n)) *
          (T.D (IPoly.toLvl n l.2.2.1 / IPoly.toLvl n l.2.2.2) /
            (IPoly.toLvl n l.2.2.1 / IPoly.toLvl n l.2.2.2))).sum +
        (d.roots.map (RootSumK.traceLvl T)).sum := sorry

/-- The whole positive certificate, in every realization; hence an elementary
integral with the same constants (H8). -/
theorem checkTowerIntegralK_sound_real {n : ℕ} (T : Tower n) (f : FExpr n) (c : Packed)
    (h : checkTowerIntegralK T f c = true) (ρ : Realization T C L) :
    ∃ d, decodeIntegral n c = some d ∧
      ρ.ρ f.denote = (ρ.ρ (IPoly.toLvl n d.vnum / IPoly.toLvl n d.vden))′ +
        (d.logs.map fun l => ((l.1 : L) / (l.2.1 : L)) *
          Differential.logDeriv (ρ.ρ (IPoly.toLvl n l.2.2.1 / IPoly.toLvl n l.2.2.2))).sum +
        (d.roots.map (RootSumK.eval ρ)).sum := sorry

theorem checkTowerIntegralK_hasElementaryIntegral {n : ℕ} (T : Tower n) (f : FExpr n)
    (c : Packed) (h : checkTowerIntegralK T f c = true) (ρ : Realization T C L) :
    HasElementaryIntegral L (ρ.ρ f.denote) := sorry

end EndToEnd

/-! ### Sanity tests for S18–S22 -/

section KTests

-- Kronecker identity checks, decided by the kernel (no tower involved):
-- `(x + 1)(x − 1) = x² − 1` in `ℤ[x]`.
example : ident (n := 0) (.mul (.p ([1, 1] : List Int)) (.p ([-1, 1] : List Int)))
    (.p ([-1, 0, 1] : List Int)) = true := by decide +kernel
-- `x = 2` is rejected, although naive evaluation at `x = 2` agrees: the bound
-- computation is what makes the check sound.
example : ident (n := 0) (.p ([0, 1] : List Int)) (.p ([2] : List Int)) = false := by
  decide +kernel
example : IPoly.ev 0 [2] ([0, 1] : List Int) = IPoly.ev 0 [2] ([2] : List Int) := by
  decide +kernel
-- Level 1 (`ℤ[x][t]`): `(t + x)² = t² + 2xt + x²`.
example : ident (n := 1)
    (.mul (.p ([[0, 1], [1]] : List (List Int))) (.p ([[0, 1], [1]] : List (List Int))))
    (.p ([[0, 0, 1], [0, 2], [1]] : List (List Int))) = true := by decide +kernel
-- `nonzero` rejects the zero polynomial with trailing zeros, accepts `x`.
example : nonzero (n := 0) (.p ([0, 0, 0] : List Int)) = false := by decide +kernel
example : nonzero (n := 0) (.p ([0, 1] : List Int)) = true := by decide +kernel

-- End-to-end (statements; proofs after P2f/P12):
/-- `1/x` on `log x`, readable. -/
def oneOverX : FExpr 1 := .div (.int 1) .x
example : oneOverX.denote = 1 / Lvl.x 1 := sorry
-- `∫ 1/x = t` accepted; `∫ 1/x = t + 1` accepted (constants are free); `∫ 1/x = 2t`
-- rejected; a zero denominator in the integrand rejected.
example : checkDerivK logX oneOverX ([[], [1]] : List (List Int)) ([[1]] : List (List Int)) = true := sorry
example : checkDerivK logX oneOverX ([[1], [1]] : List (List Int)) ([[1]] : List (List Int)) = true := sorry
example : checkDerivK logX oneOverX ([[], [2]] : List (List Int)) ([[1]] : List (List Int)) = false := sorry
example : checkDerivK logX (.div (.int 1) (.sub .x .x)) ([[], [1]] : List (List Int))
    ([[1]] : List (List Int)) = false := sorry
-- Root sum: `∫ 1/(x(t² − 2))` on `log x`, the P1b certificate (`m = 2`): `R = 16z² − 2`,
-- `S = t − 4z`, `A = t + 4z`, `Q = −1`, `B = t² − 2`, `e = 4`, `g = 2 + 4t·z`, `H = 1`.
def f2 : FExpr 1 := .div (.int 1) (.mul .x (.sub (.pow (.t 0) 2) (.int 2)))
def r2 : RootSumK 1 where
  R := [-2, 0, 16]
  S := [([[], [1]] : List (List Int)), ([[-4]] : List (List Int))]
  A := [([[], [1]] : List (List Int)), ([[4]] : List (List Int))]
  Q := [([[-1]] : List (List Int))]
  g := [([[2]] : List (List Int)), ([[], [4]] : List (List Int))]
  H := [([[1]] : List (List Int))]
  B := ([[-2], [], [1]] : List (List Int))
  e := 4
example : checkRootK logX f2 r2 = true := sorry
-- Negative controls: perturbed `B`, perturbed `g`, and the wrong integrand.
example : checkRootK logX f2 { r2 with B := ([[-3], [], [1]] : List (List Int)) } = false := sorry
example : checkRootK logX f2 { r2 with g := [([[3]] : List (List Int)), ([[], [4]] : List (List Int))] } = false := sorry
example : checkRootK logX (.div (.int 2) (.mul .x (.sub (.pow (.t 0) 2) (.int 2)))) r2 = false := sorry

end KTests

end Risch.P0
```
