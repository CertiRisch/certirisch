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
statements) are drafted.** The P1b reviews (`notes/reviews/2026-10-30-p1b.md`,
`notes/reviews/2026-10-30-p1b-2.md`) are addressed ("P1b review revisions",
"P1b review 2 revisions"). **Signed off 2026-10-31:** S18, S19, S21, `ident`,
`nonzero`, S20 (`ITower`, `valid`, `scaled`); and, on the lead's conditions
(review 2 M-1 and M-2 done, the full test file passing, all met 2026-10-31),
`checkDerivK`, `checkRootK` and their soundness statements. **Not signed off:**
`Packed`, `decodeIntegral`, `checkTowerIntegralK` (no bodies; P12), S16
(P7.5). Library code: `Risch/Certificate/Kronecker.lean` (the computable
checkers, sorry-free) with `Test/KroneckerCheckers.lean` and
`scripts/mutation_checkers.py` (CI). The meanings in `Lvl n` and the soundness
proofs come with P2/P2f.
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

**Amendment to D3's computation, not its meaning (lead, 2026-11-09; P14).** `0`, `1`,
constants (`Frac.cst`, so `C` and `up`) and the variable `X` are built as `p/1` without
normalizing: `Frac.ofP p = ⟨RatFn.ofPoly p, Frac.ofPoly_isReduced p⟩` in
`Risch/Tower/Frac.lean`, instead of `Frac.mk (RatFn.ofPoly p)`. Every value is unchanged:
`Frac.ofP_eq_mk : ofP p = mk (RatFn.ofPoly p)`, proved by `toRF_injective` (uniqueness of
reduced forms). Why: the instances of `Lvl n` call `levelData n`, which the compiled code
rebuilds from level 0 on every use, and building `Frac`'s field computed `0` and `1` with a gcd
one level down. With the amendment, a rebuild computes no gcd. The measured gain is roughly 6–10× on
level-3 inputs, and the twelve K0b log-over-log-over-exp timeouts now answer
(`notes/p14-slow-inputs.md`, "Tower levels"). Proofs adjusted: `Frac.toRF_zero`, `toRF_one`,
`toRF_cst`, `toRF_X`; `hX` in `Risch/Exp/Spec/LogLevelDriverSpec.lean`; three `show`s in
`Risch/Structure/Descent.lean` (each now after `rw [Exp.OracleSpec.ofP_C']`). `Risch.Run.ofP`
(`FastResultant.lean`) is unchanged: redefining it as `Frac.ofP` caused `whnf` heartbeat
timeouts in `P11b/Body.lean` and `BaseLevelSpec.lean`.

**Role after P1 (lead, 2026-10-30).** `Lvl n` is the representation of the
*verified reference algorithm* and of all specifications. It must run only
on small examples. Real use goes through a separate fast, unverified
producer on the flat representation (integer polynomials `IPoly n`, S18–S22,
after P1b), whose answers are checked by the verified Kronecker checker over
the same data. No equivalence between
producer and reference is needed for soundness. P1's measurements are in
"P1 results and the revised plan".

### D4. The tower check is part of the algorithm (Cor. 9.3.1)

*Landed in ADR 0006 (2026-11-06; A5): `checkTower : (T : Tower n) → TowerCheck T` with S6 `checkTower_regular_iff`, S7 `checkTower_ne_failed`, and this statement kept as S6b through `TowerCheck.toOption`; Thm 9.3.1 by tower descent (S1), not Kähler differentials.* A passing check returns `.regular`, not a proof object `IsRegular`; the proof is S6.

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
  rational computation). The three conditions are integer polynomial
  identities checked by Kronecker evaluation (S22). The kernel does no
  polynomial division and no polynomial gcd (review 2, L-2). `powerSums`
  computes in `Rat`, whose operations normalize with `Nat.gcd`; ADR 0003 §6
  concerns polynomial gcds. An all-integer form (`lc^k·p_k`) exists if the
  `deg R = 64` time needs it (not measured).
- **Side conditions (P1b review H-1).** The three identities imply the
  root-sum claim only together with four checks, all made by `checkRootK`:
  - `lc R ≠ 0`;
  - `deg_z g < deg R`, by length; otherwise `g`'s high coefficients are
    silently dropped from the trace (forgery F1);
  - `B ≠ 0` (forgery F2);
  - `e ≠ 0` (forgery F3).

  `fd ≠ 0` and `σ ≠ 0` come from `wellDefined` and the tower descriptor.
  **Squarefreeness of `R` is not required** (review M-3): `eval` and the
  power sums both count multiplicity, so soundness does not need it.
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
  -- superseded 2026-11-03 (v0.4 review M-1): see "v0.4 review", the payload is
  -- (j) (hj : j + 1 ≤ n) (hexp : T.IsExpStepAt j) (α : Lvl j) (n₀ : Option ℕ)
  | parametricLogDeriv (m : ℕ) (hm : m + 1 ≤ n) (f w : Lvl (m + 1))
      -- G1: the §7.3 heuristic (p.253) returned "failed" on (f, w = Dθ/θ)
      -- over level m + 1 = k(t)
  | internalError          -- producer bug; proved impossible, as in Phase 1
```

*Amended 2026-11-02 (P7.5 §9, signed off):* `notElementary` from the reference
algorithm carries no certificate. Its meaning is proved by `risch_sound` about the run.
`checkNonElem_sound` and the negative certificate below move to the post-exit milestone.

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
| S15 | `RootSum n` (`R : Poly ℚ`, `S : Poly (Lvl n)` in `z`, evidence) and `RootSum.eval` (sum over the roots of `R` in `C`, with multiplicity) | *Revised by S22 after the P1b review (M-3).* Soundness tests: `∫ 1/(x(t² − 2))` accepted; **wrong integrand, perturbed `B`, perturbed `g` rejected**; forgeries **F1** (junk in `z`-degree ≥ `deg R`), **F2** (`B = 0`), **F3** (`e = 0`), **F4** (`R` with a trailing zero) rejected; `S` not invertible mod `R` is covered by `B ≠ 0`. *Moved to completeness tests* (P5/P13, not checker soundness): an `R` with a root that is not a residue; non-squarefree `R` (the checker accepts it; soundness counts multiplicity). Superseded: "`R = 0` rejected" is now `lc R ≠ 0` |
| S16 | **Not signed off** (review M-2). P0 placeholder: `NonElemCert n T f` (`residue`, `rde`, `down` to the prefix tower), `checkNonElem`, soundness with `IsRegularTower T`. Redesign in task P7.5, with its own sign-off | `exp(x²)` (Gaussian, agrees with H6c); `1/log x`; `exp(x)/x`; **`¬∫ log(log x)`**, where (5.13) fails in `ℚ(x)(log x)` (needs a node above level 0); **the certificate tree for an integrable `f` cannot check** (mutation tests) |
| S17 | `RischResult T f` (constructors carry the checker's `= true` proof), `UnknownReason T` (`parametricLogDeriv` carries the failing instance), `PLDOutcome`, the spec `paramLogDerivHeuristic`, `TowerRelation` | `unknown` is never returned on class-A corpus inputs; **`internalError` unreachable on regular towers** (proved); **every `unknown` on an exp tower cites an instance on which the p.253 heuristic fails** (`risch_unknown_spec`) |
| S18 | **Signed off 2026-10-31.** `IPoly n`: integer polynomials as nested lists (not canonical), with `zero`, `const`, `x`, `gen` (body written), `topPow`; `IExpr n`: `p`, `int`, `add`, `sub`, `mul`, and `lift` (an expression of the level below), with `ev`, a 1-norm bound `nm` and degree bounds `dg` | `(x+1)(x−1) = x²−1` by `ident` (kernel); **`IPoly 1 = Lvl 1` by `rfl` rejected** |
| S19 | **Signed off 2026-10-31.** `IPoly.toMv`, `IExpr.toMv` into `MvPolynomial (Fin (n+1)) ℤ` (variable 0 is `x`, variable `i+1` is `tᵢ₊₁`); `toLvl` and `IExpr.denote` *defined through* `toMv` (`aeval Lvl.gens`) (review M-2/L-2) | `(1/x).denote = 1 / Lvl.x 1` (statement) |
| S20 | **Signed off 2026-10-31** (`ITower`, `valid`, `scaled`; `toTower` now has a body, review 2 M-2). The integer tower descriptor `ITower n` (steps `log(un/ud)`, `exp(bn/bd)` over `IPoly n`), `valid` (`un, ud, bd` nonzero by `nonzero`), the noncomputable meaning `ITower.toTower : ITower n → Tower n` (total; junk `log 1` on invalid steps); `ITower.scaled` (`σ` and `δ` on `IExpr`, computed from integer data only, review H-2) with `scaled_spec` (`σ ≠ 0`, `δ = σ·D`) | **kernel-decided:** `log x`: `σ = x`, `δ t = 1`, **`δ t ≠ 0`**; Gaussian `δ θ = 2xθ`; `log log x`: `δ s = 1`; **kernel timing of `checkDerivK` measured** (P1b review revisions) |
| S21 | **Signed off 2026-10-31.** `FExpr n` (readable integrand), `denote`, `numDen`, `wellDefined`, invariant `denote_numDen` | **kernel-decided:** `1/(x − 2)` well defined (review M-1), **`1/(x − x)` not** |
| S22 | **`ident`, `nonzero` signed off 2026-10-31; `checkDerivK`, `checkRootK` and their statements signed off on the lead's conditions, met 2026-10-31; the rest not signed off.** Each checker is defined as `(…Parts …).all id`, and every conjunct has a forgery that only it stops (`Test/KroneckerCheckers.lean`; `scripts/mutation_checkers.py`). `ident` (own bounds); `nonzero` at `ident`'s base (review M-1, exact); `checkDerivK` (no separate `nonzero fd`, L-4); `powerSums`, `RootSumK`, `checkRootK` **with body** and the four side conditions (H-1); `RootSumK.traceLvl` defined from `R` and `S` only (trace from `Lvl n[z]/(R)` of `z·DS·S⁻¹`, `Ring.inverse`) (M-2); `RootSumK.eval`; end-to-end theorems `checkDerivK_sound(_real)` (any `C`, L-1), `checkRootK_sound(_real)`. *Not for sign-off yet* (no bodies, M-4): `Packed`, `decodeIntegral`, `checkTowerIntegralK` and its theorem. Internal lemmas: `ident_sound` (at `toMv`), `nonzero_iff`, `IExpr.denote_ne_zero`, `denote_numDen` | **kernel-decided positive controls** (M-4): `∫ 1/x = t`, `= t + 1`; Gaussian `∫ 2xθ = θ`, `∫ (2x²+1)θ = xθ`; `∫ −1/(x−2)² = 1/(x−2)`; root sum `∫ 1/(x(t²−2))`. **Kernel-decided negative controls:** `∫ 1/x = 2t`, `1/(x − x)`, `∫ θ = θ` on Gaussian; root sum: wrong integrand, perturbed `B`, perturbed `g`, **forgeries F1–F4**; `x = 2` rejected (bounds matter); `nonzero` rejects `[0,0,0]` and `x·x − x²` |

*Note (ADR 0006, 2026-11-06):* S13's `checkTower` (P7) landed as ADR 0006 D3 (A5).

*After review 2:* the computable part of S18–S22 is library code,
`Risch/Certificate/Kronecker.lean`, tested by `Test/KroneckerCheckers.lean` (all
`decide +kernel`) and by `scripts/mutation_checkers.py` (in CI). The meanings in
`Lvl n` and the statements are in `~/scratch/p2k3/FlatK3.lean` (appendix B). The
earlier record follows: S18–S22 (revised) were elaborated in `~/scratch/p2k2/FlatK2.lean`:
no errors, 55 `sorry` warnings; 30 tests decided by the kernel. Negative
controls (`~/scratch/p2k2/FlatK2Neg.lean`): seven, each rejected at its own
line. **S14 and S15 are revised by S22** and need sign-off again with S22. The
CompPoly-based draft and the first integer draft are superseded.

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

*Note (ADR 0006 A5, 2026-11-06):* `checkTower_eq_none_iff` above is superseded by S6, S7; its
text is kept as S6b via `TowerCheck.toOption`.

How to read them:
- **Degenerate integer towers (P1b review 2, L-1).** `ITower.valid` checks
  nonzero data, not regularity. `exp 0`, `log 2`, `log(x/x)` and
  `log x, log x²` are valid, and their new generator is a constant. The
  checker theorems are true in `Lvl n` for every valid descriptor. Their
  realization forms are vacuous over `Q̄` for such towers, and refer to an
  unintended realization over `ℂ`. The headline theorems require
  `IsRegularTower`, and gallery theorems on `ITower`s use the `Lvl`-level
  form or carry `IsRegularTower T.toTower` (P7).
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

**Phase 3 exit (proposed).** *Status per item: "Phase 3 exit status" (2026-11-05).*
- `v0.4`; *done (tags `v0.4-sound`, `v0.5-total`; `risch_correct_logTower`, 2026-11-03)*;
- `risch_correct` on all regular exp/log towers, including
  `exists_realization` (P3) (lead, 2026-10-30); *done 2026-11-05 (`Risch.risch_correct`)*;
- the exponential pipeline P11, sound, with `risch_unknown_sound`: every
  `unknown` cites an instance (reached by the run, proved about the run) on
  which the p.253 heuristic fails. *Amended 2026-11-02 (P7.5 §8.4, §9):* the
  statement is "`∫ f` elementary iff some `m ∈ ℤ`, `z ∈ k*` give
  `α = m·Dθ/θ + Dz/z` (the **element form**, §10–11) and the cited RDE has a
  solution of degree `≤ max(n₀, m)`", with the corollary
  **an unsolvable instance ⇒ `∫ f` not elementary**. The old "iff the instance
  is solvable" is refuted by a permanent control (P7.5 §9, item 4);
  *Done: P11a and P11b (`risch_unknown_sound`, and `risch_unknown_iff` on every regular tower
  since 2026-11-05).*
- per-example theorems through the algorithm: the Gaussian (agreeing with
  H6c), `exp(x)/x`, and `exp(x)(1 + x)` positive. `sin x / x` is optional
  and not in the exit (Q4): it needs `i` in the base;
  *Done 2026-11-05 by kernel evaluation (`Test/Kernel/ExitExamples.lean`; lead: a recorded
  exception to ADR 0003 §6; outside CI, in the local suite with a 20 GB cap, approved).*
- the full corpus has no `internalError`, and every `unknown` is logged.
  *Done 2026-11-05: `corpus/EXPLOG_TRIAGE.md` (no wrong definite answer either).*
- **The practical tool (lead, 2026-10-30, option 1).** The headline
  theorems above are about the *reference* algorithm `risch` on `Lvl n`.
  The practical tool is the fast producer (P14) plus the verified checker
  over integer data (`IPoly n`, S18–S22; P12). It is documented as **sound**: every
  `integral` answer it returns passed the checker (*amended 2026-11-02, P7.5 §9:* its negative
  answers are unchecked until the post-exit certificate milestone). Its **completeness is measured on the
  corpus, not proved**. The README keeps the two distinct.
  *Moved after the exit (lead, 2026-11-05), with P13's run through it (P14 is post-exit, as in
  P10c status 16); the exit's corpus ran through the reference algorithm, compiled.*

R1 (closing G1) is not an exit requirement.

**Milestone after the exit: tower check.** P7: `checkTower`,
`checkTower_eq_none_iff`, and `risch` returning `invalidTower`, which drops
the `IsRegularTower` hypothesis from the totality theorems. *Landed in ADR 0006 (2026-11-06; A5): `checkTower : (T : Tower n) → TowerCheck T` with S6 `checkTower_regular_iff`, S7 `checkTower_ne_failed`, and this statement kept as S6b through `TowerCheck.toOption`; Thm 9.3.1 by tower descent (S1), not Kähler differentials.*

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
| P2 | `Tower`, `Lvl n` for all `n`, derivation, `toModel`, `CharZero (Lvl n)` and a compatible `ratCast` (S10, S11; review L-3). The reference representation, run only on small examples: normalization uses `RatFn.normalizeR` (`Risch/Rational/FastDiv.lean`, done 2026-10-31): the unscaled-remainder gcd `gcdU` and the scaled-shift quotient `divR`, each proved equal to CompPoly's operation (see "P2 progress"). Tests above level 1 are proofs, not evaluations. Note (review L-7): stating lemmas on `Model` through the `RatFunc` API may meet the `Algebra ℤ (RatFunc K)` diamond (`notes/mathlib-diamond.md`). *Corrected (review P2–P3 M-1):* `Model n` does meet a ℚ-algebra diamond: since P3's global `instAlgebraMO : Algebra C (MO C n)` (signed off under ADR 0003 §4), instance search on `Algebra ℚ (Model n)` returns it, and it equals `DivisionRing.toRatAlgebra` only propositionally (`Test/ModelOverDiamond.lean`) | P1 | S11 tests | ~1,200 | 4–6 |
| P2f | **Integer flat representation and checker core (S18–S22, sign-off first):** `IPoly`, `IExpr` (with `lift`), `toMv`/`toLvl`/`denote`, `ITower` and `toTower`, `ITower.scaled` and `scaled_spec`, `FExpr` and `denote_numDen`; the Kronecker lemmas (`ident_sound` at `toMv`, covering the checker's own bounds and short degree lists; `nonzero_iff`); `checkDerivK`, `checkRootK` with end-to-end soundness | P2, P1b | proved; S18–S22 tests and forgery controls (rule 9b) | ~1,500 | 5–6 |
| P3 | `Realization`, `exists_realization` (iterated `MonomialExt`, H1 transport), including the base change: no new constants over `ℚ` implies none over `C`; `Realization.algebraicIndependent`. Both rebuilt on Phase 2's `eq_zero_of_sum_const_mul` (T14; Kolchin II.1 Cor. 1), no Wronskian; see follow-ups, item 3 (S12) | P2 | proved; S12 tests; **`toModel` commutes with `D`** (the S11 test deferred from P2, lead 2026-10-31) | ~1,200 | 4–6 |
| P4 | Hermite reduction in `k(t)` (Thm 5.3.1): spec, executable, agreement | P2 | proved; tests on `ℚ(x)(log x)` | ~900 | 3–5 |
| P5 | Rothstein–Trager in `k(t)`, Thm 2.4.1 (task 12), root-sum evidence (D5, S15); residue criterion Thm 5.6.1, Lemmas 5.6.1–5.6.2, Thm 5.7.1 | P4 | proved; S15 tests | ~1,800 | 6–9 |
| P6 | Linear algebra over `ℚ` with certificates (rank/inconsistency vectors); ConstantSystem (Lemma 7.1.2) | P2 | proved; tests | ~700 | 2–4 |
| P7 | *After the exit (Q3).* Structure-theorem check: Thm 9.3.1 (via 9.2.1 / Kähler, or direct), Cor. 9.3.1, `checkTower` (D4, S13); converses of H2a/H2b (Thms 5.1.1–5.1.2) | P3, P6 | proved; S13 tests | ~2,000 | 8–14 |
| P7.5 | **Redesign the negative certificate tree (S16), before P8** (review M-2). Node kinds for: (a) RDE and parametric-RDE non-existence in `k`, including PolyRischDECancelPrim's recursive `RischDE(b, lc(c))` (p.212) and NoCancel2's hand-back; (b) limited-integration non-existence, e.g. IntegratePrimitive's (5.13) failure (p.158); (c) negative answers of recognition oracles inside degree bounds (RdeBoundDegreePrim, ParamRdeBoundDegreePrim, pp.198, 228); coefficients in `k`, with ConstantSystem (pp.224–225) only as the last step; every node tied to `f` by its evidence (normal denominator, bound, SPDE data with Bézout evidence, ADR 0003 §6). Sanity test above level 0: `¬∫ log(log x)`. **Also (M-1 decision):** the `unknown` evidence, a checked reduction chain from `f` to the cited parametric-log-derivative instance, reusing the reduction nodes, with `risch_unknown_sound` elaborated. The task must produce an implementation estimate for this chain; if disproportionate, report (fallback: the per-example caveat). **Also (review P2–P3 I-4):** state and prove that `HasElementaryIntegralAnyConstants` is invariant under a differential `C`-isomorphism, the lemma that carries negative claims through `Realization.equivModel` | P0 | design written; statements elaborated; estimate; **its own sign-off** | — | 2–3 (design only) |
| P8 | RDE, shared stages: weak normalization, normal denominator, SPDE, NoCancel1/2, base-case bound (Thms 6.1.1–6.1.2, 6.4.1, Lemma 6.5.1, Cor. 6.3.1). Before the first negative claim is transferred: the invariance of `HasElementaryIntegralAnyConstants` under a differential `C`-isomorphism (review P2–P3 I-4; designed in P7.5) | P4, P6 | proved; tests over `ℚ(x)` | ~1,800 | 6–9 |
| P9 | Parametric RDE, limited integration (Thm/Cor. 7.2.1, LinearConstraints, ParSPDE), primitive cancellation, primitive bounds (Lemmas 6.3.2–6.3.3); CancelPrim (G3) | P8 | proved; tests | ~2,200 | 8–12 |
| P10 | IntegratePrimitive (Thms 5.8.1–5.8.2); top-level recursion with termination; `risch_correct_logTower`. *Revised 2026-11-03 (lead): split into P10a (model lemmas, row 7, array-based elimination), P10b (executable run, `risch_sound`; tag `v0.4-sound`), P10c (totality, root-sum producer); see "P10 design", P10.10 and P10.14* | P5, P9 | `v0.4` headlines | 7,200–12,250 (P10.14, after the P10b review; was ~1,200) | 24–39 (was 4–6) |
| P11 | Exponential case: special denominator, bound, CancelExp, the §7.3 heuristic (sound "failed"), IntegrateHyperexponential (Thms 5.9.1–5.9.2) | P10 | sound, as in the exit | ~2,000 | 7–11 |
| P12 | **Moved earlier (after P2f and P1b).** The full positive certificate over integer data (`checkTowerIntegralK`, S22), `NonElemCert` as redesigned in P7.5, checkers, end-to-end soundness. **Compact encoding** of the evidence (`Packed`, one `Nat`, decoded in the kernel); measured on the P1b sizes, including level 2 at `k = 13`, where nested literals took over 120 s to elaborate. *P1b review 2, L-5:* the body must check `q ≠ 0`, `un ≠ 0`, `ud ≠ 0` and `vden ≠ 0` for every log term and the rational part. A checker that clears denominators would otherwise turn `q/0 = 0` or `logDeriv 0 = 0` into `0 = 0`. Each check needs its own forgery control, defined as a `…Parts` conjunct under `mutation_checkers.py`. The integrand stays readable (`FExpr`). Per-example theorems through the reference algorithm wait for P10/P11 | P2f, P7.5 (negative part) | proved; mutation tests; encoding measured | ~1,800 | 6–8 |
| P13 | Corpus: exp/log smoke set (SymPy's `risch` tests, Bronstein's examples), with licences recorded; run through the practical tool (P14 + checker), completeness measured and logged | P12, P14 | runs; results logged | ~400 | 1–2 |
| P14 | **Fast producer (unverified):** integration on integer flat data (`IPoly n`) with fraction-free gcds (pseudo-remainders, content and primitive part) instead of nested-field arithmetic; emits certificates for the P12 checkers; in the corpus executable. Not part of any proof obligation | P12 | corpus runs; every answer checked | ~2,500 | 4–8 |
| R1 | *Research, not an exit item:* close G1. Step 1 (lead, 2026-10-30): a literature search on the parametric logarithmic derivative problem since Bronstein, starting from `sources/` (Raab–Singer, Du–Gao–Li–Li), reporting what is there before proposing anything. Options from Bronstein alone: (a) prove Ex. 7.1's generalized Lemma 7.3.1 and the recursive completion (p.253); (b) prove Bronstein's p.255 claim and use Cor. 9.3.1 | P11 | either totality on class B, or a documented obstruction | ? | 6–20+ |

*Note (2026-11-06):* P7 is done in ADR 0006 Part A (A5).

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

- **The cost is in CompPoly's gcd, not in data size.** *Corrected
  2026-10-31* (side investigation, `~/scratch/comppoly-div/ISSUE.md`; "P2
  progress"). The first diagnosis blamed the quotient work in `mod`/`div`
  (`q·X^k` by general multiplication). The dominant cost is instead
  `Raw.mod` scaling the dividend by `lc(q)⁻¹`: along the Euclidean loop the
  unit factors compound.
  - On a degree-31/30 example over `ℚ`, the largest coefficient at
    remainder degree 11 has about 291,000 bits with the scaling and about
    1,600 without; the scaled sizes grow by about ×1.6 per step.
  - Over `ℚ(x)` every coefficient operation is also a reduced field
    operation with its own gcd, which makes it worse.
  - The quotient work is a real but secondary cost for single `mod` calls,
    and makes no measurable difference to the gcd.
  - Build B (no scaling) does the same gcd in 171 ms (about 200 times faster)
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

## P1b review revisions (2026-10-30)

Review: `notes/reviews/2026-10-30-p1b.md` (verbatim, with resolutions). As
directed by the lead:

- **H-1 (forged root sums).**
  - `checkRootK` now has a body checking `deg_z g < deg R`, `B ≠ 0`,
    `e ≠ 0` and `lc R ≠ 0` (D5).
  - The forgeries F1–F3 and a trailing-zero `R` (F4) are permanent
    negative controls, decided by the kernel.
  - New CLAUDE.md rule 9b: negative controls must include adversarial
    forgeries.
- **H-2 (tower data in the kernel).**
  - The checkers take an integer tower descriptor `ITower n`.
  - `ITower.scaled` uses integer data only, building `σ` and `δ` as
    expressions, so no symbolic multiplication.
  - The meaning `ITower.toTower` is noncomputable, and `u ≠ 0` comes from
    `nonzero`.
  - The recursion over `IExpr` is written over a general index, so it is
    structural and the kernel reduces it.
  - **Measured** (`decide +kernel`, `proclimit.py`, sequential): the draft
    file alone takes 6.96 s; each case adds:

  | `checkDerivK` case | Δ over the base |
  |---|---|
  | `log x`: `∫ 1/x = t` | 0.12 s |
  | Gaussian: `∫ 2xθ = θ` / `∫ (2x²+1)θ = xθ` | ≈0 / 0.08 s |
  | `log x`: `D((t+x)/(xt−1))^k`, readable integrand, k = 2 / 6 / 10 / 13 | ≈0 / 0.18 / 0.33 / 0.41 s |
  | same, k = 6, wrong `v` (negative control) | rejected, 0.07 s |
  | `log log x`: `D(((s²+ts+x)/(xs+t))^k)`, readable, k = 1 / 2 / 6 | 0.10 / 0.40 / 0.78 s |

  For comparison, P1b's hand-coded checker took 0.8 s at `k = 13` and 0.95 s
  at level 2, `k = 6`. Noise is about ±0.1–0.3 s.
- **M-1.** `nonzero` uses `ident`'s base, so it is exact. `1/(x − 2)` is a
  positive test, and so are `t − 2x` and `∫ −1/(x−2)² = 1/(x−2)`.
- **M-2/L-2.**
  - New `IPoly.toMv` into `MvPolynomial`. `ident_sound` concludes
    `lhs.toMv = rhs.toMv`.
  - `toLvl` and `denote` are defined through `toMv`, and `gen` has a body.
  - `traceLvl` is defined from `R` and `S` only.
- **M-3.** Squarefreeness of `R` is no longer required. The
  completeness-type tests move out of the checker's list, and S15's test
  list is revised.
- **M-4.** A checker is signed off only after its positive controls are
  proved:
  - `checkDerivK` and `checkRootK`: proved by the kernel;
  - `checkTowerIntegralK` and `decodeIntegral`: not yet (no bodies; P12).
- **L-1.** `checkDerivK_sound_real` holds for any `C`.
- **L-3.** The short-degree-list lemma is part of `ident_sound`.
- **L-4.** The redundant `nonzero fd` is dropped. Gallery theorems for whole
  certificates state `decodeIntegral n c = some d`.

**Re-run of the reviewer's probes.**
- `~/scratch/review-p1b/ProbeHeadK.lean`, verbatim, against the spike
  checker with the four side conditions (`~/scratch/p2k2/ProbeHeadK_rev.lean`):
  - F1, F2, F3 are now rejected;
  - the honest certificate (P0) is still accepted;
  - P1 (wrong integrand, honest data) is still rejected.
- The unrevised file still accepts F1–F3, as before.
- The same cases in the draft's `checkRootK` are decided the same way.

## P2 progress: the gcd finding (2026-10-31)

**Finding.** CompPoly's `gcdMonic` was slow over nested coefficient fields because
`Raw.mod` scales the dividend by `lc(q)⁻¹` at every Euclidean step.
- Over `ℚ(x)` that scale factor is a rational function, so the remainders
  accumulate rational-function factors and every coefficient operation grows.
- The quotient computation was not the cause. Swapping only the remainder-only
  reduction (`gcdMonicR`, which keeps the scaling) gave little.
- A side investigation on `ℚ` (`~/scratch/comppoly-div/`) found the same:
  about 1× from the swap alone, 150–180× from dropping the scaling.

**Fix (library, `Risch/Rational/FastDiv.lean`, `359fc0a`).**
- `CPolynomial.gcdU`: Euclid with the unscaled remainder `modU p q = p %ₘ (q/lc q)`,
  which is Mathlib's `p % q`.
- `gcdU_eq : gcdU p q = gcdMonic p q`, proved at the polynomial level: both have
  `toPoly = normalize (gcd p q)`. The intermediate remainders differ by units, so
  the proof does not compare step by step.
- `divR = div` (quotient recursion with `subScaledShift`), `modR = mod`, and
  `RatFn.normalizeR = normalize` (`normalizeR_eq`). Every Phase 1 lemma about
  `normalize` applies unchanged.
- Only the three standard axioms. `Test/FastDiv.lean`: kernel-decided examples
  with negative controls.

**Timings.**
- Compiled, one at a time under `proclimit.py`, nothing else running (`ps`
  checked before each command). This is a re-run after a concurrent session's
  benchmarks contaminated the earlier runs.
- Build A is the library `normalize`; build B is the unverified schoolbook build
  of P1.

| Case | A: `normalize` | `normalizeR` with `gcdU` | B (unverified) |
|---|---|---|---|
| level-1 gcd, two degree-4 polynomials over `ℚ(x)` | 33.6 s | 25 ms | 180 ms |
| level 1, `D(((t+x)/(xt−1))²)` | 33.9 s | 43 ms | 22 ms |

With `normalizeR` on `gcdU`, larger cases:

| Case | Time |
|---|---|
| level 1, `((t+x)/(xt−1))^10` | 0.96 s |
| level 1, sum of 20 reciprocals | 3.7 s |
| level 1, `D(((t+x)/(xt−1))⁵)` | 12.7 s |
| level 2, `r³` | 3.3 s |
| level 1, derivative of a 10-term sum | over 120 s |
| level 2, every derivative | over 120 s (also in build B) |

So the reference representation runs small level-1 examples. Its level-2 tests
are proofs, not evaluations, as planned for P2.

**Re-run of the earlier tables (same conditions).**
- The P1 compiled table and the full P1b series (CompPoly and Kronecker) agree
  with the recorded numbers within noise, so the go/no-go conclusions stand.
- The P1b-review `checkDerivK` table, with its baseline measured before and after
  the cases (6.9 s and 6.7 s), agrees with the recorded increments within
  ±0.2 s.

## P4 design: Hermite reduction in `k(t)` (draft for sign-off, 2026-10-31)

P4 (Bronstein Thm 5.3.1, pp.138–139) needs four notions that the project does
not have yet: Bronstein's normal and special polynomials (Def. 3.4.2, p.92) and
simple and reduced elements (Def. 3.5.2, p.103). Page numbers are printed pages,
checked against the PDF (the offset is 11 in Ch. 3 and 9 in Ch. 5). They fix what the residue
criterion (P5) and the completeness theorem mean, so they need sign-off before
library code uses them. Draft file: `~/scratch/p4/Draft.lean`, copied in Appendix C. It elaborates
against the current library; the definitions and their sanity tests are proved,
and the two theorem statements below carry `sorry` (scratch only).

### S23 (proposed). Normal, special, simple, reduced

For a field `k` with `[Differential k]` and the monomial derivation of `k[t]`
with `Dt = η` (Mathlib's `Differential.implicitDeriv η`; on `k(t)` it is
`monomialDerivation (algebraMap η)`):

```lean
/-- Def 3.4.2: `gcd(p, Dp) = 1`. -/
def IsNormalPoly (η p : k[X]) : Prop := IsCoprime p (Differential.implicitDeriv η p)
/-- Def 3.4.2: `p ∣ Dp`. -/
def IsSpecialPoly (η p : k[X]) : Prop := p ∣ Differential.implicitDeriv η p
/-- Def 3.5.2: the (monic, reduced) denominator is normal. -/
def IsSimpleElt (η : k[X]) (f : RatFunc k) : Prop := IsNormalPoly η f.denom
/-- Def 3.5.2: the denominator is special (Bronstein's `k⟨t⟩`). -/
def IsReducedElt (η : k[X]) (f : RatFunc k) : Prop := IsSpecialPoly η f.denom
```

Choices for the lead:
- `IsCoprime` rather than `gcd = 1`. They agree over a field, and `IsCoprime`
  needs no `NormalizedGCDMonoid` or `DecidableEq`.
- `0` is special and not normal, as in Bronstein (`gcd(0, 0) = 0`). Units of `k`
  are both, which is the "(p) = (1)" case on p.92.
- The element notions use `RatFunc.denom` (monic, coprime to the numerator), so
  they do not depend on the representation.
- Location: `Risch/Monomial/Hermite.lean` (not `Risch/DifferentialAlgebra/`), with
  the definitions in their own section.

Sanity tests (proved in the draft; negative controls in bold), over
`k = ℚ(x)`, `D = d/dx`:
- `log x` (`η = 1/x`): `t` is normal; **`t²` is not normal**; `1/t` is simple.
- `exp x` (`η = t`): `t` is special; **`t` is not normal**; `1/t` is reduced,
  **not simple**.
- `tan x` (`η = 1 + t²`): `t² + 1` is special.
- Polynomials are both simple and reduced.
- **`1/t²` in `log x` is neither simple nor reduced**. So the trivial
  decompositions `(0, f, 0)` and `(0, 0, f)` fail, and the spec below is not
  vacuous.

### Statements (proposed)

```lean
variable {k : Type*} [Field k] [CharZero k] [Differential k]
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- Thm 5.3.1, existence form. -/
theorem hermite_exists (η : k[X]) (f : RatFunc k) : ∃ g h r : RatFunc k,
    f = (Δ η) g + h + r ∧ IsSimpleElt η h ∧ IsReducedElt η r ∧
      g.denom ∣ f.denom ∧ h.denom ∣ f.denom ∧ r.denom ∣ f.denom

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]

/-- Executable agreement, in the form of Phase 1's `hermiteReduce_spec`. -/
theorem hermiteReduceM_spec (η : Poly K) (f : RatFn K) :
    let (g, h, r) := hermiteReduceM η f
    f.toRatFunc = (Δ (toPoly η)) g.toRatFunc + h.toRatFunc + r.toRatFunc ∧
      IsSimpleElt (toPoly η) h.toRatFunc ∧ IsReducedElt (toPoly η) r.toRatFunc ∧
      g.toRatFunc.denom ∣ f.toRatFunc.denom ∧ h.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      r.toRatFunc.denom ∣ f.toRatFunc.denom
```

Notes:
- `hermite_exists` is a corollary of `hermiteReduceM_spec` only for computable
  `k`. It is stated separately because P5 and the completeness proof (P13) work
  on the model `RatFunc k` over a realization's level, which is not computable.
  It will be proved directly (the induction on p.138), or from a noncomputable
  copy of the loop.
- Bronstein's clause "`g = 0` or `μ(g) < μ(f)`" is left out: nothing in P5–P13
  uses it (it serves iterated Hermite, Ex. 5.3). This can be added if wanted.
- `[CharZero k]`: each step divides by `1 − m`, `m ≥ 2`.
- The executable runs on `Lvl (n+1) = Frac (Lvl n)`, with
  `Differential (Lvl n) := ⟨T.D⟩` as a local instance (policy D2 and the P2 `letI`
  decision). `Tower.D_unique` pins that instance.

### Algorithm and the lemmas it needs

The algorithm follows Phase 1's `hermiteReduce`: extended Euclid and gcds only, with
fuel arguments that are degree bounds and fallback branches that are proved
unreachable.
1. **Split the denominator** `d = d_s·d_n` with `d_s` special and every squarefree
   factor of `d_n` normal: `SplitFactor` (Thm 3.5.1, pp.99–100; pseudocode p.100), computed as
   `S = gcd(p, Dp)/gcd(p, dp/dt)`, recursively.
   - Needs Lemma 3.4.4 (p.93: the gcd of `p` and `Dp` across a coprime factorization).
   - Needs Thm 3.5.1(i): `S` is the product of the special irreducible factors.
   - The proof uses irreducible factors; the code does not.
2. **Canonical representation** `f = f_p + f_s + f_n` (p.102):
   - polynomial division gives `f_p`;
   - a Bézout split between `d_n` and `d_s`, which are coprime (p.100), gives
     `f_s` and `f_n`.
3. **Hermite steps on `f_n = a/d_n`**: Phase 1's `findSplit` search (`V` squarefree,
   `V² ∣ d_n`, `gcd(U, V) = 1`), plus the normality `gcd(U·DV, V) = 1`.
   - That normality holds because a squarefree divisor of `d_n` has only normal
     irreducible factors, and a squarefree product of normal irreducibles is
     normal (Thm 3.4.1, p.93).
   - The step itself is Phase 1's `hermiteStep` with `D` for `d/dt`:
     `b·u·Dv + c·v = a`, then `a ← (1 − m)c − u·Db` and `g += b/v^{m−1}`.
4. **Output**: `h = a/(u·v)` (simple, by step 3), and `r = f_p + f_s + q`
   (reduced: `k⟨t⟩` is a subring of `k(t)`, Cor. 4.4.1, p.121, as used on p.139).

Estimate: as in the task table, about 900 lines and 3–5 weeks. About half is
step 1's lemmas, which P5 reuses (the residue criterion needs splitting
factorizations).

**Asked of the lead:** sign-off on S23 and the two statements, or changes.
Nothing of P4 enters `Risch/` before that.

**Lead's decision (2026-11-01).** S23 is signed off, with two added negative
controls: **`t` is not special in `log x`**, and **`t + 1` is not special in
`exp x`**.
1. The `μ` clause is omitted, on condition that `hermite_exists` keeps the
   divisibility clauses: the denominators of `g`, `h` and `r` divide `f`'s.
   Confirmed: both statements keep all three.
2. `Risch/Monomial/Hermite.lean` is approved. CLAUDE.md now says that the
   sign-off rule covers any new definition a headline statement depends on, in
   any directory.
3. `IsCoprime` is approved.

## P5 design: the residue criterion and Rothstein–Trager in `k(t)` (draft for sign-off, 2026-11-01)

P5 needs two new definitions and three supporting statements. The ADR lists the
statements ("Supporting statements": Thm 5.6.1(ii), Rothstein–Trager in `k(t)`,
Thm 5.7.1) but has never drafted them. Per CLAUDE.md, the definitions need sign-off
before any library code uses them.

Draft file: `~/scratch/p5/Draft.lean`, copied in Appendix D. It elaborates against
`main` at `4dd1ec0`. The definitions and their sanity tests are proved; the three
statements carry `sorry` (scratch only).

### S24 (proposed). The Rothstein–Trager resultant in `k(t)`; "monic part constant"

```lean
/-- r(z) = res_t(d, a − z·Dd) in k[z], D the monomial derivation Dt = η
(Bronstein Thm 5.6.1, p.149). Sizes: deg d and the t-degree of a − z·Dd. -/
noncomputable def monoRTResultant (η a d : k[X]) : k[X] :=
  resultant (d.map C) (a.map C - C X * ((𝒟 η) d).map C) d.natDegree
    (a.map C - C X * ((𝒟 η) d).map C).natDegree

/-- r has a monic multiple with constant coefficients. -/
def MonicConstCoeffs (r : k[X]) : Prop := ∀ i, (r.coeff i / r.leadingCoeff)′ = 0
```

Choices for the lead:
- **`MonicConstCoeffs` instead of Bronstein's splitting factorization `r = rₙ·rₛ`
  with `rₙ ∈ k`.** The two are equivalent:
  - if `rₙ ∈ k`, the monic part of `rₛ` has constant coefficients (p.151);
  - if the monic `r` has constant coefficients, then `κ_D r = (lc r)′/lc r · r`, so
    `r` is special.
  
  This keeps `SplitFactor` out of the statements. One caveat: `MonicConstCoeffs 0`
  holds trivially. P5 will prove `monoRTResultant η a d ≠ 0` for normal `d` coprime
  to `a`, so the criterion cannot hold vacuously; the tests below have `r ≠ 0`.
- **Sizes.** `deg d` and the actual `t`-degree of `a − z·Dd`. For nonlinear
  monomials `Dd` can have degree above `deg d`. For `η = 1` and `deg a < deg d` the
  sizes are Phase 1's `(deg d, deg d − 1)`. P5 will prove agreement with Phase 1's
  `rtResultantMath` as a lemma.
- Location: `Risch/Monomial/ResidueCriterion.lean`.

Sanity tests (proved in the draft; `rt_deg_one`: for `d = t` and `Dt = c ∈ k`,
`r = a₀ − c·z`):
- `t = x` over `ℚ`, `∫ 1/t`: `r = 1 − z`, so `MonicConstCoeffs` holds (positive).
- `log x` over `ℚ(x)`, `∫ 1/log x`: `r = 1 − z/x`, monic part `z − x`.
  **`MonicConstCoeffs` fails** (negative). Once P5-ii is proved, this is the proof
  that `li` is not elementary.
- `log x`, `∫ (1/x)/log x = log log x`: `r = (1 − z)/x`, so `MonicConstCoeffs`
  holds (positive).

### Statements (proposed)

```lean
variable {k : Type*} [Field k] [Differential k] [CharZero k]

/-- P5-ii: Bronstein Thm 5.6.1(ii), p.149, negative direction. -/
theorem residue_criterion (η : k[X]) (hnc : ModelNoNewConstants η) {a d p : k[X]}
    (hd : IsNormalPoly η d) (hcop : IsCoprime a d) (hdeg : a.degree < d.degree)
    {h : RatFunc k} (hh : IsReducedElt η h)
    (hint : HasElementaryIntegralAnyConstants (MonomialExt k η)
      (ι p + ι a / ι d + h : RatFunc k)) :
    MonicConstCoeffs (monoRTResultant η a d)

/-- P5-RT: Thm 5.6.1(i)–(ii) with formula (5.8), pp.149–150, with algebraically
closed constants: f − Σ c·Du/u ∈ k[t] over the roots c of r,
u = gcd(d, a − c·Dd). -/
theorem rothsteinTrager_monomial (η : k[X]) (hC : ConstantsAlgClosed k) {a d : k[X]}
    (hd : IsNormalPoly η d) (hcop : IsCoprime a d) (hdeg : a.degree < d.degree)
    (hr : MonicConstCoeffs (monoRTResultant η a d)) :
    ∃ cs : List (k × k[X]), (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧
        cu.2 ∣ d ∧ cu.2 ∣ a - C cu.1 * (𝒟 η) d ∧
        ∀ w, w ∣ d → w ∣ a - C cu.1 * (𝒟 η) d → w ∣ cu.2) ∧
      ι a / ι d - (cs.map fun cu => RatFunc.C cu.1 *
        (monomialDerivation (ι η) (ι cu.2) / ι cu.2)).sum ∈ (algebraMap k[X] (RatFunc k)).range

/-- P5-7.1: Bronstein Thm 5.7.1, p.155. -/
theorem reduced_integral_form (η : k[X]) (hnc : ModelNoNewConstants η)
    (hC : ConstantsAlgClosed k) {f : RatFunc k} (hf : IsReducedElt η f)
    (hint : HasElementaryIntegralAnyConstants (MonomialExt k η) (f : RatFunc k)) :
    ∃ (v : RatFunc k) (cs : List (k × k[X])), IsReducedElt η v ∧
      (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧ IsSpecialPoly η cu.2) ∧
      f = monomialDerivation (ι η) v +
        (cs.map fun cu => RatFunc.C cu.1 * (monomialDerivation (ι η) (ι cu.2) / ι cu.2)).sum
```

**Departures from Bronstein (for the lead):**
1. **`hnc` (no new constants in `k(t)`) on P5-ii and P5-7.1.** Bronstein assumes
   only that `t` is a monomial. His proofs use Liouville over `k(t)` with constants
   algebraic over `Const(k)`, which needs `Const(k(t)) = Const(k)`. In a monomial
   with new constants, such as `η = 0`, Liouville's constants come from
   `Const(k(t))`, and Lemma 5.6.1's `E` is then not algebraic over `Const(k)`. Every
   use is in a regular tower (`hnc` holds there, by `MO_constants`), so the
   hypothesis costs nothing downstream. It is still an added hypothesis on a
   supporting statement.
2. **P5-RT and P5-7.1 assume algebraically closed constants (`ConstantsAlgClosed`,
   S9).** Bronstein states (5.8) with the roots in `k̄`, and Thm 5.7.1 over
   `k(c₁, …, cₙ)`.
   - With `Const(k)` algebraically closed, the roots of a constant-coefficient
     polynomial lie in `Const(k) ⊆ k`, so no field extension appears in the
     statement.
   - The completeness proof (P13) runs on models over a realization's constants
     `C`, which are algebraically closed. These are the forms it needs.
   - P5-ii keeps Bronstein's generality (no `ConstantsAlgClosed`). Its proof
     passes to a finite extension of `k`: the splitting field of `r·d`, with
     Mathlib's `differentialFiniteDimensional`. That is Bronstein's "replace `k` by
     `k̄`" (Cor. 3.4.1), done finitely.
3. **Polynomial part.** P5-ii takes `f = p + a/d + h`, with `p` arbitrary and `h`
   reduced, as in Bronstein. The proper part `a/d` comes from P4's `h` after the
   division that the P4 status deferred to P5.

**Root-sum evidence (S15 "exact fields").** S22 signed off the soundness evidence
(`RootSumK`, `checkRootK`), so positive claims need nothing more. D5's *completeness*
evidence (identities mod `R` showing `S(α, ·) = gcd(a − α·Dd, d)`) is only for
display and totality, and its format is certificate language. **Proposal:** P5
proves the mathematics (P5-RT). The completeness-evidence format moves to P12 (the
full positive certificate), with its own sign-off there. If you want it fixed in P5
instead, it needs a further draft.

### Proof plan

These internal definitions and lemmas do not appear in the signed-off statements:
- **Residues at a normal irreducible `p`:** `residueAt p f ∈ k[t]/(p)`
  (`AdjoinRoot p`), equal to `a·(Dd)⁻¹ mod p` for `f = a/d` (Bronstein Def. 4.4.1 and
  Thm 4.4.1, p.118). This is an internal definition; by CLAUDE.md's new rule it needs no
  sign-off, because no signed-off statement mentions it. It will be marked
  internal.
- **Cor. 4.4.2 (p.122):** `residue_p(Du/u) = ν_p(u)`, using Phase 2's valuations
  (`Risch/Monomial/Valuation.lean`).
- **Lemma 5.6.1**, and Thm 4.4.3 (p.124; with Lemma 4.4.3, p.123: the roots of `r`
  are the residues).
- **Liouville over `k(t)`:** Phase 2's `liouville_anyConstants`.
- **Passing to the splitting field of `r·d`.** This is the main risk: the model
  `MonomialExt k' η` over a finite extension `k'`, and transporting simple and
  reduced elements.
- **`monoRTResultant_ne_zero`**, and agreement with Phase 1 for `η = 1`.

Estimate: as in the task table, about 1,800 lines and 6–9 weeks. The finite-extension
step and Thm 4.4.3 are the largest parts.

**Asked of the lead:**
- sign-off on S24 (`monoRTResultant`, `MonicConstCoeffs`) and the three statements,
  or changes;
- departures 1–2: accept them, or ask for Bronstein's generality (then P5-RT and
  P5-7.1 need `k̄` in their statements);
- the S15 completeness-evidence proposal (defer to P12).

## P7.5 design: negative certificates and the `unknown` chain (draft for sign-off, 2026-11-01)

Scratch files (elaborated against `main` at `ecff7f8`; copied in Appendix E):
- `~/scratch/p75/Tree.lean`: the tree, the chain and the soundness statements (`sorry` proofs);
- `~/scratch/p75/ResidueNode.lean`: the residue node's evidence, an executable draft checker,
  its soundness statement, and 15 forgery tests (F1–F14, F11 in two variants);
- `~/scratch/p75/Invariance.lean`: the I-4 lemma, **proved**.

### 1. The tree (S16, redesigned)

`NonElemCert T f` (`f ∈ Lvl n`) has four node kinds. Each node is about the top monomial
`t` over `k = Lvl m`, and each carries a **Hermite link** `f = Δg + rest`, checked by
cross-multiplication without gcds (P4).

| node | claim | evidence | soundness from |
|---|---|---|---|
| `residue` | the simple part fails Thm 5.6.1(ii) | Hermite link; `d` normal (Bézout); `a, d` coprime (Bézout); `deg a < deg d`; `h` reduced (`D hd = hd·m`); an index with a non-constant coefficient of the monic part of `r` | `residue_criterion` (P5) + the agreement of the executable `r` (P8) |
| `primPoly` | log step: (5.13) has no solution (p.158) | Hermite link, `m = deg p`, `a = lc p`; subtree `LimIntNo k a (Dt)` | Thm 5.8.1 (P9) |
| `expPoly` | exp step: some RDE `Dv + i·b′·v = aᵢ` (5.16)/(5.17) has no solution in `k` | Hermite link, `i ≠ 0`; subtree `RdeNo k (i·b′) aᵢ` | Thm 5.9.1 (P10) |
| `down` | the remainder `a₀ ∈ k` has no elementary integral over `k` | Hermite link `f = Δg + a₀`; subtree at level `m` | the p.136 theorem (below) |

The subtrees:
- **`RdeNo T b c`** (no `y ∈ Lvl n` with `Dy + b·y = c`; P8, P10) has two constructors:
  - `system`: staged evidence (weak normalization, normal denominator, degree bound, SPDE data
    with Bézout evidence), ending in a ConstantSystem output and an **inconsistency vector**
    (P6, `solve_spec`);
  - `cancel`: the cancellation recursion `RischDE(b, lc c)` one level down (p.212).
- **`LimIntNo T a w`** (no `y` and constant `c` with `a = Dy + c·w`; §7.2, P9): staged evidence
  and an inconsistency vector.

At level 0 there is **no negative node**: every element of `ℚ(x)` has an elementary integral
with algebraic constants.

**Supporting statement for `down` (new, for sign-off):** for a regular tower and `t` a log
or exp over `k`, `f ∈ k` has an elementary integral over `k(t)` iff it has one over `k`
(Bronstein p.136, "having an elementary integral over `k(t)` is equivalent to having an
elementary integral over `k`"; any constants, algebraically closed `C`).
- For a log `t`, a term `c·Dt` is itself a log term over `k`.
- (⇐) is H8 in `k(t)`.
- (⇒) uses H7 and `reduced_integral_form` (P5): `f ∈ k` is reduced.
- Estimate: 300–500 lines (P9/P10).

**Sanity test `¬∫ log(log x)`** (ADR row P7.5) uses `down` and `residue` only, both of whose
mathematics is done:
- on `ℚ(x)(t₁ = log x)(t₂ = log t₁)`, `t₂ = D(x·t₂) − 1/t₁`;
- `down` then reduces to `−1/t₁` over `ℚ(x)(t₁)`;
- there a `residue` node certifies it, with `r = −1 − z/x` (the `li` example of P5).

### 2. Soundness statements

- `checkNonElem_sound_model`: over the model `MO C n` with `MD C T` (constants `C`,
  algebraically closed), `¬ HasElementaryIntegralAnyConstants (MO C n) (emb f)`.
- **`checkNonElem_sound`**: in **every** realization over an algebraically closed `C`. This
  is the signed-off P0 form, unchanged. It follows from the model form through
  `Realization.equivModel` (P3) and the I-4 lemma.

### 3. The I-4 lemma (proved)

```lean
theorem hasElementaryIntegralAnyConstants_congr {F F' : Type u} [Field F] [CharZero F]
    [Differential F] [Field F'] [Differential F'] (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′)
    (hC : ConstantsAlgClosed F) (f : F) :
    HasElementaryIntegralAnyConstants F f ↔ HasElementaryIntegralAnyConstants F' (e f)
```

The proof goes through Phase 2's H7/H8. Both sides are equivalent to a Liouville form, and a
Liouville form is carried along `e`. **The hypothesis `ConstantsAlgClosed F`** holds in every
use (`MO C n` and realizations over algebraically closed `C`). The general form would have to
move an elementary tower across `e`, including its intermediate fields; it is not needed.

### 4. The residue node: draft checker and forgeries

The checker is the conjunction of 9 conjuncts (`residueParts`, in S22's `…Parts` style):
- 0: `d ≠ 0`;
- 1: `hd ≠ 0`;
- 2: the Hermite link;
- 3: `d` normal (Bézout);
- 4: `a, d` coprime (Bézout);
- 5: `a/d` proper;
- 6: `hd` special;
- 7: `r ≠ 0`;
- 8: a non-constant coefficient of `r/lc r`.

`r` is computed by interpolation at `z = 0, …, deg d` (compiled code; the kernel encoding is
P12). Tests run over `ℚ(x)(t)` (`Frac ℚ` with `d/dx`, computable).
- **Genuine certificates accepted:** `∫ 1/log x`; the same with the non-canonical encoding
  `2/(2t)`.
- **Forgeries tried, all rejected** (the conjuncts that failed are in brackets):

| # | forgery | failed |
|---|---|---|
| F1 | the integrable `(1/x)/t = (log log x)′` with honest evidence, indices 0–2 (`r`'s monic part is constant) | [8] |
| F2 | integrable `(1/x)/t` presented with the evidence of `1/t` (link lie) | [2] |
| F3 | compensation through `h = (1/x − 1)/t` claimed reduced: the link holds, but `t` is not special | [6] |
| F4 | compensation through the polynomial part `q` | [2] |
| F5 | non-normal `d = t²` (`∫ 1/log² x`), zero Bézout data | [3, 8] |
| F6 | `a = d = t`, not coprime (would make `r` degenerate) | [4, 5, 8] |
| F7 | coefficient index out of range (`i = 5`) | [8] |
| F8 | exponential monomial, `1/t` with `d = t` (special, not normal) | [3, 8] |
| F9 | exponential, `1/t` moved into the reduced part (`d = 1`, `r` constant) | [8] |
| F10 | improper `a/d` (`a = t + 1`, `d = t`) | [5] |
| F11 | zero denominators: `d = 0` / `hd = 0` | [0, 2, 3, 5, 8] / [1] |
| F12 | a wrong `g` in the link | [2] |
| F13 | genuine `1/t` with wrong normality Bézout data | [3] only |
| F14 | genuine `1/t` with wrong coprimality Bézout data | [4] only |

Single-conjunct forgeries exist for 1, 2, 3, 4, 5, 6 and 8. **Conjuncts 0 and 7 are
redundant:**
- 0 is implied by 3 (Bézout fails for `d = 0`);
- 7 is implied by 8 (`lc 0 = 0` makes every quotient `0`, a constant).

`mutation_checkers.py` would therefore leave their mutants alive. **Asked:** drop them (the
S22 policy), or keep them as documented defence in depth with a mutation-script exemption.
Not representable, so not tried: trailing-zero encodings, because `CompPoly.CPolynomial` is
canonical by type. That changes in P12's integer encoding, where it becomes a forgery class
again.

### 5. The `unknown` chain (M-1)

`UnknownChain T f` carries:
- the cited instance `(m, hm, g, w)`;
- a list of **iff-preserving** steps:
  - `hermite`: `∫f ⇔ ∫(f − Δg)`;
  - `rtPass`: when `rₙ ∈ k`, the Rothstein–Trager part is elementary;
  - `expCoeff`: Thm 5.9.1, both directions;
  - `down`: p.136;
  - `rde`: the RDE stage reductions;
  - `pld`: "the current RDE is solvable ⇔ (7.37) is solvable", pp.252–253.

Each step kind needs an iff lemma; the negative tree needs only one direction of the same
lemmas.

**Statement (replaces `risch_unknown_spec`, for sign-off):**

```lean
def PLDSolvable (ρ : Realization T C L) (g w : Lvl (m + 1)) : Prop :=
  ∃ (n k : ℤ) (v : L), n ≠ 0 ∧ v ≠ 0 ∧ v ∈ IntermediateField.adjoin C (Set.range ρ.ρ) ∧
    (n : L) * ρ.ρ g = Differential.logDeriv v + (k : L) * ρ.ρ w

theorem checkChain_sound (hreg : IsRegularTower T) (c : UnknownChain T f)
    (h : checkChain c = true) (ρ : Realization T C L)
    (ρ' : Realization (Tower.prefix T (c.m + 1) c.hm) C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ PLDSolvable ρ' c.g c.w
```

Solvability is stated in the realization, with `v` in the `C`-span of the level (decision
asked: the alternative is `Lvl (m+1)` itself, i.e. `C = ℚ`). `Tower.prefix` is a placeholder in
the draft (P11 defines it).

**Implementation estimate for the chain:** 800–1,200 lines and 4–6 weeks *beyond* P8–P11.
- The iff versions of the stage lemmas cost little extra, because Bronstein's stages are
  equivalences.
- The `pld` link is the open part: which RDE case invokes the heuristic, and the exact
  equivalence. It is pinned down in P10/P11.

This is **not disproportionate**. Recommendation: proceed (no fallback to the per-example
caveat).

### 6. Asked of the lead
1. The S16 grammar: four nodes, `RdeNo{system, cancel}`, `LimIntNo`. Evidence fields are fixed
   per node in P8–P11, each with its own forgery list, as here.
2. The residue node's evidence and checker as drafted; conjuncts 0/7 (drop or exempt).
3. The `down` supporting statement (p.136).
4. I-4 with the `ConstantsAlgClosed` hypothesis (proved).
5. `checkChain_sound` replacing `risch_unknown_spec`; `PLDSolvable` in the realization's
   `C`-span.
6. The chain estimate: proceed.

### 7. Revision after review (2026-11-02; `notes/reviews/2026-11-01-p75.md`)

All review findings are adopted.
- **The tree.** Sub-instances are now computed by typing (H-1). The constant-residue node
  `logPart` is added (H-2). `LimIntNo.paramCancel`, `BoundEv.oracle` and `RdeNo.cancelPrim`
  require a `NotLogDerivRad` certificate by typing (M-1).
- **Residue checker.** It now has 7 conjuncts (0 and 7 dropped; the implication lemmas are
  kept as tests). Conjunct numbering after the revision: 0 `hd ≠ 0`, 1 link, 2 `d` normal,
  3 coprime, 4 proper, 5 `hd` special, 6 non-constant coefficient. All earlier forgeries are
  re-run: F1–F14 and the reviewer's A1–A8, all rejected (table in the review file).
  `logPart`'s own forgery list is LP1–LP6, all rejected.
- **The chain.** It is indexed by level (L-4). `PLDSolvable` is stated in the image of the
  cited level (H-3; the `v = eˣ` test shows the naive version is false).
  `risch_unknown_sound` is tied to `risch` (M-2).
- **The predicate.** The chain and the tree use `HasElementaryIntegralAnyConstants`, not
  the `HasElementaryIntegral` of the M-1 sketch (M-2). Over algebraically closed `C` they
  are equivalent (H7/H8, `hasElementaryIntegral_iff_anyConstants`). The any-constants form
  is the one that I-4 and H7 transfer, and the stronger negative.
- **Proved now** (`Invariance.lean`, Tree):
  - `constantsAlgClosed_MO` (L-2);
  - `transfer_negative`, with no extra hypothesis;
  - `IsRegularTower.of_snoc` (L-1). *Correction (P10 review M-3 (d), 2026-11-03): it was
    proved only in `~/scratch/p75`; it is now in `Risch/Tower/Regular.lean`.*
  - `Chain.le`.
- **Stated:** `down_iff` on the model levels (L-1), and `checkResidue_baseChange` (L-3).
- **Added to P8's agreement list:** `checkResidue_baseChange`, from tower data to the model
  (L-3); the agreement of the executable `rtResultantM` with `monoRTResultant`; and the
  soundness of `checkLogPart` and `checkResidue`.

The sign-off asks of §6 stand, with these revisions. The draft files are in
`~/scratch/p75/`: `Tree.lean`, `ResidueNode.lean`, `Invariance.lean`; `TreeFull.lean` and
`TreeChecks.lean` assemble them with the review checks.

### 8. Design assessment after review 2 (2026-11-02; `notes/reviews/2026-11-02-p75-2.md`)

Asked by the lead before any patching. This section contains no code; the only code change is
the H-4 fix (§8.5).

#### 8.1 The pattern

Both reviews found the same defect: a node's **type index** is a sub-problem instance
chosen by the certificate's author, and nothing checks it against `f`.

| finding | node | free index |
|---|---|---|
| review 1, H-1 (T1, T2) | `primPoly`, `expPoly` | the sub-RDE / limited-integration instance |
| review 2, H-1 (R1) | `RdeNo.cancelPrim` | `c′` (should be `lc c_k`, the loop's current `c_k`) |
| review 2, H-2 (R2) | `LimIntNo.paramCancel` | `(a′, w′)` and the parameter list |
| review 2, H-3 (R3) | `BoundEv` | the bound `B` and the oracle's question `q` |
| review 2, H-5 | `Chain.expCoeff`, `Chain.pld` | the sub-chain's integrand; `f, g, w` of the leaf |

Typing patches each index after the fact (`sub : RdeNo T (i·b′) (laurentCoeff pos neg i)`).
That works only where the sub-problem is a function of node data alone. It breaks as soon
as the sub-problem depends on the **solutions of earlier stages**, which is the normal case
in Bronstein's loops:
- `c_k` in CancelPrim (p.212);
- the extended parameter list in the parametric cancellation;
- `β` after a positive answer to the bound oracle (pp.198, 228).

The tree mirrors the algorithm's *decisions* but not its *data flow*. Every edge where data
flows is a place to forge.

#### 8.2 Option A: certificates carry only witnesses

**The rule.** A certificate holds only answers to questions the checker computes:
- solutions (`y` with `Dy + by = c`, checked by substitution);
- Bézout and divisibility data replacing every gcd (ADR 0003 §6);
- inconsistency vectors (`solve_spec`'s `inr`);
- positive oracle answers (`m, z` with `α = m·Dt + Dz`, checked);
- negative oracle answers, as a recursive certificate **for the question the checker
  computed**.

The certificate has no type indices. Its shape is
`check : Problem → Cert → Bool`, where `Problem` is computed. Soundness reads
`check P c = true → ¬ Solvable P`.

In practice, the model-level checker is the reference pipeline with every
nondeterministic or expensive step replaced by "read the witness and check it". Each
sub-problem is computed by the same stage functions (Hermite, weak normalization, SPDE,
the bound formulas, the cancellation recurrences) from `f` and the witnesses read so far.

How it removes the findings:
- **Review 1 H-1, review 2 H-1/H-2.** The sub-instance is the stage function's output:
  - `lc c_k` from `c` and the witnessed `q₀, …, q_{k−1}`;
  - `(a′, w′, params)` from `(a, w)` and the stage data.

  No index exists to forge. T1, T2, R1 and R2 become inputs on which the checker computes
  the honest sub-problem and then demands a certificate for it. That certificate does not
  exist when the sub-claim is false, so the forgeries fail.
- **H-3.** `B` is computed by the bound formula from `(a, b, c)` and the oracle answers. The
  oracle *question* is also computed from the stage, so a certificate for the wrong
  question (R3's `NotLogDerivRad (2/x + 1)` where p.198 asks `α = m·Dt + Dz`) is a
  certificate for a different `Problem` and fails the check. The positive branch is a
  witness `(m, z)` plus the recomputed `β` question.
- **H-5.** The `unknown` chain becomes the same trace with one branch left open. The other
  coefficients `i` carry their solutions, `a₀` carries a positive certificate, and the open
  branch ends at the PLD instance the checker computes. The `pld` leaf has no free
  `f, g, w`.

What it does **not** remove:
- statement bugs such as H-4, which concern the soundness statement, not the certificate;
- the witness checks themselves, each of which still needs adversarial forgeries (rule 9b).

The forgery surface shrinks to "is each witness check strong enough". That is the kind of
question the residue node's 7-conjunct suite already answers.

**M-1 (completeness on log towers) under A.** The gaps become the algorithm's own oracle
calls:
- (a) the bound oracles (integer limited integration, element log-derivatives) are computed
  questions answered by witness or recursion;
- (b) `NotLogDerivRad` becomes the run of the §5.12 recognition (residues, polynomial part,
  recursion one level down), not a single `system` node;
- (c) the parameter list is whatever the stage carries.

The grammar is then complete exactly when the pipeline is. The proof of completeness is
the producer–checker agreement: "on a regular log tower, the certificate `risch` emits for a
`notElementary` answer checks". That theorem is needed anyway for
`risch_ne_internalError` once `notElementary` carries a checked certificate. **It is the
same size as the checker's soundness proof.**

**The cost of A before the exit** is large, because A turns the checker into a second
pipeline:
- a checker covering every negative exit of P8–P11, about 12–15 stage kinds: 1,500–2,500
  lines;
- soundness per stage (reusing the stage lemmas): 1,000–1,800;
- base change per stage, as L-3 and H-4 (H-4 shows these statements are error-prone):
  400–800;
- forgery suites: 600–1,000 test lines;
- producer–checker agreement: 800–1,500.

That is about **4,300–7,600 lines and 15–25 weeks beyond P8–P11**. On top of that, P12's
kernel encoding of the negative part replaces every gcd in the pipeline by a witness:
**+1,500–2,500 lines, +5–8 weeks.**

#### 8.3 Option B: negative certificates off the exit path

The exit statements are proved **directly about the reference algorithm's run**:

- **`risch_sound`, `notElementary` branch.** By induction on the run (P10's recursion), each
  negative exit applies the one-direction stage lemma that P8–P11 prove anyway, for example
  "RdeBoundDegreePrim's bound plus an inconsistent bounded system ⇒ no solution". The proof
  is in the model, then transferred with I-4 (`transfer_negative`, proved). Supporting
  pieces:
  - `down_iff`;
  - the residue criterion;
  - `checkResidue_baseChange` as corrected, or its analogue for the executable residue test.

  Extra cost beyond P8–P11: **400–700 lines, 2–3 weeks**, mostly wiring the stage lemmas to
  the run's exits.
- **`risch_unknown_sound`.** The iff versions of the stage lemmas are chained along the run,
  and the cited instance is the one the run reached. There is no `Chain` type, no
  `checkChain`, and no chain forgeries. Extra cost: **600–1,000 lines, 3–5 weeks**. That is
  below §5's chain estimate (800–1,200, 4–6), because the data structure and its checker are
  gone. The statement correction in §8.4 is part of this.
- **What B gives up until the post-exit milestone:**
  1. *Kernel-checked negative per-example theorems.* Evaluating `risch` in the kernel would
     compute gcds on `Lvl n` (ADR 0003 §6; P2: tests above level 1 are proofs). The exit's
     negatives are therefore proved by hand from the stage lemmas, as `li_not_elementary`
     already is. `¬∫ log(log x)` costs about 100–200 lines (`down_iff` plus the residue
     criterion).
  2. *Certified negatives from the practical tool.* P14's negative answers would not be
     checked until the milestone, so the exit's "every answer it returns passed the checker"
     covers `integral` only. Negatives are reported as uncertified.
  3. *The signed-off S17 constructor and `checkNonElem_sound`.* `RischResult.notElementary`
     would carry no certificate (`Holds` and `risch_sound` are unchanged), and
     `checkNonElem_sound` moves to the milestone. **Both changes need the lead's sign-off.**

  Under B alone, the post-exit certificate milestone still costs about A's full amount,
  minus the stage lemmas.

#### 8.4 A correction needed under any option: the shape of the `unknown` iff

Checked against the PDF:
- **p.200, RdeBoundDegreeExp:** "if `α = m·Dt/t + Dz/z` for `z ∈ k*` and `m ∈ ℤ` then
  `n ← max(n, m)`";
- **p.254, Example 7.3.2:** "it arises from bounding the degree in `θ` of the solutions … of
  (7.43)".

So the PLD answer enters only as a **degree bound**. The exit's wording, "`∫ f` is
elementary iff that instance is solvable", fails in both directions:
- the RDE may have a solution within the unconditional bound `n₀` while the PLD instance is
  unsolvable;
- the PLD instance may be solvable with `m` while no solution of degree `≤ max(n₀, m)`
  exists.

This is argued from the algorithm. No concrete `f` was constructed.

What the run does support (proposed for sign-off), with the algorithm trying the bound `n₀`
first and returning `integral` if that succeeds:

> `∫ f` elementary **iff** `∃ m`, `m` solves the cited PLD instance (as `PLDSolvable`, with
> its `m` exposed) **and** the cited RDE has a polynomial solution of degree `≤ max(n₀, m)`.
> In particular, an unsolvable PLD instance gives `¬ ∫ f`.

`m` is unique (Lemma 6.2.2, cited on p.200), so this is a finite question once the oracle
answers.

Two more consequences:
- The run must finish the other coefficients `i` (and `a₀`) before reporting `unknown`.
  Otherwise a later definite "no" could make `∫ f` non-elementary regardless of the
  instance.
- With several open instances, `UnknownReason` cites a list, and the statement becomes a
  conjunction.

The details are pinned down in P11, where the exp-case bound is implemented.

#### 8.5 H-4, fixed now

`checkResidue_baseChange` now takes:
- `s : Step m`;
- `η := stepEta T s`;
- `IsRegularTower (T.snoc s)`.

It concludes `¬ HasElementaryIntegralAnyConstants (MO C (m+1)) (emb C (m+1) (Frac.mk f))`
under `MD C (T.snoc s)`. It moved to `Tree.lean`, next to `stepEta`.

Tests:
- R4 is a permanent test: the checker alone accepts it with `η = 0`.
- `stepEta_log_ne_zero` is proved.
- R4's `η = 0` arises from `log 2`, which is irregular; `log x` is admissible.

`checkLogPart` has no base-change statement yet. When it gets one, it takes the same
corrected form (listed, not done).

#### 8.6 Recommendation: B for the exit, with A's rule built into P8–P11

1. **Prove the exit directly (B).** `risch_sound`'s `notElementary` branch and the corrected
   `risch_unknown_sound` are proved about the run. The `NonElemCert` tree and `Chain` drafts
   are shelved. What carries over:
   - `down_iff`;
   - I-4 / `transfer_negative`;
   - `IsRegularTower.of_snoc`;
   - the corrected `checkResidue_baseChange`;
   - the residue node's checker and its forgery suite (the residue node is already
     witness-only: its input is `f`, and `η` is computed).
2. **Write P8–P11 in witness-passing style.** Each stage is
   `stage : Problem → Witness → Option Result`, and its lemma quantifies over **every**
   witness that passes the stage's checks: Bézout instead of gcd, an inconsistency vector
   instead of "the solver found none", a positive oracle answer checked by substitution.
   `risch` supplies the witnesses by computing them. P6's `solve_spec` already has this
   form. With this discipline the direct proof of B *is* the soundness of the replayed
   pipeline under any witnesses. The post-exit certificate is the recorded witness stream,
   the model-level checker is the replay, and A's rule holds by construction: the
   certificate contains no problem instances.
3. **After the exit: the certificate milestone.** It covers serialization, P12's integer and
   kernel encoding of the negative replay, its agreement with the model replay, forgery
   suites per witness check, and P14 emitting witnesses. It runs alongside P7.

**Estimates** (focused person-weeks beyond P8–P11; calibration as in "Estimates": actuals
have been far below, so the ratios matter more than the totals):

| route | before the exit | after the exit |
|---|---|---|
| A, now | 4,300–7,600 lines, 15–25 weeks (+P12 negative part 1,500–2,500, 5–8) | — |
| B alone | 1,000–1,700, 5–8 | the certificate route at about A's cost |
| **B + witness-passing (recommended)** | 1,500–2,700, 7–11 (B plus 10–20% stage overhead) | 2,500–4,000, 8–12 |

**Asked of the lead:**
1. The route: B + witness-passing, A, or B alone.
2. Under B, sign-off on:
   - `RischResult.notElementary` without a certificate (S17);
   - `checkNonElem_sound` and per-example kernel negatives moving to the milestone;
   - the exit's practical-tool claim covering `integral` answers only.
3. The corrected `unknown` statement (§8.4), replacing "iff the instance is solvable" in
   the exit.
4. H-4's corrected statement (§8.5).

### 9. Decisions of the lead (2026-11-02)

1. **Route: the combination.** B for the exit, and witness-passing stages in P8–P11, each
   sound for any witness passing its checks. This is now CLAUDE.md rule 9c.
2. **Signed off (the B changes):**
   - `notElementary` from the reference algorithm carries no certificate; its correctness is
     a theorem (`risch_sound`, proved about the run). S17 is amended accordingly.
   - `checkNonElem_sound` and kernel-checked negative per-example theorems move to a
     **post-exit milestone: negative certificates** (the recorded witness stream, its model
     replay, P12's integer and kernel encoding, P14 emitting witnesses; 2,500–4,000 lines,
     8–12 weeks).
   - Until then, the README limits "every answer checked" to `integral` answers (done).
   - The exit's negative per-example theorems (`¬∫ 1/log x`, `¬∫ log(log x)`) are proved
     from the stage lemmas, as `li_not_elementary` is.
3. **H-4:** the corrected `checkResidue_baseChange` (§8.5) is approved. The constant-residue
   node's base change, when written, takes the same form: `s`, `η := stepEta T s`,
   `IsRegularTower (T.snoc s)`, conclusion in `MO C (m+1)`.
4. **§8.4: approved in principle**, subject to a machine-checked concrete `f` on which the
   old iff fails. That `f` is kept as a permanent control. The corollary "an unsolvable
   instance ⇒ `∫ f` not elementary" is to be stated prominently, as its own theorem. The exit
   criteria are amended above.
5. **The `NonElemCert` tree and the `Chain` drafts are shelved** (`~/scratch/p75/`, Appendix
   E). What carries over:
   - `down_iff`;
   - I-4 / `transfer_negative`;
   - `IsRegularTower.of_snoc`;
   - `stepEta_log_ne_zero`;
   - the corrected `checkResidue_baseChange`;
   - the residue and constant-residue checkers with their forgery suites (F1–F14, A1–A8,
     LP1–LP6, R4), for the post-exit milestone.

   The review-2 forgeries R1–R3 become permanent tests of the witness-passing stages in P8
   and P9. Each stage must reject them by recomputing the honest sub-problem.

### 10. The §8.4 control (2026-11-02; `Test/UnknownIffControl.lean`, for the lead)

A machine-checked `f` on which the old `unknown` iff fails, kept as a permanent control.

**The setup.**
- Tower: `C(x)(θ)(φ)` with `θ′ = θ` (`θ = eˣ`) and `φ′ = β·φ`, where
  `β = 1/2 − 1/θ = (x/2 + e^{−x})′`.
- The integrand: `f = φ = exp(x/2 + e^{−x})`.
- The model: `MonomialExt` twice over `RatFunc C`, with `C` algebraically closed of
  characteristic 0.

**What the run does** (checked against the PDF; the heuristic is argued from its pseudo-code,
not executed, since it is P11):
1. H5 / Thm 5.9.1 reduces `∫ φ` to `Dy + β·y = 1` in `C(x)(θ)`.
2. RdeSpecialDenomExp (p.190) computes `n_b = −1`, `n_c = 0`, `n = 0`, `N = 1`, giving
   `θ·Dq + (θ/2 − 1)·q = θ` (`rde_iff_special`).
3. RdeBoundDegreeExp (p.200) has `d_a = d_b`, `n₀ = 0` and `α = −1/2` (`alpha_eq`). It asks
   whether `−1/2 = m·Dθ/θ + Dz/z`.
4. The p.253 heuristic on `(−1/2, θ)` with `w = 1` returns **failed** (`z = 1 ∈ k`).

So the run returns `unknown` with the instance `(g, w) = (−1/2, 1)`.

**Proved** (axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`):
- `pld_solvable`: (7.37) is solvable, since `2·(−1/2) = 1′/1 + (−1)·1`.
- `phi_not_elementary_anyConstants`: `∫ φ` is not elementary, new constants allowed. The
  ingredients:
  - `not_exists_rde`: `Dy + β·y = 1` has no solution in `C(x)(θ)`. A normal pole would grow
    under `D`. The lowest coefficient forces `y ∈ θ·C(x)[θ]`. The top coefficient gives
    `q_d′ = (k − d − 1/2)·q_d`, which is impossible in `C(x)`.
  - `not_isLogDerivRadical_β`: the step is regular, because at `θ` a logarithmic derivative
    has no pole while `β` has a simple one.
- **`old_unknown_iff_fails_ratFunc`**: `¬ (∫ φ elementary ↔ PLD737 (−1/2) 1)`.
- **`corollary_consistent_ratFunc`**: the element-form bound question
  `−1/2 = m + z′/z`, `z ∈ C(x)*`, is unsolvable, and `∫ φ` is not elementary. So the
  corollary of the corrected statement holds on this `f`.
- `positive_control`: in the same field, `∫ β·φ = φ` is elementary.

**A further correction this shows.** The old iff fails here not through the degree bound but
through the **notion of solvability**. (7.37) allows any `n ≠ 0` (radicals), and it is
solvable with `n = 2`, `m = −1`. The bound needs the element form `α = m·Dθ/θ + Dz/z` with
`z ∈ k*` (`n = 1`; p.200, review 2 M-4), which is unsolvable here. So §8.4's statement must
cite the **element form**, with its `m`:

> `∫ f` elementary **iff** `∃ m ∈ ℤ, ∃ z ∈ k*, α = m·Dθ/θ + Dz/z` **and** the cited RDE has a
> solution of degree `≤ max(n₀, m)`.
>
> Corollary, stated prominently: **if the element-form instance is unsolvable, then `∫ f` is
> not elementary.**

The degree-bound half of §8.4 (a solvable instance with no solution within
`max(n₀, m)`) is not exercised by this `f`; it is machine-checked separately in §12.

**Asked of the lead:** confirm the element form in the corrected statement. `UnknownReason`
would then cite `(α, θ)` at the bound, and the heuristic is used only to try to decide that
question.

### 11. Decisions of the lead on §10 (2026-11-02)

1. **Approved: the element form.** The `unknown` statement uses `α = m·Dθ/θ + Dz/z` with
   `z ∈ k*` (`n = 1`). `UnknownReason` cites `(α, θ)` at the bound, where
   `α = −lc(b)/lc(a)` comes from RdeBoundDegreeExp (p.200), or from the analogous oracle of
   RdeSpecialDenomExp (p.190) when `n_b = 0`.
2. **When the heuristic decides the bound question.** The p.253 heuristic answers (7.37),
   where `n ≠ 0` is free. The run uses its answer only in two cases:
   - **a solution with `n = 1`**: decided yes, with that `m`, and the bound is `max(n₀, m)`;
   - **a verified "no solution"**: "no" for (7.37) implies "no" for the element form; the
     soundness of the heuristic's "no" is a P11 lemma. The bound is then `n₀`.

   **A solution with `n ≠ 1` does not decide it.** Neither does "failed". In both cases the
   run reports `unknown`, citing the element-form instance.

   Tests (`Test/UnknownIffControl.lean`):
   - `boundQ_of_solution_one` and `not_boundQ_of_not_pld`: the two deciding cases are sound.
   - `n_two_undecided_no`: at `α = −1/2`, `(2, −1, 1)` solves (7.37), the rule leaves it
     undecided, and `BoundQ` is false.
   - `n_two_undecided_yes`: at `α = −1`, `(2, −2, 1)` solves (7.37), the rule leaves it
     undecided, and `BoundQ` is true (`m = −1`, `z = 1`). So an `n ≠ 1` solution is
     compatible with both answers.

   `HeurOut` and `boundAnswer` are test-local models. P11 implements the rule on S17's
   `PLDOutcome`.

### 12. The other half of §8.4, machine-checked (2026-11-02)

Timeboxed attempt, successful. This is the second control in `Test/UnknownIffControl.lean`
(`solvable_instance_not_elementary_ratFunc`; no `sorry`; axioms
`[propext, Classical.choice, Quot.sound]`).

**The setup.**
- Tower: `C(x)(θ)(ψ)` with `θ = eˣ` and `ψ′ = β₂·ψ`, where
  `β₂ = −1 − 1/θ = (−x + e^{−x})′`. The step is regular (`not_isLogDerivRadical_βs`).
- The integrand: `f = x·ψ`.

**What the run does.**
1. RdeSpecialDenomExp (p.190) gives `θ·Dq − (θ + 1)·q = x·θ` (`rde_iff_special₂`).
2. RdeBoundDegreeExp (p.200) has `n₀ = 0` and `α = 1` (`alpha_eq₂`).
3. The heuristic returns "failed" on `(1, θ)`, as on every constant `α` with `w = 1`
   (cf. Example 7.3.2, p.254). This is argued from the pseudo-code, not executed.

**Proved.**
- The element-form instance is solvable: `1 = 1·1 + 1′/1`, so `m = 1`.
- Hence the bound is `max(0, 1) = 1`.
- The RDE `Dy + β₂·y = x` has no solution in `C(x)(θ)` (`not_exists_rde₂`), so in particular
  none of degree `≤ 1`.
- `∫ f` is not elementary, new constants allowed.
- Hence `¬ (∫ f elementary ↔ BoundQ 1 1)`.

So the instance alone does not determine `∫ f` in either direction:
- the first control is radical-solvable with `∫ f` not elementary;
- this one is element-solvable with `∫ f` not elementary.

The corrected statement (§10–11) needs both clauses: element-form solvability with `m`, **and**
a solution of the cited RDE within `max(n₀, m)`.

**Shared proof.** Both controls use one reduction lemma, `rde_reduce` (any `s ∈ ℚ`, any `e ∈ K*`,
for `Dy + (s − 1/θ)·y = e`). It finishes differently at the top coefficient in each case.

## P8 design: RDE shared stages, witness-passing (draft for sign-off, 2026-11-02)

P8 is the first task under the combination route (P7.5 §9) and rule 9c. Its first sign-off
point comes before any implementation: the problem predicates and witness formats that every
later stage, and `risch_sound`'s `notElementary` branch, will depend on.

Draft: `~/scratch/p8/Draft.lean`, elaborated against `main` with 0 errors; `sorry` appears only in
the statements. It is copied in Appendix F.

### P8.1 Scope and sources

All are in Bronstein Ch. 6 (printed pages checked against the PDF):

| stage | source | negative exits |
|---|---|---|
| weak normalization | Thm 6.1.1, p.182; WeakNormalizer, p.183 | none (an equivalence) |
| normal denominator | Thm 6.1.2, p.184; Cor. 6.1.1, p.185; RdeNormalDenominator, p.185 | `e_n ∤ d_n·h²` |
| base-case degree bound | Lemma 6.3.1, p.193; RdeBoundDegreeBase, p.199 | none (a bound) |
| SPDE | Thm 6.4.1, p.202; SPDE, p.203 | `gcd(a, b) ∤ c`; bound `< 0` |
| no cancellation | Lemma 6.5.1, p.206; PolyRischDENoCancel1–3, pp.208–210 | a degree mismatch in the recursion |

Also in P8, with no sign-off needed:
- **done (step 0):** move the proved I-4 file (`~/scratch/p75/Invariance.lean`: `constantsAlgClosed_of_equiv`,
  `liouvilleForm_map`, `hasElementaryIntegralAnyConstants_congr`, `constantsAlgClosed_MO`,
  `transfer_negative`) into `Risch/Tower/Invariance.lean` before the first negative transfer
  (ADR row P8; lemma-map RISCH-25);
- the forgeries R1–R3 of review 2 become tests when the stages that would see them exist (R3 at
  the bound in P8/P9; R1, R2 in P9).

### P8.2 Definitions for sign-off

- **S25. The problems.**
  - `RdeSolvable η f g := ∃ y ∈ k(t), Dy + f·y = g`;
  - `PolyRdeSolvable η a b c n := ∃ q ∈ k[t], (q = 0 ∨ deg q ≤ n) ∧ a·Dq + b·q = c`.
- **S26. Witnesses, each with a `Check`** that only multiplies, compares and divides (no gcds;
  ADR 0003 §6):
  - `GcdEv`: `g, qa, qb, s, t` with `a = g·qa`, `b = g·qb`, `s·a + t·b = g`;
  - `SplitEv`: a splitting factorization `d = d_s·d_n` (p.100) with `d_n` normal by Bézout and
    `d_s` special by a quotient. These are S23's predicates (`IsNormalPoly`, `IsSpecialPoly`),
    witnessed;
  - non-divisibility, as a nonzero remainder (computed by division, not supplied);
  - **`NoPosIntRootEv` (design point, below).**
- **S27. `IsWeaklyNormalized η f`** (Def. 6.1.1, p.181): at every normal irreducible `p` where
  `f` has a simple pole, the residue is not a positive integer. It is stated by divisibility:
  `p ∤ a − n·Dp·d′` for `f = a/(p·d′)`.
- **The stage form.** Each stage is
  `stage : Problem → Witness → Outcome Problem′`, with `Outcome = next p | no | reject`. The
  next problem is computed. Its lemma holds for **every** witness:
  - `next p′` gives "solvable ⇔ solvable" (or "⇒" where only a bound is claimed);
  - `no` gives "not solvable";
  - `reject` is a witness-check failure. It becomes `internalError`, which is proved
    unreachable for the reference producer.

### P8.3 The design point: certifying weak normality

The normal-denominator "no" exit, and every later "no" through the bound `h`, is sound only if
`f` is weakly normalized (Thm 6.1.2's hypothesis). That is a statement that a resultant
`r(z) = res_t(a − z·Dd₁, d₁) ∈ k[z]` has **no positive integer root**. Bronstein computes the
roots (p.183). A witness must certify that the list is complete. Two options:

- **(a) Constants (recommended).** A positive integer `n` is a constant, so `r(n) = 0`
  implies `(κ_D r)(n) = 0`, where `κ_D` is the coefficientwise derivative (Mathlib's
  `Differential.mapCoeffs`). Witness:
  - `r₀ ∈ ℚ[z]` and `A, B ∈ k[z]` with `r₀ = A·r + B·κ_D r`, checked by multiplication;
  - `r₀ ≠ 0`;
  - no positive integer roots of `r₀`, excluded exactly over `ℚ` (Phase 1's rational-root
    machinery).

  It is sound for any witness (`NoPosIntRootEv.sound`, stated). It may need iterated `κ_D`,
  a combination of `r, κ_D r, κ_D² r, …`, when `gcd(r, κ_D r)` still has non-constant
  coefficients. Its completeness rests on the constant roots of `r` being Galois-stable
  algebraic constants, so their monic product lies in `ℚ[z]`. That is argued, to be proved
  in P8.
- **(b) Specialization.** Evaluate the coefficients at a rational point avoiding the nested
  denominators, which is a partial ring hom `Lvl m ⇀ ℚ`. Then bound and evaluate. This needs a
  new evaluation definition on `Lvl m`, with its own sign-off, and points can be unlucky.

**Asked:** (a), (b), or both.

### P8.4 Proposed sanity tests (written with the definitions)

*Superseded in part by P8.6–P8.7: "rejects `d_n = t²`" was wrong (review H-3) and is now "accepts `t²`".*

- `RdeSolvable`:
  - `Dy = 1` over `ℚ(x)` is solvable (`y = x`);
  - the Gaussian `Dy − 2x·y = 1` is not (reusing `not_exists_deriv_add_mul_neg_two_X_eq_one`);
  - `Dy + y = 1/x` is not (review 2, R1).
- `PolyRdeSolvable` is degree-sensitive: `Dq = 1` (`t = x`) is solvable at `n = 1` but not at
  `n = 0`.
- `GcdEv.Check` rejects `g = 0` for `a = b = 1`, and a `g` that does not divide.
- `SplitEv.Check` over `log x`:
  - it accepts `t·1` with `d_n = t`;
  - it rejects `d_n = t²`, since `gcd(t², 2t/x) = t`;
  - over `exp x`, it rejects `d_n = t`, since `t` is special.
- `NoPosIntRootEv`:
  - it accepts `r = z + 1` (`r₀ = z + 1`, `A = 1`, `B = 0`);
  - **no witness passes for `r = z − 1`** (by soundness);
  - a forgery with `r₀ = 1`, `A = B = 0` fails the identity.
- `IsWeaklyNormalized` (`t = x` over `ℚ`): `1/x` is **not** weakly normalized (residue `1`);
  `−1/x` and `(1/2)/x` are.
- Forgeries (rule 9b) for each `Check`:
  - zero data (`g = 0`, `d_n = 0`, `r₀ = 0`);
  - a non-canonical encoding (a trailing-zero `Poly`, in P12's integer encoding);
  - a witness for the wrong problem: under rule 9c, the checker recomputes the problem, so the
    witness must fail.

### P8.5 Asked of the lead

*Superseded by P8.8.*

1. S25, S26 and S27 as drafted.
2. The stage form (`Outcome`, lemmas for every witness, `reject` → `internalError`).
3. The weak-normality certificate: (a), (b) or both.
4. The sanity tests and forgery classes above.

### P8.6 Revision after review (2026-11-02; `notes/reviews/2026-11-02-p8.md`)

All the review's findings are adopted. The revised draft is `~/scratch/p8/Draft.lean`, with the
statements; `~/scratch/p8/Exec.lean` has the executable checks and 32 `#guard` tests. The first
draft is kept in `~/scratch/p8/v1/`. Both files are copied in Appendix F, revised.

- **H-1.** `[CharZero k]` is on every stage statement (section variable). **N1 is permanent:**
  `N1_solvable` (`y = t⁻³` over `ZMod 3`), `not_charZero_zmod3`, and a `fail_if_success` showing
  `normalDenom_no` no longer applies.
- **H-2.** There is a new stage `weakNormCheck` (`WeakNormEv`, 8 conjuncts in `Exec.lean`).
  - `d₁` is computed as `(d_n/g₁)/g₂` with `g₁ = gcd(d_n, Dd_n)` and `g₂ = gcd(d_n/g₁, g₁)`. It
    is complete by construction (WeakNormalizer, p.183).
  - `a` comes from `num = a·c + b·d₁`.
  - `r = res_t(a − z·Dd₁, d₁)` is computed (`weakNormRes`; the twin interpolates).
  - `weakNormCheck_sound : Check → IsWeaklyNormalized` is stated (via Thm 4.4.3).
  - **N3 is permanent:** `f = 1 + 1/x` fails only at conjunct 6, root `1`. The reviewer's `d₁ = 1`
    forgery fails at conjunct 0 (a wrong split) or 2 (a wrong gcd).
- **H-3.** `SplitEv` now witnesses normality of the squarefree part: `d_n = s·q_s`,
  `s^N = d_n·q_n`, and Bézout for `(s, Ds)`. `SplitEv.sound` is stated (every irreducible factor of
  `d_n` is normal). Tests:
  - "accepts `t²`" replaces "rejects `t²`";
  - **`∫ −1/x²` must not reject.** `h = x ≠ 1`, `x² ∣ x²`, and the next problem `x·Dq − q = −1`
    is solved by `q = 1 = y·h`;
  - forgeries `h = 1` and `gcd(x², 2x) = 1` are rejected.
- **M-1.** `r` is made squarefree first, by a witnessed `r/gcd(r, r′)`. The check is stated to run
  over `Lvl m`, where the constants are `ℚ`. **The `(2t − 3)/((t − 1)(t − 2))` example passes**:
  `r = −(1 − z/x)²`, squarefree part `−1 + z/x`, and `r₀ = 1 = (−1)·(−1 + z/x) + (−x)·κ(−1 + z/x)`.
  The same `(A, B)` on the unsquarefreed `r` fails.
- **M-2.** S25 gains `HasSpecialDenom` and `RdeSolvableSpecial` ((6.2), `q ∈ k⟨t⟩`). There is now
  a next-problem lemma, `normalDenom_next` (with `hwn`). `normalDenom_no` keeps `hwn`, marked
  "dropped if unused" (the review argues it is not needed).
- **M-3.** Every P8 stage now has a signature:
  - `Outcome.Sound` (the lemma form);
  - `special_prim` (`k⟨t⟩ = k[t]` when special polynomials are constants);
  - `boundBase` and `boundBase_sound` (Lemma 6.3.1, RdeBoundDegreeBase);
  - `SpdeEv`, `spde_no` and `spde_next` (Thm 6.4.1);
  - `noCancel1` and `noCancel1_spec`;
  - `NoCancel2Out`, `noCancel2` and `noCancel2_spec` (with the hand-back to P9).
- **L-1. Departure, recorded.** `h` uses `gcd(·, D·)` where Bronstein uses `d/dt` (Thm 6.1.2,
  p.184; p.185). For polynomials whose irreducible factors are all normal, the two agree:
  `ν_p(Dq) = ν_p(q) − 1 = ν_p(dq/dt)` for normal `p ∣ q`. `SplitEv` guarantees this for `d_n` and
  `e_n`, and hence for `c = gcd(d_n, e_n)`.
- **L-2.** `NoPosIntRootQ` is the decidable form: a Cauchy bound plus a finite check. It comes with
  `noPosIntRootQ_iff` (stated). `NoPosIntRootEv.sound` is **proved** from it (the review's proof).
  The citation is fixed: Def. 3.5.1 is on p.99 (SplitFactor is on p.100).

**Two further defects, found by the pre-sign-off checklist and fixed:**
1. **`deg 0` in the base-case bound** (item 2). With `natDegree 0 = 0`, `boundBase 1 0 1 = 0`,
   but `q′ = 1` has the solution `q = t`. Bronstein's `deg 0 = −∞` drops `deg b` from the `max`
   when `b = 0`, and the draft now does so. Tests: `boundBaseE 1 0 1 = 1`, and the naive reading
   gives `0` (kept as a control).
2. **Unreduced `RatFn`** (rule 9b, non-canonical encodings; CLAUDE.md on representational `=`).
   The executable checks read `den` as given.
   - `f = x/x²` passes the weak-normality conjuncts with `d₁ = 1`, although `1/x` has residue `1`.
   - `g = (x + 1)/(x²(x + 1)) = 1/x²` (solvable) would give a false "no": `e_n = x²(x + 1) ∤ h² = x²`.
   - Fix: Bézout witnesses that `(num, den)` are coprime, for `f` (weak normality) and for `f, g`
     (normal denominator). Both forgeries are now tests, and both are rejected.

### P8.7 Pre-sign-off checklist (CLAUDE.md), results

**1. Rule 9c table** (every input of every stage):

| stage | problem data (computed upstream or the input) | witnesses (checked) | computed by the stage |
|---|---|---|---|
| `weakNorm_iff` | `η, f, g` | `q ≠ 0` | next `(f − Dq/q, q·g)` |
| `weakNormCheck` | `f` | `cf` (reduced); `sp` (split of `den f`); `g1`, `g2` (gcds); `c, a, b` (checked by `den = d₁·c`, `num = a·c + b·d₁`); `rs` (gcd of `r, r′`); `np` | `d₁ = g2.qa`; `r`; `r′`; the squarefree part `rs.qa` |
| `normalDenom_next` / `_no` | `f, g`; `hwn` **from `weakNormCheck_sound`** | `cf, cg`; `sd, se`; `c₀, c₁, c₂`; `h` (quotient `c₁ = h·c₂`, `c₂ ≠ 0`) | the gcd arguments; next `(d_n h, d_n h f − d_n Dh, d_n h² g)`; the "no" test (a remainder) |
| `special_prim` | `a, b, c` (from the previous stage) | none | `hsp` is a property of the step, proved from regularity (Thm 5.1.1), not supplied |
| `boundBase` | `a, b, c` | none | everything, including integrality over `ℚ` |
| SPDE | `a, b, c, n` | `g` (gcd); `qc`; `r, z` (checked by `qc = a′z + b′r`, `deg r < deg a′`; unique) | next `(a′, b′ + Da′, z − Dr, n − deg a′)`; "no" by remainder |
| `noCancel1/2` | `b, c, n` | none | the solution or "no"; the hand-back `(h, b₀, c₀)` |

No stage takes problem data from the producer. The one bare hypothesis left is `hwn` on
`normalDenom_next`/`_no`. The pipeline discharges it with `weakNormCheck_sound`.

**2. Degenerate settings:**

| setting | effect | resolution / test |
|---|---|---|
| characteristic `p` | Lemma 6.1.1 fails, and v1 proved `False` (N1) | `[CharZero k]`; N1 permanent |
| zero derivation (`η = 0`, `t` constant) | no normal polynomials; every polynomial is special | statements hold. Test: `d_n = t` rejected (Bézout), `d_s = t` accepted |
| `b = 0` in the bound | `deg 0` convention | **defect 1**, fixed; test |
| `c = 0` | `natDegree 0 = 0` over-approximates the bound | sound (a larger bound); `n < 0 ⇒ q = 0` by S25 |
| `a = 0` or `a = b = 0` in SPDE | `g = gcd(0, b) = b`; for `a = b = 0`, `g = 0` with **free quotients** | `spde_no` is still true (`b·q = c`; `0 = c`). *Corrected (review 2, H-1):* the v2 claim "`spde_next` needs `0 < deg a′`" was **wrong**, because the guard does not pin `a′` (forgery S1). Now `a ≠ 0` (p.202) is required, and `spdeStep` rejects `a = 0`; S1 is a Lean and a `#guard` test |
| `f = 0`, `g = 0`, constant `f` | trivial denominators | tests `triv`, the `−1/x²` run with `f = 0` |
| repeated factors in `den f`, `den g` | v1's `SplitEv` rejected them | H-3 fixed. Tests `1/x²` (`d₁ = 1`), `1/(x²(x + 1))` (`d₁ = x + 1`, rejected for residue `1`), `−1/x²` |
| repeated roots of `r` | route (a) incomplete | M-1 fixed (squarefree part); the `(2t − 3)/((t − 1)(t − 2))` test |
| unreduced encodings | false "no" | **defect 2**, fixed; two forgery tests |
| constants beyond `ℚ` (`MO C m`, `C ⊋ ℚ̄`) | route (a) incomplete for transcendental constant residues | the check runs over `Lvl m` (stated); the model is reached by base change |

**3. Honest-input controls** (each "no" or reject exit, on an ordinary or solvable input):

| exit | honest input that must pass | test |
|---|---|---|
| weak normality reject | `f = 1` (after WeakNormalizer of N3), `−1/x`, `1/x²`, `(2t − 3)/((t − 1)(t − 2))` over `log x` | `triv`, `negx`, `dbl`, `m1` |
| normal denominator reject | `Dy = −1/x²` | `ndX2` (next problem solved by `q = 1`) |
| normal denominator "no" | does not fire on `−1/x²`; fires on the unsolvable `Dy = 1/x` | both are tests |
| SPDE reject / "no" | `x·Dq − q = −1` passes to `(x, 0, 0, −1)` (`q = 1`); `x²·Dq + x·q = 1` gives "no" (no polynomial solution) | both are tests; plus the forgery `gcd(x², x) = 1`, rejected |
| bound | `q′ = 1` (bound `1`); the Gaussian (bound `0`, Ex. 6.3.2); `t·q′ − 3q = t³` (cancellation, `m = 3`) | `boundBaseE` tests |
| no-cancellation "no" | not executable yet | P8 implementation tests: `Dq + t·q = t² + 1` (`q = t`, NoCancel1) must not give "no" |

**4. No unstated signatures.** Every stage of P8.1 has a stated lemma (14 statements with `sorry`).
`NoPosIntRootEv.sound` is proved.

### P8.8 Asked of the lead (revised)

1. S25 (`RdeSolvable`, `HasSpecialDenom`, `RdeSolvableSpecial`, `PolyRdeSolvable`), S26
   (`GcdEv`, `SplitEv` with the squarefree part, `NoPosIntRootQ`/`NoPosIntRootEv`, and the
   coprimality witness of the executable twin), and S27, as revised.
2. The stage form (`Outcome.Sound`) and the stage signatures of P8.6 (M-3).
3. Route (a) for weak normality, with the squarefree step, over `Lvl m`. Option (b) is not needed
   (review Info).
4. `normalDenom_no` keeps `hwn`, marked "drop if unused".
5. The two checklist defects and their fixes.

### P8.9 Revision after review 2 (2026-11-02; `notes/reviews/2026-11-02-p8-2.md`)

All the findings are adopted. The revised drafts are `~/scratch/p8/Draft.lean` (0 errors, 16
statements with `sorry`) and `~/scratch/p8/Exec.lean` (39 `#guard`s, all passing). v2 is kept in
`~/scratch/p8/v2/`.

- **H-1.** `spde_next_bounded` and `spde_next_recover` take `a ≠ 0` (p.202, "`a ≠ 0`"; SPDE's input
  spec, p.203), and `spdeStep` rejects `a = 0`. **S1 is permanent** in both forms:
  - Lean: `S1_check`, `S1_ha`, `S1_lhs`, `S1_rhs`;
  - `#guard`: v2 returned `next (x, 1, 1, −1)`, and the stage now rejects.

  The P8.7 row is corrected.
- **H-2. The stage form changes (shown below, awaiting the lead).** Bounded stages use
  `Outcome.SoundBounded`, with `next` giving `S p → S′ p′` and `S′ p′ → S∞ p`. SPDE's `next`
  lemma is split into `spde_next_bounded` and `spde_next_recover`. **S2 is permanent:**
  - `S2_lhs`, `S2_rhs` and `S2_not_iff` refute the old `⇔`;
  - `S2_recovered`: the recovered `q = x` solves the original at degree `1 > n = 0`;
  - the `#guard` computes the next problem `(x², 1 + 2x, 0, −2)` and checks the recovered
    solution.
- **M-1.**
  - The new predicate `IsDdt η` (`D = d/dt`: `η = 1` and `D|k = 0`) and `delta η = deg η`.
  - `noCancel1_spec` takes `b ≠ 0 ∧ (IsDdt η ∨ deg b > max(0, δ − 1))` (p.208).
  - `noCancel2_spec` takes `(b = 0 ∨ deg b < δ − 1) ∧ (IsDdt η ∨ δ ≥ 2)` (p.209), with
    `deg 0 = −∞`.
  - The executable `noCancel1E` is added, with tests:
    - **`q′ + q = x` → `q = x − 1`**;
    - "no" at bound 0;
    - `Dq + t·q = t² + 1` → `q = t`, the P8.7 control, now executable.
- **L-1.** `special_prim` now takes `b, c : k(t)` with reduced denominator `1`, and uses
  `b.num, c.num`. The glue lemma `normalDenom_next_prim_denom` (the normal-denominator outputs
  have denominator `1` in the primitive case) is stated. The executable `specialPrimStage` divides
  exactly by a constant denominator and rejects otherwise; there are tests for both.
- **L-2.** The bounds are `n : ℤ` where Bronstein allows `+∞` (NoCancel1, p.208). That is harmless:
  every caller supplies a finite bound (`boundBase`; `special_prim`'s `∃ n`, whose witness is the
  bound P9/P10 compute). Recorded on `noCancel1`.
- **CLAUDE.md, checklist item 2:** every degenerate row is backed by a machine-checked test where
  feasible, not only a reason.

**The revised stage-form statements (for the lead):**

```lean
/-- Exact stages (weak normalization; normal denominator into `k⟨t⟩`), unchanged. -/
def Outcome.Sound {P P' : Type*} (S : P → Prop) (S' : P' → Prop) (p : P) : Outcome P' → Prop
  | .next p' => (S p ↔ S' p')
  | .no => ¬ S p
  | .reject => True

/-- Bounded stages (new). `S` is bounded, `Sinf` unbounded, `S'` the next problem with its
bound. -/
def Outcome.SoundBounded {P P' : Type*} (S Sinf : P → Prop) (S' : P' → Prop) (p : P) :
    Outcome P' → Prop
  | .next p' => (S p → S' p') ∧ (S' p' → Sinf p)
  | .no => ¬ S p
  | .reject => True

theorem spde_next_bounded (η a b c : k[X]) (n : ℤ) (ha0 : a ≠ 0) (e : SpdeEv k)
    (he : e.Check a b c) (ha : 0 < e.g.qa.natDegree) :
    PolyRdeSolvable η a b c n → PolyRdeSolvable η e.g.qa (e.g.qb + (𝒟 η) e.g.qa)
      (e.z - (𝒟 η) e.r) (n - e.g.qa.natDegree)

theorem spde_next_recover (η a b c : k[X]) (ha0 : a ≠ 0) (e : SpdeEv k) (he : e.Check a b c)
    (m : ℤ) :
    PolyRdeSolvable η e.g.qa (e.g.qb + (𝒟 η) e.g.qa) (e.z - (𝒟 η) e.r) m →
      ∃ n : ℤ, PolyRdeSolvable η a b c n
```

**Which stages use which form:**
- `Outcome.Sound`: weak normalization and the normal denominator. Both are equivalences:
  `RdeSolvable ↔ RdeSolvableSpecial`, with no bound.
- `Outcome.SoundBounded`: SPDE and the no-cancellation hand-back.
- Terminal stages (`noCancel1`, a `sol`) return a solution together with its bound check.

**How the pipeline uses the two forms:**
- **"no"** composes the `⇒` halves down to the final "no", so `¬ S_n` at the start. With the
  degree bound (`boundBase_sound`: every solution has `deg ≤ n`), that becomes `¬ RdeSolvable`.
- **A solution** found at the end composes the recovery halves, giving an unbounded solution of
  the original. That is all `integral` needs.

**Asked:**
1. `Outcome.SoundBounded` and the split SPDE lemmas, as above.
2. The rest of P8.9.

## P8 status (2026-11-02)

P8 (RDE shared stages, witness-passing) is **done** on branch `p8-rde-stages`, as signed off
(S25–S27, `Outcome.Sound` and `Outcome.SoundBounded` with the unbounded recovery clause, the
split SPDE lemmas). Nothing in `Risch/Rde/` uses `sorry`; all axioms are the three allowed.

| module | content (all proved) |
|---|---|
| `Risch/Rde/Stage.lean` | `Outcome`, `Outcome.Sound`, `Outcome.SoundBounded`, `bind`; the composition lemmas `SoundBounded.bind` (bounded then bounded) and `Sound.bind` (exact then bounded); `no_imp`, `recover` |
| `Risch/Rde/Basic.lean` | S25–S27; `SplitEv.sound`; `noPosIntRootQ_iff` (via Mathlib's Cauchy bound); `NoPosIntRootEv.sound` |
| `Risch/Rde/WeakNorm.lean` | `weakNorm_iff` (Thm 6.1.1); `WeakNormEv`; **`weakNormCheck_sound`** (a residue at a simple normal pole is a root of `r`, hence of its squarefree part, hence excluded) |
| `Risch/Rde/NormalDenom.lean` | the local lemma `valuation_mul_h_le_one` (Thm 6.1.2(i): three cases on the pole order of `f`, weak normality for the simple pole); `normalDenom_next`, `normalDenom_no` (Cor. 6.1.1) |
| `Risch/Rde/SpecialPrim.lean` | `special_prim` (`k⟨t⟩ = k[t]`); the glue `normalDenom_next_prim_denom` |
| `Risch/Rde/Bound.lean` | `boundBase`, `boundBase_sound` (Lemma 6.3.1, base case) |
| `Risch/Rde/Spde.lean` | `spde_no`, `spde_next_bounded`, `spde_next_recover` (Thm 6.4.1); `spdeStage`, `spdeStage_sound` |
| `Risch/Rde/NoCancel.lean` | `IsDdt`, `delta`; Lemma 6.5.1(i)/(ii) (`lead_noCancel1`, `lead_noCancel2`); `noCancel1`, `noCancel1_spec`; `noCancel2`, `noCancel2_spec` |

Also: `Risch/Tower/Invariance.lean` (I-4, step 0).

Tests:
- `Test/Rde.lean`:
  - definition sanity tests (`Dy = 1` solvable; the Gaussian not; degree sensitivity);
  - N1, S1, S2;
  - **stage composition**: two and three bounded stages, and exact then bounded.
- `Test/RdeExec.lean` (40 `#guard`s):
  - N3 and the unreduced-encoding forgeries;
  - the honest-input controls;
  - `∫ −1/x²` (with `h = x`) and the `(2t − 3)/((t − 1)(t − 2))` example;
  - `q′ + q = x` → `x − 1`;
  - **a two-stage SPDE chain** on `x²·Dq + q = 3x⁴ + x³ + 1`, recovering `q = x³ + 1`.

Lemma-map rows RISCH-25 to RISCH-32.

**Departures and choices** (none changes a signed-off statement):
1. **NoCancel2 (p.209) for `δ(t) ≥ 2`.** Two corners of the pseudo-code are incomplete; both were
   found while proving completeness (`notes/paper-notes.md`). `noCancel2` sends every `m ≤ 0` to
   the degree-0 branch and hands back a constant remainder when `b = 0`. `noCancel2_spec` is
   proved as signed off. Neither corner arises on log/exp towers.
2. `weakNormRes` is S24's `monoRTResultant` (`weakNormRes_eq`, by `natDegree_map`).
3. `boundBase`'s `let n` is the definition `boundBaseN` (same value).
4. `normalDenom_no` does use `hwn` (through `normalDenom_next`), so the marked hypothesis stays.
5. **Executable twins.** The stage checks run as compiled code in `Test/RdeExec.lean`, as a test
   harness. Their agreement lemmas with the spec-level stages are deferred to P10, where the
   executable pipeline on `Lvl n` is assembled. No unverified executable code is in `Risch/`.

**Not in P8** (by scope):
- the exponential special denominator (P11);
- NoCancel3 (`δ ≥ 2`, `deg b = δ − 1`), which is not needed for log/exp towers;
- the parametric RDE and cancellation (P9).

## P9 design: parametric RDE, limited integration, primitive bounds and cancellation (draft for sign-off, 2026-11-02)

P9's first sign-off point comes before implementation. Under the witness-passing rule (9c), it
adds new problem definitions, a new stage form, and an oracle interface. The draft is
`~/scratch/p9/Draft.lean`, elaborated against `main` with 0 errors; the 10 `sorry`s are
statements or definition bodies to be written in P9. It is copied in Appendix G.

### P9.1 Scope and sources (Bronstein, printed pages checked against the PDF)

| stage | source | form |
|---|---|---|
| parametric normal denominator | Thm 7.1.1, p.218; Cor. 7.1.1, p.219; ParamRdeNormalDenominator, p.219 | exact (`PSound`), `q ↦ q/h` |
| parametric special part, primitive | p.220 | exact, `p ↦ φ p` |
| linear constraints | Lemma 7.1.1, p.223 (LinearConstraints) | exact, with constraints `Σ cᵢ rᵢ = 0` |
| ConstantSystem | Lemma 7.1.2, pp.224–225 | **done in P6** |
| primitive degree bound | Lemmas 6.3.2–6.3.3, pp.196–197; RdeBoundDegreePrim, p.198 | a bound, with oracle answers |
| parametric primitive bound | ParamRdeBoundDegreePrim, p.228 | the same, `dc = max deg qᵢ` |
| parametric SPDE | Thm 7.1.2, p.230; ParSPDE, p.231 | bounded (`PSoundBounded`), `(c, p) ↦ (c, a·p + Σ cᵢ rᵢ)` |
| limited integration | (7.30), p.245; Cor. 7.2.1, p.247 | an equivalence with a parametric RDE |
| primitive cancellation | PolyRischDECancelPrim, p.212 | "yes": integration in `k[t]` (P10); "no": a level-below RDE loop |

### P9.2 Definitions for sign-off

- **S28, the problems.**
  - `IsConstVec`;
  - `ParamRdeSol` ((7.1));
  - `ParamRdeSolSpecial` ((7.2)–(7.3), `q ∈ k⟨t⟩`);
  - `PolyParamRdeSol` ((7.7), bounded);
  - `LimIntSol` ((7.30));
  - the oracle questions, in **element form** (P7.5 §10–11; P8 review 2, M-4):
    - `IntLimIntSolvable α β`: `α = m·β + z′`, `m ∈ ℤ`, `z ∈ k`;
    - `IsLogDerivElt α`: `α = z′/z`, `z ∈ k*`.
- **S29, the parametric stage forms.** A parametric problem always has the trivial solution
  `c = 0, y = 0` (a machine-checked test), so there is **no "no" exit**. Stages relate solution
  spaces through an explicit, computed map `T`:
  - `PSound Sol Sol′ T`: `Sol x ⇔ ∃ x′, Sol′ x′ ∧ T x′ = x`;
  - `PSoundBounded`: bounded solutions lift to bounded next solutions, and unbounded next solutions
    map to unbounded current ones (the analogue of `Outcome.SoundBounded`, with the same
    unbounded-recovery clause).

  The final ConstantSystem step (P6) turns the remaining constraints into a linear system over the
  constants.
- **S30, the oracle interface.** RdeBoundDegreePrim, ParamRdeBoundDegreePrim and CancelPrim ask
  questions **about `k`, the level below**. The questions are computed from the stage data
  (rule 9c); the answers are inputs:
  - **"yes"** carries a witness checked by substitution (`IntLimAns.yes m z`: `α = m·β + z′`;
    `LogDerivAns.yes z`; an RDE solution `s`);
  - **"no"** is an input whose correctness is a hypothesis (`…Correct`, `RdeOracleCorrect`).
    P10's induction on the tower level discharges it. This is route B: the reference algorithm's
    own recursive answer is proved correct, with no certificate.

  A "yes" witness to `IntLimIntSolvable α (Dt)` gives the **unique** `m` (Lemma 6.3.2): two
  witnesses differ by `(m − m′)·Dt = (z′ − z)′`, impossible under regularity
  (`hη₀ : ∀ v, v′ ≠ Dt`). So any passing witness gives the right bound.

**Points for the lead:**
1. **The common multiple of the `gᵢ` denominators need not be the lcm** in the parametric normal
   denominator. A larger common multiple enlarges `h` but keeps Thm 7.1.1's bound valid: in both
   cases of its proof (p.218), `ν_p(h)` only grows. So the witness is "a common multiple" (quotients
   checked), not "the lcm", which would need a minimality certificate. Argued; proved in P9.
2. **`boundPrim` takes `deg 0 = −∞` for `b`.** The cancellation branches need `b ≠ 0`. This is the
   P8 `boundBase` lesson, applied before review; there is a test.
3. **CancelPrim's "no" branch** needs `¬ IsLogDerivElt b` for completeness: the RDE in `k` then
   has at most one solution (Lemma 5.9.1), so each leading coefficient is forced. That is its
   hypothesis, and the "yes" branch handles the rest.

### P9.3 Pre-sign-off checklist (CLAUDE.md)

**1. Rule 9c table.**

| stage | problem data (computed or input) | witnesses / answers | computed by the stage |
|---|---|---|---|
| parametric normal denominator | `f, gᵢ`; `hwn` from P8's `weakNormCheck_sound` | splittings `sd, se`; `e` with quotients `qeᵢ`; gcds `c₀, c₁, c₂`; `h` (quotient) | the next problem `(d_n h, d_n h f − d_n Dh, d_n h² gᵢ)`; `T` |
| parametric special, primitive | `a, b, gᵢ` | none | the numerators (`denom = 1` checked); `T` |
| linear constraints | `a, b, gᵢ` | `d` with quotients `qdᵢ` | `qᵢ, rᵢ` by division; the constraint rows (coefficients of `rᵢ`) |
| primitive bound | `a, b, dc` | `ans1`, `ansL`, `ans2` ("yes": checked; "no": `Correct` hypothesis) | the questions `α`, `β`; the bound |
| parametric SPDE | `a, b, qᵢ, n` | Bézout `(s, t)` for `gcd(a, b) = 1`; `(rᵢ, zᵢ)` with `qᵢ = a zᵢ + b rᵢ`, `deg rᵢ < deg a` (unique) | the next problem; `T` |
| limited integration | `f, wᵢ` | none | the parametric problem `(0, (f, −w))`, with `c₀ = 1` |
| CancelPrim | `b, c, n` | `LogDerivAns` for `b`; the integration answer ("yes"); the RDE oracle `rde` ("no") | each round's question `Ds + b·s = lc c` |

No problem data comes from the producer. The "no" answers are the only hypotheses, and P10's
recursion proves them.

**2. Degenerate settings**, machine-checked in the draft where feasible:

| setting | effect | test |
|---|---|---|
| any problem, `c = 0`, `y = 0` | always a solution, so no parametric "no" exit | `ParamRdeSol η f g 0 0` |
| `m = 0` (no parameters) | the homogeneous RDE; limited integration becomes integration | two `↔` examples |
| non-constant `c` | excluded by `IsConstVec` | `c = x` over `ℚ(x)` is rejected |
| `Dt` a derivative in `k` | irregular step, `t − v` constant | `hη₀` fails for `Dt = 1` over `ℚ(x)` (`x′ = 1`); the bound's hypothesis is not vacuous |
| `b = 0` in CancelPrim | `0 = Dz/z` with `z = 1`, so the integration branch | `IsLogDerivElt 0` |
| `β = 0` in the bound question | "is `α` a derivative" | an `↔` example |
| `b = 0` in `boundPrim` | the `deg 0 = −∞` convention | `boundPrim a 0 … = max(0, dc − deg a + 1)` |
| `a = 0` in ParSPDE | Thm 7.1.2 needs `a ≠ 0`; `ha : 0 < deg a` | by hypothesis; S1-type forgery test in P9 |
| `gᵢ` already polynomial | `d = 1`, `rᵢ = 0`, no constraints | P9 test (planned) |
| characteristic `p` | excluded by `[CharZero k]` (P8, N1) | inherited |

**3. Honest-input controls (planned for P9; the stages are not implemented yet):**
- Example 6.3.1 (p.198): `t = log x` over `ℚ(x, e^{−1/x})`, the primitive bound with cancellation.
- Example 7.1.1 (p.224): LinearConstraints and ConstantSystem on `(2t³ + 3t + 1)/(t² − 1)`, with
  solution space `(c₁, c₂, c₃) = (λ, −3λ, −2λ)`.
- Example 6.4.1 (p.203), parametric analogue.
- `q′ + q = x`-style CancelPrim control: `b ∈ k*` not a logarithmic derivative, with a solution;
  must not answer "no".
- A limited-integration control from IntegratePrimitive (`∫ log x`).
- The forgeries of P7.5 review 2 (R1 `c′` free, R2 parameter list free, R3 the wrong oracle
  question) become tests of these stages: each recomputes the honest sub-problem.

**4. No unstated signatures.** Every stage of P9.1 has a stated lemma in the draft. Two bodies
are `sorry` here and are written in P9: `cancelPrimNo` (the p.212 loop) and the stage functions.
ConstantSystem is P6.

### P9.4 Asked of the lead

1. S28 (problems, with element-form oracle questions), S29 (`PSound`, `PSoundBounded`) and S30
   (oracle answers with `Correct`; "no" discharged by P10's recursion, route B).
2. The stage signatures in the draft.
3. Points 1–3 of P9.2 (common multiple, not lcm; `deg 0 = −∞` in `boundPrim`; CancelPrim's
   hypothesis).
4. The planned controls in P9.3.

### P9.5 Revision after review (2026-11-02; `notes/reviews/2026-11-02-p9.md`)

All adopted. The revised draft is `~/scratch/p9/Draft.lean`: 0 errors, 20 `sorry`s, all statements
or bodies written in P9; the forgery tests use only the three allowed axioms. v1 is kept in
`~/scratch/p9/v1/`. Appendix G is revised.

- **H-1.**
  - `ParamNormalDenomEv.Check` requires `e ≠ 0`.
  - **P8 is hardened:** `SplitEv.Check` requires `d_s ≠ 0` (`Risch/Rde/Basic.lean`, committed on
    this branch; all P8 proofs and tests pass unchanged otherwise, and the executable harness
    mirrors it).
  - **F1 is permanent:** `F1_rejected` (`e = 0` fails), `F1_split_rejected` (`d_s = 0` fails), and
    `F1_sol`/`F1_no_preimage`, which show why the v1 statement was false.
- **M-1. The post-SPDE stages are added to P9**, with signatures:
  - `paramNoCancel1` (p.234);
  - `paramNoCancel2` (p.238; its `b ∈ k` branch calls the level-below parametric RDE);
  - `paramLiouvillian` (pp.241–242; one level-below call per coefficient, with a growing
    parameter list).

  Their output `ParamPolyOut` is **parameter-extending**: `T (c, d) = (c, Σ dⱼ hⱼ)`. S29 is stated
  for arbitrary solution types, so it covers this. Also added:
  - `PSound.trans` and `PSoundBounded.trans` (proved);
  - **the level-below parametric-RDE oracle** `ParamRdeAns`. Its **sound direction is checked**
    (constant entries, and a coefficient identity `(−g; Df + b·f) = Wᵀ·A`; `ParamRdeAns.sound`).
    Its **spanning contract** `ParamRdeAns.Spans` is the hypothesis.
- **M-2.**
  - (a) `RdeNoneCorrect`: only `none` is assumed; each `some s` is checked by substitution in the
    stage.
  - (b) Hypothesis 4 is `ansb : LogDerivAns` with `ansb = no ⇒ ¬ IsLogDerivElt b`.
  - (c) Every oracle hypothesis is **conditional on its branch**: `boundPrim`'s `h1` only when
    `deg b = deg a − 1`; `hL`, `h2` only when `deg b = deg a`; CancelPrim's (4)–(6) only in their
    branches.
  - (d) Hypothesis 6 (the integration answer of CancelPrim's "yes" branch) is stated.
  - CancelPrim is now one stage, `cancelPrimStage` with `SolOut = sol | no | reject`.
  - **F2 is permanent** (`F2_wrong`; control `F2_bound_yes`). `yes_unique` (Lemma 6.3.2) is proved.
- **L-1.** `divGcd_sound`: divide by `g = gcd(a, b)` with the computed division `qᵢ = g·sᵢ + tᵢ` and
  the constraint `Σ cᵢ tᵢ = 0`. The constraint-stability lemmas `PSound.constrain` and
  `PSoundBounded.constrain` are proved.
- **L-2.** Chapter 7's standing assumption `Const(k(t)) = Const(k)` (p.218) is recorded in the draft
  header. It holds on regular towers, and `IsConstVec` is over `k`.

**P10's discharge list: where a "no" enters** (the review's table, updated). Each row is a
hypothesis that P10 proves by induction on the tower level. Every "yes"/`some` answer is checked
by its stage.

| # | statement | hypothesis | question (level `k`) |
|---|---|---|---|
| 1 | `boundPrim_sound`, `boundPrim_param_sound` | `h1` (if `deg b = deg a − 1`) at `ans1 = no` | `−lc b/lc a = m·Dt + z′` |
| 2 | same | `hL` (if `deg b = deg a`) at `ansL = no` | `−lc b/lc a = z′/z` |
| 3 | same | `h2` (if `deg b = deg a`, `ansL = yes z`) at `ans2 = no` | `β = m·Dt + w′` |
| 4 | `cancelPrimStage_spec` | `hb` at `ansb = no` | `b = z′/z` |
| 5 | same | `hrde` at `rde γ = none` (each round, "no" branch) | `Ds + b·s = lc c` |
| 6 | same | `hint` at `intAns = none` ("yes" branch) | `z·c = Dp`, `p ∈ k[t]`, `deg p ≤ n` |
| 7 | `paramNoCancel2_spec`, `paramLiouvillian_spec` | `hspan`: the spanning contract of each level-below parametric RDE | the parametric RDE over `k` |

### P9.6 Pre-sign-off checklist on the revised draft

**1. Rule 9c table.** As in P9.3, with these changes:
- `e` (now `≠ 0`);
- the oracle answers, where "yes"/`some` are checked and only "no"/`none`/spanning are
  hypotheses;
- `ParamRdeAns` (`f`, `A` constant, `W` checked);
- the post-SPDE stages, all computed except the oracle calls;
- `divGcd` (`g` witnessed; `sᵢ, tᵢ` by division).

No problem data comes from the producer.

**2. Degenerate settings: inputs and witnesses**, machine-checked in the draft:

| setting | test |
|---|---|
| trivial solution; `m = 0`; non-constant `c`; `Dt` a derivative; `b = 0` in CancelPrim and `boundPrim`; `β = 0` | P9.3's examples (kept) |
| **zero common multiple `e = 0`** (F1) | `F1_rejected` |
| **zero special part `d_s = 0`** | `F1_split_rejected` |
| **zero log-derivative witness `z = 0`** | `LogDerivAns.yes 0` is never correct |
| **empty parametric answer** (`r = 0`, no rows) | passes the check only if every `gᵢ = 0`, so it cannot hide solutions of a nonzero problem soundly |
| **`a = b = 0` in divide-by-`g`** | `GcdEv` forces `g = 0` with free quotients; `divGcd_sound` requires `a ≠ 0` |
| false "no" answer (F2) | `F2_wrong`, with control `F2_bound_yes` |
| two "yes" witnesses | `yes_unique` (same `m`) |

**3. Honest-input controls.** As planned in P9.3. The review's `ch7.py` adds executable controls:
the bound (F2; case (iii) `q = x·t³`) and CancelPrim on five honest instances. These go into
`Test/RdeExec.lean` with the stages.

**4. No unstated signatures.** Every stage on the path has a stated lemma (see item 5).

**5. Path coverage: IntegratePrimitive on log towers** (Thm 5.8.2, p.159; IntegratePrimitive and
IntegratePrimitivePolynomial, pp.158–160). The path, branch by branch:

| step | branch | lands in |
|---|---|---|
| HermiteReduce | always | P4, `hermite_exists` / `hermiteReduceM_spec` (done) |
| ResidueReduce | non-constant residues: "not elementary" | P5, `residue_criterion` (done); the executable root-sum part is P10/P12 (D5) |
| | constant residues: log part | P5, `rothsteinTrager_monomial` (done) |
| IntegratePrimitivePolynomial | `p ∈ k` | recurse one level down (P10, `down_iff` from P7.5) |
| | `deg p > 0`: LimitedIntegrate(lc p, Dt) over `k` | `limInt_iff_param`, then the parametric pipeline over `k` (below) |
| | LimitedIntegrate "no solution": not elementary | Thm 5.8.1 (P10) |
| parametric pipeline over `k = k₀(t₀)` (`t₀` a log) | weak normalization | P8 `weakNormCheck_sound` (`b = 0` is trivially weakly normalized) |
| | normal denominator | `paramNormalDenom_sound` |
| | special part, primitive | `paramSpecial_prim` |
| | linear constraints | `linearConstraints_sound` |
| | degree bound, primitive | `boundPrim_param_sound`; oracle questions at `k₀` (rows 1–3) |
| | divide by gcd, ParSPDE | `divGcd_sound`, `parSpde_sound` |
| | after SPDE, `deg b > 0` | `paramNoCancel1` |
| | after SPDE, `b ∈ k`, `D ≠ d/dt` | `paramLiouvillian`, a level-below parametric RDE (row 7) |
| | constants | ConstantSystem (P6, done) |
| base level `k = ℚ(x)` (`D = d/dt` over `ℚ`) | degree bound | **`boundBase_param_sound`** (added, found by this trace) |
| | after SPDE, `b ≠ 0` / `b = 0` | `paramNoCancel1` / `paramNoCancel2` (`D = d/dt`) |
| | `b ∈ ℚ` hand-back | **`paramRde_constField`** (added, found by this trace): the bottom of the recursion, with no hypothesis |
| oracle questions (rows 1–3) at a level | `IntLimIntSolvable α (Dt)` | LimitedIntegrate one level down, plus the glue **`intLim_of_limInt`** (added, found by this trace: `c` is unique, so "yes" iff `c ∈ ℤ`) |
| | `IsLogDerivElt α` (element form) | **no stated stage. Gap; see below** |

**Gaps found by item 5 and assigned:**
- Added to P9: `boundBase_param_sound`, `paramRde_constField`, `intLim_of_limInt` (signatures).
- **Not covered:** an algorithm deciding `IsLogDerivElt α` ("`α = z′/z`, `z ∈ k*`") on log towers,
  which rows 2 and 4 need. On a log tower this is decidable by residues (the Rothstein–Trager
  resultant must have integer roots only, with polynomial part handled one level down: §5.12,
  element form) and recursion. **Proposed:** a new task **P9b** (element log-derivative
  recognition on log towers), before P10, with its own design and sign-off.
- Rows 2 and 4 are on the log-tower path, since ParamRdeBoundDegreePrim's `deg b = deg a` case
  asks the question. So P9b is needed for the exit.

### P9.7 Asked of the lead (revised)

1. S28–S30 as revised: `ParamRdeAns` with its checked soundness and its spanning contract;
   `SolOut`; parameter-extending maps.
2. The stage signatures of the revised draft, including the post-SPDE stages and the three
   added by item 5.
3. The P10 discharge list (rows 1–7).
4. **P9b** (element log-derivative recognition on log towers) as a new task before P10.

### P9.8 Revision after review 2 (2026-11-02; `notes/reviews/2026-11-02-p9-2.md`)

**The lead's decision on M-1: option 1** (the limited-integration route, §7.2).
- **Monic gcd and `h` witnesses** on the limited-integration path: `ParamNormalDenomEv.CheckLI`
  requires a monic `h`, and every divide-by-`g` witness on the path is monic.
- **The invariant `b_final = 0` is proved** (`invariant_chain`; the acceptance condition). The
  argument tracks the homogeneous solution `p_hom`:
  - `invariant_init`: it starts as `h` (with `f = 0`, `a = h` and `b = −Dh`).
  - `invariant_divGcd`: divide-by-`g` keeps it, and keeps `a` monic.
  - `invariant_spde`: an SPDE step divides it by `a` and keeps it monic.
  - `invariant_final`: at `a = 1`, a monic `p` with `Dp + b·p = 0` over a primitive `t` forces
    `b = 0`, because the top coefficient of `Dp` is `(lc p)′ = 0`.

  `invariant_run` carries this along any list of valid steps (`LIStep`, `runLI`, `AllValid`).
  All of these use only `[propext, Classical.choice, Quot.sound]`.
- **`hspan` is restricted to `b′ = 0`:**
  - `paramLiouvillian` is stated for `b = 0` and primitive `t` (`hη` restricted, L-1);
  - its `hspan` covers only the queries it makes (`paramLiouvillianQueries`, L-1);
  - `paramNoCancel2`'s `hspan` covers only `b′ = 0`.
- **The bound uses §7.2** (Thm 7.2.1, Cor. 7.2.1, LimitedIntegrateReduce, pp.246–248):
  `limIntBound_sound`, `deg p ≤ deg h + max(0, 1 − μ)`, with no oracle. With `f = 0`, the
  parametric normal denominator's `h = gcd(e_n, De_n)` is Thm 7.2.1's `h_n`, and
  `isWeaklyNormalized_zero` discharges `hwn`.
- **P9b (the element log-derivative question) moves to before P11** (the exponential case), not
  before P10.
- **The P10 discharge list shrinks** (P9.5's rows):
  - rows 1–6 are **off the log-tower path**: the primitive bound with `f ≠ 0`, and CancelPrim,
    belong to RischDE over primitive fields, used by P11;
  - row 7 is restricted to `b′ = 0` and to the queries made.

  So **P10 discharges only row 7, by recursion on limited integration.**

**H-1.**
- `paramSpecial_prim` is restated for **rational `gᵢ`**, through the new problem `PolyParamRdeSolR`
  (a polynomial unknown with rational right sides). LinearConstraints then makes the right sides
  polynomial.
- **The end-to-end path test** `~/scratch/p9/E2E.lean` (19 `#guard`s, all passing) runs the
  limited integration from `∫ log(log x)`, `LimitedIntegrate(1, 1/(x t₁))` over `ℚ(x)(t₁)`, as
  set out below.

**M-2.**
- `reencode_spans` states the re-encoding of the pipeline's output as a `ParamRdeAns` (block (7.18),
  p.234).
- `findW_spec` computes `W` with P6's `solve` on `Aᵀ·W = vec`. An `.inr` result is a genuine
  unsoundness certificate, so the honest recursion is accepted.
- In the path test, the re-encoding rows are computed (`reencodeRows`), and `W` is computed by
  `solve` and passes `ParamRdeAns.Check`.

**L-1.**
- `hη` is restricted (primitive `t`; the general linear form `Dt = η₁t + η₀` is not needed on the
  path).
- The `n < 0` glue `polyParam_neg` is proved.
- `hspan` is restricted to the queries made.

**The end-to-end path test, stage by stage** (`E2E.lean`). **Executed** means the stage's check
and its computed next problem run as code; **witness** means the data was supplied by hand and
checked by the stage's check.

| stage | on this input | how |
|---|---|---|
| parametric normal denominator (`f = 0`, monic `h`) | `e = t₁` (witness; quotients checked, `e ≠ 0`); split `1·t₁`; `h = gcd(t₁, 1/x) = 1`; giving `a = 1`, `b = −Dh = 0` | executed checks on witnesses |
| special part (primitive, rational `gᵢ`) | `b = 0` polynomial; `gᵢ` unchanged | a no-op on this input (stated, not exercised) |
| LinearConstraints | `d = t₁`; `q = (1, 0)`, `r = (0, −1/x)` by division; the row `c₁·(−1/x) = 0` | executed |
| limited-integration bound | `μ = 0`, `N = 1` | executed |
| divide-by-`g` / SPDE | `a = 1`, so no step; `b = 0` (the invariant) | trivial on this input |
| Liouvillian round `n = 1` | query `(0, 0)`; answer `f = (1)`, checked | executed check |
| Liouvillian round `n = 0` | query `(1, 0, −1/x)` over `ℚ(x)` | the level-0 pipeline below |
| level 0: normal denominator, LinearConstraints, bound | `e = x`, `h = 1`; row `d₁ = 0`; `N = 1` | executed |
| level 0: ParamNoCancel2 (`D = d/dt`, `b = 0`) | `h = (x, 0, 0)`; remainders `0` | executed |
| level 0: constant-field hand-back | basis `(1)` | stated (`paramRde_constField`), not executed |
| re-encoding (7.18) | rows computed by `reencodeRows` | executed |
| `W` | P6's `solve`; then `ParamRdeAns.Check` passes | executed |
| ConstantSystem (P6) | constant rows; kernel one-dimensional: `c₁ = 0`, `d₁ = 0`, `e₀ = c₀` | executed |
| result | `c₀ = 1` gives `v = x`, `c = 0`; `Dx = 1` | executed |

Two stages are **not exercised** by this input: the special part (no special denominator) and
SPDE (`a = 1` from the start). Exercising them needs an input with `deg h > 0` (an `e_n` with a
repeated normal factor), e.g. `LimitedIntegrate(1/t₁², Dt₂)`. That second path test is planned
with the implementation.

**Full CI-equivalent suite on `p9-review-fixes`** (part 3; P8's `SplitEv.Check` now requires
`d_s ≠ 0`), all passing:
- `lake build`: 2849 jobs, no errors;
- no `sorry`;
- the import check (67 files) and the axiom audit (1633 declarations), each with its self-test;
- the proclimit tests;
- all `Test/*.lean` (0 failures);
- `mutation_iic` (mutant killed) and `mutation_checkers` (every mutant killed).

### P9.9 Pre-sign-off checklist on the revised draft

1. **Rule 9c.** As in P9.6. In addition, the limited-integration path's `h` and gcd witnesses are
   required to be monic: a unit choice would change `b_final` (review 2, M-1(c)). `W` is computed,
   not supplied. No problem data comes from the producer.
2. **Degenerate inputs and witnesses.**
   - P9.6's rows are kept: F1, `d_s = 0`, `z = 0`, the empty answer, `a = b = 0`, F2.
   - **Non-monic witnesses** are excluded by `CheckLI` and `LIStep.Valid` (review 2, M-1(c): a unit
     `λ = x` would give `f = 1/x`, not weakly normalized).
   - `n < 0` (`polyParam_neg`, proved).
3. **Honest-input controls.** The path test is an honest run: it is accepted at every stage and
   ends with the right solution. The review's `ch7.py` controls go into `Test/RdeExec.lean` with
   the implementation.
4. **No unstated signatures** on the path: every stage in the table above has a stated lemma.
   `paramRde_constField` is stated (and true, per the review). Its execution in the path test is
   by hand.
5. **Path coverage**, re-traced. IntegratePrimitive on log towers now uses:
   - P4 (Hermite) and P5 (residues), both done;
   - the limited-integration route, every stage stated;
   - `down`, which is P10.

   No element log-derivative answer is needed. The **end-to-end path test** passes, with the two
   unexercised stages noted above.

### P9.10 Asked of the lead

1. The revised stage set for the limited-integration path:
   - `CheckLI` (monic), `paramSpecial_prim` for rational `gᵢ`, `limIntBound_sound`;
   - the invariant lemmas (proved);
   - the restricted `paramLiouvillian` and `paramNoCancel2`;
   - `reencode_spans`, `findW_spec`, `polyParam_neg`.
2. P10's discharge list reduced to row 7 (`b′ = 0`, queried inputs).
3. P9b before P11.
4. A second path test (with `deg h > 0`) at implementation time.

## P10 design: IntegratePrimitive on log towers and the top-level run (draft for sign-off, 2026-11-02)

P10 delivers the `v0.4` headline `risch_correct_logTower` (signed off in P0): realizations
exist, the answer `risch T f` holds in every realization, and it is never `unknown` on a regular
log tower. The draft statements are in `~/scratch/p10/Draft.lean` (Appendix H); they elaborate
against the library (no errors; proofs `sorry`).

### P10.1 The run (Bronstein Thms 5.8.1–5.8.2, pp.157–160, checked against the PDF)

`risch T f` on `Lvl n`, by recursion on `n`:
- **`n = 0`**: rational integration (Phase 1, `integrateRational`), re-expressed as a
  `RischResult`. *Corrected in P10.7:* when `R` does not split over `ℚ`, the root-sum producer
  runs at level 0 as well.
- **`n + 1`, `log` step** (IntegratePrimitive, p.160), with `k = Lvl n` and `Dt = η₀ = Du/u`:
  1. HermiteReduce (P4): `f = Dg₁ + h + r`, with `h` simple and `r` reduced.
  2. ResidueReduce (P5): if the monic part of the Rothstein–Trager resultant has a
     non-constant coefficient, the answer is **notElementary** (`residue_criterion`).
     Otherwise `g₂` is the root-sum log part, and `h − Dg₂ ∈ k[t]` (`rothsteinTrager_monomial`;
     with algebraically closed constants, p.159's "not in `k[t]`" exit cannot occur, so no
     lemma is needed for it).
  3. IntegratePrimitivePolynomial (Thm 5.8.1, p.158), by recursion on `deg p`:
     - if `p ∈ k`, stop;
     - otherwise query LimitedIntegrate(`lc p`, `Dt`) in `k` (the P9 pipeline at level `n`);
     - "no solution" gives **notElementary** (`ipp_no`);
     - a solution `(b, c)` gives `q₀ = c/(m+1)·t^{m+1} + b·t^m` and recurses on `p − Dq₀`,
       whose degree is `< m` (`ipp_next`).
  4. `f − Dg ∈ k`: recurse at level `n` (`down_iff`), and add `g` to the result.
- **`exp` step**: P11 (see Q2).

Termination: structural on `n`; inside a level, on `deg p` (fuel `deg p + 1`). The level-below
parametric answers recurse on `n` only.

The model side is where each exit is proved. Every stage lemma (P4, P5, P8, P9, and the new
P10 ones) is over a generic `k` with `RatFunc k`, instantiated at `MO C n`. `MO C n` has
algebraically closed constants (`constantsAlgClosed_MO`), and `transfer_negative` carries each
negative to every realization.

### P10.2 What P10 adds (statements in Appendix H)

| item | statement | source |
|---|---|---|
| `ipp_no` | `deg p > 0` and no `(b, c)` with `lc p = Db + c·Dt` ⇒ `p` not elementary over `k(t)` | Thm 5.8.1 proof, (5.12)–(5.13), pp.157–158 |
| `ipp_next` | with `lc p = Db + c·Dt`, `deg(p − Dq₀) < deg p` | IntegratePrimitivePolynomial, p.158 |
| `hasElemAny_sub_deriv` | subtracting a derivative preserves integrability | — |
| `down_iff` | `f ∈ k` is elementary over `k(t)` iff over `k` (statement from P7.5) | p.136 |
| `paramAnsModel`, `paramAnsModel_spec` | **row 7 discharged**: the reference level-below answer passes `Check` and `Spans`, by induction on `n` (`constFieldAns_spec` at the bottom, P9 exactness above) | P9 discharge list |
| transfer lemmas (`gcdEv_check_map`, one per check) | a check passed on `Lvl n` passes in `MO C n` under `emb` (checks are ring identities and `≠ 0`; `emb` is injective and commutes with `D`) | — |
| S14′ `TowerIntegralCert`, `RootSumL`, `checkTowerIntegral` | the positive certificate on `Lvl n` (see Q1) | D5, S14/S22 |
| `risch`, `risch_sound`, `risch_ne_unknown_of_logTower`, `risch_correct_logTower` | as signed off in P0, with S17 as amended in P7.5 §9 | — |

**Architecture of the proofs (rule 9c).** The run is executable on `Lvl n`. Every stage emits
witnesses (gcd and Bézout, splits, divisions, `W`, inconsistency vectors), and each witness is
checked. The proof of each exit:
1. maps the checked witnesses to the model with `emb` (transfer lemmas);
2. applies the model stage lemma, which holds for any passing witness;
3. carries the conclusion to every realization (`transfer_negative`, or the certificate
   checker for `integral`).

This replaces most twin-agreement lemmas: what must agree are the *checks*, not the
producers. **Totality** (`≠ unknown`) is the exception. It needs the producers to succeed:
- every computed witness passes (division, extended gcd and `solve` are correct on `Lvl n`);
- every level-below answer exists (row 7, `paramAnsModel_spec`);
- every root sum is found (Q3).

### P10.3 Pre-sign-off checklist (CLAUDE.md)

1. **Rule 9c table.**

| stage / checker | witnesses | problem data (computed from `f` and the tower) |
|---|---|---|
| HermiteReduce (P4) | — (computed, then `hermiteReduceM_spec`) | `f`, `η` |
| ResidueReduce (P5) | resultant and root-sum evidence (D5: `A`, `B`, `Q`, `g`, `H`, `e`) | `a`, `d` from Hermite; `η` |
| LimitedIntegrate (P9) | gcd/split/division witnesses, `W`, kernel or inconsistency vectors | `lc p`, `Dt` |
| level-below answers | the answer itself (checked by `Check`; `Spans` proved, row 7) | the query `g`, computed by the stage |
| IPP step | `(b, c)` (checked: `lc p = Db + c·Dt`, `c′ = 0`) | `p` |
| `checkTowerIntegral` | `v`, logs, root sums | `f`, `T` |

   No stage takes a problem instance from the producer. Each query (`lc p`, `p − Dq₀`, `f − Dg`)
   is recomputed by the run from the data above.
2. **Degenerate settings**, each to get a machine-checked test with the implementation:
   - `n = 0` (rational integration, Phase 1);
   - `f = 0` (`integral` with `v = 0`, no logs);
   - `f ∈ k` at level `n + 1` (Hermite and residues trivial; straight to `down`);
   - `p` of degree 0 (IPP stops immediately);
   - `lc p` a constant multiple of `Dt` (`b = 0`; e.g. `∫ 1/x` over `ℚ(x)(log x)`);
   - characteristic `p` and the zero derivation are excluded by `Lvl` (`CharZero`, `x′ = 1`);
   - an irregular tower: `log x, log x²`. Here `risch_sound` assumes regularity and
     `invalidTower` is P7's (Q4).
   - *Degenerate witnesses (added after review L-6):* see the table in P10.9.
3. **Honest-input controls** for each "no" exit:
   - `ipp_no` must not fire on `∫ log x` (`lc p = 1 = D(x)`), nor on `∫ (log x)²`;
   - the residue exit must not fire on `∫ 1/(x log x)` (residue `1`), nor on
     `∫ 1/(x((log x)² − 2))` (algebraic residues `±1/(2√2)`, a root sum).
4. **No unstated signatures**: every new stage has a stated lemma (Appendix H). `risch`'s
   body has none to state: its meaning is the signed-off `Holds`.
5. **Path coverage, with end-to-end path tests on log towers** (to be built with the
   implementation):
   - **notElementary through `down`**: `∫ log(log x)`. At level 2, IPP runs
     LimitedIntegrate(`1`, `1/(x t₁)`) in `ℚ(x)(t₁)`, which has the solution `b = x`, `c = 0`
     (P9's path test 1). So `q₀ = x·t₂`, and `p − Dq₀ = −1/t₁ ∈ k`. `down` then passes
     `∫ −1/log x` to level 1, where the residue exit fires (`li`). This path exercises IPP's
     reduction step, `down`, and the residue exit.
   - **notElementary through IPP's "no" exit**: `∫ log x/(x + 1)` (a dilogarithm). At level 1,
     LimitedIntegrate(`1/(x+1)`, `1/x`) in `ℚ(x)` has no solution, because `1/(x+1) = Db + c/x`
     is impossible with `b ∈ ℚ(x)`. So `ipp_no` fires.
   - **integral**:
     - `∫ log x = x log x − x` (IPP, `down`, rational);
     - `∫ 1/(x log x) = log log x` (residue, rational log);
     - `∫ 1/(x((log x)² − 2))` (a root sum).

### P10.4 Estimate (revised)

PLAN.md's ~1,200 lines and 4–6 weeks are too low. They predate route B, rule 9c, and the
executable/model split. A revised estimate:

| part | lines |
|---|---|
| `ipp_no`, `ipp_next`, `down_iff`, assembly | 600–800 |
| row 7: `paramAnsModel` and its induction | 400–600 |
| executable stages on `Lvl n` (P8/P9 checks as code) and transfer lemmas | 800–1,200 |
| S14′ checker and its soundness (trace-form root sums on `Lvl`) | 500–800 |
| root-sum producer and its correctness (Q3) | 600–1,500 |
| `risch`, `risch_sound`, totality, `risch_correct_logTower` | 500–800 |
| tests (degenerate rows, controls, path tests) | 300–500 |

That totals **3,700–6,200 lines, 12–20 weeks**. The range is driven by Q3.

### P10.5 Asked of the lead

1. **Q1, the positive certificate (S14 needs sign-off again, per S22).** Proposal: S14′ on
   `Lvl n`. It has `v`, rational logs `(cᵢ ≠ 0, uᵢ ≠ 0)`, and root sums `(R ∈ ℚ[z], S ∈ Lvl n[z])`
   with D5's evidence (`A`, `B`, `Q`, `g`, `H`, `e` and the four side conditions), checked by
   exact arithmetic in `Lvl n` (no gcd in the check). Soundness is D5's argument on `Lvl` data.
   The P12 integer checker (`checkTowerIntegralK`) stays the kernel path for per-example
   theorems.
   - Alternative: encode the run's answers as `ITower` data and use P12 directly. This is
     cheaper in checker code, but needs an `Lvl → IPoly` encoding with scaling, and couples the
     reference run to the kernel format.

   Sanity tests as S14/S22: `∫ 1/(x log x)`, the root sum `∫ 1/(x(t² − 2))`, **wrong `v`**,
   **`(0, u)` and `(c, 0)` log terms**, **F1–F4**.
2. **Q2, exp steps before P11.** `risch` is total in its signature. Until P11, an exp step
   needs some answer:
   - **(a) recommended:** a temporary constructor `UnknownReason.notYetImplemented`
     (an S17 change, removed in P11). `risch_sound` holds, `risch_correct_logTower` is
     unaffected, and `risch_ne_internalError` stays true;
   - **(b):** `unknown .internalError` on exp steps, with `risch_ne_internalError` false until
     P11.
3. **Q3, the root-sum producer (totality).** *Superseded by P10.7, which recommends (b′).* D5 lets the producer compute root sums however it
   likes; totality needs a **proved** producer. Options:
   - **(a) recommended:** factor the monic resultant `R ∈ ℚ[z]` into irreducibles over `ℚ`
     (a new ℚ-factorization with a correctness proof; or Phase 1's rational-root path where it
     suffices). For each irreducible `Rᵢ`, compute `Sᵢ = gcd(d, a − z·Dd)` in `Lvl n[z]/(Rᵢ)[t]`.
     That is a field, because `ℚ` is algebraically closed in `Lvl n`. Then emit D5's evidence.
     Correctness is the Rothstein–Trager theorem in `k(t)` (P5, `rothsteinTrager_monomial`),
     transported along `ℚ(α) ⊂ C`;
   - **(b):** dynamic evaluation (split `R` when a gcd meets a zero divisor). This avoids
     factoring, but its correctness proof is harder;
   - **(c):** Lazard–Rioboo–Trager. It is the standard producer, but needs subresultant
     theory (G5 avoided it).

   Each option is a significant part of P10 (600–1,500 lines).
4. **Q4, irregular towers.** `risch` returns `invalidTower` only from P7 (after the exit). On
   an irregular tower, P10's `risch` may answer anything, and `risch_sound` assumes regularity
   (as signed off). Confirm that nothing more is wanted in P10.
5. **Q5, the revised estimate** (P10.4) and whether to split P10 into:
   - **P10a**, the model lemmas and row 7;
   - **P10b**, the executable run with `risch_sound` and `integral` certificates;
   - **P10c**, totality and the root-sum producer.

   `risch_correct_logTower` lands with P10c.

### P10.6 Lead's decisions (2026-11-03)

- **P9 accepted**, including level 0 through `paramLiouvillian` with `η₀ = 1`.
- **Unused hypotheses dropped** (signed off): `hη₀` from `paramLiouvillian_spec`, and `hh` and
  `hA` from `reencode_spans`. They are not kept renamed. Done on branch `p9-drop-unused-hyps`.
- **New task: array-based elimination** (P10a.1). It replaces P6's closure-based `kernel` and
  `constantSystem`, carrying over their spec lemmas, so that the reference algorithm computes
  kernels at realistic sizes. It comes with a timing test on the 10-column system from P9's
  path tests.
- **Q1: agreed.** S14′ is defined on `Lvl n`, with D5's root-sum evidence.
- **Q2: (a), with conditions.**
  - `UnknownReason.notYetImplemented` is used for exp steps.
  - The log-tower totality theorem must prove that it never occurs on log towers, with a test:
    a log-tower example provably not answered `notYetImplemented`. The control is an exp
    tower that is answered `notYetImplemented`, which shows the test is not vacuous.
  - P11 removes the constructor; P11's sign-off checks that it is gone.
- **Q3: assess first** (P10.7).
- **Q4: nothing more for P10.** The README already states it: "Both will be meaningful only for
  regular towers until the tower check (ADR 0005, task P7) is done: the correctness theorem
  takes regularity (no new constants) as a hypothesis, and on an irregular tower an answer may
  be wrong." No change is needed.
- **Q5: split** into P10a, P10b and P10c, each with its own sign-off, and a milestone tag after
  P10b (P10.8). PLAN.md's P10 estimate is updated. An independent review of the P10 design comes
  before the final sign-off.

### P10.7 Q3 assessment: the root-sum producer

**Setting.** After ResidueReduce at level `n + 1` (`k = Lvl n`), the monic resultant is
`R ∈ ℚ[z]`; the constants of a regular tower are `ℚ`. The producer emits root sums `(Rⱼ, Sⱼ)`
with D5's evidence. Two facts frame the choice:
- **Soundness never depends on the producer.** S14′'s check (D5) needs neither irreducibility
  nor squarefreeness of `Rⱼ` (D5, review M-3).
- **Only totality does.** Totality needs a proof that the producer always emits evidence that
  passes, on every regular log tower.

**Correction to P10.1 (level 0).** P10.1's "`n = 0`: Phase 1" breaks totality. `integrateRational`
returns `needsAlgebraicExtension` when `R` does not split over `ℚ` (e.g. `∫ 1/(x² − 2)`), and
that is not a `RischResult`. At level 0 the run uses Phase 1 when `R` splits, and otherwise the
same root-sum producer with `k = ℚ`, `t = x`. The producer is generic over a computable field `k`,
and `rothsteinTrager_monomial` is generic in `k`. So this adds no new code, only the path test
`∫ 1/(x² − 2)`.

**Does "factor over `ℚ`" need a verified irreducible factorization?**
- **For soundness, no**, by the first fact above.
- **For totality, yes, in option (a)** as proposed. Euclid in `k[z]/(Rᵢ)[t]` inverts leading
  coefficients. Only irreducibility of `Rᵢ` over `k` guarantees that every nonzero coefficient it
  meets is invertible. (Irreducibility over `k` is the same as over `ℚ`, by the core lemma
  below.)
- **A reducible modulus can block the run.** It meets a zero divisor whenever the degree of
  `gcd(d, a − α·Dd)` differs between the roots `α` of `Rᵢ`. Example:
  `f = 1/x + 2/(x − 1) + 2/(x − 2)` has residues `1, 2, 2`, and
  `R ∝ (z − 1)(z − 2)²`, with squarefree part `(z − 1)(z − 2)`. The gcd is `x` at `z = 1` and
  `(x − 1)(x − 2)` at `z = 2`. So Euclid modulo `(z − 1)(z − 2)` meets a leading coefficient
  vanishing at one root only.
- **Hence an unverified factorization alone gives no totality.** Handling the blocked case means
  splitting, which is option (b).

**The common core (every option): 700–1,100 lines.**
1. **Squarefree part of `R`.** Phase 1's Yun (`squarefreeFactor`, proved) supplies it. The trace
   counts multiplicity, while Rothstein–Trager sums over distinct residues. (50–100)
2. **`ℚ` is algebraically closed in `k` on a regular tower.** Consequence: a monic divisor in
   `k[z]` of `R ∈ ℚ[z]` lies in `ℚ[z]`. In the model, its coefficients are polynomials in the
   roots, hence constants, hence in `ℚ`. (100–200)
3. **Per-root evidence makes S14′ pass.**
   - The evidence is a set of identities modulo `Rⱼ`:
     - `S·Q₁ ≡ d`;
     - `S·Q₂ ≡ a − z·Dd`;
     - `U·d + V·(a − z·Dd) ≡ S`;
     - `S` monic in `t`.
   - From these, evaluation gives "`S(α) = gcd(d, a − α·Dd)` at every root `α`".
   - Next, `rothsteinTrager_monomial` must be restated as a sum over the distinct roots of `R`.
     The proved statement gives a list `cs` with the gcd property; the restatement needs that
     `cs` ranges over the roots and that roots with trivial gcd contribute 0.
   - Finally, "the identity holds at every root of squarefree `R`" becomes the trace identity
     modulo `R`, by interpolation.
   
   (400–600)
4. **D5's evidence.** The inverse of `S` modulo `R` comes from an extended gcd in `Lvl n[z]`
   (`S(α) ≠ 0` at every root, so it is a unit). The reduction `g + R·H` comes from division by
   the monic `R`. Both need correctness proofs. (150–250)

**Options, each including the core:**

| option | producer-specific part | lines (total) | runtime | totality depends on |
|---|---|---|---|---|
| **(a)** verified factorization, then field Euclid in `k[z]/(Rᵢ)` | a verified complete factorizer over `ℚ`, plus a computable field `k[z]/(Rᵢ)` (inverse by extended gcd; field proof from irreducibility, 200–400). With **Kronecker's method**: interpolation at `⌊deg/2⌋ + 1` points, divisor enumeration, Gauss's lemma, completeness of the search (1,000–1,500). With **Zassenhaus/van Hoeij**: Hensel lifting, recombination, coefficient bounds (my guess is 4,000+; the Isabelle/HOL Berlekamp–Zassenhaus development was a multi-paper effort, size not checked, *unverified*) | Kronecker 1,900–3,000; Zassenhaus 4,700+ | Kronecker: exponential in `deg R` | the verified factorizer |
| **(b)** dynamic evaluation in `k[z]/(R)` | <ul><li>extended Euclid in `(k[z]/(R))[t]`, testing each leading coefficient `c` by an extended gcd of `c` and `R` in `k[z]`;</li><li>the test returns an inverse (Bézout `u·c + v·R = 1`) or a proper monic divisor `G`;</li><li>`G ∈ ℚ[z]` by core 2, checked; a coefficient outside `ℚ` means an irregular tower, answered `unknown .internalError`, impossible on regular towers;</li><li>on a split, restart on `G` and `R/G`.</li></ul> Proofs: Euclid over a commutative ring with unit leading coefficients (300–500); the split recursion, termination on `(deg R, deg_t)`, invariant `Π Rⱼ = R` (250–450) | 1,250–2,050 | polynomial; no factoring | nothing beyond (b) |
| **(b′)** (b) with unverified factor witnesses | <ul><li>factors `R₁ … R_s` from any factorizer, checked by product: `Π Rᵢ = sqfree(R)`, each nonconstant;</li><li>a failed check discards the witness and uses `[R]`, never `unknown`;</li><li>(b) then runs on each `Rᵢ` and never splits when `Rᵢ` is irreducible.</li></ul> (+100–200) | **1,350–2,250** | polynomial; fewer splits | nothing beyond (b); witness quality affects only speed and output shape |
| **(c)** Lazard–Rioboo–Trager | subresultant theory (Mathlib has none; G5) | 2,000–3,500 | polynomial | the subresultant theory |

**No complete irreducibility certificate exists to rescue (a) cheaply.** Certificates such as
"irreducible mod `p`" or degree patterns across primes are incomplete: `z⁴ + 1` is irreducible
over `ℚ` but factors modulo every prime. So totality cannot rest on them.

**Revised recommendation: (b′).**
- **This reverses P10.5's recommendation.** P10.5 called (b)'s proof "harder". That is wrong under
  the witness architecture: the output of (b) is checked by the core's per-root evidence. No
  specialization lemma about the run is needed. Its extra proof is a ring Euclid and a split
  recursion, smaller than any verified factorizer.
- **The factor source for P10** is Phase 1's rational-root finder (`fastRationalRoots`, each root
  checked exactly), which supplies the linear factors; the rest of `R` is kept whole. A full
  unverified factorizer is optional and later: code only, no proofs.
- **Output shape.** Without irreducible factors, a root sum may be indexed by a reducible `Rⱼ`.
  That is correct (D5 sums over all roots), only less canonical for display.

### P10.8 Revised split and estimate

*Superseded by P10.10 after the design review (row 7 moved into P10b; new items M-1, M-2, M-3).*

Each part has its own sign-off. The estimate uses P10.4's rate (about 310 lines a week) and
replaces P10.4's totals.

**P10a: model lemmas, row 7, and array-based elimination.** 1,500–2,350 lines, 5–8 weeks.

| item | lines |
|---|---|
| P10a.1: array-based `kernel` and `constantSystem` (P6). The spec lemmas carry over through an equality with the closure versions, or are reproved. Timing test: the 10-column system from P9's path tests, under `proclimit` (bound to fix with the measurement; proposed 10 s). The P9 path tests then compute their kernels directly; the witness certification stays as a cross-check | 400–800 |
| `ipp_no`, `ipp_next`, `hasElemAny_sub_deriv`, `down_iff` | 600–800 |
| `paramAnsModel`, `paramAnsModel_spec` (row 7) | 400–600 |
| tests: degenerate rows for these lemmas; honest controls for `ipp_no` (`∫ log x`, `∫ (log x)²`) | 100–150 |

**P10b: the executable run, proved sound.** 1,750–2,750 lines, 6–9 weeks. Root sums come from an
unverified producer and are checked by S14′, so `integral` answers are sound. A producer failure
answers `unknown .internalError`, which is allowed until P10c.

| item | lines |
|---|---|
| executable stages on `Lvl n` and transfer lemmas | 800–1,200 |
| S14′ (`TowerIntegralCert`, `checkTowerIntegral`) and its soundness; S14/S22 sanity tests and forgeries F1–F4 | 500–800 |
| S17 change: `UnknownReason.notYetImplemented` (exp steps); `risch`, `risch_sound` | 300–500 |
| path tests (P10.3 item 5, plus level-0 `∫ 1/(x² − 2)`) and controls | 150–250 |

**Milestone tag after P10b:** proposed `v0.4-sound`. The reference run on log towers is proved
sound; totality is not yet proved. The tag needs the full suite to pass.

**P10c: totality.** 1,900–3,250 lines, 6–11 weeks.

| item | lines |
|---|---|
| the root-sum producer (b′), the common core, and their correctness | 1,350–2,250 |
| producer correctness on `Lvl n`: division, extended gcd, `solve` and the array kernel always pass their checks | 300–600 |
| `risch_ne_unknown_of_logTower` (so neither `notYetImplemented` nor `internalError` occurs on log towers), `risch_correct_logTower` | 200–300 |
| tests: the `notYetImplemented` test and its exp-tower control (Q2) | 50–100 |

**P10 total: 5,150–8,350 lines, 17–28 weeks** (P10.4 said 3,700–6,200 and 12–20). The increase
comes from four places:
- the array task (+400–800, new);
- producer correctness, now itemized (+300–600; it was implicit before);
- the root-sum common core (item 3 above was missing from P10.4's 600–1,500 row);
- level-0 root sums.

Phase 3's overall 9–18 months has not been re-totaled.

### P10.9 Revision after the design review (2026-11-03; `notes/reviews/2026-11-03-p10.md`)

The lead adopted the review's findings, with one decision of the lead's own (L-3), and added a
process fix. The revised draft is `~/scratch/p10/Draft.lean` (v2, Appendix H; v1 is kept as
`Draft-v1.lean`). **It elaborates: 0 errors, 24 `sorry` warnings** (statements and the bodies of
executable definitions).

**H-1: row 7 restated on `Lvl`.**
- `paramAnsModel` and `paramAnsModel_spec` are withdrawn.
- Row 7 is now `paramAns_spec`: for the executable answer `paramAns T g` (on `Lvl n` data,
  computable, body P10b), `ParamRdeAns.map (emb C n) (paramAns T g)` passes `Check` and
  `Spans 0 (emb ∘ g)` in every model `MO C n`, on regular log towers.
- The proof is by induction on `n`, with **round-agreement lemmas**: the executable round,
  mapped, is the model round. The representative is `LStateX.next_agree`, with one such lemma
  per executable stage.
- It is a **soundness** lemma (the IPP "no" exit), so it moves into **P10b, before the
  `v0.4-sound` tag**.
- The review's control (an under-claiming answer passes `Check` and does not span) is now a
  permanent test, `Test/LevelBelowControl.lean`, with a control that `Check` is not vacuous.
- P10.2's "what must agree are the checks, not the producers" is withdrawn for row 7.

**M-1: `W` exists.**
- `exists_W`: a constant matrix's kernel is spanned by constant vectors, so a vector vanishing
  on the constant kernel lies in the row space.
- Its corollary `findW_inl`: P6's `solve` returns `W` on honest data.
- Both are model-generic, so P10a.

**M-2: resultant agreement restored.**
- `rtResultantM` is the executable `res_t(d, a − z·B)`, by interpolation as in Phase 1.
  `toPoly_rtResultantM` states that it equals `monoRTResultant`. Both are P10b.
- `monoRTResultant_map` and `monicConstCoeffs_map_iff` are the base change for an injective
  differential ring hom. They are P10a.
- Together they replace P7.5's `checkResidue_baseChange`, since `notElementary` carries no
  certificate in P10.

**M-3: the totality walk's five lemmas.**
- (a) The branch `h − Dg₂ + r ∉ k[t]` is dead (P10c). Its proof is core 3 together with
  `rothsteinTrager_monomial`.
- (b) `hasElemAny_sub_logDeriv` (P10a, stated).
- (c) `checkTowerIntegral_up` (P10b, stated), with `TowerIntegralCert.up`.
- (d) `IsRegularTower.of_snoc`: **moved into `Risch/Tower/Regular.lean` now** (branch
  `p10-review-fixes`), with tests in `Test/RegularIff.lean`. They cover the positive case, the
  contrapositive, and a control that the converse fails. Lemma-map RISCH-42.
- (e) The level-0 producer's correctness is proved in the model `MO C 0 = C(x)` over `(C, 0)`, not
  at `k = ℚ`, because `rothsteinTrager_monomial` takes `ConstantsAlgClosed k` (P10c). P10.7's
  "`k = ℚ`, `t = x`" describes the executable only.
- The statements of (a) and (e) depend on the producer's evidence format, which is fixed at
  P10c's sign-off.

**L-1.** Core 2 uses `Risch.Lvl.eq_ratCast_of_isAlgebraic` (`#check`ed; every `n`, no regularity).
It remains to prove that a monic divisor in `k[z]` of `R ∈ ℚ[z]` has algebraic coefficients.
Estimate: 50–100 lines (was 100–200). In (b), the branch "a coefficient outside `ℚ`" is
**dropped**: it is dead on every tower, and the extraction of the rational is total.

**L-2: the producer's two conditions, stated.**
1. **Reduction and stripping.** Before each unit test, coefficients are reduced modulo `Rⱼ` and
   zero leading coefficients are stripped. So every split is proper (`0 < deg G < deg Rⱼ`), and
   the measure `(deg Rⱼ, deg_t)` decreases.
2. **Invariant.** `Π Rⱼ = sqfree(R)`, with the `Rⱼ` monic, hence pairwise coprime.

A factor witness is compared after making each factor monic, so a non-monic factorizer is not
discarded.

**L-3 (lead's decision).**
- S14′ requires **squarefree `R` through a Bézout witness** `u·R + v·R′ = 1` (gcd-free).
- Its meaning is the **sum over distinct roots**. `checkTowerIntegral_sound` states it with
  `roots.toFinset`.
- New checks: **`R(0) ≠ 0`** and **`deg R ≥ 1`**.
- Permanent forgeries (rule 9b), in P10b's tests:
  - `R = z` with `g = 0`, `H = e·δS·A`;
  - `deg R = 0` with `g = []`;
  - the non-squarefree `R = (z − 1)²`, `S = x` (it certifies `2/x` while the display reads
    `log x`).
- The honest producer never violates these checks: each `Rⱼ` divides `sqfree(R)`, and
  `R(0) ∝ res(d, a) ≠ 0`.
- Core 4's extended gcd is in `Lvl (n+1)[z]` (S's coefficients contain `t`).

**L-4.** S14′ is computable: `RootSumX` and `TowerIntegralCert` use CompPoly, and
`checkTowerIntegral` is a `def` (body P10b), so the run decides it. There is no twin, so no
agreement lemma is needed.

**L-5: not adopted as written; the lead to decide.** The instruction was to record that
Thm 5.8.1 obtains `b, c` in an algebraic extension and never justifies descending to `k`. The
page images do not bear that out:
- **p.157 (PDF p.166, image checked):** "Theorem 5.7.1 says that if `p` has an elementary
  integral over `k(t)`, then there are `v ∈ k[t]`, `c₁, …, cₙ ∈ C̄` and
  `u₁, …, uₙ ∈ k(c₁, …, cₙ)`". So `v` is over `k`, and `b, c` are coefficients of `v`. Only the
  `uᵢ` are over `K`.
- **p.155:** the proof of Thm 5.7.1 gets `v ∈ k(t)` from Thm 5.5.3, so the descent is done
  there.
- **Not re-checked:** I did not read the proof of Thm 5.5.3.

So no paper note was written. `hC` stays on `ipp_no`: our Liouville form
(`liouville_anyConstants`) needs it. The review's other L-5 points (the reparametrization
`c ↔ (m+1)c`, `hm`, `down_iff`'s p.136 statement) agree with the ADR.

**L-6: degenerate-witness rows, added to P10.3 item 2.**

| witness | test | where |
|---|---|---|
| under-claiming level-below answer (`r = 0`, row `c₀ = 0`) | passes `Check`, does not span | `Test/LevelBelowControl.lean` (**done**) |
| IPP witness `b = 0`, `c = 0` where the honest `b ≠ 0` (`∫ log x`: `lc p = 1`, honest `b = x`) | the check `lc p = Db + c·Dt` rejects it | P10a |
| empty, constant or zero factor list in (b′) | the product check rejects it, and the run falls back to `[sqfree R]` | P10c (the review's `controls.py` cases) |
| S14′ with `R = z` or constant `R`, and non-squarefree `R` | rejected by `R(0) ≠ 0`, `deg R ≥ 1` and the Bézout witness | P10b |

**Info.**
- P5 status names `residue_criterion_of_constantsAlgClosed`. After decision A it was renamed
  `residue_criterion`, as noted there.
- `IsRegularTower.of_snoc`, listed as "Proved now" in P7.5, existed only in `~/scratch/p75`.
  It is now in `Risch/`.

**Process fix: the lemma-map check.**
- `scripts/check_lemma_map.py` checks every lemma-map row marked `proved`:
  - it must name at least one `Risch.` declaration;
  - every backticked name in its Lean-name cell must exist. Qualified names must be in the axiom
    audit with allowed axioms; relative names are resolved against the cell's namespaces; other
    names are `#check`ed.
- `scripts/test_check_lemma_map.py` gives 1 positive control and 7 negative controls:
  - a missing declaration;
  - a `sorryAx` declaration;
  - an unresolved relative name;
  - a relative name resolving to a `sorryAx` declaration;
  - a row with no `Risch.` name;
  - a missing external name;
  - the native_decide axiom.
- Both are in CI (`.github/workflows/ci.yml`) and in the full suite.
- Run on the repository, it found two stale rows: **MON-6 and MON-7**. They named planned iffs
  (`isRegular_primitive_iff`, `isRegular_hyperexponential_iff`) that never existed. They now
  point to RISCH-23's tower-level iffs, `snoc_log_iff` and `snoc_exp_iff`.
- It now passes: 97 `proved` rows, 1 external name.

**Asked of the lead (new, small).** P6's `solve` builds `A'` as a closure, as `kernel` does, and
`findW` uses it. I recommend adding `solveArr` to P10a.1 (+100–200 lines). I have not added it,
because the decision named only `kernel` and `constantSystem`.

### P10.10 Re-estimate (replaces P10.8's figures)

Same rate as P10.4 (about 310 lines a week).

**P10a: model lemmas and array-based elimination.** 1,450–2,400 lines, 5–8 weeks.

| item | lines |
|---|---|
| P10a.1: `kernelArr`, `constantSystemArr` with `kernelArr_eq`, `constantSystemArr_eq`; timing test on the 10-column system (proposed bound 10 s) | 400–800 |
| `ipp_no`, `ipp_next`, `hasElemAny_sub_deriv`, `hasElemAny_sub_logDeriv`, `down_iff` | 650–880 |
| M-1: `exists_W`, `findW_inl` | 150–300 |
| M-2, model half: `monoRTResultant_map`, `monicConstCoeffs_map_iff` | 150–250 |
| tests: degenerate rows, honest controls for `ipp_no`, the IPP degenerate witness (L-6) | 100–150 |

Row 7 has left P10a (it was 400–600 there).

**P10b: the executable run, proved sound.** 2,950–5,000 lines, 10–16 weeks.

| item | lines |
|---|---|
| executable stages on `Lvl n` (CompPoly), each with an agreement lemma: normal denominator, special part, LinearConstraints, bound, SPDE, divide-by-`g`, Liouvillian init, round and run, `toOut`, re-encoding, `W` (H-1; was "executable stages and transfer lemmas", 800–1,200) | 1,200–2,000 |
| row 7: `paramAns`, `paramAns_spec` by induction (H-1) | 400–700 |
| M-2, executable half: `rtResultantM`, `toPoly_rtResultantM` | 250–450 |
| S14′ computable (L-3, L-4), `checkTowerIntegral_sound` (distinct roots), `TowerIntegralCert.up`, `checkTowerIntegral_up` | 600–1,000 |
| S17 change (`notYetImplemented`); `risch`, `risch_sound` | 300–500 |
| tests: path tests (P10.3 item 5 and level-0 `∫ 1/(x² − 2)`), honest controls, the L-3 forgeries | 200–350 |

The `v0.4-sound` tag follows P10b. It now includes row 7 and the resultant agreement, both
needed for soundness.

**P10c: totality.** 2,050–3,550 lines, 7–11 weeks.

| item | lines |
|---|---|
| root-sum producer (b′) with the common core; core 2 smaller (L-1) | 1,300–2,150 |
| producer correctness on `Lvl n` (division, extended gcd, `solve`, array kernel) | 300–600 |
| M-3 (a), the dead branch | 100–200 |
| M-3 (e), the level-0 producer in the model `C(x)` | 100–200 |
| `risch_ne_unknown_of_logTower`, `risch_correct_logTower` | 200–300 |
| tests: `notYetImplemented` and its exp control (Q2); the (b′) witness controls (L-6) | 50–100 |

**P10 total: 6,450–10,950 lines, 22–35 weeks** (P10.8 said 5,150–8,350 and 17–28). Most of the
increase is H-1: the agreement lemmas that P9 deferred and P10.4–P10.8 had dropped, plus row 7 on
`Lvl`. Smaller parts are M-1, M-2 and the L-3/L-4 S14′ changes; L-1 makes core 2 smaller.

**Sign-off asked now:** P10a's statements, as in Appendix H v2:
- `ipp_no`, `ipp_next`, `hasElemAny_sub_deriv`, `hasElemAny_sub_logDeriv`, `down_iff`;
- `exists_W`, `findW_inl`, `monoRTResultant_map`, `monicConstCoeffs_map_iff`;
- the array definitions and their agreement lemmas.

P10b's statements (`paramAns_spec`, `LStateX.next_agree`, `toPoly_rtResultantM`, S14′ v2) are in
the draft for review, and their sign-off is P10b's.

### P10.11 P10b pre-sign-off checklist (2026-11-03, on Appendix H v3)

**In scope:**
- `paramAns`, `paramAns_spec`, `ParamRdeAns.map`;
- `LStateX` (`toModel`, `next`, `next_agree`);
- `rtResultantM`, `toPoly_rtResultantM`;
- S14′ v2: `RootSumX`, `TowerIntegralCert`, `checkTowerIntegral`, `checkTowerIntegral_sound`;
- `TowerIntegralCert.up`, `checkTowerIntegral_up`;
- `UnknownReasonP10` (with `notYetImplemented`), `RischResult`;
- `risch` and `risch_sound`, as signed off in P0 with S17 as amended.

**v3 changes** (draft `~/scratch/p10/Draft.lean`; v2 is kept as `Draft-v2.lean`):
- `LStateX.next` now has a body, following P9's `LState.next`.
- **`LStateX.next_agree` is proved** for every input.
- The draft elaborates: **0 errors, 22 `sorry` warnings**.

The check files are in `~/scratch/p10b/` and reproduced in Appendix H. Commands run, each 0 errors:
- `lake env lean ~/scratch/p10b/Path.lean` (all `#guard`s pass);
- `~/scratch/p10b/S14.lean` (all `#guard`s pass, one theorem);
- `~/scratch/p10b/Agree.lean`;
- `~/scratch/p10b/Res.lean`;
- `~/scratch/p10/Draft.lean`.

**1. Rule 9c table.**

| stage / checker | witnesses | problem data (computed) |
|---|---|---|
| `paramAns` (executable) | none from outside. The stage witnesses (gcd, split, division, `W`, kernel) are computed and checked inside, as in P9 | the query `g` and `T` |
| `paramAns_spec` | none: it is a statement about the producer's output | `g`, `T` |
| agreement lemmas (`next_agree`, one per stage) | none: equalities of computations | the executable state and answer |
| `rtResultantM` | none (computed) | `a`, `d` from Hermite, and `B = 𝒟η d`, computed by the run |
| `checkTowerIntegral` | `v`, logs `(cᵢ, uᵢ)`, and root sums `(R, S, u, v, A, B, Q, e, g, H)` | `f`, `T`. `DS` and the power sums of `R` are computed by the checker |
| `checkTowerIntegral_up` | the certificate, lifted by `Lvl.up` | `f`, the step `s` |
| `risch` | none | `f`, `T` |

`R` is a witness (part of the claim). Soundness holds for any `R` that passes, so no problem
instance is taken from the producer.

**2. Degenerate settings and witnesses.**

| setting / witness | result | evidence |
|---|---|---|
| characteristic `p`, zero derivation | excluded: `Lvl` has `CharZero` and `x′ = 1`; the model likewise | — |
| `paramAns_spec`, `M = 0` (no parameters) | the answer must span the constants; the executed basis is `(1)` | `Path.lean` (executed) |
| `paramAns_spec`, `g = (0)` | basis `(0, 1)` | `Path.lean` (executed) |
| `paramAns_spec`, base `n = 0` | the whole P9 pipeline over `C(x)`, with `constFieldAns` on `(C, 0)` (review H-1 note) | `Path.lean` runs it for `∫ log x/(x+1)` |
| irregular tower; exp step | excluded by `hreg` and `hT`. On exp steps the run answers `notYetImplemented` (Q2) | — |
| **`next_agree`**: empty answer `r = 0`; `M = 0`; `j = 0` (`X^(j−1) = X⁰`, coefficient `η₀·0·f = 0`); `η₀ = 0`; no rows `s = 0` | holds | **proved for every input** (`Agree.lean`, Draft v3), with the `r = 0` and `M = j = η₀ = 0` cases as corollaries |
| **`toPoly_rtResultantM`**: an evaluation point where `deg_t(a − z·B)` drops | the natural-size resultant is **wrong** there; the fixed-size `resultantMN` is right (`d = 2t² + 1`, `a = 2t + 1`, `B = 2t`, `z = 1`: 2 vs 1) | `Res.lean` (**finding F1**) |
| `toPoly_rtResultantM`, `deg d = 0` | excluded by `hdeg` | — |
| **S14′, `R = z`** (L-3; vacuous) | rejected by `R(0) ≠ 0`; **accepted without it** | `S14.lean` |
| **S14′, `R = 1`** (L-3; no roots) | rejected by `deg R ≥ 1`; **accepted without it** | `S14.lean` |
| **S14′, `R = (z − 1)²`, `S = x`** (L-3; certifies `2/x`, displays `log x`) | rejected by the squarefree witness; **accepted without it**; **no witness exists** (`no_sqfree_witness`, proved) | `S14.lean` |
| S14′: log terms `(0, u)` and `(c, 0)`; a wrong `v`; a wrong `f` | rejected | `S14.lean` |
| S14′: `f = 0` with the empty certificate | accepted | `S14.lean` |
| `checkTowerIntegral_up`: empty logs or roots; `uᵢ ≠ 0`, `B ≠ 0` after lifting | preserved (`Lvl.up` is injective and `D(up a) = up(Da)`). **Not yet machine-checked**: the body is P10b | to be tested with the body |

**3. Honest-input controls.**
- **LimitedIntegrate "no"** (the exit `paramAns_spec` makes sound): `∫ log x`, i.e.
  LimitedIntegrate(`1`, `1/x`) at level 0, has a kernel vector with `c₀ = 1` that recovers
  `v = x` (`Path.lean`). P9's path test 1 checks the same at level 1.
- **S14′ rejection exits:** the honest root sum `∫ 1/(x² − 2) = Σ_{8α²=1} α·log(x − 4α)` (all of
  D5's evidence), the rational log `∫ 1/x`, and the empty certificate for `0` are accepted
  (`S14.lean`).
- **Residue exit (`rtResultantM`):** the control `∫ 1/(x log x)` (monic part constant, so it
  must not fire) needs the executable body. It is planned with P10b's implementation; P5's
  tests cover `monoRTResultant` itself.

**4. No unstated signatures.**
- Every P10b item above is stated in Appendix H v3.
- **Gap (asked of the lead):** the per-stage agreement lemmas are stated **by one
  representative** (`next_agree`, now proved) plus a uniform pattern,
  "`(stageX inputs).toModel φ = stage (inputs.toModel φ)`". The pattern covers normal
  denominator, special part, LinearConstraints, bound, SPDE, divide-by-`g`, `liouInit`,
  `liouRun`, `toOut`, re-encoding and `W`. They are not stated individually.
- `risch`'s body has nothing to state; its meaning is the signed-off `Holds`.

**5. Path coverage: end-to-end path test `∫ log x/(x + 1)`** (`Path.lean`).
- **The run:** level 1 is `ℚ(x)(log x)`, with `p = t/(x+1)`. Hermite and the residue stage are
  trivial (`p ∈ k[t]`). IPP queries LimitedIntegrate(`1/(x+1)`, `1/x`) over `ℚ(x)`. As a
  parametric RDE with `g = (1/(x+1), −1/x)` this is `paramAns base g`, which is
  `paramAns_spec` at `n = 0`.

| stage | `∫ log x/(x+1)` | control `∫ log x` |
|---|---|---|
| normal denominator (`e = x(x+1)`, split, `h = 1`) | **E** (witnesses checked; a wrong split rejected) | E |
| special part | n/a (primitive) | n/a |
| LinearConstraints (`d = x² + x`; rows `−c₁ = 0`, `c₀ − c₁ = 0`) | **E** | E |
| bound (`μ = 1`, `N = 0`) | **E** | E (`N = 1`) |
| SPDE | no-op (`a = 1`) | no-op |
| Liouvillian round(s) with the proved `constFieldAns` | **E** (`j = 0`) | E (`j = 1, 0`) |
| answer: `Check` with `W` computed by `solve` | **E** (control: without the LinearConstraints rows no `W` exists) | E |
| ConstantSystem, kernel: **array-based** (P10a.1) | **E**: kernel `[(0,0,0,0,1)]`, so `c₀ = 0` | E: a vector with `c₀ = 1`, `v = x` |
| conclusion | LimitedIntegrate **no**. With `Spans` (`paramAns_spec`) and `limInt_iff_param` this is `hli`, and `ipp_no` (P10a, proved) gives **notElementary** | solution `v = x` |

- **Executed through the list twins** (P9's `roundX`, `runX`, `outRows`, `linCons`, copied),
  not through P10b's executable stages, which are not yet implemented. In P10b's
  implementation the test becomes a run of `paramAns` and `risch`, and the twins are dropped.
- **Not exercised by this path:** `rtResultantM`, S14′ on a tower (tested on `ℚ(x)` in
  `S14.lean`), `down`, Hermite and residues at level 1. The integral paths (P10.3 item 5) cover
  these in P10b's implementation.

**Findings of the checklist.**
- **F1.** `rtResultantM`'s body must use the **fixed-size** resultant (`resultantMN` at
  `deg d` and the generic `deg_t(a − z·B)`), at least `deg d + 1` evaluation points (`deg_z R ≤ deg d`).
  The natural-size resultant is wrong at points where the degree drops (`Res.lean`). Recorded in
  the body's docstring requirements.
- **F2.** The proof of `next_agree` uses the CompPoly lemmas `X_toPoly`, `coeff_toPoly` and
  `toPoly_neg`. They are not yet on `Test/Axioms.lean`'s `compPolyBridge` list, and must be added
  when the lemma moves into `Risch/`.
- **F3.** In S14′'s condition "`deg g < deg R`", the encoding matters for the constant-`R`
  forgery. With "`natDegree g < natDegree R`", a constant `R` is already rejected (`0 < 0`
  fails). With the draft's "`g = 0 ∨ natDegree g < natDegree R`", it is accepted unless
  `deg R ≥ 1` is checked (`fc` control). The new check `deg R ≥ 1` makes the result independent
  of the encoding.

**Asked of the lead before sign-off:**
1. the per-stage agreement lemmas: is the representative plus the uniform pattern acceptable, or
   should each be stated (item 4)?
2. F1 and F3 as body requirements.

The independent review of P10b comes next.

### P10.12 Lead's decisions on P10.11, and every agreement lemma stated (2026-11-03)

**Decisions:**
1. **Every per-stage agreement lemma is stated explicitly.** They are in the draft v4 (section
   `StageAgreement`, A0–A25), elaborated with `sorry`. `lake env lean ~/scratch/p10/Draft.lean`:
   **0 errors, 53 `sorry` warnings** (statements, and the bodies of executable definitions). v3 is
   kept as `Draft-v3.lean`.
2. **F1 and F3 are confirmed as body requirements.**
   - `rtResultantM` uses the fixed-size resultant (`resultantMN` at `deg d` and the generic
     `deg_t(a − z·B)`) with at least `deg d + 1` evaluation points.
   - The S14′ check includes `deg R ≥ 1`.
3. **F2.** `X_toPoly`, `coeff_toPoly` and `toPoly_neg` go on `Test/Axioms.lean`'s
   `compPolyBridge` list when `next_agree` moves into `Risch/`.

**The agreement lemmas.** `φ : K →+* L` commutes with `D`; in the run, `φ = emb C n`. There are
five shapes:
- **(C) computation**, the uniform pattern: `(stageX inputs).toModel = stage (inputs.toModel)`;
- **(T) check transfer**: an executable Boolean check implies the model's `Prop` check on the
  mapped data;
- **(V) value**;
- **(O) oracle-conditioned**;
- **(M) map commutation** of a P6 algorithm.

| # | stage | lemma | shape |
|---|---|---|---|
| A0 | executable `D` on `K[t]` (P4's `polyDM`) | `pm_polyDM` | C |
| A1 | gcd witness | `GcdEvX.check_map` (with monicity) | T |
| A2 | splitting witness | `SplitEvX.check_map` | T |
| A3 | normal denominator | `ParamNormalDenomEvX.checkLI_map` | T, **`hnorm`** |
| A4 | next problem after the normal denominator | `ndNextX_agree` | C |
| — | special part (primitive) | **no executable stage** (`paramSpecial_prim` is a logical step) | — |
| A5 | LinearConstraints division data | `linConsCheckX_map` | T, **`hnorm`** |
| A6 | LinearConstraints rows | `linRowsX_agree` | C (an iff with `Σ cᵢ rᵢ = 0`) |
| A7 | the bound | `limIntBoundX_agree` | **V**: `μ` meets `limIntBound_sound`'s hypothesis, and the bound equals the model's |
| A8 | LI step validity | `LIStepX.valid_map` | T |
| A9 | LI step effect on `(a, b)` | `LIStepX.apply_agree` | C |
| A10 | divide-by-`g` right sides | `divQCheckX_map` | T |
| A11 | SPDE right sides | `spdeQCheckX_map` | T |
| A12 | SPDE new right sides `z − Dr` | `spdeNextQ_agree` | C |
| A13 | P6 `kernel` | `kernel_map` | **M** |
| A14 | P6 `solve` | `solve_map` | **M** |
| A15 | P6 `constantSystem` | `constantSystem_map` (needs `hD`) | **M** |
| A16 | Liouvillian init | `liouInitX_agree` (via A15) | C |
| — | Liouvillian round | `LStateX.next_agree` (**proved**, v3) | C |
| A17 | answer check | `ansCheckX_iff`, `ParamRdeAns.check_map_iff` (both directions) | T |
| A18 | Liouvillian run | `liouRunX_agree` | **O**: needs `horacle` (the model oracle answers each mapped query with the mapped executable answer; `paramAns_spec`'s induction supplies it) |
| A19 | output | `LStateX.toOut_agree` | C |
| A20 | re-encoding | `reencodeX_agree` | C, entrywise (the model side is `reencode_spans`'s formula, not a function) |
| A21 | `W` | `findW_agree` (= A14; with P10a's `solveArr_eq`) | C/M |
| A22 | bottom answer | `constFieldAns_map` | C |
| A23 | Hermite (run) | `hermiteReduceM_map` (the proved properties transfer) | T |
| A24 | IPP witness check (run) | `ippCheckX_map` | T |
| A25 | IPP step `p − Dq₀` (run) | `ippNextX_agree` | C |
| — | residue exit (run) | `toPoly_rtResultantM` (stated), `monoRTResultant_map`, `monicConstCoeffs_map_iff` (P10a, proved) | C, T |
| — | `down` (run) | no executable stage beyond `emb_up` (P3, proved) | — |
| — | positive certificate | none: `checkTowerIntegral` is decided on `Lvl n` | — |

**Not fitting the uniform pattern (C):**
- every T-shaped lemma: A1–A3, A5, A8, A10, A11, A17, A23, A24. These are the stages whose model
  lemma holds for any passing witness (rule 9c), so soundness needs only the check to transfer,
  not the producer to agree;
- the value lemma A7;
- the oracle-conditioned run A18;
- the map-commutation lemmas A13–A15 (P6's algorithms, whose decisions `x ≠ 0` and `x′ ≠ 0` an
  injective differential `φ` preserves);
- A20, entrywise against a formula.

**A finding from stating them: `hnorm`.** The model checks of A3 and A5 read `RatFunc.denom`
and `RatFunc.num`, the monic reduced representatives. The executable `RatFn` is representational
(CLAUDE.md), so the transfer holds only for normalized executable fractions. A3 and A5 carry
the hypothesis `hnorm` explicitly. The body must normalize the right sides first (`RatFn.normalize`,
as `hermiteReduceM` does), and a lemma "normalized ⇒ `hnorm`" joins A3/A5 in P10b.

**Estimate.** The 25 lemmas fall within P10.10's "executable stages with agreement lemmas,
1,200–2,000 lines". With A13–A15 and `hnorm` made explicit, I expect the upper half of that range.

### P10.13 Revision after the P10b review (2026-11-03; `notes/reviews/2026-11-03-p10b.md`)

The lead's decisions are adopted; the draft is v5 (Appendix H; v4 is kept as `Draft-v4.lean`).
Each finding's resolution is in the review's table. In summary:
- **H-1, option (a).** `paramAns` returns an `Option`. `paramAns_spec` assumes success; the run
  maps a failure to `unknown .internalError` (`LIAnswer.fail`, `ippFromLI`). P10c's
  `paramAns_isSome` (stated) shows the failure never happens on log towers. P10b's scope is
  unchanged.
- **L-4: no new check.** The S14′ documentation now says that vacuous terms (`S` constant at the
  roots, cancelling pairs) are sound and allowed, and that the producer emits none
  (`producerShape`).
- **M-1:** `rootSumOk`, `contrib`, `contrib_sound`, `emb_logTerm`, and the path test
  `∫ (1/(x((log x)² − 2)) + log x/(x+1))`.
- **M-2:** the query agreement (`liouQueriesX_agree`), `oracleL` (with `junkAns`, `oracleL_spec`),
  and the composite chain (`ChainEv`, `chain_sound`, `chain_hsound`, `chain_hvec`).
- **M-3:** A3 and A5 by witness rescaling, with no `hnorm`. Normalization lemmas for the residue
  exit (`rm_num_denom_of_isReduced`, `residueInputsX_spec`). A non-polynomial IPP entry answers
  `internalError` (`ippFromEntry_none`).
- **L-1** (`hN`), **L-2** (`a ≠ 0`, `0 < deg a` in `validX`, `divQCheckX`, `spdeQCheckX`), and
  **L-3** (`MO_log_not_deriv`, `MO_log_noNewConstants`, `MO_exp_noNewConstants`,
  `MO_constantsAlgClosed`).

### P10.14 Pre-sign-off checklist on the changes

**Commands run** (0 errors in each):
- `lake env lean ~/scratch/p10/Draft.lean` (v5): **74 `sorry` warnings**, from statements and
  executable bodies. Proved:
  - `next_agree`, `junkAns_check_iff`, `ippFromLI_fail`, `ippFromLI_notElementary`,
    `ippFromEntry_none`, `MO_constantsAlgClosed`, `findW_agree`;
  - the L-1 `example`;
  - three L-2 `#guard`s.
- `~/scratch/p10b/Path.lean`: all `#guard`s pass, including H-1's failure tests.
- `~/scratch/p10b/S14.lean`: all `#guard`s pass, including L-4 and the M-1 path (about 45 s,
  which is level-1 evaluation).
- `~/scratch/p10b/Agree.lean` and `~/scratch/p10b/Res.lean`: unchanged.

**1. Rule 9c table (the new items).**

| item | witnesses | problem data |
|---|---|---|
| `paramAns` (now `Option`) | none from outside | `g`, `T` |
| `limitedIntegrateX` | none | `f`, `w` (from `lc p` and `Dt`) |
| `ChainEv` (model level) | every field: `nd`, `(d, qd, q, r)`, the steps with their data, `μ`, `nB`, `o` | `g`. The next problems, rows, back-transform and basis are computed (`stepsEnd`, `stepsBack`, `stepsCons`, `polyRows`, `ChainEv.g₁`, `basis`, `ansRows`) |
| `oracleL` | none (a definition) | — |
| `rootSumOk`, `contrib` | the root sum `rs` | `T` (and `DS`, the power sums, computed) |
| `residueInputsX`, `ippEntryX` | none (computed) | Hermite's `h`, the remainder |

**2. Degenerate settings and witnesses (the new items).**

| setting / witness | result | evidence |
|---|---|---|
| a forced internal failure: broken oracle | `fail`, then `internalError`; **never "no"** | `Path.lean` (#guard) |
| a forced internal failure: missing `W` | `fail`; not `notElementary` | `Path.lean` (#guard) |
| `oracleL` off the image: `junkAns` | passes `Check` only for `g = 0` | `junkAns_check_iff` (proved) |
| A6 with `d` constant (`N = 0`, `r = 0`) | the lemma applies | `example` in the draft (L-1) |
| SPDE with constant `a`; divide-by-`g` with `a = 0` | rejected; `deg a = 1` accepted | `#guard`s in the draft (L-2) |
| `contrib`, `deg R = 1` | `1·Dx/x = 1/x` | `S14.lean` |
| vacuous terms V1 and V2 | accepted by S14′ (sound); rejected by `producerShape` | `S14.lean` |
| `paramAns_spec`, `M = 0` and `g = 0` | basis spans the constants | `Path.lean` (unchanged) |
| `ChainEv` with no steps (`steps = []`) | `StepsOk` is `True`; `stepsBack = (0, 1)`; `stepsEnd` is the identity | by definition (`rfl`) |

**3. Honest-input controls.**
- H-1's failure channel does not fire on honest inputs: `∫ log x/(x+1)` answers `no`, and
  `∫ log x` answers `sol`.
- The new negative path (M-1): `1/(x((log x)² − 2))` alone is integrable. Its remainder is 0 and
  its certificate passes S14′.

**4. No unstated signatures.**
- Every item the review listed as missing is now stated: queries, `oracleL`, the chain,
  `contrib_sound`, the residue normalization, the IPP entry, and the instantiation lemmas.
- `ChainEv.Check` is an explicit conjunction of P9's checked hypotheses, on data computed by
  explicit definitions. None of its parts is a `sorry` body.

**5. Path coverage: the M-1 path** `∫ (1/(x((log x)² − 2)) + log x/(x + 1))`, at level 1.

| stage | status |
|---|---|
| resultant, fixed size (F1), at `deg d + 1 = 3` points | **E** |
| monic part `z² − 1/8` constant | **E** |
| root sum `rootOk` | **E** |
| `contrib = h` | **E** |
| remainder `t/(x+1) ∈ k[t]` | **E** |
| IPP's LimitedIntegrate(`1/(x+1)`, `1/x`) | **E**, the level-0 run in `Path.lean`: answer **no** |
| conclusion | `notElementary` via `ipp_no`, `contrib_sound`, `hasElemAny_sub_logDeriv` |

- Hermite at level 1 is checked only in that its split `h + p` is the input as written; the
  executable `hermiteReduceM` at level 1 was not run.
- As in P10.11, the run goes through the copied list twins and the S14′ draft body, not P10b's
  stages, which are not yet implemented.

**Estimate.** H-1 (a) keeps P10b's scope, but the new statements need proofs. P10b goes from
2,950–5,000 lines to **3,700–6,300**, or 12–20 weeks:
- the chain lemmas (`chain_sound`, `chain_hsound`, `chain_hvec`): composition by induction on the
  step list, 400–700;
- queries and `oracleL`: 100–200;
- `contrib_sound` as a lemma of its own: +100;
- the residue normalization and IPP entry: 100–200;
- the instantiation lemmas: 50–100.

**The P10 total is now 7,200–12,250 lines and 24–39 weeks.**

**Sign-off asked:** P10b's statements as in Appendix H v5.

## P11-iff draft v1 (2026-11-04): for sign-off

Lead (2026-11-04): stop at (5) and bring the P11-iff draft for sign-off with the checklist.
Draft: `~/scratch/p11iff/Draft.lean` (elaborates; statements `sorry`; tests pass). Text:
Appendix K below.

**What P11-iff says.**
- `risch` consults an element-form oracle (`expLogDerivX`) at three sites (p.190, p.200,
  p.213). Each question is built by `askAt` from stage-computed data (P2/P3, rule 9c).
- P11-iff: on a regular P11a tower, `∫ f` is elementary (any realization, new constants allowed)
  **iff** the same run, with every consultation answered **truthfully** (`trueOracle`), answers
  `int`.
- The `unknown` answer cites exactly the consultations the real oracle left undecided
  (`risch_cited_undecided`). With every cited question unsolvable, this is
  `risch_unknown_sound` (proved).

**New definitions (sign-off needed):**
1. `ElemOracleFam` (an oracle at every level);
2. `OracleCorrect`, `OracleDecisive`;
3. `trueOracle` (classical, used only in statements);
4. `rdeXWith orc`, `runUWith orc`: a refactor of `Risch/Exp/Driver.lean` that turns the oracle
   into a parameter (`elemOracle T'` becomes `orc T'`). The current run is
   `runUWith (expLogDerivX ·)` by `rfl` (`runUWith_expLogDerivX`), so `risch` is unchanged.

**Statements:**
- `runUWith_expLogDerivX`, `rdeXWith_expLogDerivX` (the refactor changes nothing);
- `trueOracle_correct`, `trueOracle_decisive`, `expLogDerivX_oracleCorrect`;
- the run's spec for any correct oracle: `runUWith_total`, `runUWith_no`, `runUWith_int_check`
  (the proofs of `runU_*` use only `expLogDerivX_correct`, i.e. `OracleCorrect`);
- `runUWith_decided` (a decisive oracle leaves nothing undecided);
- `risch_cited_undecided` (draft v5's `rischU_cited_undecided`, for the switched `risch`);
- **`risch_unknown_iff`**.

**Two decisions for the lead:**
1. **The form of the iff.** The draft's global form is honest about nesting. Answering one cited
   question can change the run's path and raise new questions, so "the cited question is
   solvable" alone cannot be the right-hand side when there are several or nested questions.
   - Its hypothesis `h : risch T f = unknown …` is not needed for the truth of the iff (it holds
     for every `f`). It locates where the iff carries information.
   - The **local §8.4 form** ("elementary iff `∃ m z`, element form, and the cited RDE has a
     solution of degree `≤ max(n₀, m)`") would need the cited RDE `(a, b, c, n₀)` as data in
     `PLDQ` (an S17-type change). It is exact only when the cited question is the run's single
     consultation.
   - **Recommendation:** the global form as P11-iff. Optionally, the local form as a corollary
     for single-question runs, after the `PLDQ` extension.
2. **Whether to implement the refactor** (`runUWith`) or to state P11-iff about a copy of the
   run. Recommendation: the refactor, since `rfl` keeps the body equations P2/P3.

**Checklist** (CLAUDE.md, pre-sign-off):

*1. Rule 9c table.*

| input | of | classification |
|---|---|---|
| `T`, `f` | everything | problem data |
| `qs` | `risch_cited_undecided`, `risch_unknown_iff` | **computed by the run** (`h : risch T f = unknown (parametricLogDeriv qs hne)`); never supplied |
| `orc` | `runUWith`, `rdeXWith` | an oracle; in `risch_unknown_iff` it is `trueOracle`, fixed (not chosen per input), with `trueOracle_correct` |
| the questions `orc` is asked | `runUWith` | computed by the stages (`askAt`, P2/P3 by the refactor's `rfl`) |
| `ρ`, `C`, `L` | `risch_unknown_iff` | the realization (as in `risch_sound`) |

*2. Degenerate settings* (draft tests: `#guard`s in `Draft.lean`, all pass):
- Base tower and log towers: `risch` never cites, so the iff's hypothesis is unsatisfiable
  (`risch_ne_unknown_of_logTower`; tests `risch Tower.base 0`, `1/x`).
- `f = 0`, `f` constant on `ℚ(x)(eˣ)`: `integral` (tests).
- `α = 0` at an oracle site: decided (`expLogDerivX_zero`).
- Degenerate oracles:
  - `orc ≡ undecided` is correct but not decisive, which shows `runUWith_decided` needs
    `OracleDecisive`;
  - `orc ≡ no` is decisive but not correct, which shows `runUWith_no` needs `OracleCorrect`.

  Machine-checked tests of these need `runUWith`'s body: **planned, with the refactor (stand-in
  until then)**.
- Characteristic `p` / the zero derivation: excluded by the tower types (`Lvl n` has
  characteristic 0; `IsRegularTower`).

*3. Honest-input controls:*
- `∫ x·eˣ` gives `integral`, and `∫ eˣ/x` gives `notElementary` (draft tests);
- `expLogDerivX Tower.base 1 (−1/2)` is decided `no` (draft test; the true oracle's answer there
  too).

*4. No unstated signatures:* every new definition has its statement above.

*5. Path coverage:* `risch` → `runU` → `stepExpU` → `rdeX` at each level → the oracle sites
p.190 (`specialDenomExpX`, `pend₁`), p.200 (`boundExpX`, `pend₂`), p.213 (`cancelExpStageX`).
Each is a consultation of `orc` in `rdeXWith`. Log levels and the base consult nothing.

*6. Stand-ins:* the degenerate-oracle tests (item 2) wait for `runUWith`'s body.

*7. Failure-site table.*

| failure site | excluded by |
|---|---|
| the refactored run differs from `risch`'s run | `runUWith_expLogDerivX`, `rdeXWith_expLogDerivX` |
| the true oracle answers wrongly | `trueOracle_correct` |
| the true-oracle run answers `undecided` | `runUWith_decided`, `trueOracle_decisive` |
| the true-oracle run answers `internalError`/`notYetImplemented` | `runUWith_total` |
| the true-oracle run answers a wrong `no` | `runUWith_no` |
| the true-oracle run's `int` certificate fails (the ← direction) | `runUWith_int_check` |
| `unknown` cites a question the oracle decided (CE2-style fake) | `risch_cited_undecided`, `expLogDerivX_zero` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11-iff draft v1" --draft ~/scratch/p11iff/Draft.lean`:

```
ok   row the refactored run differs from `risch`'s run: runUWith_expLogDerivX, rdeXWith_expLogDerivX
ok   row the true oracle answers wrongly: trueOracle_correct
ok   row the true-oracle run answers `undecided`: runUWith_decided, trueOracle_decisive
ok   row the true-oracle run answers `internalError`/`notYetImplemented`: runUWith_total
ok   row the true-oracle run answers a wrong `no`: runUWith_no
ok   row the true-oracle run's `int` certificate fails (the ← direction): runUWith_int_check
ok   row `unknown` cites a question the oracle decided (CE2-style fake): risch_cited_undecided, expLogDerivX_zero
failure-site check passed (7 rows, draft /home/claude/scratch/p11iff/Draft.lean)
```

## P11-iff status 1 (2026-11-04): signed off, implemented; (a) and (b) drafted for sign-off

**Lead's decisions (2026-11-04).**
- P11-iff signed off in the global form, with `runUWith`, `OracleCorrect`, `OracleDecisive`,
  `trueOracle`; route: refactor the driver, today's run recovered by `rfl`.
- `cancelPrimStage_ne_reject`: replaced by its primed form (revision below).
- Also required before the Phase 3 exit: (a) the local corollary for single-question runs (§8.4
  form, with the cited RDE and bound); (b) an agreement lemma: `runUWith expLogDerivX` and
  `runUWith trueOracle` agree up to the first consultation `expLogDerivX` leaves undecided, and
  the cited questions are exactly those.
- Settle the cited question on the `ℚ(x)(eˣ)(e^{x²})(e^{b₀})` example and record the true answer.

**The refactor** (`Risch/Exp/Driver.lean`). `rdeExp` takes the oracle at the level below as an
argument; `rdeDWith orc`, `rdeXWith`, `derivXWith`, `stepExpUWith`, `runUcoreWith`, `runUWith`
take the family. `rdeD`, `rdeX`, `derivX`, `stepExpU`, `runUcore`, `runU` are the instances at
`expFam := fun T => expLogDerivX T`. `runUWith_expLogDerivX` and `rdeXWith_expLogDerivX` are
`rfl`, and so are the body equations P2/P3 (`rdeXWith_exp`, `runUcoreWith_exp`). The
definitions `ElemOracleFam` (Driver), `OracleCorrect`, `OracleDecisive`, `trueOracle`
(`Risch/Exp/Spec/DriverDefs.lean`) are Appendix K's, verbatim.
- The exp-level and run specs are now proved for any oracle with `OracleCorrect` (the local
  form `OracleCorrectAt T' elem` in `ExpLevelSpec`): `rdeDWith_spec`, `rdeXWith_no`/
  `_undecided`/`_ne_err`/`_sol`, `runUWith_total`/`_no`/`_undecided`/`_int_check`/`_logTower`.
  The signed-off `rdeX_*`, `runU_*` are their instances (`expFam_oracleCorrect`, from
  `expLogDerivX_correct`). No signed-off statement changed.

**Proved** (`Risch/Run/UnknownIff.lean`, `Risch/Run/CitedUndecided.lean`; axioms only `propext`,
`Classical.choice`, `Quot.sound`, `#print axioms` on each):
- `trueOracle_correct`, `trueOracle_decisive`;
- `runUWith_decided` (a decisive oracle leaves nothing undecided: structural, any tower; the
  `*_NU` lemmas mirror P11a's `*_NE`);
- **`risch_unknown_iff`** (Appendix K's statement, verbatim), via `runUWith_trueOracle_int_iff`
  (the same iff for every `f`, without the `unknown` hypothesis);
- **`risch_cited_undecided`** (Appendix K's statement, verbatim), via `runUWith_cited` for any
  oracle (`CitedBy orc q`: `orc` answered `undecided` at `q`'s level and data);
- `trueOracle_agree_of_decided` (new, **not signed off**, proposed for (b) below): where `risch`'s
  run answers `int` (resp. `no`), the true-oracle run answers `int` (resp. `no`).

**Revision of a signed-off statement (lead's decision).** `cancelPrimStage_ne_reject` (draft v4)
had `hrde : ∀ β γ s, rde γ = some s → s′ + β * s = γ`, which no caller can supply (it is true but
vacuous in use). It now has `hrde : ∀ γ s, rde γ = some s → s′ + b * s = γ` (the former
`cancelPrimStage_ne_reject'`, moved to `Risch/Exp/Spec/LogLevelDriverSpec.lean`; the ∀β form
is removed). Its one caller is unchanged.

**Degenerate-oracle tests** (checklist item 2; the stand-in of draft v1 item 6 is closed).
`Test/UnknownIff.lean` (~100 s), inputs `∫ x·eˣ`, `∫ eˣ/x`, `∫ eˣ·e^{x²}`, `∫ (2x+1)·eˣ·e^{x²}`,
`∫ e^{2x}`, `∫ 1/x`:

| oracle | answers | reading |
|---|---|---|
| `expFam` (`risch`'s) | int, no, no, int, int, int | reference |
| `undecFam` (always `undecided`: the empty answer) | int, no, **undecided 3**, int, int, int | more questions cited where `expLogDerivX` decides; the `int` on input 4 shows a dropped consultation (below) |
| `noFam` (always `no`; decisive, not correct in general) | int, no, no, int, int, int | never `undecided` (`runUWith_decided`) |
| `completeNo` (`expLogDerivX`, `undecided` read as `no`) | int, no, no, int, int, int | decisive; `completeNo_decisive` proved in the test |
| `zeroWit` (`yes 0 0`: zero witness) | int, no, **internalError**, **internalError**, int, int | rejected by `yesOkX`, never a wrong definite answer |
| `wrongYes` (`yes 1 1`: false witness) | as `zeroWit` | same |

No input was found where `noFam`'s wrong `no` changes a definite answer. I also probed
special-denominator consultations on `ℚ(x)(eˣ)(e^{x²})`, and none needed a `yes` there. So
`OracleCorrect`'s necessity is argued, not tested. On `∫ e^{b₀}` below, `noFam` and
`completeNo` answer `no` (probe, ~4 min each, not in the suite).

**The real `unknown`: `∫ e^{b₀}`** (`Test/UnknownIffExample.lean`, timed, ~4 min). The tower is
`ℚ(x)(eˣ)(e^{x²})(e^{b₀})`, with `b₀ = x/2 − eˣ/((1 − 2x)·e^{x²})` and `ψ = e^{b₀}`.
- **The actual run** (`#guard`): `risch T4 ψ` answers `unknown`, citing exactly one question:
  `j = 1` (`ℚ(x)(eˣ)`, the step `e^{x²}`), degree-bound site, bound 0, `α = −1/2`. The question
  is whether `−1/2 = m·D(x²) + Dz/z`. This is p.253's "failed" exit (`η = 2x ∈ ℚ(x)`).
- **The question settled, machine-checked: no** (`cited_unsolvable`). By `polyLogDeriv_exp`,
  `Dz/z = q + Dc/c` with `c ∈ ℚ(x)`. The polynomial part at `ℚ(x)` (`polyLogDeriv_prim`,
  `base_step`) then gives `−1/2 − q = 0` with `q ∈ ℤ`, which is impossible.
- **The tower is regular** (`isRegular_T1/T3/T4`; agent, verified). `D b₀ =
  1/2 − (θ/φ)(1 + 2/(1−2x)²)` has a simple pole at `φ = 0`, while `n·D b₀ = Dv/v` has none there
  (`φ` is special: `val_logDeriv_le`, `special_of_assoc_X`).
- **True answer: `∫ e^{b₀}` is not elementary** (new constants allowed, any realization):
  `int_not_elementary`, via `risch_unknown_sound`. It is conditional on the run's answer, which
  only the `#guard` checks: the kernel cannot evaluate the run.
- **Consistent with P11-iff:** `trueOracle_run_not_int` (via `risch_unknown_iff`): the
  true-oracle run does not answer `int`. With (a) (below), it also matches the local form: the
  question has no `m`, so the right-hand side is false.

**(a) and (b): what they need (for sign-off).** Neither can be stated faithfully with the signed-off
definitions alone.

*(a) The local corollary (§8.4 form).*
- **The data.** The cited RDE is the SPDE-reduced polynomial problem `(a', b, c)` (*wording corrected in "P11a review": the problem after the special denominator, before SPDE*) at the degree
  bound, over `Lvl q.j`, with `n₀ = q.bound`. It is not in `PLDQ`, and rule 9c says it must be
  computed by the run.
- **Proposal A1** (an S17-type change): `PLDQ` gains `inst : Option (Poly (Lvl j) × Poly (Lvl j) ×
  Poly (Lvl j))`, set by `askAt` at the degree-bound site to `(a', bP, cP)`, and `none` at the
  other two sites. `Holds` is unchanged.
- **Proposal A2** (no type change): a run-computed `openInstance T f : Option (OpenInst T)`, as
  P11.11 item 7 sketched. It needs a second copy of the driver's path plus an agreement proof, so
  it is worse than A1.
- **Scope, exact only here:** `risch T f = unknown [q]`, `q.site = .degreeBound`, and `q.j + 2 = n`.
  The last condition means the question comes from a Laurent-coefficient RDE of the top exp step,
  not from a recursive call inside one: those have `q.j + 2 < n`. Then:

  > `∫ f` elementary ↔ `∃ m z, z ≠ 0 ∧ q.α = m·Db + Dz/z ∧` the cited polynomial RDE has a
  > solution of degree `≤ max(q.bound, m)`.

  At the other sites the right-hand side is different: a yes at p.190 changes the special
  denominator, and so every later stage. For a nested question it is only an implication, since
  inside the cancellation loop a solvable inner RDE can be followed by a later `no`. The
  `∫ e^{b₀}` example is in scope.
- **Estimate:** roughly 400–700 lines: the converse chain of `rdeExp_core`, and `bound_exec`
  under the yes answer.

*(b) Agreement up to the first undecided consultation.*
- **What the run actually does.** The literal "the cited questions are exactly those" is false.
  The run **drops** consultations it left undecided when a checked solution is found
  (`finishWith`'s `.sol`) or a definite `no` wins (`stepExpU`'s `anyNo`). This is
  machine-checked: on `∫ (2x+1)·eˣ·e^{x²}`, `wrongYes` changes the answer (so the run consults),
  but `undecFam` still answers `int` with nothing cited.
- **What holds without new definitions** (proved):
  - `risch_cited_undecided`: every cited question was left undecided;
  - `trueOracle_agree_of_decided`: where `risch`'s run decides, the true-oracle run gives the same
    kind. Values can differ: a `yes` witness of the true oracle may differ from `expLogDerivX`'s,
    and SPDE may then return another solution of the same RDE.
- **What the literal statement needs:** a consultation trace. Proposal B2: `runUWithLog orc T f :
  RunResU T × List Consult`, the same body in a writer monad, with `runUWithLog_fst :
  (runUWithLog orc T f).1 = runUWith orc T f`. Then:
  - (i) for every oracle that agrees with `expLogDerivX` on the consultations before the first
    undecided entry of `expFam`'s log, the two logs agree up to and including that entry;
  - (ii) when the result is `undecided qs`, `qs` is exactly the log's undecided entries minus
    those dropped by a checked `sol` or a definite `no` (a definable "live" filter on the log).
  - B2 rewrites the driver's bodies (signed-off route: the `rfl` equations would hold for
    `runUWithLog`'s first projection by a proof, not by `rfl`). Estimate: 600–1,000 lines.
- **Recommendation for (b):** the two proved statements, plus a sentence in the exit notes that
  dropped consultations are by design. Choose B2 if the trace statement itself is wanted.

**Commands and results**: in the final report (full suite before merge).

## P11b design v1 (2026-11-05): for sign-off

**Scope.** P11b covers towers with a log step above an exp step: the complement of
`IsLogBelowExp`, e.g. `ℚ(x)(eˣ)(log x)`. Today these answer `unknown .notYetImplemented` (U2).
After P11b, `notYetImplemented` is gone on regular towers. This is Q2's condition, which U2 moved
to P11b.

**What a log step over an exp level needs** (Bronstein SI-I; pages from the PDF's text layer,
checked against the index):

| step | stage | source | status |
|---|---|---|---|
| 1 | Hermite, residue criterion, log part at the log level `k(t)`, `Dt = Du/u` | Thm 5.3.1, 5.6.1 | **reused** (P10's stages are generic in `k`) |
| 2 | IntegratePrimitivePolynomial: each coefficient by limited integration over `k` | p.158 | reused, but its oracle changes (row 3) |
| 3 | **LimitedIntegrate over an exp level** `k = k'(θ)` | §7.2, pp.245–250 (Thm 7.2.1, Cor. 7.2.1, LimitedIntegrateReduce p.248) | **new** |
| 4 | the parametric RDE at the exp level: ParamRdeNormalDenominator p.219, **ParamRdeSpecialDenomExp p.221** (question: `−b(0)/a(0) = s·Dθ/θ + Dz/z`), LinearConstraints p.223, **ParamRdeBoundDegreeExp p.229** (question: `−lc b/lc a = s·Dθ/θ + Dz/z`), ParSPDE p.231, NoCancel1/2 pp.234, 238, the Liouvillian cancellation (7.23) p.241 | §7.1 | **new** |
| 5 | (7.23) is a parametric RDE `Dy + (b + nη)y = Σ cᵢ gᵢₙ` **one level down, with `f ≠ 0`** | p.241 | **new at every level kind**: base (bound p.228), log (bound p.228 and (7.22); the bound's own oracles are limited integration and P9b one level down), exp (recursive) |
| 6 | the log level's RDEs (`rdeLog`) when an exp step lies above: `boundPrim`'s oracles `intLimOf` (row 3) and P9b `logDerivX` **at an exp level** | p.198 | **new**: P9b at an exp level reduces (by `stripG`) to the element form one level down, so it is 3-valued |

**Findings that shape the design:**
- Both questions of the parametric exp case (rows 4, p.221 and p.229) have **the element form of
  P11a** (`α = s·Dθ/θ + Dz/z`). `PLDQ` and `Holds` need no change. Only the sites are new: the
  parametric special denominator and the parametric bound.
- The parametric Liouvillian cancellation (7.23) asks **no** question. It recurses into a
  parametric RDE one level down, unlike p.213's non-parametric CancelExp.
- P9's pipeline (`Risch/Run/Pipeline.lean`) solves only `b = 0`, on primitive levels. Row 5 needs
  the general parametric RDE (`b ≠ 0`) on all three kinds of level.

**Decisions for the lead.**
1. **Scope: one task for every regular tower** (recommended), removing `notYetImplemented`.
   Alternative: first one log level above exp levels, then the rest.
2. **The parametric driver:** a new `paramRdeX`, the parametric twin of `rdeX` (any `f`; base,
   log and exp levels; constraints in P9's S28–S30 forms, witnesses checked as in P9).
   Recommended: keep P9's pipeline and `runX` unchanged on log towers, so P10's signed-off
   statements stand, and use `paramRdeX` where an exp level lies below.
3. **`unknown` inside parametric problems:** `ParamRdeAns` gains a 3-valued wrapper (an answer,
   or `undecided qs` citing `PLDQ`s), and so do limited integration and IPP. The meaning of
   "undecided" is: if every cited question fails, the answer's "no" and spanning parts hold
   (as `Ans3.Spec`). The run concatenates the lists as `stepExpU` does. Recommended. The
   alternative, an undecided parametric question → `internalError`, would break totality.
4. **Headlines** (statement changes; sign-off):
   - `risch_unknown_sound`, `risch_unknown_iff` (global), `risch_cited_undecided` and
     `trueOracle_agree_of_decided` drop `hT : T.IsLogBelowExp`;
   - a new totality headline: on a regular tower `risch` never answers `notYetImplemented` or
     `internalError`;
   - `risch_sound` and the log-tower headlines are unchanged;
   - the local corollary keeps P11a's scope (exactness was argued only for the top coefficient
     RDE of an exp step).
5. **P9b at an exp level** (row 6): decided by the element form one level down, so 3-valued;
   its question is a `PLDQ` at that exp step (new site `.logDeriv`). Recommended.

**Estimate:** 5,000–9,000 lines. Rows 4–5 are most of it (P9 was ~4,000 lines for `b = 0` on
primitive levels alone).

**Next, after sign-off:** the statement draft (Appendix L) with the pre-sign-off checklist,
before any implementation (as P11a).

### P11b draft v1: the statement draft (Appendix L, `~/scratch/p11b/Draft.lean`)

The draft follows the recommended options 1–5 (above). New definitions:
- `ParamAns3`: P9's `ParamRdeAns`, a **conditional answer** `cond a qs` (computed with every cited
  question read as "no"), and `fail`;
- `ParamSpec`;
- `paramRdeXWith`, `stepLogUWith`, `runUWith'`, `risch'`;
- three new `Site` constructors (`pSpecialDenom`, `pDegreeBound`, `logDeriv`).

The statements:
- the stages: `paramRdeXWith_spec`, `paramRdeXWith_cited`, `paramRdeXWith_logTower`;
- the run: `runUWith'_of_logBelowExp` (no regression on P11a towers), `runUWith'_total`, `_no`,
  `_undecided`, `_int_check`, `_decided`, `_cited`;
- the headlines: `risch'_sound` (unchanged statement), **`risch'_ne_internal`** (new totality),
  `risch'_unknown_sound`, `risch'_unknown_iff`, `risch'_cited_undecided` (each without `hT`).

Bodies are `sorry`. The draft elaborates and its `#guard`s pass:
`lake env lean ~/scratch/p11b/Draft.lean` gives no errors and only `sorry` warnings.

**Pre-sign-off checklist (v1).**

*1. Rule 9c table.*

| stage / statement | input | kind |
|---|---|---|
| `paramRdeXWith orc T f g` | `T`, `f`, `g` | problem data from the caller: the run (IPP's coefficients, (7.23)'s right sides, the limited-integration pair `![f, −w]`) |
| | `orc` | the oracle family (correctness is a hypothesis) |
| `ParamAns3.ans a`, `.cond a qs` | `a` (`r, f, s, A, W`) | **witnesses**, checked (`ParamRdeAns.Check`) as in P9 |
| | `qs` | computed: each question is built by `askAt` at the two parametric sites from stage-computed `α` (`−b(0)/a(0)` at p.221, `−lc b/lc a` at p.229), or at `.logDeriv` (P9b at an exp level); `paramRdeXWith_cited` |
| `stepLogUWith orc T' u hu f` | `T'`, `u`, `f` | problem data |
| headlines | `q ∈ qs` | from `h : risch' T f = …` only |

No problem data is supplied by a witness.

*2. Degenerate settings.*

| setting | outcome | check |
|---|---|---|
| characteristic `p`, the zero derivation | excluded by the types | — |
| `M = 0` (no right sides), `g = 0` | the answer is the basis of `Dy + f·y = 0` (constants, or nothing) | today's P9 interface on a log tower: `#guard`s in the draft (`paramAns TL ![]`, `![0]`) |
| `f = 0` (limited integration) | P9's `b = 0` path on log levels; at an exp level the Laurent coefficient `i ≠ 0` gives (7.23) with `f = i·η ≠ 0` | stand-in (no body yet) |
| `cond a []` (a conditional answer citing nothing) | excluded: `ParamSpec` requires `qs ≠ []` | the statement |
| `fail` | excluded on regular towers: `ParamSpec _ _ _ .fail = False`, so `paramRdeXWith_spec` is also totality | the statement |
| a witness `a` that passes `Check` but does not span | only allowed under `cond`, and only while some cited question holds | `ParamSpec` |
| irregular towers | excluded by `hreg` (the irregular-tower caveat stays as in P11a: `Test/IrregularTower.lean`) | — |
| log towers | nothing is cited (`paramRdeXWith_logTower`); `runUWith'` is `runX` there | statement; `runUWith'_of_logBelowExp` |
| P11a towers | no change (`runUWith'_of_logBelowExp`) | statement; P11a's tests unchanged |
| the exp level, today | `paramAns Texp ![θ] = none` (P9 has no exp branch): the gap this task closes | draft `#guard` |

*3. Honest controls* (in the draft, machine-checked today where possible):
- `∫ (eˣ·log x + eˣ/x) = eˣ·log x` (the antiderivative is checked: `Tel.D (θ·L) = θ·L + θ/X`);
- `∫ eˣ·log x` (not elementary: Ei);
- `∫ log x` (elementary).
- Today all three answer `notYetImplemented` (`#guard`). After P11b they are the path tests, with
  expected answers integral, notElementary, integral.
- P11a's class is unaffected (`∫ x·eˣ` integral, `∫ eˣ/x` notElementary, `#guard`).

*4. No unstated signatures:* every new definition has a stated lemma above. `stepLogUWith`'s
internals (Hermite, residue, log part) are P10's stated stages. The P9b-at-exp-level oracle is a
stage of `paramRdeXWith`'s spec (row 6 of the trace); its own statement is owed in v2 (see 7,
last row).

*5. Path coverage* on the target class (the trace above), for `∫ eˣ·log x + eˣ/x` on
`ℚ(x)(eˣ)(L)`:
1. the log level: Hermite (nothing), residue (nothing), polynomial part `θ·L + θ/x`;
2. IPP: the leading coefficient `θ` gives limited integration over `ℚ(x)(eˣ)` with `w = 1/x`, i.e.
   `paramRdeXWith` at the exp level with `f = 0`, `g = ![θ, −1/x]`;
3. there: the normal denominator, the special denominator at `θ` (p.221; `f = 0` has `ν_θ(b) = 0`
   and asks `−b(0)/a(0) = 0`, decided `yes 0`), LinearConstraints, the bound (p.229; `da ≠ db`),
   ParSPDE, then cancellation (b = 0): (7.23) at `n = 1` gives the parametric RDE `Dy + y = c₁·1`
   over `ℚ(x)` (**`f = 1 ≠ 0` at the base**), and at `n = 0` the parametric integration
   `Dy = −c₂/x` over `ℚ(x)` (P9's base case);
4. back at the log level, the next coefficient, the same, then `a₀`'s limited integration.

Every branch lands in a stated stage of this task. **The path test is a stand-in until the bodies
exist** (item 6).

*6. Stand-ins:* the three path tests (item 3) and the degenerate rows marked stand-in. They are to
be re-run with the computed outputs before the stages' completeness is signed off.

*7. Failure-site table.*

| failure site | excluded by |
|---|---|
| a parametric answer that does not span is used as if exact | `paramRdeXWith_spec`, `ParamRdeAns.sound` |
| a conditional answer cites nothing (vacuous `cond`) | `paramRdeXWith_spec` |
| a cited parametric question was decided by the oracle (CE2-style fake) | `paramRdeXWith_cited`, `runUWith'_cited` |
| the run regresses on P11a towers | `runUWith'_of_logBelowExp` |
| `notYetImplemented` or `internalError` on a regular tower | `runUWith'_total`, `risch'_ne_internal` |
| a wrong `no` on the new class | `runUWith'_no`, `paramRdeXWith_spec` |
| a wrong `int` | `runUWith'_int_check` |
| an `unknown` whose questions all fail although `∫ f` is elementary | `runUWith'_undecided`, `risch'_unknown_sound` |
| the true-oracle run fails to decide | `runUWith'_decided`, `risch'_unknown_iff` |
| P9b at an exp level answers a wrong `no` | `paramRdeXWith_spec` (the oracle is a stage of the driver; its own statement is owed in v2) |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11b draft v1" --draft ~/scratch/p11b/Draft.lean`:
`failure-site check passed (10 rows, draft /home/claude/scratch/p11b/Draft.lean)`.


### P11b draft v2 (2026-11-05): revised after the independent review

Review: `notes/reviews/2026-11-05-p11b-design.md` (3 High, 4 Medium, 5 Low, 3 Info). I reproduced
its machine checks: `Fake.lean` and `Eval.lean` give 0 errors, with the axioms as reported. Draft
v2: `~/scratch/p11b/Draft.lean`, Appendix L.2 (v1 kept as `Draft_v1.lean`). It elaborates, and
every `#guard` passes.

**H-3's evidence does not affect today's `risch`:** `runUWith` answers `notYetImplemented` before
`runUcoreWith` on every non-P11a tower (`Risch/Exp/Driver.lean`, `runUWith`). So the wrong `no` of
`logDerivX` at an exp level, the `err` of `rdeX Tel` and the `some 0` of `derivX Tel` are
unreachable from `risch`. They are kept as negative controls in the draft.

| id | resolution in v2 |
|---|---|
| H-1 | **New decision 6:** widen `OracleCorrect` to every regular tower (`OracleCorrectAll`; it implies the signed-off one, `OracleCorrectAll.toOracleCorrect`). The stated stage `expLogDerivX_correct_all` is new proof work: the `no` exits at a log top over an exp level. `trueOracle_correct_all`. The review's fake oracle is kept as a test (`fakeOrc_correct`, `#guard`) |
| H-2 | **New decision 8: bodies first** (P11.15). The body equations are stated: `paramRdeXWith_exp_eq`, `runUWith'_log_eq`, `runUWith'_exp_eq`, and `paramExp_questions` (every cited question is `askAt` at the stage with an undecided answer, or a lift). They become `rfl` once the bodies exist. **Signing off the statements waits for the bodies**, since with `sorry` bodies the review's fakes still satisfy the stage statements. Only the design decisions can be signed off now |
| H-3 | **New decision 7:** revise P9's off-path signatures (`boundPrim`'s `IntLimAns`/`LogDerivAns`, `cancelPrimStage`'s `rde : K → Option K`) to 3-valued answers. New stated stages: `logDeriv3With` (P9b, 3-valued, with `logDeriv3With_spec`), `limInt3With` (`LimInt3`), `rdeLog3` (no masking of `err`/`undecided`), `rdeDWith'` with `rdeDWith'_spec` on every regular tower and `rdeDWith'_of_logBelowExp` (no regression) |
| M-1 | The parametric spec moves to the model: `ParamSpecM` (as `paramAns_spec`), so no parametric base change is needed |
| M-2 | Limited integration over an exp level goes through LimitedIntegrateReduce (p.248; Thm 7.2.1, Cor. 7.2.1) and **asks no question at that level** (`limInt3With_exp_noQuestion`). Questions arise only inside (7.23)'s recursion and in `paramRdeXWith` proper |
| M-3 | Trace corrected (below). The planned path tests now reach each new site (below) |
| M-4 | Failure-site table v2 (below): a row for chosen questions (`paramExp_questions`, `paramRdeXWith_exp_eq`); P9b's row now names `logDeriv3With_spec`; `paramRdeXWith_spec`'s rows are split |
| L-1 | `trueOracle_agree'` added |
| L-2 | The new sites: `inst = none`; `bound` is the stage's "no" value (p.221: `min(0, n_c − min(0, n_b))`; p.229: `max(0, d_c − max(d_a, d_b))`; `.logDeriv`: `0`). The local corollary does not extend to the parametric sites (no `inst`) |
| L-3 | Trace: (7.23)'s `f = b + nη` can be `0` (then it is P9's parametric integration); NoCancel2 (p.238) is not reached at an exp level (`δ(t) = 1`, `D ≠ d/dt`; p.240) |
| L-4 | `Tel`'s regularity is owed as a machine-checked lemma, like `isRegular_TS`, before the path tests run (stand-in) |
| L-5 | Correctness is conditional on success (`ParamSpecM _ .fail = True`); totality is separate (`paramRdeXWith_ne_fail`) |
| I-1 | Noted. `logDeriv3With` at exp levels will also serve `cheapYes`/`logDerivO` inside the oracle (decision 5); expect frequent `unknown` until then |
| I-2 | Estimate revised (below) |
| I-3 | — |

**Trace corrections (M-3, L-3).** On `∫ eˣ·log x + eˣ/x`, step 3 of the path: limited integration
over `ℚ(x)(eˣ)` with `f = 0` reaches no question (`b = 0`, so `ν_θ(b) = ∞`; nothing is asked at
p.221). (7.23) at `n = 1` gives `Dy + y = c₁` over `ℚ(x)` (`f = 1`). At `n = 0` it gives `Dy = −c₂/x`
(`f = 0`: P9's parametric integration).

**Planned path tests** (after the bodies; each a `#guard` plus the stated lemma):
1. `∫ eˣ·log x + eˣ/x` (integral);
2. `∫ eˣ·log x` (not elementary);
3. a parametric RDE at an exp level with `b(0) ≠ 0`, reaching `pSpecialDenom`;
4. one with `deg a = deg b`, reaching `pDegreeBound`;
5. P9b at an exp level, reaching `logDeriv`;
6. a cited question surviving to `unknown` on the new class;
7. an exp step over `Tel` (`ℚ(x)(eˣ)(log x)(e^{x·log x})`).

**Decisions for the lead (v2):** 1–5 as in v1, plus:
- **6.** Widen `OracleCorrect` to all regular towers (`OracleCorrectAll`), with `expLogDerivX`'s
  correctness re-proved there. Recommended.
- **7.** Revise P9's signed-off off-path signatures (`boundPrim`, `cancelPrimStage`) to 3-valued
  answers. Recommended.
- **8.** Bodies before statement sign-off (as P11.15): sign off decisions 1–8 now, and the
  statements after the bodies of `paramExp`, `stepLogUWith` and `runUWith'` exist with the
  `rfl` body equations. Recommended.

**Estimate (I-2):** 5,000–9,000 lines (v1), plus H-1 800–1,500, H-3 1,500–3,000 and M-1 300–600,
giving **7,600–14,100 lines**.

**Checklist v2.**
- Items 1 (rule 9c), 2 (degenerate) and 3 (honest controls) are as in v1, with these changes:
  - the degenerate rows now include the H-1 and H-3 controls (`#guard`, machine-checked);
  - `fail` is no longer folded into correctness (L-5);
  - the rule 9c row for `qs` points to `paramExp_questions` and the body equations.
- Item 4: every stage reached on the new class now has a stated lemma (`logDeriv3With_spec`,
  `limInt3With_exp_noQuestion`, `rdeDWith'_spec`, `paramRdeXWith_spec`), and every body equation
  is stated. Their bodies are owed (decision 8).
- Item 5: the path is traced above; the path tests are stand-ins until the bodies exist.
- Item 6: the stand-ins are the path tests 1–7, the `M = 0`/`g = 0` rows for the new driver, and
  `Tel`'s regularity.

*Failure-site table v2.*

| failure site | excluded by |
|---|---|
| a cited question is chosen rather than computed by the run | `paramExp_questions`, `paramRdeXWith_exp_eq`, `runUWith'_log_eq`, `runUWith'_exp_eq` |
| a cited question was decided by the oracle | `paramRdeXWith_cited`, `runUWith'_cited` |
| the oracle's `no` is wrong off P11a prefixes | `expLogDerivX_correct_all`, `OracleCorrectAll.toOracleCorrect` |
| a parametric answer that does not span is used as exact | `paramRdeXWith_spec`, `ParamRdeAns.sound` |
| a conditional answer cites nothing | `paramRdeXWith_spec` |
| the parametric driver fails on a regular tower | `paramRdeXWith_ne_fail` |
| limited integration over an exp level cites a question there | `limInt3With_exp_noQuestion` |
| P9b at an exp level answers a wrong `no` | `logDeriv3With_spec` |
| the log-level RDE over an exp level masks `err`/`undecided` or answers wrongly | `rdeDWith'_spec` |
| the run regresses on P11a towers | `runUWith'_of_logBelowExp`, `rdeDWith'_of_logBelowExp` |
| `notYetImplemented` or `internalError` on a regular tower | `runUWith'_total`, `risch'_ne_internal` |
| a wrong `no` on the new class | `runUWith'_no` |
| a wrong `int` | `runUWith'_int_check` |
| an `unknown` whose questions all fail although `∫ f` is elementary | `runUWith'_undecided`, `risch'_unknown_sound` |
| the true-oracle run fails to decide | `runUWith'_decided`, `risch'_unknown_iff`, `trueOracle_correct_all` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11b draft v2" --draft ~/scratch/p11b/Draft.lean`:
`failure-site check passed (15 rows, draft /home/claude/scratch/p11b/Draft.lean)`. The check only
confirms that the names exist; by H-2 the provenance rows hold only once the bodies exist
(decision 8).

**P11b stops here, for the lead's sign-off** (decisions 1–8; statements after the bodies).

**Lead's decisions (2026-11-05).**
- **Signed off:** decisions 1–5 as recommended (v1) and decisions 6–8 (v2).
- **Order of work:** implement the bodies, then bring the statements for sign-off once provenance
  holds by definition (the body equations by `rfl`, decision 8).
- **Internal checkpoint (the lead's addition).** First get one log level above an exp level
  working end to end, then generalize. The checkpoint is a path test through `paramRdeX` on a
  tower such as `ℚ(x)(eˣ)(log(eˣ+1))`; report briefly when it passes.

## P11b status 1 (2026-11-05): executable bodies, the checkpoint passes

Branch `p11b`, file `Risch/P11b/Exec.lean`. These are executable bodies only. Every parametric
answer is checked at run time (`ansCheckX`, the sound direction of `ParamRdeAns.sound`). The
spanning direction and the stage statements are owed, per decision 8.

**The lead's checkpoint passes** (`Test/P11bCheckpoint.lean`, about 145 s, 4.5 GB peak; timed):
- Tower `ℚ(x)(eˣ)(t = log(eˣ+1))`; run `stepLogExpX` (P10's stages, IPP with `limIntExpX`, then
  `runU` one level down).
- Six integrals are certified by `checkTowerIntegral`.
- Two non-elementary inputs (polylogarithms) answer `no`.
- Eight limited integrations at the exp level check.

**Bodies written:**

| body | source | notes |
|---|---|---|
| `baseParamX` | ParamRdeNormalDenominator p.219, ParamRdeBoundDegreeBase p.228 | parametric RDE on `ℚ(x)` for **any** `f`. Departure: no SPDE. With `y = Σ dₑxᵉ/h`, `e ≤ n`, the equation is one linear system over `ℚ`, the coefficient rows of `E·(Dy + fy − Σ cᵢgᵢ)`. Spanning rests only on `h` (Thm 7.1.1) and `n` (Lemma 6.3.1 / p.228) |
| `viaWeak`, `baseParamW` | Thm 6.1.1, Thm 7.1.1's hypothesis | `z = q·y`; the answer maps back as `(fⱼ/q, A, W/q)`. Test: `Dy + (2/x)y = 0` has `1/x²` only after weak normalization (positive test and negative control) |
| `liReduceExp` | LimitedIntegrateReduce p.248, Cor. 7.2.1 (ii) | `h_n`, `h_s = tᵏ`, `N = deg h_n + k + max(0, −μ)` (`δ(t) = 1`). No question (M-2) |
| `paramExpX0`, `paramExpX` | p.219, ParamRdeSpecialDenomExp p.221, ParamRdeBoundDegreeExp p.229 | the questions are `askAt T' b0 α .pSpecialDenom n` and `… .pDegreeBound n`, with the stage's `α` and "no" bound, asked only on `undecided`. `paramExpX` adds weak normalization (`weakNormWit`) |
| `expCore` | LinearConstraints p.223, ParSPDE p.231 (P9's `stepsWit`), NoCancel1 p.234 (`noCancel1Exp`), cancellation (7.23) p.241 (`expRounds`, `nextExp`) | at an exp level `(7.23)` decouples: `D(qⱼtʲ) + b₀qⱼtʲ = (Dqⱼ + (b₀ + jη₀)qⱼ)tʲ`, one parametric RDE per `j` one level down (`below`), with no coupling to `tʲ⁻¹` |
| `limIntExpX`, `stepLogExpX` | Cor. 7.2.1; Thm 5.8.1 (IPP) | a cited question in limited integration gives `fail` for now (decision 7's 3-valued IPP is owed) |
| `Site` | L-2 | gains `pSpecialDenom`, `pDegreeBound`, `logDeriv` |

`Test/P11bParamExp.lean` (about 15 s) runs `paramExpX` on eleven equations over `ℚ(x)(eˣ)`: the
special-denominator question (`Dy + y = 1/θ`, `y = x/θ`), the degree-bound question
(`Dy − y = θ`, `y = xθ`), NoCancel1 (`Dy + θy = θ`), the rounds, and two no-solution cases. Every
solution found checks.

**Owed, in order:**
1. The parametric RDE with general `f` at log levels (row 5: an exp level above a log level, as in
   `ℚ(x)(log x)(eˣ)(…)`). This is the primitive bound p.227 with its oracles, and the primitive
   cancellation rounds with `b ≠ 0`.
2. The 3-valued IPP and limited integration (decision 7, `LimInt3`), P9b at an exp level
   (`logDeriv3With`, site `.logDeriv`, decision 5), `rdeLog3` and `rdeDWith'` (H-3).
3. `paramRdeXWith` over every level kind, and `runUWith'` / `risch'` with the body equations by
   `rfl` (H-2).
4. The stage statements and their proofs, then the headlines for sign-off.

## P11b status 2 (2026-11-05): drivers on every tower, the mixed-tower run, profile

Still executable bodies only; proofs are owed (decision 8).

**Added** (`Risch/P11b/Exec.lean`):
- **The core** `coreG` is generic in the level kind:
  - exp rounds (7.23), decoupled;
  - primitive rounds (7.22) with `b ≠ 0`, using P9's `LStateX.next`;
  - NoCancel1 (p.234) for either derivation.
- **`paramPrimX`**: the parametric RDE at a log level for any `f`. Its bound (p.227) uses
  LimitedIntegrate and P9b one level down, both 3-valued.
- **`logDeriv3`**: P9b at every level (decision 5). At an exp level the remainder is the element
  form one level down, citing `.logDeriv` when undecided.
- **`drvs`**: the per-level drivers. LimitedIntegrate is P10's on log towers (decision 2) and
  LimitedIntegrateReduce at exp levels (M-2).
- **`ippLoop3`**: the 3-valued IPP (decision 7).
- **`stepLogW`**: a log step over a non-log level.
- **`rdeFromParam`, `stepExpR`**: the exp step's coefficient RDEs from the parametric driver (H-3).
- **`runUW`**: the run on every tower.
  - On log towers it is `runX`; on P11a towers it is `runUcoreWith`, so there is no regression by
    construction.
  - **It never answers `notYetImplemented`** (there is no such branch).

**Tests:**
- `Test/P11bParamPrim.lean` (about 15 s): nine log-level equations.
- `Test/P11bMixed.lean` (about 375 s, timed 900 s): on `ℚ(x)(eˣ)(log x)`, four integrals certified
  and `∫ eˣ log x` `no` (Ei).
  - The exp step `xˣ` over it: `∫ xˣ` `no`.
  - P9b at an exp level, six cases. One expectation was mine and wrong:
    `1/(eˣ+1) = D(eˣ/(eˣ+1))/(eˣ/(eˣ+1))` is a log-derivative. That was fixed before the first
    commit, so rule 14 does not apply.
  - These were the draft's planned path tests 1, 2, 5 and 7.

**The mixed-tower run and its profile** (lead, 2026-11-05):
- The first full run (`Tel` cases and two exp steps over `Tel`) took about 15 minutes and was
  correct. The cases on `Tel` take 14–25 s each; the exp steps over `Tel` are the slow part.
- `perf` attributes the time mostly to the IR interpreter (`eval_body`, `call`, the symbol-cache
  lookups). There are no big-integer routines among the top samples, so this is not coefficient
  swell.
- A native build is about 6× faster, but still slow: the parametric RDE at `Tel`'s log level in
  `Lvl 2`. This is the reference algorithm's known cost (risk D3), recorded as P14 M1–M6
  (`notes/p14-slow-inputs.md`).
- The interpreted path test keeps the smallest exp step over `Tel`, M2 (`∫ xˣ`).

**Opt-in compiled runner** (`lake exe slowtests`, not in CI), run once natively:

| check | input | expected | result | native time |
|---|---|---|---|---|
| `mixed-ex2-int` | `ℚ(x)(eˣ)(log x)(ψ = e^{x²})`, `∫ 2x·ψ` | `int` (cert checked) | PASS | 311 s |
| `mixed-ex2-erf` | same, `∫ ψ` | `no` (erf) | PASS | 281 s |
| (the four P10c checks) | | | PASS | 0.5–1.1 s each |

The negative control, `slowtests --wrong --only mixed-ex2-erf`, reports FAIL and exits 1. Both
cases take over 1200 s interpreted.

**Still owed:**
- the body equations by `rfl` (`runUW` against the draft's `runUWith'` shape) and `risch'`;
- every stage statement and proof (spanning of each new stage, `paramExp_questions`, the oracle on
  all towers `expLogDerivX_correct_all`);
- the headlines for sign-off;
- the planned path tests 3, 4 and 6 through `runUW`. They are reached directly so far
  (`Test/P11bParamExp.lean` hits the p.221 and p.229 questions); a cited question surviving to
  `unknown` on the new class is not yet tested.

## P11b status 3 (2026-11-05): proofs started, statements v3 drafted

**Proved** (`Risch/P11b/Spec/`, no `sorry`):
- `check_divQ`, `spans_divQ`: weak normalization preserves an answer.
- `expRound`: the exp round (7.23) is exact.
- `primRound`: the primitive round (7.22) is exact for any `b ∈ k`; P9's `liouRound` is the case
  `b = 0`.
- `nc1Step_inv`, `nc1Loop_inv`, `nc1_exact`: ParamPolyRischDENoCancel1 (p.234) is exact for any
  degree-non-raising derivation.

These are model-level statements in any differential field. The agreement of the executable
bodies with them is still owed.

**Statements v3** (Appendix L.3) are draft v2's statements with the bodies' names. Every one
elaborates. They are not yet for sign-off: the pre-sign-off checklist still has to run.

**Path test 6** (a cited question surviving to `unknown` on the new class) is
`slowtests mixed-weak-unknown`. The weak oracle leaves `α = −2x` at the base exp step undecided.
No question arises on a log-over-exp top (LimitedIntegrate at the exp level asks none, M-2), so
the cheapest input is P14's M6, and the test is native only.

**`mixed-eex-int`** (P14 M3): PASS natively in 203 s.

**Path test 6 result:** `mixed-weak-unknown` PASS natively in 278 s.
- The run answers `undecided`. Every cited question is the left-open one: `j = 0`, `b = x`,
  `α = −2x`.
- The sites `.logDeriv` (P9b at the exp level, from the log level's bound p.227) and
  `.pSpecialDenom` (p.221, from the primitive rounds one level down) are both reached.
- Control: the same input with `expFam` answers `no` (`mixed-ex2-erf`).

## P11b statements v3 checklist (2026-11-05)

Pre-sign-off checklist on Appendix L.3, with the stage statements added (item 4). The draft is
`~/scratch/p11b/stmts/Statements.lean`; it elaborates with `sorry` proofs only.

**1. Rule 9c table.**

| stage | problem data, computed by the run from `f` (body equations, `rfl`) | witnesses, and how each is checked |
|---|---|---|
| `baseParamW` | `f`, `g` from the caller (the rounds' coefficients) | weak normalizer `q` (unchecked; `spans_divQ` holds for any `q ≠ 0`); `h`, bound `n` (unchecked, owed in the S1 proof: Thm 7.1.1, p.228); coefficient rows and `W` (checked: `ansCheckX`) |
| `paramExpX0` | `f`, `g`; `α` at p.221 and p.229, computed from `(a, b)` | oracle `yes s z` (checked: `yesOkX`); oracle `no` (trusted: `OracleCorrectAll`); split, `h`, `N` (unchecked, owed in S1); LinearConstraints quotients (checked: `linConsCheckX`); step list (checked: `stepsOkX`); final answer (checked: `ansCheckX`) |
| `liReduceExp` | `g` | `h_n`, `h_s`, `N` (unchecked, owed in `paramExpLI_spec`: Thm 7.2.1) |
| `paramPrimX0` | `f`, `g`; `α`s at p.227 | LimitedIntegrate and P9b answers one level down (a `sol` / `yes` is checked; a "no" relies on `hli` / `logDeriv3_spec`); the rest as `paramExpX0` |
| `coreG` | `CoreIn` from a front end | as above; the rounds' answers are checked by `ansCheckX` at the level below |
| `logDeriv3` | `α` | `stripG`'s `z₁` (a `yes` is checked); oracle answers as above |
| `stepLogW`, `stepExpR`, `rdeFromParam`, `liFromParam` | `f`; the coefficients from P10's / P11a's stages | IPP's `(b, c)` (checked: `ippCheckX`); RDE solutions (checked through the parametric answer) |

No problem data is supplied by a caller or chosen. Every cited question is built by `askAt` from the
stage's own `α` and bound (`paramExpX_questions`, `logDeriv3`'s body, the body equations). The
**unchecked producers** (`h`, the bounds, the weak normalizer, the splittings) are why S1's spanning
and S2's totality need proofs about the producers, not just about checked witnesses. This is the
review's focus (S2).

**2. Degenerate settings.** `Test/P11bDegenerate.lean`, machine-checked:
- `M = 0`; zero right sides; `f = 0`; constant `f`; a special pole in `f`; repeated normal factors;
  `α = 0`; LimitedIntegrate with `f = 0`; the RDE with `g = 0`;
- `coreG` with `a = 0` or `H = 0` (outside the call-site shape) fails;
- forged oracle witnesses (`yes 0 0`, `yes 5 1`) at p.221 are rejected.

**This item found a defect:** `Dy + y/θ = …` failed. ParSPDE can run out of bound with
`deg a > 0` (p.231's `n < 0` exit), which P9's `f = 0` pipeline never meets. Fixed by
`stepsWitB` and `zeroStateX`; every P11b test passes again.

Not applicable: characteristic `p` and the zero derivation of the top field (towers are over
`ℚ(x)`, `Dx = 1`; the base's zero derivation on `ℚ` is the base case).

**3. Honest-input controls.** Every "no" or reject exit has a solvable control that is not
rejected:
- `Test/P11bParamExp.lean`, nine solvable equations;
- `Test/P11bParamPrim.lean`, seven;
- `Test/P11bCheckpoint.lean`, six integrals and eight limited integrations;
- `Test/P11bMixed.lean`, four integrals;
- `slowtests`: `mixed-ex2-int`, `mixed-eex-int`;
- for `yesOkX`, the honest oracle at the same question (`Test/P11bDegenerate.lean`).

**4. No unstated signatures.** Stage statements added: `belowBase_spec`, `paramExpX_spec`,
`paramExpLI_spec`, `paramPrimX_spec`, `liFromParam_spec`, `rdeFromParam_spec`, `stepLogW_spec`,
`stepExpR_spec`, with the contract `BelowSpec`. The model lemmas already proved are `spans_divQ`,
`check_divQ`, `expRound`, `primRound` and `nc1_exact`; their agreement with the executable bodies
is owed with the proofs.

**5. Path coverage.**
- The run on the new class is traced in "P11b status 1–2".
- Every new stage is reached end to end: on `Tel` and its exp step (`Test/P11bMixed.lean`), and
  natively (`slowtests mixed-*`).
- Path test 6 (a cited question surviving to `unknown`) is `mixed-weak-unknown`.

**6. Stand-ins.** The path tests' towers have **no machine-checked regularity**: `Tel`,
`ℚ(x)(eˣ)(log(eˣ+1))`, and the exp steps over `Tel`. L-4 owes this before completeness is signed
off. An `int` answer is certified by `checkTowerIntegral` whatever the regularity.

**7. Failure-site table.**

| failure site | excluded by |
|---|---|
| a cited question is chosen rather than computed by the run | `paramExpX_questions`, `drvs_param_cited`, `runUW_exp_eq`, `runUW_log_eq`, `drvs_exp_param` |
| a cited question was decided by the oracle | `drvs_param_cited`, `runUW_cited` |
| the oracle's `no` is wrong off P11a prefixes | `expFam_correct_all`, `OracleCorrectAll.toOracleCorrect` |
| a forged oracle `yes` is used | `paramExpX_spec`, `logDeriv3_spec` |
| a parametric answer that does not span is used as exact | `drvs_param_spec`, `belowBase_spec`, `paramExpX_spec`, `paramPrimX_spec` |
| weak normalization loses solutions | `paramExpX_spec`, `spans_divQ` |
| a round (7.22)/(7.23) loses or adds solutions | `paramExpX_spec`, `paramPrimX_spec`, `expRound`, `primRound` |
| NoCancel1 loses solutions | `paramExpX_spec`, `nc1_exact` |
| ParSPDE runs out of bound with `deg a > 0` | `paramExpX_spec`, `paramPrimX_spec` |
| LimitedIntegrateReduce's bound is too small | `paramExpLI_spec` |
| the parametric driver fails on a regular tower | `drvs_param_ne_none` |
| LimitedIntegrate at an exp level cites a question there | `drvs_li_exp_noQuestion` |
| LimitedIntegrate answers a wrong "no" | `drvs_li_spec`, `liFromParam_spec` |
| P9b at an exp level answers a wrong `no` | `logDeriv3_spec` |
| the RDE over a mixed level masks `undecided` or answers wrongly | `rdeFromParam_spec` |
| the run regresses on P11a towers | `runUW_of_logBelowExp`, `runUW_exp_of_logBelowExp` |
| `notYetImplemented` or `internalError` on a regular tower | `runUW_total`, `risch'_ne_internal` |
| a wrong `no` on the new class | `runUW_no`, `stepLogW_spec`, `stepExpR_spec` |
| a wrong `int` | `runUW_int_check` |
| an `unknown` whose questions all fail although `∫ f` is elementary | `runUW_undecided`, `risch'_unknown_sound` |
| the true-oracle run fails to decide | `runUW_decided`, `risch'_unknown_iff`, `trueOracle_correct_all` |

Output of `python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section
"P11b statements v3 checklist" --draft ~/scratch/p11b/stmts/Statements_v3.lean` (added after the
v3 review, L-3; the v3 draft is kept as `Statements_v3.lean`): 21 `ok` rows, then
`failure-site check passed (21 rows, draft /home/claude/scratch/p11b/stmts/Statements_v3.lean)`.

## P11b statements v4: the v3 review's resolutions, and the checklist re-run (2026-11-05)

The v3 review (`notes/reviews/2026-11-05-p11b-statements-v3.md`) found 0 High, 2 Medium, 3 Low and
3 Info items. Statements v4 (Appendix L.4, `~/scratch/p11b/stmts/Statements.lean`) is v3 plus:

- **S5a `paramExpX0_questions`** replaces S5 (M-2). Each question at the exp top is the p.221
  question with `α = ExpND.alphaSD` and bound `ExpND.n0`, or the p.229 question with
  `α = ExpBD.alphaDB` and bound `ExpBD.nD0`, where `F = expND f g` and `nS` is `sdStage`'s bound;
  or a lift.
- **S5b `viaWeak_questions`** and **S5c `paramExpX_eq`** (proved by `rfl`): weak normalization
  passes the questions through, with the computed `q`.
- **S8c `logDeriv3_exp_questions`**: P9b's question at an exp level cites `ldAlpha0 α`.
- **S6b `drvs_li_total`** and **S8b `logDeriv3_ne_none`** (M-1): LimitedIntegrate and P9b never
  fail on a regular tower.
- **`solveSel_const`** (L-1) and **`isExpLogDerivElt_emb_iff`** (L-2): proof obligations the
  review found unstated.

**New definitions for sign-off** (the statements depend on them; `Risch/P11b/Exec.lean`,
`3d40e9c`): `ExpND`, `expND`, `ExpND.nb`, `ExpND.n0`, `ExpND.alphaSD`, `sdStage`, `ExpBD`, `expBD`,
`ExpBD.alphaDB`, `bdStage`, `ldAlpha0`. `paramExpX0` is now built from them. Its behaviour is
unchanged: `Test/P11bParamExp`, `P11bDegenerate` and `P11bParamPrim` pass unchanged, and no
expected answer changed (rule 14).

**Provenance resting on the bodies (M-2 option (b), for explicit sign-off).** The top-level
questions are pinned by S5a and S8c. Which sub-problems a stage passes *down* is fixed only by
these definitions in `Exec.lean`:
- `coreG`'s rounds (`expRounds`, `primRounds`, the calls to `below`);
- `paramPrimX0`'s calls to `li` and `ld` (through `intLimFrom`, with the p.227 `α`s);
- `liFromParam` and `rdeFromParam`;
- `ippLoop3` and `stepLogW`;
- `stepExpR`'s coefficient RDEs.

Their questions come back as lifts. The lead is asked to sign off these bodies as the provenance
specification, as decision 8 anticipated.

Also proved (I-2): `logStage_ne_err_any` and `expLogStage_ne_err_any`, the pre-IPP totality
without `hT` (`fc8b99d`).

**Checklist, re-run on v4.**

1. **Rule 9c table.** As in v3, with two changes.
   - The `α`s of `paramExpX0` are now named computations (`ExpND.alphaSD`, `ExpBD.alphaDB`, from
     `f`, `g` and `sdStage`'s bound), and `logDeriv3`'s is `ldAlpha0`.
   - Review I-1 corrects the v3 text: **S2 does not rest on the unchecked producers.** The `W`
     solve succeeds as soon as every constant kernel vector of the rows gives a true solution,
     which holds for any `h ≠ 0`, `N`, `nS ≤ 0` and `q ≠ 0`. Only S1's spanning needs the
     producers to be right.
2. **Degenerate settings.** The new definitions add no new exit: `expND` returns `none` iff
   `h = 0`, as before. `Test/P11bDegenerate.lean` passes unchanged.
3. **Controls.** `Test/P11bProvenance.lean`:
   - honest questions at p.221, at p.229, at both, and P9b's `.logDeriv` question match the named
     computations under an all-undecided oracle;
   - negative controls: the review's fake (an extra question with a chosen `α⋆`) and a P9b
     question with a chosen `α₀` are rejected by the same check.
4. **No unstated signatures.** Every review-named obligation is now stated (list above).
5. **Path coverage.** Unchanged from v3.
6. **Stand-ins.**
   - **`Tel = ℚ(x)(eˣ)(log x)` is now proved regular:** `isRegularTower_Tel` in
     `Test/TelRegular.lean` (`1d99d5c`), using only `propext`, `Classical.choice` and
     `Quot.sound`. The negative control `not_isRegularTower_logExp` shows `ℚ(x)(eˣ)(log eˣ)` is
     not regular.
   - With this, the headlines are non-vacuous on the new class, and `Tel`'s `no` answers will
     follow from `runUW_no` once it is proved.
   - **Still stand-ins:** `ℚ(x)(eˣ)(log(eˣ+1))` (checkpoint), the exp steps over `Tel`, and the
     `slowtests` towers (`e^{x²}`, `e^{eˣ}`).
7. **Failure-site table.**

| failure site | excluded by |
|---|---|
| a cited question at an exp top is chosen rather than computed by the run | `paramExpX0_questions`, `viaWeak_questions`, `paramExpX_eq`, `logDeriv3_exp_questions`, `drvs_exp_param` |
| a lifted question comes from a sub-problem chosen rather than computed by the run | `drvs_param_cited`, `runUW_exp_eq`, `runUW_log_eq`, `drvs_exp_param`, and by definition of `coreG`, `expRounds`, `primRounds`, `paramPrimX0`, `intLimFrom`, `liFromParam`, `rdeFromParam`, `ippLoop3`, `stepLogW`, `stepExpR` (option (b), for sign-off) |
| a cited question was decided by the oracle | `drvs_param_cited`, `runUW_cited`, `paramExpX0_questions`, `logDeriv3_exp_questions` |
| the oracle's `no` is wrong off P11a prefixes | `expFam_correct_all`, `OracleCorrectAll.toOracleCorrect` |
| a forged oracle `yes` is used | `paramExpX_spec`, `logDeriv3_spec` |
| a parametric answer that does not span is used as exact | `drvs_param_spec`, `belowBase_spec`, `paramExpX_spec`, `paramPrimX_spec` |
| a "no" in `Lvl` is used as a "no" in the model | `isExpLogDerivElt_emb_iff`, `paramExpX_spec`, `paramPrimX_spec` |
| weak normalization loses solutions | `paramExpX_spec`, `spans_divQ` |
| a round (7.22)/(7.23) loses or adds solutions | `paramExpX_spec`, `paramPrimX_spec`, `expRound`, `primRound` |
| NoCancel1 loses solutions | `paramExpX_spec`, `nc1_exact` |
| ParSPDE runs out of bound with `deg a > 0` | `paramExpX_spec`, `paramPrimX_spec` |
| LimitedIntegrateReduce's bound is too small | `paramExpLI_spec` |
| the parametric driver fails on a regular tower | `drvs_param_ne_none` |
| LimitedIntegrate fails (`none` or `.fail`) on a regular tower | `drvs_li_total` |
| P9b fails on a regular tower | `logDeriv3_ne_none` |
| a solve over constant rows returns a non-constant solution | `solveSel_const` |
| LimitedIntegrate at an exp level cites a question there | `drvs_li_exp_noQuestion` |
| LimitedIntegrate answers a wrong "no" | `drvs_li_spec`, `liFromParam_spec` |
| P9b at an exp level answers a wrong `no` | `logDeriv3_spec` |
| the RDE over a mixed level masks `undecided` or answers wrongly | `rdeFromParam_spec` |
| the pre-IPP stages fail off P11a towers | `runUW_total`, `logStage_ne_err_any`, `expLogStage_ne_err_any` |
| the run regresses on P11a towers | `runUW_of_logBelowExp`, `runUW_exp_of_logBelowExp` |
| `notYetImplemented` or `internalError` on a regular tower | `runUW_total`, `risch'_ne_internal` |
| a wrong `no` on the new class | `runUW_no`, `stepLogW_spec`, `stepExpR_spec` |
| a wrong `int` | `runUW_int_check`, `solveSel_const` |
| an `unknown` whose questions all fail although `∫ f` is elementary | `runUW_undecided`, `risch'_unknown_sound` |
| the true-oracle run fails to decide | `runUW_decided`, `risch'_unknown_iff`, `trueOracle_correct_all` |

Output of `python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section
"P11b statements v4" --draft ~/scratch/p11b/stmts/Statements.lean`: 27 `ok` rows, then
`failure-site check passed (27 rows, draft /home/claude/scratch/p11b/stmts/Statements.lean)`.
`lake env lean ~/scratch/p11b/stmts/Statements.lean` prints only `declaration uses 'sorry'`
warnings (exit 0); `paramExpX_eq` is proved (`rfl`).

**Sign-off (lead, 2026-11-05).** Signed off:
1. Statements v4 (Appendix L.4), including `risch'_ne_internal`.
2. The new definitions `ExpND`, `expND`, `ExpND.nb`, `ExpND.n0`, `ExpND.alphaSD`, `sdStage`,
   `ExpBD`, `expBD`, `ExpBD.alphaDB`, `bdStage`, `ldAlpha0`.
3. Provenance by the bodies: `coreG`, `expRounds`, `primRounds`, `paramPrimX0`, `intLimFrom`,
   `liFromParam`, `rdeFromParam`, `ippLoop3`, `stepLogW`, `stepExpR` are the provenance
   specification. They are in CLAUDE.md's sign-off list (`1b09cdf`); changing any of them needs
   the lead's approval.

Next: the proofs. P11b is complete when the headlines are proved and `risch` is switched to
`risch'`.

## P11b status 4 (2026-11-05): statements v4 proved; `risch` switched

Every statement of v4 (Appendix L.4) is proved, with only `propext`, `Classical.choice` and
`Quot.sound`. `Test/P11bStatements.lean` is the signed-off file copied verbatim, each placeholder
proof replaced by the repository lemma (37 statements; `paramExpX_eq` is `rfl` as signed off). If a
proved lemma stops matching the signed-off text, that file stops compiling.

**Where the proofs are** (`Risch/P11b/Spec/`):

| statements | file(s) | how |
|---|---|---|
| S1 `drvs_param_spec`, S6 `drvs_li_spec`, `paramPrimX_spec` | `Drvs.lean` | one induction (`drvs_spec`): `belowBase_spec`, `paramExpX_spec`, `paramPrimX_spec'`, `liFromParam_spec`, `paramExpLI_spec` |
| `paramExpLI_spec` | `ExpLI.lean`, `LiReduce.lean` | `liFront_spec` (Cor. 7.2.1 front) and `coreG_spans` |
| S2 `drvs_param_ne_none`, S6b `drvs_li_total` | `CoreTotal`, `CoreBack`, `CoreSome`, `ExpTotal`, `ParamTotal`, `BaseTotal`, `DrvsTotal` | the `W` solve succeeds because every constant kernel vector of `coreG`'s rows is a true solution (`coreG_hvec`: `cRounds_bwd`, `core_steps_bwd`, LinearConstraints backward, and each front end's backward identity `CoreBack`: `expFront_back`, `primFront_back`, `liFront_back`); the step witnesses pass (`stepsWitB_spec`: measure `deg a + n`); `h ≠ 0`; an `OracleCorrectAll` `yes` passes `yesOkX`; `coeffRows_sum` at the base |
| S8b `logDeriv3_ne_none` | `LogDeriv3Total.lean` | `stripG_ne_none`; the `yes` re-checks pass (`ld_log_check`, `ld_exp_check`) |
| S3, S4, S7 | `QsCore.lean`, `DrvsQs.lean` | questions pass up unchanged through `coreG`, `viaWeak`, `intLimFrom`, `paramPrimX0`; new ones are `askAt` with an `undecided` answer |
| `rdeFromParam_spec` | `RdeFromParam.lean` | as `liFromParam_spec` |
| `stepLogW_spec`, `stepExpR_spec`, `runUW_*` | `RunW`, `RunWExp`, `RunWAll` | `ippLoop3_spec`; `stepExpR`'s case lemmas are P11a's `stepExpUWith` proofs with the RDE abstracted; `runUW_int_check`, `runUW_cited` need no hypotheses (`drvs_param_check`: every producer checks its answer at run time) |
| `expFam_correct_all`, `trueOracle_correct_all` | `OracleAll.lean` | P11a's `expLogDerivCore_no` used `IsLogBelowExp` only to read P9b's `none` as "no"; P9b's `some .no` is a correct "no" on every tower (`logDerivO_not_some`), so P11a's proof runs on every regular tower (`expLogDerivCore_no_all`) |
| headlines `risch'_*` | `Headlines.lean` | as P11a's, with `runUW` |

**Deviations, all without changing a signed-off statement or body:**
- `solveSel_const` (L-1) is proved in its signed-off form (array membership, no `CharZero`: it
  follows from `ι : ℚ →+* K`). The form the drivers use is renamed `solveSel_const_vec`.
- `DrvsTotal`'s per-level lemmas are named `drvs_*_ne`/`drvs_*_total` (Body.lean already has
  `drvs_log_param` etc. as body equations).
- New `Prop` definitions used only inside proofs (no statement depends on them): `CoreBack`,
  `FinalBwd`, `RowsConstX`, `BelowQs`, `AllCited`.

**The switch.** `risch` (`Risch/P11b/Switch.lean`) is now `risch'`. P11a's body is kept as
`rischP11a` (`Risch/Exp/Driver.lean`), and `risch_eq_rischP11a` shows they agree on P11a towers.
The headlines keep their signed-off statements:
- `risch_sound`, `risch_cited_undecided`, `risch_unknown_sound` come from the P11b headlines,
  on every regular tower; `risch_unknown_sound`'s `hT` is now unused.
- `risch_ne_unknown_of_logTower`, `risch_correct_logTower`, `risch_unknown_iff` and
  `risch_unknown_local_imp`/`_iff` are on P11a towers; they come from P11a's via
  `risch_eq_rischP11a`.
- New: `risch_ne_internal` (P11b's totality headline for `risch`).

**Changed test expectations** (rule 14). No answer flipped between `integral` and `notElementary`.

| test | input | old | new | why the new answer is correct |
|---|---|---|---|---|
| `Test/P10bPath.lean` | `∫ log x` on `ℚ(x)(eˣ)(log x)` | `unknown notYetImplemented` (U2) | `integral`, `v = x·log x − x`, no logs, no root sums | the `integral` constructor carries the `checkTowerIntegral` proof, and the test checks `v`; `D(x log x − x) = log x` |
| `Test/P10cTotality.lean` | same | same | same | as above |

P11a's run `runU` is unchanged (`Test/RunU.lean` still expects `notYetImplemented` there).

## Phase 3 exit status (2026-11-05): the exit items, for the exit review

Lead's message (2026-11-05): four exit items. (1) the exp/log corpus; (2) the per-example theorems
by kernel evaluation; (3) `risch_correct` and `risch_unknown_iff` without `hT`, both signed off;
(4) bookkeeping. Branch `phase3-exit`.

**(3) Headlines** (`Risch/P11b/Switch.lean`; signed off 2026-11-05).
- `risch_correct`: `exists_realization` ∧ `risch_sound` on every regular tower, for any
  algebraically closed `C` of characteristic 0.
- `Risch.Exp.risch_unknown_iff` is now `risch'_unknown_iff`: there is no `hT`, and the right side
  is about `runUW trueOracle` (P11a's `runUWith trueOracle` before). Its one caller
  (`Test/UnknownIffExample.lean`, a P11a tower) rewrites with `runUW_of_logBelowExp`.
- Lemma map: row RISCH-80. `scripts/check_lemma_map.py` now requires a `proved` row naming
  `risch_correct`; its self-test has a new negative control for that.

**(2) Per-example theorems through the algorithm** (`Test/Kernel/ExitExamples.lean`).
- `risch`'s answers are computed by the kernel (`decide +kernel` on a Boolean test of the answer):
  - the Gaussian, `notElementary` (`gaussian_risch`);
  - `eˣ/x`, `notElementary` (`expx_over_x_risch`);
  - `eˣ(1 + x)`, `integral` with `v = x·eˣ` (`expx_one_plus_x_risch`).
- From these, `risch_sound` and `integral_holds` give the statements about every realization:
  `gaussian_not_elementary_by_risch`, `expx_over_x_not_elementary`, `expx_one_plus_x_elementary`.
  The tower `ℚ(x)(e^{−x²})` is proved regular (`isRegular_Tg`).
- Plain `rfl` fails at elaboration.
- Measured (local suite): 17 s and 7.0 GB, 22 s and 7.9 GB, 49 s and 12.5 GB. The whole file
  takes 83.7 s with a 13.0 GB peak. Axioms: the standard three.
- **Exception to ADR 0003 §6 (lead, 2026-11-05).** These kernel evaluations run gcds inside the
  kernel. That is allowed for this file only; checkers and certificates still never compute
  gcds in the kernel.
- **Not in CI** (approved by the lead, 2026-11-05): CI's private runners cannot hold 13 GB. So the
  file lives in `Test/Kernel/`, outside CI's `Test/*.lean` loop. `scripts/run_tests.py` collects
  `Test/Kernel/*.lean` too, and runs this file sequentially with a 600 s limit and a 20 GB
  memory cap (`RSS_MB`). It passed in the full suite.

**(1) The exp/log corpus** (`corpus/explog.json`, `corpus/EXPLOG_TRIAGE.md`).
- **Generator.** `scripts/make_expcorpus.py` (SymPy 1.14.0) builds each entry's tower with
  SymPy's `DifferentialExtension`, or uses a tower given by hand. The 168 entries:

  | source | entries |
  |---|---|
  | SymPy's `test_risch.py` | 22 |
  | Rubi's `2.3 Exponential functions.m` and `3.5 Logarithm functions.m` (MIT licence, copied to `corpus/LICENSE-rubi-testsuite.txt`): every parameter-free entry in our class | 129 |
  | Bronstein, Examples 5.6.2 and 6.1.1 (tutorial Example 11) | 2 |
  | the three exit examples | 3 |
  | hand-written edge cases (PLAN.md §6), one of them a known `unknown` input (`Test/UnknownIffExample.lean`) | 12 |

  - 128 inputs are excluded, each with its reason in `corpus/explog_excluded.json`: algebraic
    or trigonometric extensions, and constants such as `log 2`.
- **Expected answers.**
  - SymPy, Bronstein and the exit examples: the answer their source asserts.
  - Rubi:
    - `integral` when its antiderivative is elementary (checked numerically);
    - otherwise `notElementary`, marked **presumed**: a special-function answer is not a proof.
- **Runner.** The compiled runner `lake exe expcorpus` (`Scripts/ExpCorpus.lean`, a new
  `lean_exe` target in `lakefile.toml`; no pin changed) runs each entry under
  `scripts/proclimit.py`: 120 s and 4 GB, then a 600 s pass for the entries that timed out. A
  timeout is recorded as the entry's outcome.
- **Cross-check.** SymPy's `risch_integrate`, with a 60 s limit, and an independent numeric check
  of each `integral` answer that has no root sum.
- **Result.**
  - **Outcomes:** 120 `integral`, 46 `notElementary`, 1 `unknown`, 1 timeout.
  - **No wrong definite answer, no `internalError`.** The one `unknown` (`H-unknown-T4`) cites one
    question: `j = 1`, `degreeBound`, `α = −1/2`, bound 0. This is the test's `qT4`, proved
    unsolvable there.
  - **The timeout:** SymPy's issue-23948 integrand (log over exp over log), with no answer in 600 s.
    One more entry is slow: `S-hexp-logx2` answered in 207 s, over the first limit. Both are
    recorded for P14 in `notes/p14-slow-inputs.md`.
  - **SymPy disagrees on two entries, and is wrong on both** (R-exp-1197, R-exp-1198): it claims
    `NonElementaryIntegral` for `e^{x+eˣ}` and `e^{x+eˣ+e^{eˣ}}`. Our checked answers `e^{eˣ}` and
    `e^{e^{eˣ}}` differentiate to the integrands. Every other decided SymPy answer agrees.
  - **The independent check:** 98 `integral` answers re-checked numerically. The other 22 carry root
    sums and are checked only by the Lean certificate, which every `integral` answer carries.
- **Checks found by the corpus**, now permanent controls (rule 9b):
  - The first run flagged R-exp-1198 as wrong, because the absolute tolerance failed at values
    near `10^(10^6)`. It also accepted Rubi's `0/0` antiderivative for R-log-299, because
    `abs(nan) > tol` is false.
  - Both checks now use a relative tolerance at 60 digits and reject NaN and infinity.
  - The generator's self-test has 9 cases (7 forgeries, 2 honest). The runner's has 15 controls:
    forged `v`, a degenerate `v = 0`, a doubled log coefficient, a dropped log term, the wrong
    tower, and misclassified answers.
- **Reproducibility.** The generator fixes `PYTHONHASHSEED`. Even so, one entry (R-exp-1162)
  still varies between `eˣ` and `e^{−x}` as its generator, so the committed `explog.json` is the
  reference input of the results.

**(4) Bookkeeping.** The checks behind every tick are listed in PLAN.md:
- the full suite on `phase3-exit` passed: build; no `sorry`; axiom audit, 5589 declarations;
  `tests fail=0`;
- `#check` passes for every name cited;
- the lemma map passes: 136 `proved` rows, 22 headlines.

| PLAN.md Phase 3 box | ticked by |
|---|---|
| polynomial part | `Risch.Rde.ipp_next`, `Risch.Rde.ipp_no`, `Risch.P11b.ippLoop3_spec`, `Risch.Exp.intExp_spec` |
| residue criterion, log part | `Risch.residue_criterion`, `Risch.rothsteinTrager_monomial`, `Risch.reduced_integral_form` |
| RDE, exponential case | `Risch.Exp.rdeExp_spec`, `Risch.Exp.specialDenomExp_sound`, `Risch.Exp.cancelExpStage_spec`, `Risch.P11b.rdeFromParam_sol` |
| limited integration, degree bounds | `Risch.Run.limitedIntegrateX_no`, `Risch.Rde.limIntBound_sound`, `Risch.Rde.boundBase_sound` |
| top level, termination | `Risch.risch` (a Lean definition), `Risch.risch_ne_internal` |
| three-way result | `Risch.risch_sound`, `Risch.risch_correct` |
| `unknown` impossible for the advertised class | `Risch.risch_ne_unknown_of_logTower`; with exponentials, `unknown` is allowed only as the heuristic's failure (`risch_unknown_sound`, `risch_unknown_iff`) |
| exp/log corpus | item (1) |

**Open at this writing; resolved by the lead the same day (see "Phase 3 exit review fixes"):**
- **The "practical tool" item** of the proposed exit list (P14 with the verified checker; P13
  runs the corpus through it): moved after the exit.
- **Stale lemma-map rows** (fixed the same day, see below):
  - RISCH-2, `todo (P11)`: the hyperexponential polynomial part, now `Risch.Exp.intExp_spec`;
  - RISCH-5, `partial`: the exponential RDE;
  - RISCH-8: still says that exp steps answer `notYetImplemented`;
  - RISCH-11: planned `risch_total`;
  - there are no rows for P11b's lemmas.
- **The paper draft** (a Phase 2 exit criterion) does not exist (`notes/paper-notes.md` holds
  notes only).

## Phase 3 exit review fixes (2026-11-05)

The lead's decisions on "Phase 3 exit status". Branch `exit-review-fixes`.
- **The practical tool moves after the exit.** This is the P14 item, with P13's corpus run
  through it. It is recorded in the exit list above and in PLAN.md.
- **The kernel examples stay outside CI** (approved). They run in the local suite with the 20 GB
  cap.
- **Lemma map.**
  - New rows:
    - RISCH-81: P11a's exponential case;
    - RISCH-82–89: the lemma behind every statement of `Test/P11bStatements.lean`.
  - RISCH-2 and RISCH-5 are now `superseded` (→ RISCH-81, 84, 86). RISCH-8 and RISCH-11 are
    updated.
  - `scripts/check_lemma_map.py` gains check 3b. Every `theorem` of a signed-off statements file
    (`Test/*Statements.lean`) must cite, as `_root_.Risch.…`, exactly one repository lemma of the
    same name, and a `proved` row must name that lemma.
    - Two statements have no lemma of their own and are exempt, with the reason recorded in the
      script: `OracleCorrectAll.toOracleCorrect` (a helper) and `paramExpX_eq` (`rfl`).
    - A stale exemption is an error.
    - Self-test: 6 new negative controls, among them a forgery that "proves" a statement by a
      covered lemma of another name, and a positive control for the exemptions.
    - Real-data control: removing RISCH-88 makes the check report the 7 `runUW_*` statements.
    - Repository: 145 `proved` rows; 39 statements checked, 2 of them exempt.
- **SymPy.** The corpus found two wrong SymPy answers (R-exp-1197, R-exp-1198), and they are now
  in `notes/paper-notes.md`.
  - The root cause, traced in 1.14.0: `parametric_log_deriv_heu` returns "proven no solution"
    when the heuristic fails (`z ∈ k`). This loses Example 6.2.1's `m = −1`, so `special_denom`
    misses the denominator `eˣ`.
  - SymPy master already fixes the cause (commit 5418d73, 2026-08-04; issue #28407 is the first
    integral). By reading master's source the nested integral is fixed too; master was not run.
  - The second issue draft (`~/scratch/sympy-nc2/ISSUE2.md`, `repro2.py`, not posted) therefore
    says the report is probably not worth filing as a bug. At most it proposes a regression test
    for the nested case, which master's tests do not cover.

## Phase 3 exit review (2026-11-05): resolutions

Review: `notes/reviews/2026-11-05-phase3-exit.md` (no High finding). The lead's decisions:
fix M-1, L-1, L-3, L-4, I-1 and I-3; L-2 is optional. Branch `phase3-review`.
- **M-1, the README.** It now has:
  - the Phase 3 status (the headlines and their hypotheses), and v1 done in the scope table;
  - the three answers, with `unknown` on exp towers (the §7.3 heuristic's failure, cited
    questions, the iff);
  - the base field `ℚ(x)` (I-2);
  - running times on exp and mixed towers, with a link to `notes/p14-slow-inputs.md`;
  - regularity assumed until the tower check, negative certificates and P14 after the exit;
  - the corpus and the SymPy findings.
- **L-1.** The generator now writes hyperbolic functions with `exp`. Exactly the four inputs
  enter, and they answer as the review found:
  - R-log-403 and R-log-408: `notElementary`;
  - R-log-423 and R-exp-1128: `integral`.

  SymPy 1.14.0 is wrong on R-log-423 too: `parametric_log_deriv_heu(−1, −1)` returns "no", the
  same cause as R-exp-1197/1198. The corpus now has 172 entries; still no wrong definite answer
  and no `internalError`.
- **I-3.** `tower_desc` is computed from our own tower tree, so `t_k` is level `k`.
  `--keep-existing` keeps the committed entries.
- **L-3.** `Test/ExitStatements.lean` holds the verbatim signed-off texts of `risch_correct`, the
  promoted `risch_unknown_iff` and the new `risch_unknown_sound`, each proved by its repository
  lemma. Check 3b covers this file (`Test/*Statements.lean`). `risch_unknown_sound` had no
  `proved` row; it is now named in RISCH-80.
- **I-1, a statement change, signed off.** `risch_unknown_sound` drops P11a's unused
  `hT : T.IsLogBelowExp`. The proof is unchanged (`risch'_unknown_sound`). The one caller,
  `Test/UnknownIffExample.lean`'s `int_not_elementary`, no longer passes `trivial`. No test
  expectation changes.
- **L-4.** M-C-int (868 s native) is in `notes/p14-slow-inputs.md`.
- **L-2 (optional): attempted, not done.** A `decide +kernel` evaluation of the `unknown` answer
  on `T4` got stuck at the `match` on `risch T4 ψ` (397 s, 31 GB peak). The `unknown` example
  stays a `#guard` evaluation.

## P11a review (2026-11-05): resolutions; retroactive checklist on `PLDQ.Good` (L-2)

Review: `notes/reviews/2026-11-05-p11a.md`. Lead's decisions: M-1 cheap candidates; M-2 recorded
under P14; L-1 permanent control; L-2 retroactive checklist (this section); I-1 wording.

**M-1.**
- **The change:** `expLogDerivX` is now `expLogDerivCore` (Lemma 7.3.1's heuristic, unchanged)
  followed, where the core leaves a question `undecided`, by `cheapYes`.
- **`cheapYes`'s candidates:** `m = α/η` an integer with `z = 1`; `m = 0` with P9b's `z`; `α` in
  the level below with P9b's `z` there.
- **Soundness:** every candidate is checked before it is returned. The signed-off oracle lemmas
  (`expLogDerivX_correct`, `_zero`, `_base_decided`) are re-derived for the wrapper
  (`Risch/Exp/Spec/OracleCheap.lean`).
- **Tests:** `Test/ElemOracle.lean` now has review 3 I-2's controls (`α = 2x, 4x, −6x` give
  `yes m`; `α = 1/x` gives `yes 0`). The M-1 integral answers `integral` with `v = e^{x²}·ψ`
  (`Test/LocalIffPositive.lean`). Regularity of the M-1 tower is machine-checked
  (`isRegular_TM`; agent, verified).
- **One changed test answer:** `Test/ElemOracle.lean`'s `chk T0 (1/(x² − 2)) (1/x)` went from
  `undecided` to `yes 0`, which is correct (`1/x = Dx/x`). `Test/BaseDecidedCex.lean` now refers to
  `expLogDerivCore`, the code its counterexample was about.

**M-2.** C03 and C28 are recorded in `notes/p14-slow-inputs.md` (PLAN: performance limit, P14).

**L-1.** `Test/OracleNecessary.lean` (the review's `adv/A1.lean`) makes it a permanent control: the
always-`no` oracle turns an elementary integrand into `no`, and `noFam_not_correct` proves that
oracle is not `OracleCorrect`.

**I-1.** `PLDQ.inst`'s docstring, and status 1 and 2 above, now say "the problem after the special
denominator (before SPDE)".

**L-2: the pre-sign-off checklist, retroactively.** The Lean texts, verbatim:

```lean
def _root_.Risch.PLDQ.Good {n : ℕ} {T : Tower n} (q : PLDQ T) : Prop :=
  letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  ∃ (m : ℤ) (z : Lvl q.j), z ≠ 0 ∧
    q.α = (m : Lvl q.j) * (T.prefix q.j (by have := q.hj; omega)).D q.b +
      (T.prefix q.j (by have := q.hj; omega)).D z / z ∧
    ∀ a b c, q.inst = some (a, b, c) →
      PolyRdeSolvable (Polynomial.C ((T.prefix q.j (by have := q.hj; omega)).D q.b) * X)
        (CompPoly.CPolynomial.toPoly a) (CompPoly.CPolynomial.toPoly b)
        (CompPoly.CPolynomial.toPoly c) (max q.bound m)

theorem risch_unknown_local_imp {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) → ∃ q ∈ qs, q.Good

theorem risch_unknown_local_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (q : PLDQ T) (hne : [q] ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv [q] hne)) (hs : q.site = .degreeBound)
    (htop : q.j + 2 = n) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ q.Good
```

*Amended (ADR 0006, gating review I-1, signed off by the lead 2026-11-07):* both statements above
drop `(hreg : IsRegularTower T)`. Since ADR 0006's switch an `unknown` answer implies regularity
(H2), so the hypothesis is redundant. The text above is kept as signed off; the current texts are
in `Risch/Structure/Switch.lean`, checked by `Test/Adr6Statements.lean`.

The same statements also hold for any correct oracle, as `runUWith_local_imp` and
`runUWith_local_iff`; the tests use them with oracles that leave the question undecided.

*1. Rule 9c table.*

| input | kind | where it comes from |
|---|---|---|
| `T`, `f`, `ρ` | problem data / any realization | the caller |
| `q` (and `qs`) | computed | `h : risch T f = …` (`risch_runU_undecided`) |
| `q.j`, `q.b`, `q.α`, `q.site` | computed | `askAt` in `rdeExp`'s body, then `lift` (P2/P3) |
| `q.bound` | computed | `boundExpX`'s value with the undecided answer (`n₀`) |
| `q.inst` | computed | `(a', bP, cP)` in `rdeExp`'s body, the problem after the special denominator |
| `m`, `z`, the polynomial solution | witnesses (existential in `Good`) | — |

Nothing is supplied as problem data.

*2. Degenerate settings* (each row machine-checked where a test is named):

| setting | outcome | check |
|---|---|---|
| characteristic `p`, the zero derivation | excluded by the types (`Lvl n`, regular towers) | — |
| `inst = none` at the degree-bound site (`Good` would collapse to `Holds`) | the run never produces it: `RecP` asserts `inst = some` for a top degree-bound question | `rdeExp_recP`; `Test/UnknownIff.lean` `instShape` |
| `z = 0` | excluded by `Good`'s `z ≠ 0`; zero oracle witnesses are rejected by the stages | `Test/OracleNecessary.lean` (`zeroWit`) |
| `m ≤ bound` | `max bound m = bound`; `Good` means `Holds` and the RDE is solvable within the run's own bound | `bound_of_pend` (both cases) |
| `Holds` true, `Good` false, in scope | the §12 shape: `∫ x·e^{−x+e^{−x}}` not elementary | `Test/LocalIffPositive.lean` `holds_not_good` |
| `Holds` false (so `Good` false), in scope | `∫ e^{b₀}` not elementary | `Test/UnknownIffExample.lean` `local_iff_consistent` |
| `Good` true (both sides true), in scope | the M-1 integrand under the pre-M-1 oracle | `Test/LocalIffPositive.lean` `local_iff_both_true` |
| outside the scope (`q.j + 2 < n`, other sites) | only `risch_unknown_local_imp` applies; the iff's hypotheses exclude them | the hypotheses `hs`, `htop` |
| several questions | only the implication applies | `risch_unknown_local_imp` |

A nested-question example (an implication that is strict) was not constructed. The argument that
it can be strict is in "P11-iff status 1" (a).

*3. Honest controls:*
- the M-1 integral answers `integral`;
- `∫ x·eˣ`, `∫ e^{2x}` answer `int` under every oracle tested (`Test/UnknownIff.lean`);
- §12 answers `notElementary` under `risch`.

*4. No unstated signatures:* the Lean texts are above; every helper is in
`Risch/Run/UnknownLocal.lean`, `Risch/Exp/Spec/ExpLevelSpec.lean` and `Risch/Exp/Spec/QuestionsGen.lean`.

*5. Path coverage:* `risch` → `runU` → `stepExpU` (the coefficient RDEs, `a₀`) → `rdeX` at `T'` →
`rdeExp` → `boundExpX`'s question (`pend₂`) → SPDE `no`. The tests follow this path on the M-1,
§12 and `e^{b₀}` integrands.

*6. Stand-ins:* none. The run facts are `#guard`-checked and taken as hypotheses, as in every run
test.

*7. Failure-site table.*

| failure site | excluded by |
|---|---|
| the cited question, its bound or its RDE is chosen rather than computed by the run | `risch_runU_undecided`, `rdeExp_recP`, `runUWith_cited` |
| an undecided degree bound with `m > bound` makes an unsolvability argument wrong (⇒) | `runUWith_local_imp`, `bound_of_pend` |
| a lifted (nested) question is taken for the top-level one | `runUcoreWith_j`, `termE_notTop` |
| `inst = none` at the degree-bound site | `rdeXWith_top_good`, `rdeExp_recP` |
| another coefficient RDE or `a₀` fails although `q` is `Good` (⇐) | `runUWith_local_iff`, `rdeXWith_sol`, `runUcoreWith_int_check` |
| the model's answer differs from a realization's | `transfer_iff` |
| a question at the special-denominator or cancellation site | `risch_unknown_local_imp` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11a review (2026-11-05)" --draft Risch/Run/UnknownLocal.lean`:

```
ok   row the cited question, its bound or its RDE is chosen rather than computed by the run: risch_runU_undecided, rdeExp_recP, runUWith_cited
ok   row an undecided degree bound with `m > bound` makes an unsolvability argument wrong (⇒): runUWith_local_imp, bound_of_pend
ok   row a lifted (nested) question is taken for the top-level one: runUcoreWith_j, termE_notTop
ok   row `inst = none` at the degree-bound site: rdeXWith_top_good, rdeExp_recP
ok   row another coefficient RDE or `a₀` fails although `q` is `Good` (⇐): runUWith_local_iff, rdeXWith_sol, runUcoreWith_int_check
ok   row the model's answer differs from a realization's: transfer_iff
ok   row a question at the special-denominator or cancellation site: risch_unknown_local_imp
failure-site check passed (7 rows, draft Risch/Run/UnknownLocal.lean)
```

**Checklist result: nothing found.** Every degenerate row is excluded by a stated lemma or backed by
a test. Per the lead's instruction, `PLDQ.Good` is thereby signed off.

## P11-iff status 2 (2026-11-05): (a) and (b) done; P11a complete

**Lead's decisions (2026-11-05).**
- (a): A1 signed off (`PLDQ.inst`, set by `askAt` at the degree-bound site). The local corollary is
  an iff for a single question at the top exp step's coefficient RDE and an implication
  elsewhere; the `e^{b₀}` example is its test.
- (b): signed off as `risch_cited_undecided` plus `trueOracle_agree_of_decided`; B2 not pursued.
- Pre-exit: (c) for the Phase 3 exit; the Ch. 9 structure theorems (shared with P7's route R) are
  the next major milestone after the exit (PLAN.md).

**A1, the data.**
- `PLDQ` gains `inst : Option (Poly (Lvl j) × Poly (Lvl j) × Poly (Lvl j)) := none`.
- `askAt` takes it as an optional last argument, and `lift` keeps it.
- `rdeExp` cites `askAt T' b0 α₂ .degreeBound B (some (a', bP, cP))`, where `(a', bP, cP)` is the
  problem after the special denominator (before SPDE; wording corrected, P11a review I-1) whose bound
  `B` the question is about.
- `Holds` is unchanged. The test `instShape` checks that `inst` is set exactly at the degree-bound
  site.

**The local right-hand side**, `PLDQ.Good q` (`Risch/Exp/Spec/DriverDefs.lean`):
- `α = m·Db + Dz/z` with `z ≠ 0`, and,
- when `inst = some (a, b, c)`, `PolyRdeSolvable (C (Db)·X) a b c (max q.bound m)`.
- It implies `Holds` (`holds_of_good`). At the other two sites it is `Holds` (`good_askAt_none`).
- This is a new definition that the corollary's statement uses. Its shape is the lead's
  decision 1; I recorded it here, not as a separate sign-off.

**The implication everywhere.**
- The internal specs `RdeSpec`/`DerivSpec` now read "no cited question `Good` ⇒ unsolvable"
  (strengthened from `Holds`; they are not signed-off statements).
- The new step is `bound_of_pend`. An undecided degree-bound answer whose question is not `Good`
  still gives a correct bound: either `α` is not of the element form, or it is with `m`. In the
  second case the true bound is `max B m` (`boundExpX` with `yes m z`), and the cited RDE has no
  solution within it.
- The signed-off `rdeX_undecided`, `derivX_spec`, `runU_undecided` and `risch_unknown_sound` are
  re-derived unchanged.
- **`risch_unknown_local_imp`**: if `∫ f` is elementary, some cited question is `Good` (any number
  of questions, any site).

**The iff at the top step.**
- **`risch_unknown_local_iff`**: for `risch T f = unknown [q]` with `q.site = .degreeBound` and
  `q.j + 2 = n`, `∫ f` is elementary (any realization, new constants allowed) **iff** `q.Good`.
- ⇒ is the implication.
- ⇐ goes in four steps:
  1. `runUcoreWith_j`: the run's own questions sit at `j + 2 ≤ n`, those from `a₀` lower still, so
     `q` comes from a coefficient RDE.
  2. `rdeExp_recP`: a top-step degree-bound question carries its RDE, and any polynomial solution
     of that RDE is carried back through the special denominator, the normal denominator and weak
     normalization. The terminal stage cites none (`termE_notTop`).
  3. Every coefficient RDE is then solved: `sol` directly, `undecided` only with `q` itself (via
     `rdeX_top_good`). The `a₀` part has an integral (its certificate, in the model).
  4. `expPoly_a0_of_eq_deriv`, then `transfer_iff` (new: the model ↔ any realization, from
     `hasElementaryIntegralAnyConstants_congr`).
- Supporting file: `Risch/Exp/Spec/QuestionsGen.lean` (the generic question-provenance lemmas,
  moved from `CitedUndecided.lean`).

**Test** (`Test/UnknownIffExample.lean`).
- The run's question on `∫ e^{b₀}` carries its RDE (`isQT4` now requires `inst = some _`).
- `local_iff_consistent`: `∫ e^{b₀}` elementary ↔ `q.Good`, and `¬ q.Good` (`q` does not even
  hold), so both sides are false. This agrees with `int_not_elementary` and
  `trueOracle_run_not_int`.

**P11a is complete** (items (1)–(5); (5) = P11-iff with (a), (b)), ready for its review and tag.

## P11a status 6 (2026-11-04): (3) finished; (4) the switch of `risch`

**(3) finished.**
- `runU_logTower`, `runU_total`, `runU_no`, `runU_undecided`, `runU_int_check` (signed off,
  draft v5) are proved (`Risch/Exp/Spec/RunU.lean`; agent, verified).
- `runU_int_check` needed `rdeX_NE`: `rdeX` never returns `undecided []`, structurally on any
  tower.
- Every item of (3) is done; the axiom audit passes on 4683 declarations.

**(4) the switch** (signed off: P11.13, U1 (a)).
- **`UnknownReason.parametricLogDeriv`** now cites `(qs : List (PLDQ T)) (hne : qs ≠ [])`.
  `Risch/Run/Question.lean` imports `Risch.Run.Run` (it used nothing from `Risch.Run.Risch`), so
  `Risch/Run/Risch.lean` can import it.
- **`risch`** (`Risch/Exp/Driver.lean`, after the run) has P11's body: `runU`, the certificate
  checked as before, `undecided qs` becomes `unknown (parametricLogDeriv qs hne)`.
- **Headlines, reproved** (`Risch/Run/Headline.lean`):
  - `risch_sound` (by `runU_no` and `transfer_negative`; on non-P11a towers the answer is
    `notYetImplemented`);
  - `risch_ne_unknown_of_logTower` and `risch_correct_logTower` (by
    `runU_eq_runX_of_logTower`).
  - **New:** `risch_unknown_sound`, the U1 (a) corollary, stated for the switched `risch`. The
    draft stated it for `rischU`; the body equations make that a rewrite.
- **Tests whose expected answers changed** (lead, 2026-11-04: for each, the old answer, the new
  answer, and why the new one is correct). None changed from one definite answer to the other
  (`integral` ↔ `notElementary`).

| test | input | old | new | why the new answer is correct |
|---|---|---|---|---|
| `Test/P10bPath.lean` | `∫ eˣ` on `ℚ(x)(eˣ)` | `unknown notYetImplemented` (Q2) | `integral`, `v = eˣ`, no logs, no roots | the certificate passes `checkTowerIntegral` (the `integral` constructor carries that proof), and the test checks `v = θ`; `D θ = θ` |
| `Test/P10cTotality.lean` | `∫ eˣ` on `ℚ(x)(eˣ)` | `unknown notYetImplemented` | `integral`, `v = eˣ` | as above |
| `Test/P10cTotality.lean` | `∫ e^{−x}` (`1/θ`) | `unknown notYetImplemented` | `integral`, `v = −1/θ` | the certificate passes the checker, and the test checks `v = −1/θ`; `D(−θ⁻¹) = θ⁻¹` |
| `Test/UnknownReasonShape.lean` | the payload shape | `parametricLogDeriv j hj hexp α n₀` | `parametricLogDeriv [q] hne` with `q = askAt …` | the signed-off S17 change (U1 (a)) |

- Unchanged controls: `ℚ(x)(eˣ)(log x)` (a log step above an exp step, U2) still answers
  `notYetImplemented` (`Test/P10cTotality.lean`; added to `Test/P10bPath.lean`). The log-tower
  tests are unchanged, since `risch` equals P10's run there.

## P11a status 5 (2026-11-04): (3) — the stages, the exp step, base change, and the RDE driver

Lead (2026-11-04): finish (3), then (4); stop at (5) with the P11-iff draft. Standing authorization
applies.

**Proved** (`Risch/Exp/Spec/*.lean`; no `sorry`; only the three standard axioms; each file
verified here). Fresh-context agents proved them against statements written first
(`~/scratch/p11a-s/W1.lean`, `W2.lean`, `W3a.lean`, `W3b.lean`), copying each statement
character for character; I wrote the assemblies.
- Signed-off statements:
  - `expLogDerivX_base_decided` (with `hb`, status 4);
  - `rde_baseChange` (U3) and `not_isLogDerivRadical_emb` (I-3);
  - `cancelPrimStage_spec`, `cancelPrimStage_ne_reject`;
  - `boundPrim_sound`, **revised** (item 4 below);
  - `expLogStage_ok_eq`, `expLogStage_no`, `expLogStage_ne_err`;
  - `expPoly_eq`, `expPoly_no`;
  - `rdeX_sol`, `rdeX_no`, `rdeX_undecided`, `rdeX_ne_err`, `derivX_spec`.
- New lemmas:
  - `boundPrimX_agree`, `cancelPrimStageX_agree`, `expLogStage_ok_zero`;
  - `stripG_ne_none`, `candG_base_ne_none`;
  - `expPoly_a0_of_eq_deriv` (the `a₀` half for `η₀ = b′`), `expPoly_a0_mpr`, `expPoly_a0'`;
  - `weakNorm_total_gen` and its base/log/exp corollaries (Thm 6.1.1: the producer's witness
    always passes);
  - the per-level specs `rdeBase_spec`, `rdeLog_spec`, `rdeExp_spec`, `derivBase_spec`,
    `derivLog_spec`, `derivExp_spec` (predicates `RdeSpec`, `NoUndec`, `DerivSpec` in
    `DriverDefs.lean`);
  - `rdeX_logTower` (log towers cite nothing).

**Code defects found while proving, all fixed in my executable code** (no signed-off definition
changed; each has a regression test):
1. **`derivLog` gave a wrong `none`.** It read the log-tower run's integral, which writes `∫ 1/x`
   over `ℚ(x)(log x)` as a new `log x`, although `D t = 1/x`. Now it solves `Dy = γ` with `rdeLog`
   (`f = 0`). Tests: `Test/RunULog.lean`.
2. **SPDE's fuel was `deg a + 2`, too small** (with `gcd(a, b) = 1` a step keeps `deg a`). The
   drivers answered `err` on solvable RDEs (`θ⁸`, `x¹⁰`, `t⁸`). The fuel is now `B.toNat + 2`.
   Tests: `Test/SpdeFuel.lean`.
3. **Weak normalization's positive integer roots came from the incomplete fast finder only.**
   With residues `1, 1/P` (`P` the primorial of its primes) the drivers answered `err`. Now: fast
   roots, then `rationalRoots` on the deflated rest (as `integrateRational`). Test:
   `Test/SpdeFuel.lean`.
   - **Limit:** on that adversarial input the complete finder enumerates the divisors of an
     800-digit number, so the run is correct but does not finish in practice. This is the
     reference algorithm's performance limit (README; P14).
4. `rdeLog` now asks P9b through `logDerivX` (a `none` is read as a correct `no`), not
   `logDerivO`, which removes an internal-error exit.

**Statements:**
- **`boundPrim_sound` (signed off, Appendix G) was false: revised under the standing
  authorization.**
  - Counterexample in characteristic 2 (`ZMod 2`, zero derivation, `η₀ = 1`, `a = 1`, `b = c = 0`:
    `q = t²` solves `Dq = 0` above the bound `1`), machine-checked in `Test/BoundPrimCex.lean`.
  - The fix adds `[CharZero k]`. Every caller works over `Lvl n`; no definition changes; not a
    headline. Noted at the Appendix G text.
- **`expPoly_a0` was my own proposal (wave 3; never signed off), and it was false.** The log term
  `c·Dt/t = c·η₀` lands in `t⁰` (`η₀ = e^{−x²}`; `Test/ExpPolyA0Cex.lean`). It is replaced by
  `expPoly_a0_of_eq_deriv` (the tower case `η₀ = Db₀`) and `expPoly_a0'`.
- **For the lead: `cancelPrimStage_ne_reject` (signed off, draft v4) is true but never
  applicable.** Its `hrde : ∀ β γ s, rde γ = some s → s′ + β·s = γ` quantifies over every `β`,
  which no oracle returning a nonzero `s` satisfies.
  - The drivers use `cancelPrimStage_ne_reject'`, which assumes `hrde` for the loop's own `b`
    (same proof).
  - The standing authorization covers only false statements, so the signed-off version is kept
    as proved. **Decision requested:** replace it by the primed form?

**Not done in (3) yet:** the `runU` lemmas (`runU_total`, `runU_logTower`, `runU_no`,
`runU_undecided`, `runU_int_check`; an agent is running), then (4).

## P11a status 4 (2026-11-04): (3), first part — the oracles' answers are correct

Lead (2026-11-04): in (3), prove the oracles' "no" answers correct first (`expLogDerivX`
including the extended log-top descent, and `logDerivX`), before the other soundness/totality
lemmas and before switching `risch`. If the extended descent cannot be proved, make it answer
`undecided` outside p.252's case. Start with the counterexample for `expLogDerivX_base_decided`.
Note the extended descent in `notes/paper-notes.md`.

**1. `expLogDerivX_base_decided`: revised under the standing authorization.**
- Machine-checked counterexample: `Test/BaseDecidedCex.lean`.
  - `η = 1/(x² − 2)` is not a radical's logarithmic derivative (`η_not_radical`; via the
    valuation at `x² − 2`, using `valuation_logDeriv_sub_le_one` and
    `valuation_sub_logDeriv_le_one_iff`; only the standard axioms).
  - The oracle answers `undecided` at `α = 1/x`.
- Revision: adds `(hb : ∃ b : Lvl 0, η = Tower.base.D b)`. Every caller has it (an exp step's
  `η = Db`), no definition changes, not a headline. Recorded in Appendix J.
- The input first found (`α = 1`, through `elemForm0`) is now decided (a correct `no`; see 2).
- `expLogDerivX_base_decided` itself is **not yet proved** (a totality statement, scheduled with
  the rest of (3)).

**2. The oracles on one generic core** (`Risch/Exp/OracleCore.lean`; no signed-off definition
changes).
- `stripG` is the log-derivative test at one monomial level. It requires `gcd(d, Dd) = 1`
  (replacing Hermite's non-simple part), integer residues and `z₁`, and returns the remainder.
- `candG` is Lemma 7.3.1's candidate:
  - the deflation is taken against `D` (paper note);
  - the polynomial parts are compared exactly at `ℚ(x)`, which replaces `elemForm0` on the path
    (`elemForm0` and its tests are kept).
- `logDerivO`, `logDerivX` (the signed-off total wrapper: internal failure read as `no`) and
  `expLogDerivX` (all three tops and the extended descent) are thin wrappers over these.
- `logDeriv0` and the earlier Hermite-based producers were removed.
- Tests pass unchanged in outcome (`ElemOracle`, `RunULog`, `RunU`, `ElemForm0(Cex)`), and the
  40-case oracle check agrees 40/40.

**3. Proved** (`Risch/Exp/Spec/Oracle{Defs,AB,C,D,No}.lean`; no `sorry`; the axiom audit passes
on 4093 declarations).
- Groups A–D were each proved by a fresh-context agent in its own scratch file against
  statements written first (`~/scratch/p11a-no/Statements.lean`). Each statement was copied
  character for character, and each file was verified here (no errors, no `sorry`, only the
  standard axioms):
  - A–B (`OracleAB`): `lvlToRat_lawful`, `intOfG_sound`/`_int`, `polyLogDeriv_prim`/`_exp`,
    `polyPart_add`/`_intMul`, `polyPart_logDeriv_natDegree`;
  - C (`OracleC`): `stripG_not` (any `tp`), `stripG_some`, `stripG_add_C`;
  - D (`OracleD`): `candG_correct` (Lemma 7.3.1, p.251).
- E (`OracleNo`, the assembly, by me):
  - `logDerivO_not`: P9b's `no`/`none` are correct on log towers; no regularity is needed;
  - `logDerivO_yes`;
  - `expLogDerivX_no`: at the base, at a log top **including the extended descent**, and at an
    exp top;
  - `expLogDerivX_yes`;
  - the regularity bridges: `hnc_of_regular`, `hN_base`, `hN_log`, `hN_exp_model` (Thm 5.1.2),
    and `not_radical_of_regular_exp`.
- **Signed-off statements now proved**, under their signed-off names and binders:
  `Risch.Exp.logDerivX_correct`, `Risch.Exp.expLogDerivX_correct`, `Risch.Exp.expLogDerivX_zero`.
- **The extended descent is proved**, so it stays as implemented (the lead's fallback to
  `undecided` is not needed). `notes/paper-notes.md` is updated.
- `notes/lemma-map.md`: rows RISCH-75–77.

**Not done in (3) yet:**
- `expLogDerivX_base_decided` (with `hb`);
- `rdeX`/`runU` soundness and totality (`rdeX_no`, `rdeX_undecided`, `rdeX_ne_err`, `runU_*`),
  `rde_baseChange`, `rdeLog`'s stages (agreement for `boundPrimX`/`cancelPrimStageX`, their specs),
  `derivX_spec`, and the `expLogStage` lemmas;
- then (4), the switch of `risch`, and (5), P11-iff.

## P11a status 3 (2026-11-04): (1) RDEs at a log level below an exp step, the exp fuzz set, (2) Lemma 7.3.1

Lead (2026-11-04): continue P11a in order (1)–(5); after (1), a differential fuzz set on exp towers.

**(1) The RDE at a log level** (`Risch/Exp/LogLevel.lean`, `Risch/Exp/Driver.lean`). No new
signatures: `boundPrim` is P9's signed-off body (Appendix G), and `cancelPrimStage` has P9's
signed-off signature and terminal type (`Rde.SolOut`; a duplicate I had written was removed).
- Stages:
  - `boundPrim`/`boundPrimX` (p.198);
  - `cancelPrimStage`/`cancelPrimStageX` (p.212). A `yes z` is checked (`z ≠ 0 ∧ b = Dz/z`), the
    integral `p` is checked (`Dp = z·c`, `deg p ≤ n`), and each level-below solution is checked
    by substitution.
- Oracles:
  - `intLimOf`: integer limited integration through P10's `limitedIntegrateX`;
  - P9b (`IsLogDerivElt`): `logDeriv0` at `ℚ(x)`, and `logDerivLog`/`stripLog` at a log level
    (no non-simple part, polynomial part in `K`, integer residues, `z₁ = ∏ gcd(d, a − n·Dd)ⁿ`,
    then recursion). It is called through `logDerivO`, by recursion on the log tower. Every
    `yes` is checked.
- `rdeLog`, the RDE at a log level, runs:
  1. weak normalization and the normal denominator (the P8 witnesses, with `Dt = C η₀`);
  2. the bound, whose questions are computed from `(a, b)`;
  3. SPDE;
  4. the terminal step: NoCancel1, `cancelPrimStageX`, or (for `b = 0`) `intPolyPrim`, which is
     IPP followed by one more limited integration for the constant term (`q = acc + v + e·t`).

  The computed `y` is checked by substitution.
- `derivLog`: the log-tower run's integral, when it has no log part.
- `rdeD`'s log case was `err`; it is now `rdeLog`/`derivLog`.
- Tests: `Test/RunULog.lean` (timed 240; about 51 s).
  - Stage forgeries: a wrong `z`, `z = 0`, a wrong `p`, `deg p` above the bound, a wrong
    level-below `s`. Each is rejected, with honest controls.
  - `boundPrimX`, and P9b yes/no at levels 0 and 1.
  - `runU` on `ℚ(x)(log x)(eˣ)`:
    - `∫ log x·eˣ`, `∫ eˣ/x` and `∫ eˣ/log x` are **no**;
    - `∫ (log x + 1/x)eˣ` and `∫ (log² x + 2 log x/x)eˣ` are `int`, and their certificates pass
      `checkTowerIntegral`;
    - a wrong `v` is rejected.
- Scratch only, not in `Test/`: on `ℚ(x)(log x)(log log x)(eˣ)` (level 3), `∫ log(log x)·eˣ` is
  **no** (241 s) and `∫ (log log x + 1/(x log x))eˣ` is `int` (424 s). These are correct but slow
  (the reference-algorithm limit, P14).

**The differential fuzz set on exp towers** (`~/scratch/fuzz-exp/`: `gen.py`, `run.sh`,
`check.py`; seed 11; 41 cases).
- Towers: `ℚ(x)(eˣ)`, `ℚ(x)(e^{x²})`, `ℚ(x)(log x)(eˣ)`, `ℚ(x)(eˣ)(e^{x²})`; 5 cases of each
  kind on each.
- **Elementary by construction:** `f = Dv` with `v = Σ yᵢθⁱ` (`i ∈ {−1, 1, 2}`), sometimes
  `+ c·Du/u`. Expected: `int`, with the certificate passing `checkTowerIntegral`.
- **Non-elementary by construction:** `f = (Dy₀ + η·y₀ + c/(x − a))·θ` with `c ≠ 0`, `y₀` a
  polynomial, `η = Dθ/θ`. A solution `w` of `Dw + ηw = c/(x − a)` one level down cannot exist:
  - a pole of order `k ≥ 1` of `w` at `x = a` gives a pole of order `k + 1` on the left;
  - a polynomial `w` gives a polynomial left side.

  Over `ℚ(x)(log x)` and `ℚ(x)(eˣ)`, comparing coefficients in `log x` (resp. the Laurent
  coefficients in `eˣ`) first reduces to that case.
- **Control:** one deliberately mislabeled case (`D(x·eˣ)` labeled "no"). The checker must
  report it as a MISMATCH.
- **Result before (2)** (the code of (1)): all 40 labeled cases agree, every `int` certificate
  passes, and the control is reported as a MISMATCH. Times are 1–40 s per case.
- **After (2):**
  - seed 11: 40 of 40 agree, control flagged;
  - seed 23: 40 of 40 agree, control flagged (one case rerun alone after a concurrent rebuild
    removed its olean);
  - seed 37, through the repo script `scripts/fuzz_exp.py` (opt-in, not CI; exit 2 if the
    control is not reported): 40 of 40 agree, control flagged, exit 0 (cases 1–40 s).

**(2) The element-form oracle above level 0** (`expLogDerivX`, replacing "`undecided` above
level 0"). This is the signed-off design, `expLogDerivX` (P11 design, "The oracles").
- `lemma731` (Lemma 7.3.1, p.251; the heuristic p.253, with `n = 1` since S31 is the element
  form). `B = max(0, δ(t) − 1) = 0` at both log and exp tops. It returns the unique candidate
  `M` from either of the lemma's branches (`deg q > 0`, or the remainder modulo `l_s·l_n⁻`), or
  "no" (a non-integer candidate, or no solution of the system), or "failed".
- **One deviation from p.253:** Bronstein returns "no solution" for `s = 0`, but S31 allows
  `m = 0`. So `s = 0` is the candidate `M = 0`.
- An integer `M` reduces to `IsLogDerivElt (α − M·η)`:
  - at a log top, by `logDerivLog`;
  - at an exp top, by the new `logDerivExp`. Since `Dz/z = q·η₀ + Dc/c + Σ eᵢ·Dpᵢ/pᵢ`, it
    strips the normal simple part (integer residues) and asks the remainder in `K` as the element
    form one level down.
- **"Failed":**
  - At a log top with `η ∈ k` (`Dt ∈ k`, so `z = c·∏ pᵢ^eᵢ`): `stripLog`, then the element form
    one level down. This is p.252's descent, extended to `α ∉ k`. A randomized check found three
    `undecided` answers that this extension now decides.
  - At an exp top it is `undecided`: the (7.40) case, which needs Ex. 7.1's generalized lemma.
- `α = 0` is decided (`expLogDerivX_zero`).
- Tests: `Test/ElemOracle.lean` (3.8 s).
  - Bronstein's Example 7.3.1: candidate `M = 3`, then residue `1/2`, so **no** with `n = 1`
    (the book's solution has `n = 2`, p.254).
  - Yes instances from both branches at both tops, each checked by `yesOkX`.
  - No instances: a non-integer candidate, a non-integer residue, `θ` in a denominator.
  - The extended descent, the exp-top "failed" exit (`undecided`), `α = 0`, and `logDerivExp`.
- Randomized check (`~/scratch/fuzz-elem/`; 40 cases on `ℚ(x)(log x)` and `ℚ(x)(eˣ)`,
  `η = Db₀`):
  - instances `α = M·η + Dz/z` (expected `yes M`);
  - instances `α = (M + 1/2)·η + Dz/z` (expected `no`: two solutions would make `e^{b₀/2}`
    radical over the level, contradicting the monomial).

  Result: 40 of 40 agree, 0 undecided, 0 wrong. Before the extended descent: 37 agree,
  3 undecided, 0 wrong.
- **E7 moved.**
  - The old E7 question (`α = −1/2`, `η = θ` on `ℚ(x)(eˣ)(e^{eˣ})`) is now decided: a **no**,
    which is correct, since `m = −1/2` is forced at `ℚ(x)`.
  - `Test/RunU.lean` now takes E7 on `ℚ(x)(eˣ)(e^{x²})`: the same RDE shape asks `α = −1/2`,
    `η = 2x ∈ ℚ(x)` at `j = 1`. That reaches the exp-top "failed" exit, and the run cites exactly
    that question. `RunU` takes 73 s (240 budget).

**Names, and a signed-off statement that was false for the code.**
- The oracles now have the signed-off names: `expLogDerivX` (same signature as the draft) and
  `logDerivX : Tower n → Lvl n → LogDerivAns` (complete, as signed off).
  - `logDerivX` is a wrapper over the `Option`-valued producer `logDerivO` that reads `none` as
    `no`. Showing that `none` does not occur on regular log towers is part of
    `logDerivX_correct`.
  - `elemOracle` is `expLogDerivX`.
- **`expLogDerivX_zero` (signed off, no hypotheses) was false for the base code.** `elemForm0`
  answers `undecided` when `η` has zero polynomial and non-simple parts, including at `α = 0`
  (`η = 0`, `η = 1/(x² − 2)`; `#eval` confirmed both).
  - I fixed the **code**, not the statement: `expLogDerivX` decides `α = 0` first at every level.
  - Tests: `Test/ElemOracle.lean`.
  - `elemForm0` itself is unchanged.
- **`expLogDerivX_base_decided` (signed off) looks false as stated; not yet changed.**
  - Its only hypothesis is `¬ IsLogDerivRadical η`. For `η = 1/(x² − 2)` (irrational residues,
    so not radical) and `α = 1`, the oracle answers `undecided` (test in `Test/ElemOracle.lean`).
  - Every caller has `η = Db` (an exp step), and with that the first exit cannot occur. The fix
    under the standing authorization would add `∃ b, η = D b`.
  - That authorization needs a **machine-checked** counterexample, i.e. a Lean proof that
    `1/(x² − 2)` is not a radical's logarithmic derivative. I have not written it yet; it is
    scheduled in (3), before that theorem is proved. Until then the statement stays as signed
    off, and this note records the expected revision.

**Not proved (P11a item (3)):**
- `rdeLog`'s soundness and totality, and agreement for `boundPrimX` and `cancelPrimStageX`.
- `logDerivLog`'s and `logDerivExp`'s `no`.
- `expLogDerivX_correct` (now about `expLogDerivX`) and `expLogDerivX_zero`.
- `derivLog`'s and `derivExp`'s `.none` for an integral with a nonempty log part. That is a proof
  obligation: an in-field antiderivative would make the log part constant.

## P11a status 2 (2026-11-04): items 1–5 (stage lemmas, the P8 stages at an exp level, `j = 0`, the exp step, the drivers)

Lead (2026-11-04): continue through items 1–5 without stopping between them.

**1. The stage correctness lemmas: all eleven proved** (`Risch/Exp/Spec/*.lean`).
- The statements are draft v5's, unchanged, checked character for character.
- Only the three standard axioms.
- The proofs were written by four fresh-context agents, each in its own scratch file importing
  only the stage modules. I verified each independently: `lake env lean`, `#print axioms`, no
  `sorry`.

| file | statements | Bronstein |
|---|---|---|
| `SpecialDenomSpec.lean` | `specialDenomExp_sound`, `_poly`, `_isSome` | Lemmas 6.2.1–6.2.3, Thm 5.1.2 (p.186–190) |
| `BoundSpec.lean` | `expLogDeriv_m_unique`, `boundExp_sound`, `boundExp_isSome` | Lemma 6.2.2, Lemma 6.3.4 (p.189, 200) |
| `CancelExpSpec.lean` | `cancelExpStage_spec`, `cancelExpStage_ne_reject` | p.213, Lemma 5.9.1 |
| `IntExpSpec.lean` | `intExp_spec`, `cancelExpZero_spec`, `cancelExpZero_ne_reject` | p.213, §5.12 |

The agents found some hypotheses unnecessary. The statements are kept as signed off:
- `hη` in `intExp_spec`, `cancelExpZero_spec` and `cancelExpStage_spec`;
- `hb0` in `cancelExpStage_spec`;
- `ha` in `specialDenomExp_sound`.

**2. P8's polynomial stages at an exp level** (`Risch/Exp/PolyStages.lean`).
- NoCancel1: `noCancel1X_agree`.
- Executable witnesses whose passing checks are P8's model checks on the image under any
  differential field hom `φ`: `SpdeEvX.check_map`, `NormalDenomEvX.check_map` and
  `WeakNormEvX.check_map`.
- An executable "no positive integer root" check: `noPosIntRootX_iff`.
- Producers, parameterized by the derivation and the splitting: `spdeWit`, `ndWitG`/`ndWitExp`,
  `weakNormWitG`/`weakNormWit` (Thm 6.1.1's `q`), `splitWitExp`.
- Tests: `Test/ExpPolyStages.lean`.

**3. The `j = 0` element-form decision** (`Risch/Exp/ElemForm0.lean`, `elemForm0`).
- At level 0, `η = Db` always has a nonzero polynomial or non-simple part, so `m` is forced.
  Review 2 L-4's "free `m`" case does not arise at `j = 0`.
- **A bug in my producer, found while proving its `no`.**
  - The fast root finder alone gave a wrong `no` on an input that is in element form: residues
    `1` and `1 + P`, where `P` is the primorial of the finder's primes.
  - The proving agent machine-checked it, kept as `Test/ElemForm0Cex.lean`.
  - Fixed: the fast finder is accepted only when it finds every root of the squarefree `Rq`;
    otherwise the complete `rationalRoots` runs.
- `elemForm0_no` (the `no` is correct) is **not yet proved**. The agent's analysis: the three
  other `no` exits follow from the uniqueness of Hermite's split. That needs a new lemma, that
  Hermite's `g` is proper.
- Tests: `Test/ElemForm0.lean`, covering the P11.10 controls.

**4. The exp step** (`Risch/Exp/ExpStep.lean`, `expLogStage`).
- Hermite with `Dθ = η₀θ`; the residue criterion; the log part (fast path, then `dynGcd`) under
  the exp derivation (`rootSumOfST tp`); the Laurent remainder (`laurentEntryX`).
- Tests: `Test/ExpStep.lean`, including E5 computed by the stage and passing `checkTowerIntegral`.

**5. The drivers** (`Risch/Exp/Driver.lean`).
- **`rdeX`/`derivX`** by recursion on the tower (`rdeD`):
  - base `ℚ(x)`: weak normalization, normal denominator, `boundBaseX`, SPDE, then NoCancel1 or
    polynomial integration;
  - exp levels: weak normalization, normal denominator, `specialDenomExpX` and `boundExpX` with
    `elemOracle`, SPDE, then NoCancel1 / `cancelExpStageX` (+ `intExpX`) / `cancelExpZeroX`.
  - A computed `y` is checked by substitution before it is returned.
- **`runU`:**
  - `stepExpU` at exp steps: `expLogStage`, `rdeX` per Laurent coefficient, `runUcore` on `a₀`;
    a definite `no` wins;
  - `runX` at log steps over log towers;
  - the P11a guard (`isLogBelowExpB`) gives `notYetImplemented` otherwise.
- **`rischU`:** the certificate check, and `unknown (parametricLogDeriv qs)`.
- **P1 proved:** `rischU_undecided_iff`, `rischU_no_iff`, `rischU_int_iff`.
- **P2 and P3 by definition (`rfl`):** `rdeX_exp`, `derivX_exp`, `runUcore_exp`. Every cited
  question is `askAt T' b0 α site bound` with `α` computed by a stage, or a lifted one from a
  recursive call.
- **End to end** (`Test/RunU.lean`, 49 s; each `int` certificate passes `checkTowerIntegral`):
  - `∫ x·eˣ = (x − 1)eˣ`, `∫ e^{2x}`, E5, and `∫ (2x+1)eˣe^{x²}` are `int`;
  - `∫ eˣ/x`, `∫ 1/(eˣ + x)`, `∫ e^{−x²}`, P7.5 §10's `∫ φ` (decided at `j = 0`) and
    `∫ eˣe^{x²}` (CancelExp's no branch) are **no**;
  - **the `unknown` channel (E7):** `Dv + (1/2 − θ/φ)v = 1` on `ℚ(x)(eˣ)(e^{eˣ})` cites exactly
    the degree bound's `α = −1/2` at `j = 1` with bound `0`;
  - a log-above-exp tower gives `notYetImplemented`.

**Not done (P11a remainder; no sign-off needed except where noted):**
- **RDEs at a log level below an exp step** (P9's off-path `boundPrim`, `cancelPrimStage`) are
  not written: `rdeD` answers `err` there. So exp steps over log levels (e.g. `ℚ(x)(log x)(eˣ)`)
  answer `internalError` today.
- **The `j ≥ 1` oracle** (Lemma 7.3.1, p.253): `elemOracle` answers `undecided` there.
- **The `rdeX`/`runU` soundness and totality proofs:** `rdeX_no`, `rdeX_undecided`, `runU_no`,
  `runU_undecided`, `rdeX_ne_err`, `runU_total`, `runU_int_check`. Also `rde_baseChange` (direct,
  U3 (a)), `elemForm0_no`, the `expLogStage` lemmas, and agreement for the base-level twins
  (`noCancel1T`, `boundBaseX`, the SPDE loop).
- **Switching `risch` to `rischU`** and changing `UnknownReason` (both signed off). This needs
  `risch_sound`, `risch_correct_logTower` and `risch_ne_unknown_of_logTower` reproved through
  "`runU = runX` on log towers". Until then the new run sits next to `risch`, which is unchanged.
- **P11-iff** (scheduled, P11.13).

## P11a status 1 (2026-11-04): provenance definitions and the first executable exp-level stages

**Lead (2026-11-04):**
- `IsExpLogDerivElt` is signed off. A test confirms that it is exactly §10–11's element form.
- Do (B), then stop optimizing the reference (P10c status 16).
- Continue P11a: executable exp-level stages with agreement lemmas, then the `rdeX`/`runU`
  exp-branch bodies.

**Merged in `Risch/`** (no `sorry`; only the three standard axioms):
- `Risch/Run/Question.lean`: the provenance definitions:
  - `Tower.prefix`, `lastStep`, `stepAt`, `IsLogBelowExp`;
  - S31 `IsExpLogDerivElt`;
  - `Site`, `PLDQ`, `PLDQ.Holds`, `askAt`, `PLDQ.lift`;
  - lemmas: `askAt_holds`, `lift_holds`, the prefix and step lemmas.
- `Risch/Exp/Stages.lean`:
  - the model `ExpLogDerivAns`, `yesOk`, `ordT`, `alphaSD`, `specialDenomExp` (p.190) and
    `boundExp` (p.200);
  - executable twins on `Frac K`/`Poly K`;
  - **proved agreement:** `specialDenomExpX_agree`, `boundExpX_agree`, with `ordX_eq`,
    `ordTX_eq`, `alphaSDX_eq`, `yesOkX_eq`, `toRF_num_denom`.
- `Risch/Exp/Cancel.lean`:
  - `Ans3` (with `Spec`, which requires nonempty `undecided` lists, and `all`, `map`), `SolOutU`;
  - the model `cancelExpLoop`, `cancelExpStage` (p.213), `intExp` (U4) and `cancelExpZero`
    (§5.12), and executable twins;
  - **proved agreement:** `cancelExpLoopX_agree`, `cancelExpStageX_agree`, `intExpX_agree`,
    `cancelExpZeroX_agree`, with `implicitDeriv_C_mul_X_pow`.

**Tests** (each with negative controls):
- `Test/Question.lean`:
  - the element-form check;
  - a question that holds and one that does not;
  - a lift that keeps truth;
  - towers that are, and are not, P11a towers.
- `Test/ExpStages.lean`: E1's and E3's data through the executable stages; a forged `yes` and a
  zero witness are rejected.
- `Test/ExpCancel.lean`: honest controls; the bound; the H-2 `undecided` handling; six forgeries
  rejected (a lying level-below RDE, a wrong `m`, `z = 0`, a wrong `q`, a lying `deriv`).

Full suite passed before the merge.

**Next (no sign-off needed):**
- the stage *lemmas* for these bodies (`specialDenomExp_sound`, `boundExp_sound`,
  `cancelExpStage_spec`/`_ne_reject`, `intExp_spec`, `cancelExpZero_spec`/`_ne_reject`, still
  `sorry` in the draft);
- executable weak normalization, normal denominator, SPDE and NoCancel1 at an exp level;
- the `j = 0` element-form procedure;
- the exp step (`expLogInputs`, …);
- then the `rdeX`/`runU` exp-branch bodies (P2/P3 by definition).

## P10c status 16 (2026-11-04): option (B) done; the reference algorithm's optimization stops here

Lead (2026-11-04): do (B), then (A2). On learning (A2)'s obstacle, the lead decided: **stop
optimizing the reference algorithm after (B)**, and don't pursue (A1) or (A2). The reference only
needs small and medium inputs; big inputs are the post-exit fast producer's job (P14, per the P1
decision).

**(B), implemented** (branch `perf-b`): one Hermite run per stage.
- New functions: `logInputsH`, `logRemH`, `logStageTailH`, `logStageFastH` and `logStageBH`. They
  take the Hermite result (and `v₀`) as arguments.
- `logInputs`, `logRem`, `logStageTail`, `logStageFast` and `logStageB` are these applied to
  `hermiteReduceM`, **by definition** (`logStageB_eq` is `rfl`). So no statement changes.
- Before (B), the normalization of `f` inside Hermite ran three times per stage (`logInputs`,
  `logRem`'s `v₀`, and the `ok` result); now it runs once.
- Proof edits: unfolding through the `H` variants (`rw [logStageB_eq]`, `erw`) in `RischSound`,
  `IntCheck`, `LogStageBase`, `LogStageTotal` and `RemPolySpec`.

**Fuzz, the four slow cases** (900 s cap; `~/scratch/fuzz-B/results.txt`):
- **case 17 now answers `integral`, correctly, in 759 s** (no answer within 900 s before);
- cases 10, 11 and 26 still give no answer in 900 s. Their time is in building and normalizing
  the integrand over `ℚ(x)` (status 15).

**(A1)/(A2): not pursued.** (A2) would not have left the generic statements untouched, as status
15 claimed. If `Lvl (n+1)` normalized with a different gcd, its `Field` instance would no longer
be definitionally `Frac (Lvl n)`'s, and the generic `Frac K` statements would stop applying at the
levels unless the routine became a parameter of `Frac`. That is (A1)'s binder spread: by grep, up
to 312 declarations in 23 files.

**README:** the known-limits paragraph now names the slow inputs, and says that the fast producer
(P14) addresses them.

## P10c status 15 (2026-11-04): where cases 10, 11, 17 and 26 spend their time; options (not implemented)

Lead (P11.15 item 2): profile, and propose options in the same pattern (fast path, strong check,
proved fallback); report, don't implement. Scratch: `~/scratch/prof4/P*.lean`, `P*.out`, each
stage timed with `IO.monoMsNow`, all four run in parallel.

**Case 17** (finished):

| stage | time |
|---|---|
| building `f` and `normalizeR f` (`num` degree 9, `den` degree 8 over `ℚ(x)`) | **245.6 s** |
| `yun`, `specialPart`, `bezout`, `hlist` | 5.2 s, 0.1 s, 0.1 s, 0.5 s |
| `hermiteReduceM`, whole | **249.3 s** (its own `normalizeR` of `f`) |
| `rtResultantF` | 0.7 s |
| `logPartF` (fast path; accepted: one root sum) | 14.9 s |
| `rootOkG` | 1.8 s |
| the remainder check (`logRem`, `Frac` arithmetic) | **249.2 s** |

**Cases 10, 11 and 26:** no stage finished in **22 minutes**. The first timed stage is "build `f`
and `normalizeR` it", the same operation that takes 246 s on case 17. Stopped.

**Diagnosis.** The time is no longer in the resultant (status 13) or `dynGcd` (status 14). It is
in **`Frac` normalization at level 1**: every `Frac (Lvl 0)` operation calls `RatFn.normalizeR`,
i.e. `gcdU` over `ℚ(x)[t]`. That is Euclid over `ℚ(x)`, with the same coefficient swell: the gcd
is small, the remainders are not. Each case pays it at least three times (building `f`, Hermite's
first normalization, the remainder check), and the integrands of cases 10, 11 and 26 are larger.
Building `f` from its parts is part of the test input, but a user's `f : Lvl 1` would be built the
same way.

**Options, in the pattern fast path, strong check, proved fallback:**
- **(A) A fast gcd for `ℚ(x)[t]`, used by `normalizeR`.**
  - *Fast path:* clear denominators; compute the gcd over `ℚ[t]` at several `x`-values;
    interpolate in `x` (Brown's dense evaluation gcd); make the result monic.
  - *Strong check:* `g` monic, `g ∣ num` and `g ∣ den` by exact division, and
    `res_t(num/g, den/g) ≠ 0`, computed by `FastResultant` (fast). A nonzero resultant gives
    `IsCoprime`, so `g` is the monic gcd.
  - *Fallback:* `gcdU`.
  - *Proof:* `gcdF_eq : gcdF a b = gcdMonic a b`, from the check, Mathlib's resultant and
    coprimality lemmas, and `gcdU_eq`. Then `normalizeR_eq`, and every statement, are unchanged.
  - **Obstacle (needs your decision):** `Frac K` is generic in `K`, and the fast path needs
    `K = Frac K'` (as the resultant did). Two ways to dispatch:
    - **(A1)** a lawful class `FastGcd K` used by `RatFn.normalizeR`. Its binder reaches every
      generic `Frac` statement, which is much wider than `FastResultant`'s 26.
    - **(A2)** carry the gcd routine in `LevelData` (with its law), and have `Lvl (n+1)` use a
      `Frac` variant whose normalization takes that routine. This **changes S11** (`Frac`'s
      operations); the generic statements are untouched.
  - Estimate: 500–900 lines for the routine and `gcdF_eq`, plus the dispatch.
- **(B) Fewer normalizations** (local, no statement change):
  - the remainder check normalizes the full `f − Dv₀ − …` in `Frac`; it could test
    polynomiality on `(a/d − log part)` with the already-reduced `a/d` (smaller degrees);
  - Hermite re-normalizes an `f` that is already reduced (a `Frac` value is reduced by
    definition, so `normalizeR` could be skipped there, with the `IsReduced` proof in hand).

  This saves about two thirds of case 17's time, but not the cost of building `f`, and leaves
  cases 10, 11 and 26 dominated by it.
- **(C) Leave it:** README states the limit.

**Recommendation:** (B) now (cheap, local, proved), and (A2) after your decision. (A2) keeps every
generic statement, at the cost of an S11 change; (A1) keeps S11, at the cost of the binder
spread.

## P10c status 14 (2026-11-04): the fast root-sum path (lead's P11.13 item 4)

**Implemented** (branch `dyngcd-fast`; `Risch/Run/Run.lean`):
- **`logPartF`** (unverified): `logPartB`'s rational logs, and for each factor `Rᵢ` a root sum
  from the **subresultant PRS** of `d` and `a − z·B` over `K[z]` (`subresPRS`, Collins). It takes
  the member of `t`-degree `m`, where `m` is `Rᵢ`'s multiplicity in `R` (Lazard–Rioboo–Trager),
  reduces it mod `Rᵢ`, and makes it monic.
- **`logStageB`** tries `logStageFast` first, and accepts its result only if every root sum passes
  `rootOkG` **and the remainder is a polynomial**. Otherwise it runs `logStageTail`, the
  signed-off body (`logPartB`, `dynGcd`).
- **Why the extra remainder check:** `rootOkG` alone does not imply that `S` is the gcd, and the
  totality proofs need that (`rootSumsB_root_gcd`). `Test/LogPartFast.lean` shows a wrong `S`,
  whose evidence `rootSumOfS` recomputes, that passes `rootOkG` but leaves a non-polynomial
  remainder. With both checks, a fast result is only ever an `ok`, so `logStage_ne_err` and
  totality hold unchanged.

**Statements:**
- No signed-off statement changes, and no headline changes.
- One internal lemma, `logStage_ok_data`, has a weaker first conjunct: the log part comes from
  `logPartB` **or** `logPartF`.
- New lemmas: `logStageFast_spec`, `logPartF_logs`, `logPartF_logs_ne_zero`,
  `logStage_ok_logs_ne_zero`, and `ratLogs_ne_zero` (factored out of `logPartB_logs_ne_zero`).
- Proofs patched: `logStage_no_cond`, `logStage_ok_cond`, `logStage_ne_err`, `logStage_base_ok`
  and `runX_int_check_aux`.

**Test** `Test/LogPartFast.lean` (timed, budget 400 s; about 105 s):
- on case 21, the fast result is accepted: one root sum, passing `rootOkG`, with a polynomial
  remainder;
- negative controls: a perturbed `S` fails `rootOkG`, and the wrong-`S` case above fails the
  remainder check;
- `risch` answers `integral` on case 21.

**Fuzz, the five slow cases** (900 s cap; `~/scratch/fuzz-0506/results.txt`):
- **case 21 now answers `integral`, correctly, in 57 s** (no answer within 900 s before);
- cases 10, 11, 17 and 26 still give no answer in 900 s.

**Profile of case 10:** `logInputs` (Hermite and the resultant) did not finish in 15 minutes.
Its denominator has repeated factors (`(t − x)²`, `(t² + 1)²`), so Hermite does real work over
`ℚ(x)`. The bottleneck there is upstream of the log part, a different one from case 21's. Cases
11, 17 and 26 were not profiled.

## P10c status 13 (2026-11-04): `FastResultant` (lead's decision 1), and the next bottleneck

**Lead's decision 1 (2026-11-04):** approve the fast resultant, "as a separate lawful class (e.g.
`FastResultant`) with its correctness law, not an extension of `ToRat` (`ToRat`'s safety rests on
any reader being harmless; a resultant routine must be correct)". The instance for `Frac K'` is
evaluation at `x`-values over ℚ (fixed-size resultants, which commute with evaluation), plus
interpolation with a proved `x`-degree bound. Do it first, then re-run the five slow fuzz cases
and profile any still slow. Branch `fast-resultant`.

**Implemented** (`Risch/Run/FastResultant.lean`; axioms: `propext`, `Classical.choice`,
`Quot.sound`):
- **`class FastResultant (K) [Field K] [DecidableEq K]`**: a routine `res` and its law `res_eq`,
  stating `res f g m n = Poly.resultantMN f g m n` when `deg f ≤ m` and `deg g ≤ n`.
- **Instances:**
  - `FastResultant ℚ`: `Poly.resultantMN` itself.
  - `FastResultant (Frac K)` for `K` of characteristic 0 with a `FastResultant K` (`fracRes`).
    It works in four steps:
    1. clear denominators with a common denominator `L` (`commonDen`; **checked** by `clearOk`:
       `L ≠ 0` and `num·(L/den) = clearNum·den` for every coefficient, with
       `Poly.resultantMN` as the fallback when the check fails);
    2. take resultants over `K` (by `FastResultant.res`) at `x = 0, …, D`, where
       `D = n·deg_x F + m·deg_x G`;
    3. interpolate;
    4. rescale by `L_f^{−n}·L_g^{−m}`.
  - `FastResultant (Lvl n)` by recursion (`lvlFastRes`, as `lvlToRat`).
- **Proved:**
  - `natDegree_det_le_sum` (a determinant's degree is at most the sum of column bounds);
  - `natDegree_resultant_le` (the cleared resultant has degree ≤ `n·dF + m·dG`);
  - **`fracRes_eq`** (the law), through Mathlib's `resultant_map_map`, `resultant_C_mul_left/right`
    and `Lagrange.eq_interpolate_of_eval_eq`;
  - `rtResultantF_eq : rtResultantF a B d = rtResultantM a B d`.
- **Wiring:** `logInputs` computes `R` by `rtResultantF`. `logInputs_res` and `logStage_no_cond`
  each gain one rewrite by `rtResultantF_eq`; no other proof changes.
- **Statement change (binder only; lead's decision):** `[FastResultant K]` is added to the **26
  generic declarations that reach `logInputs`**, and only to them. They are:
  - `logInputs`, `logStageB`, `logStage`, `stepRunG`;
  - `logInputs_res`, `logInputs_eval_zero`, `rtResultantM_deg_zero`, `logInputs_deg_lt`,
    `logInputs_den_monic`, `logInputs_R_ne`;
  - `logPart_data`, `logPartB_logs_ne_zero`, `logPartB_roots_ok`, `logPartB_isSome_gen`,
    `logRem_mem_range_gen`;
  - `logStage_no_cond`, `logStage_no`, `logStage_ok_cond`, `logStage_ok`, `logStage_ok_data`,
    `logStage_ok_eq`, `logStage_ok_eq_int`;
  - `stepRunG_no`, `stepRunG_int`, `stepRunG_int_eq`, `stepRunG_total`.

  The list was produced by a `MetaM` scan of every `Risch` constant whose type mentions
  `FastResultant` (`~/scratch/fastres/binders.lean`). A first, wider attempt put the binder on
  section `variable` lines, and the scan showed that it then also reached `dynGcd`, `unitTest`,
  `rootSumsB` and others that never call `logInputs`. Those were narrowed back, and
  `ippLoop_spec` has `omit [FastResultant K] in`. **The `Lvl n` headlines are unchanged**
  (`Risch/Run/Headline.lean` and `risch_sound` are untouched; the instance is found).
- **Tests** (`Test/FastResultant.lean`, timed, budget 120 s; 28 s):
  - agreement with `Poly.resultantMN` over `ℚ(x)` and over `ℚ(x)(t)` (where the inner resultant
    is itself `fracRes`), including zero, constant, common-factor and zero-coefficient inputs,
    sizes above the degrees, and `m = n = 0`;
  - **negative controls**: `clearOk` rejects `L = 0` and an `L` missing one denominator factor
    (three forgeries), and accepts a multiple. With one evaluation point fewer than `D + 1`, the
    result is **wrong** on an input where the bound is attained (`x`-degree 4), so the bound is
    not slack;
  - case 21's resultant: `R(2) = 0` (a residue), `R(3) ≠ 0`.
- **Full suite** (`scripts/fullsuite.sh`, `JOBS=6`): `suite passed`, exit 0. Every test passed:
  64 parallel, 6 timed, `Test/FastResultant.lean` 28.2 s.

**Speed.** Case 21's twelve resultant evaluations take **0.69 s** (about 40 minutes before), and
give the same values as the prototype of status 12. `logInputs` on case 21 takes **7 s** in all,
most of it Hermite.

**Fuzz re-run** (the v0.5 reviewer's 39 inputs, on `fast-resultant` at `e63d39a`, one file per
input, 900 s cap; `~/scratch/fuzz-0505/results.sorted.txt`): **the same answers as on
`67ef20a`.** 34 of the 39 inputs answered, all correctly, as before; no wrong answer and no
`unknown`. **Cases 10, 11, 17, 21 and 26 still give no answer in 900 s.**

**Profile of case 21 after the fix** (`~/scratch/fastres/prof21b.lean`, `prof21c.lean`):

| stage | time |
|---|---|
| `logInputs` (Hermite and `R`) | 7.2 s |
| `readMonic`, `sqfreeQ`, rational roots (`2`, `−1/2`) | 50 ms |
| the two rational logs (`gcdU d (a − c·B)`) | 50 ms, 86 ms |
| `restQ`: the cubic factor of `R` (algebraic residues) | 1 ms |
| **`dynGcd`** over `ℚ(x)[z]/(cubic)` on `(d, a − z·B)` (`t`-lengths 7, 6) | **> 19 min** (stopped; a second run, step by step, below) |

Inside `dynGcd`, the Euclidean remainder steps over `K[z]/(R)`, `K = ℚ(x)`:
- step 0: 0.23 s, the remainder's coefficients go from `x`-degree 2 to **8**;
- step 1: 31.8 s, `x`-degree **21**;
- step 2: did not finish in **14 minutes** (stopped; the run's 15-minute total minus steps 0–1).

This is the same coefficient swell as the resultant's (status 12), now in the log-part
producer's dynamic-evaluation gcd. Cases 10, 11, 17 and 26 were not timed. Each contains
root-sum terms such as `1/(t² − 2)`, whose residues are irrational, so each runs the same
`dynGcd` path. Case 26 (not elementary because of its polynomial part `t/(x − 1)`) reaches IPP
only after the log part.

**A fix is not a swap.** `dynGcd`, `unitTest` and `rootSumsB` are the (b′) producer. Its outputs
are checked (`rootOkG`), so soundness does not depend on it, but **totality** does. `dynGcd_spec`,
`dynGcd_ne_fail` and `rootSumsB_isSome` (Appendix I v2) are proved about this code. Options
(none implemented):
- (a) compute `S = gcd_t(d, a − z·Dd)` over `K[z]/(R)` from **subresultants** (Lazard–Rioboo–
  Trager: the subresultant of degree `i` of `d` and `a − z·Dd`, reduced mod the factor `Rᵢ`).
  These are fixed-size determinants, so the evaluation/interpolation of this status applies.
  The totality proofs would need rework (the `.split` branch is replaced), so it needs your
  sign-off.
- (b) keep `dynGcd`, but run it on images: evaluate `x` at a few points, compute `S` over
  `ℚ[z]/(R)` at each, and interpolate. This is unverified and checked afterwards by `rootOkG`, so
  soundness is safe, but proving totality is harder.
- (c) leave it (README).

The README's known-limits paragraph is updated (resultant fixed; `dynGcd` named as the remaining
bottleneck).

## P11 design: the exponential case (draft for sign-off, 2026-11-04)

**Status: draft v4.** P11.2–P11.4, P11.6's failure table and P11.9's failure table describe v1/v2
and are **superseded** (review 2 M-2). The current statement list is P11.11 item 6, the current
failure table is P11.12's, and the draft is Appendix J (v4).

Overnight item 4 (lead, 2026-11-04). Draft file: `~/scratch/p11/Draft.lean` (Appendix J;
elaborates against `main` at `67ef20a`, `sorry` only there). Sources: Bronstein's printed pages,
checked against the page images (extraction `~/scratch/p11/bronstein-exp.md`, which lists every
OCR/image disagreement and five misprints in the book). **Not signed off; nothing implemented.**

### P11.1 Scope: split into P11a and P11b

At an exp step `θ` over `k` (`Dθ/θ = Db ∈ k`), IntegrateHyperexponential (p.163) needs:
- Hermite;
- the residue exit and log part;
- then, for each nonzero Laurent exponent `i`, the **non-parametric** RDE `Dv + i·Db·v = aᵢ` over
  `k` (p.162, Thm 5.9.1);
- `a₀` goes to `down` (p.136).

No limited integration is needed at the exp level. Parametric exp pieces (LimitedIntegrate over an
exp level, the parametric Liouvillian cancellation (7.23), pp.241–242) are needed **only when a log
step lies above an exp step**: there, IPP's oracle is limited integration over the exp level.
Hence:
- **P11a: `T.IsLogBelowExp`**, i.e. no log step above an exp step: `ℚ(x)(log…)(exp…)`. This
  covers the exit's per-example theorems (the Gaussian, `exp(x)/x`, `exp(x)(1 + x)`, all on
  `ℚ(x)(θ)`) and both P7.5 controls (§10, §12).
- **P11b: log above exp**: the parametric exp stages and LimitedIntegrate over an exp level
  (Thm 7.2.1, Cor. 7.2.1 give the denominator and bound; no new oracle, extraction §6). Until
  P11b, such towers keep `notYetImplemented` (U2).

### P11.2 The run on an exp step (trace, pp.160–163, 181–213)

| step | stage | source | new or reused | oracles |
|---|---|---|---|---|
| 1 | Hermite in `k(θ)`, `η = Db·X` (special part = `θ`-powers) | Thm 5.3.1 | **reused** (P4 `hermiteReduceM`, any `η`) | — |
| 2 | residue exit, log part, `R = res_θ(d, a − z·Dd)` | Thm 5.6.1, (b′) producer | **generalized**: `expLogInputs`, `logPartE`, `expLogRem` (P10c's code fixes `η = C η₀`) | — |
| 3 | the remainder is in `k[θ, θ⁻¹]` | Thm 5.6.1, (5.1) p.131 | new: `laurentEntryX`, `expLogRem_laurent` | — |
| 4 | for each `i ≠ 0`: `rdeX (i·Db) aᵢ` | Thm 5.9.1, p.162 | new: `rdeX` (below) | RDE one level down |
| 5 | `a₀` → `down` | p.136 | reused (`runX`) | — |

**The RDE driver `rdeX` over `Lvl n`** (Ch. 6, p.181), by the top step of `Lvl n`:

| stage | base `ℚ(x)` | log level (primitive) | exp level |
|---|---|---|---|
| weak normalization, normal denominator | P8 | P8 | P8 |
| special part | P8 `special_prim` | P8 `special_prim` | **new** `specialDenomExp` (p.190); oracle when `ν_θ(b) = 0` |
| degree bound | P8 `boundBase` | P9 off-path `boundPrim` (p.198; oracles: integer limited integration one level down, P9b) | **new** `boundExp` (p.200); oracle when `deg a = deg b` |
| SPDE | P8 | P8 | P8 |
| no cancellation | P8 NoCancel1/2 (`D = d/dx`) | P8 NoCancel1 | P8 NoCancel1 (`deg b ≥ 1`; NoCancel2/3 do not apply, p.208) |
| cancellation | — | P9 off-path `cancelPrimStage` (p.212; oracles: P9b, in-field integration, RDE one level down) | **new** `cancelExpStage` (p.213; oracle on `b ∈ k*`; in-field integration in `k(θ)`; RDE one level down) and `cancelExpZero` (`b = 0`, §5.12) |

**The oracles** (all on `Lvl n`, by recursion on the tower, witness-passing):
- `expLogDerivX T η α` (**new**): is `α = m·η + Dz/z`, `z ∈ (Lvl j)*` (S31, the element form)?
  - **`j = 0`: decided.** At `ℚ(x)`, `Dz/z` is proper with integer residues. So the polynomial
    parts fix `m` (a linear equation over `ℚ[x]`). Then the proper part of `α − m·η` must have
    integer residues (P9b at level 0).
  - **`j ≥ 1`:** Lemma 7.3.1 (p.251) at the top generator of `Lvl j`. It gives "no", or a unique
    candidate `s ∈ ℚ`. A non-integer `s` gives "no", since the element form has `n = 1` and `m` is
    unique (Lemma 6.2.2, p.189). An integer `s = M` reduces to `IsLogDerivElt (α − M·η)` in
    `Lvl j`: P9b at a log level, or this oracle at an exp level.
  - p.253's "failed" exit (`z ∈ k`) is **`undecided`**, except for the p.252 descent at a
    primitive top generator when `α, η` lie one level down (then recurse).
- `logDerivX` (**P9b**, §5.12 p.176, Ex. 4.2 p.126): `IsLogDerivElt α` on log towers. Complete:
  simple-ness, integer residues, residue reduction, then the polynomial part in the level below.
- `derivX` (**new**, §5.12 pp.175–176): is `γ = Dv`, `v ∈ Lvl n`?
- `limitedIntegrateX` (P10), only at log levels. On a P11a tower every log level is a log tower.
- `rdeX` itself, one level down.

**What `unknown` means now.** An `undecided` answer at a bound stage (pp.190, 200) is handled in
two parts:
1. The run **continues** with the "no" value of the bound, `n₀`. If that finds a solution, it is
   used (the recovery direction of the stage lemmas holds for any answer). If it ends in "no",
   the answer is `unknown (parametricLogDeriv j α n₀)`, citing the first undecided question; see
   U1 for nested ones.
2. Following P7.5 §8.4, the run first finishes the other coefficients `i` and `a₀`. A definite
   "no" there answers `notElementary`, independently of the question.

An `undecided` answer at CancelExp's question (p.213) cites `b` the same way. Its "no" branch needs
the inner RDE's uniqueness, so the run cannot continue there and reports `unknown` directly.

### P11.3 Definitions for sign-off

1. **S31** `IsExpLogDerivElt η α`, `ExpLogDerivAns` (`yes m z` checked, `no` must be correct,
   `undecided` claims nothing) and `ExpLogDerivAns.Correct`.
2. `ordT`, `alphaSD`, `specialDenomExp` (p.190, with `ν_θ(0) = +∞` handled), `boundExp` (p.200,
   with `deg 0 = −∞` for `b` and `c`), `cancelExpStage` and `cancelExpZero` (p.213, §5.12), and
   `SolOutU` (`sol | no | undecided | reject`).
3. `Tower.IsLogBelowExp` (the P11a class), `Tower.prefix`, `Tower.stepAt`, and `Question`
   (`Σ j, Lvl j × Option ℕ`).
4. `RdeOutX`, `rdeX`, `logDerivX`, `derivX`, `expLogDerivX`: the driver and the oracles.
5. `expLogInputs`, `logPartE`, `expLogRem`, `laurentEntryX`, `expLogStage`, `stepExpX`: the exp step.
6. **Changes to signed-off definitions:**
   - `RunResG` gains `undecided (q : Question)`;
   - `runX` gets an exp branch (`stepExpX`);
   - `risch` maps `undecided` to `UnknownReason.parametricLogDeriv` (with `IsExpStepAt` checked)
     and runs on P11a towers (`isLogB` becomes an `IsLogBelowExp` test).

   S17 is unchanged, except as U1/U2 decide.

### P11.4 Statements (Appendix J; `sorry`)

- **Stage lemmas (model level, generic `k`):**
  - `expLogDeriv_m_unique` (Lemma 6.2.2);
  - `specialDenomExp_sound` (exact given a decided, correct answer; recovery for any answer);
  - `specialDenomExp_poly`;
  - `boundExp_sound` (Lemma 6.3.4);
  - `cancelExpStage_spec` and `cancelExpZero_spec` (each "no"-type hypothesis conditional on its
    branch, as `cancelPrimStage_spec`);
  - `expPoly_eq` ((5.16)/(5.17)) and `expPoly_no` (Thm 5.9.1's "no", with `ConstantsAlgClosed`
    as P5's decision A).
- **On `Lvl n`:**
  - `rde_baseChange` (RDE solvability unchanged by the constants' base change to `MO C n`);
  - `rdeX_sol`, `rdeX_no`, `rdeX_no_model`, `rdeX_ne_err`;
  - `logDerivX_correct`, `derivX_none`, `derivX_some`, `expLogDerivX_correct`,
    `expLogDerivX_base_decided`;
  - `expLogStage_ne_err`, `expLogRem_laurent`, `laurentEntryX_isSome`, `stepExpX_total`.
- **Headlines (P11a):**
  - `risch_unknown_sound`, the §9-item-4 corollary, stated prominently: an unsolvable cited
    element-form question implies `¬ HasElementaryIntegralAnyConstants`;
  - `risch_ne_internalError_of_logBelowExp`, which also excludes `notYetImplemented`;
  - `risch_unknown_spec'` (`unknown` only as `parametricLogDeriv`);
  - `risch_ne_unknown_of_baseExp` (complete on `ℚ(x)(θ)`).

  `risch_sound` and `risch_correct` keep their signed-off statements; P11 must reprove them with
  the exp branch.
- **Not yet stated** (U1): the full §8.4 iff, which needs the cited RDE as data.

### P11.5 Open design questions (asked of the lead)

- **U1, several undecided questions.** The corollary is sound when a single undecided question
  was answered with its "no" bound. If the continuation meets a second one, the corollary needs
  *both* to be unsolvable. Options:
  - (a) **recommended**: `parametricLogDeriv` cites a **list** of questions (an S17 change), with
    the corollary "all unsolvable ⇒ not elementary";
  - (b) cite the first only, and stop (report `unknown`) at a second;
  - (c) cite the first, and state the corollary relative to a run-computed list.

  The full iff (§8.4) also needs the cited RDE `(a, b, c, n₀)` as data: a run-computed
  `openInstance T f` (a new definition) in a statement of the form
  `risch T f = .unknown r → ∃ inst, openInstance T f = some inst ∧ (Elementary ↔ …)`.
- **U2, log above exp until P11b:** keep `notYetImplemented` for those towers only (recommended),
  or do P11a and P11b together before removing it (Q2's condition).
- **U3, `rde_baseChange`:** proved directly (linear disjointness of `C` and `Lvl n` over `ℚ`,
  as in `paramAns_spec`'s spanning proof), or obtained by running the stage lemmas in `MO C n`,
  as P10 did with `pipeline_spec` (larger, but reuses the existing pattern).
- **U4, CancelExp's first branch** (extraction §5 [note] (b)): the book leaves `p` up to a
  constant. The draft makes `q` itself the witness, checked by substitution, so no
  normalization of `p` is needed.
- **U5, the p.253 misprint** (branch 1 swaps `N` and `M`): the design follows the text,
  `c = M/N`.

### P11.6 Pre-sign-off checklist (CLAUDE.md), results

**1. Rule 9c table** (every input of every new stage and oracle):

| stage / oracle | input | kind |
|---|---|---|
| `specialDenomExp` | `a, b, c` | problem data (from the previous stage) |
| | `ans` | **witness**: `yes m z` is checked (`Correct`); `no` comes only from a proved oracle; `undecided` claims nothing |
| `boundExp` | `a, b, c`; `ans` | problem data; **witness**, as above |
| `cancelExpStage` | `b, c, n` | problem data |
| | `ansb` | **witness** (as above) |
| | `intAns` (`q`) | **witness**, checked by substitution |
| | `rde` | oracle; each `some s` is checked; `none` only from the proved `rdeX` |
| `cancelExpZero` | `rde`, `deriv` | oracles, as above |
| `rdeX` | `f, g` | problem data |
| | its stages' witnesses (P8's `WeakNormEv`, `NormalDenomEv`, `SpdeEv`, …) | **witnesses**, each checked |
| `expLogDerivX` | `η, α` | problem data: `η = D b` from the step, `α` computed by the stage (`alphaSD` or `−lc b/lc a`) |
| | Lemma 7.3.1's candidate `s` | computed |
| | the final `z` | **witness**, checked |
| `logDerivX`, `derivX` | `α`, `γ` | problem data; `some` outputs are witnesses, checked |
| `expLogStage` | `f` | problem data; the factor source `Rs` is a witness, checked by `factorWitnessOk` (as P10c) |
| `laurentEntryX` | the remainder | computed by `expLogRem` |

No stage takes a sub-problem instance as input. The questions are computed from `(a, b)` by the
stage itself, as P7.5 §8.2 requires (review 2's R3 forgery: a certificate for the wrong question).

**2. Degenerate settings** (machine-checked where noted, `~/scratch/p11/Degenerate.lean`, 0
errors):

| setting | where | result |
|---|---|---|
| `c = 0` | `boundExp` | bound `0`, or `m` after a "yes `m`" (homogeneous solutions; checked: `= 3` for `yes 3`, `= 0` for `no`) |
| `b = 0` | `boundExp` | no question asked (`= 2` for `deg c = 3`, `deg a = 1`; checked); the `b = 0` RDE goes to `cancelExpZero` |
| a "yes" in a non-cancellation case | `boundExp` | ignored (checked) |
| `undecided` | every stage | **vacuously `Correct`** (checked), so every forward direction excludes it explicitly (`specialDenomExp_sound`, `boundExp_sound`; `cancelExpStage_spec` returns `.undecided`) |
| `η = 0` (`θ′ = 0`, irregular) | S31 | `IsLogDerivRadical 0` holds (checked), so `m` is not unique; every lemma assumes `¬ IsLogDerivRadical η`, from the step's regularity (Thm 5.1.2) |
| `c = 0` | `specialDenomExp` | `ν_θ(0) = +∞`: `n = 0` and `N = max(0, −ν_θ(b))` (in the definition) |
| `b = 0` | `specialDenomExp` | no question (`b ≠ 0` is in the branch condition) |
| `t ∣ a` | `specialDenomExp` | excluded by `hat` (`a(0) ≠ 0`); P8's normal denominator gives `a` coprime to special polynomials |
| zero witness `z = 0` | S31 | excluded by `yes`'s `Correct` (`z ≠ 0`) |
| `i = 0` | Thm 5.9.1 | no RDE (`0 ∉ s`), since `a₀` goes to `down` |
| characteristic `p`, the zero derivation | — | excluded by `[CharZero k]`; the zero derivation makes `η = 0` (above) |
| inputs outside the call-site shape | `boundExp` with `deg c` arbitrary | the lemma is stated for any `c` |

*Not machine-checked yet:* the forgeries of the new witnesses (a wrong `(m, z)`, a `q` for
CancelExp's first branch failing substitution, an RDE `some s` that is not a solution). They are
P11a implementation tests, with the controls of P7.5 §10, §12.

**3. Honest-input controls** (each "no" exit; owed as tests at implementation):
- `∫ eˣ(1 + x)` must not reach `no`: `Dv + v = 1 + x` gives `v = x`.
- At `θ = eˣ`, `α = −1` (Example 6.2.1, p.190) must be decided **yes** with `m = −1`.
- Example 6.3.3 (p.201): `α = −1/x²` must be decided **no** (polynomial part `0`, and the proper
  part has a non-integer residue).
- P7.5 §12's control `α = 1` must be decided **yes** with `m = 1`.

**4. No unstated signatures:** every stage and oracle above has a stated lemma (§P11.4). The
bodies of `rdeX`, `logDerivX`, `derivX`, `expLogDerivX`, `cancelExpStage`, `cancelExpZero` and
`stepExpX` are `sorry` in the draft (as P9's `cancelPrimStage` was); their behaviour is fixed by
the lemmas and the trace.

**5. Path coverage** (IntegrateHyperexponential on P11a towers, by hand; no executable test yet):

| input | path | expected |
|---|---|---|
| `∫ x·eˣ` on `ℚ(x)(θ)` | Hermite trivial; no log part; `i = 1`: `Dv + v = x`, base `rdeX` (boundBase, SPDE, NoCancel): `v = x − 1` | `integral` |
| `∫ eˣ/x` | `i = 1`: `Dv + v = 1/x`; normal denominator `h = x`, then no polynomial solution | `notElementary` |
| `∫ e^(−x²)` (`Dθ = −2x·θ`) | `i = 1`: `Dv − 2x·v = 1` has no solution (H6c) | `notElementary` |
| P7.5 §10: `∫ φ` on `ℚ(x)(θ)(φ)`, `Dφ = (1/2 − 1/θ)·φ` | `i = 1` at `φ`: `rdeX` at the exp level `ℚ(x)(θ)`; `specialDenomExp`; `boundExp` asks `−1/2` at `j = 0`: **decided no**; bound `0`; no solution | `notElementary` (the run never reports `unknown` here) |
| P7.5 §12: `∫ x·ψ` | `boundExp` asks `α = 1` at `j = 0`: yes, `m = 1`; bound `1`; no solution of degree `≤ 1` | `notElementary` |
| Rothstein's (7.43) (p.254) | the question is `11` at `θ = eᵗ` over `ℚ(t)`, `j = 0`: yes, `m = 11`; a solution of degree 11 exists | `integral` |
| an `undecided` case | needs `j ≥ 1` and the "failed" exit, e.g. `α ∈ ℚ` at an exp step over `ℚ(x)(eˣ)` with no primitive descent | `unknown` (to be constructed) |

**Owed before sign-off (item 5's end-to-end test):** one example through every new stage. Since
the stages are not implemented, this needs hand-supplied stage outputs (item 6 stand-ins). Not
done tonight.

**6. Stand-ins:** none yet (no path test was run).

**7. Failure-site table** (every `err` / `internalError` / `reject` site the P11a run adds, and the
lemma excluding it on regular P11a towers):

| # | failure site | excluded by |
|---|---|---|
| 1 | exp step: log part `none`, or a root sum failing `rootOkG` | `expLogStage_ne_err` |
| 2 | exp step: remainder not a Laurent polynomial after a passing residue test | `expLogRem_laurent`, `laurentEntryX_isSome` |
| 3 | `rdeX`: a stage witness rejected (producer bug) | `rdeX_ne_err` |
| 4 | special denominator output not polynomial | `specialDenomExp_poly` |
| 5 | CancelExp / `cancelExpZero` `reject` | `rdeX_ne_err`, `cancelExpStage_spec` |
| 6 | a log level's integer limited integration (`boundPrim`'s oracle) failing | `rdeX_ne_err`, `limitedIntegrateX_ne_fail` |
| 7 | `down` on `a₀` | `stepExpX_total`, `runX_total` |
| 8 | `notYetImplemented` on a P11a tower | `risch_ne_internalError_of_logBelowExp` |
| 9 | the base level's question `undecided` | `expLogDerivX_base_decided` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11 design:
the exponential case" --draft ~/scratch/p11/Draft.lean`:

```
ok   row 1: expLogStage_ne_err
ok   row 2: expLogRem_laurent, laurentEntryX_isSome
ok   row 3: rdeX_ne_err
ok   row 4: specialDenomExp_poly
ok   row 5: rdeX_ne_err, cancelExpStage_spec
ok   row 6: rdeX_ne_err, limitedIntegrateX_ne_fail
ok   row 7: stepExpX_total, runX_total
ok   row 8: risch_ne_internalError_of_logBelowExp
ok   row 9: expLogDerivX_base_decided
failure-site check passed (9 rows, draft /home/claude/scratch/p11/Draft.lean)
```

### P11.7 Estimate

P10 (log towers) took 7,200–12,250 lines (P10.14). P11a reuses the producer, Hermite and P8's
stages, but adds:
- the RDE driver over three level kinds with its totality proof;
- P9b;
- the in-field derivative oracle;
- the element-form oracle with Lemma 7.3.1;
- CancelExp;
- the exp step and its model lemmas (Thm 5.9.1, `rde_baseChange`).

Estimate: **6,000–10,000 lines**. P11b (the parametric exp stages, LimitedIntegrate over exp
levels): **3,000–5,000 lines**. Calibration as in "Estimates" (actuals have run below).

### P11.8 Asked of the lead

1. The P11a/P11b split, and U2.
2. S31 and the definitions of P11.3, including the changes to `RunResG`, `runX` and `risch`.
3. U1 (several undecided questions; the iff's data) and U3–U5.
4. The statements of P11.4 (Appendix J), as revised after the review below.

### P11.9 Revision after the independent review (v2, 2026-11-04; `notes/reviews/2026-11-04-p11.md`)

The review (fresh-context sub-agent, rule 10) found **4 High, 5 Medium, 4 Low**. All are adopted.
Draft v2 is `~/scratch/p11/Draft.lean`; Appendix J now holds v2, and v1 is
`~/scratch/p11/Draft_v1.lean`. v2 elaborates with 0 errors.

| ID | finding | resolution in v2 |
|---|---|---|
| H-1 | `specialDenomExp`'s `c̄` was `c·t^(N+n)`; `_sound` and `_poly` false (machine-checked counterexample) | `c̄ = c·t^(N−n)` as on p.190. Machine-checked in `~/scratch/p11/SpecialDenomTests.lean` (0 errors, three standard axioms): the review's input now gives `(1, 0, t, −1)` (`h1_fixed`), and `r = t` solves the output equation (`h1_forward`) |
| H-2 | CancelExp stopped on `undecided`; corollary unprovable | on `undecided` the stage runs p.213's "no" branch. A `sol` is used (checked); a "no" becomes `undecided (ask b :: …)`. `cancelExpStage_spec`'s `.undecided qs` case: all of `qs` unsolvable ⇒ no solution |
| H-3 | `Option`-typed oracles cannot carry `undecided` | **`Ans3`** (`some / none / undecided qs`) with `Ans3.Spec`. `undecided qs` is a correct "no" when every question in `qs` is unsolvable. It is used by `derivX`, by `cancelExpStage`'s `rde` and `intAns`, and by `cancelExpZero`'s `rde` and `deriv`. `rdeX` returns `undecided qs` (`rdeX_undecided`) |
| H-4 | U1: one RDE asks several questions; "cite the first" is false | **U1 (a) adopted in the draft:** `UnknownReason'.parametricLogDeriv (qs : List (PLDQ T)) (hne : qs ≠ [])`, an S17 change for sign-off. `risch_unknown_sound`: every cited question unsolvable ⇒ not elementary. `PLDQ` records the step `j` with its `b` (`hb : T.stepAt j hj = .exp b`), `α`, the site and the bound |
| M-1 | the `j = 0` procedure was wrong when `η` has no polynomial part | corrected (`expLogDerivX`'s docstring): the polynomial part **and the non-simple part** of `α − m·η` vanish (linear in `m`), then integer residues (over `ℚ̄` when `m` is free). `expLogDerivX_base_decided` now assumes `¬ IsLogDerivRadical η`. The item 3 controls are corrected below |
| M-2 | missing lemmas | added: `rdeX_undecided`; `expLogStage_no`; `expLogStage_ok_eq` (the identity with the Laurent remainder, result type `LogResE`); `runU_total`, `runU_no`, `runU_undecided`, `runU_int_check`; `runU_logTower` (never `undecided` on log towers); the CancelExp producer `intExpX` with `intExpX_spec`; `rischU_sound`. `Tower.prefix`, `Tower.lastStep` and `Tower.stepAt` have bodies, with `rfl` sanity tests. S31 sanity tests: `isExpLogDerivElt_neg_one` (positive), and `Test/UnknownIffControl.lean`'s `bound_question_unsolvable` (negative, already machine-checked: `BoundQ` is S31) |
| M-3 | failure-site table incomplete, row 4 false, row 7 log-only | new table below (12 rows), citing v2 lemmas |
| M-4 | checklist not fully run | item 2's `specialDenomExp` rows and the witness forgeries are now machine-checked (below). Items 3 and 5 are still owed, as stated below. The path table is redone with exp-over-exp examples |
| M-5 | no stage checked a `yes (m, z)` | `ExpLogDerivAns.yesOk`. `specialDenomExp` and `boundExp` return `none` (a reject) on a failing `yes`; `specialDenomExp_isSome` covers an honest one. Machine-checked: a wrong `m` (`forged_yes_rejected`) and `z = 0` (`zero_witness_rejected`) are rejected, and `no` passes (`no_answer_passes`) |
| L-1 | `n₀ : Option ℕ` cannot hold the order bound | `PLDQ` has `site : Site` (`specialDenom`, `degreeBound`, `cancel`) and `bound : ℤ` |
| L-2 | the `baseExp` docstring was wrong | corrected: on `ℚ(x)(θ)` no question is asked. Added `rischU_ne_unknown_of_twoExp` (two exp steps over `ℚ(x)`: every question is at `j = 0`) |
| L-3 | `∫ eˣ/x`: `h = 1`, not `x` | corrected in the path table below |
| L-4 | P7.5 §10 says the run returns `unknown` there | **superseded**: with the `j = 0` procedure the run decides "no" (`α = −1/2`, `η = 1`: polynomial parts give `m = −1/2 ∉ ℤ`) and answers `notElementary`. `Test/UnknownIffControl.lean`'s docstring is updated with the implementation (not tonight: rule 6) |

**Item 2, machine-checked now** (`~/scratch/p11/Degenerate.lean` and `SpecialDenomTests.lean`,
both 0 errors):
- `boundExp` with `c = 0`, with `b = 0`, and with a "yes" outside the cancellation case;
- `undecided` being vacuously "Correct";
- `η = 0` (`IsLogDerivRadical 0`);
- `specialDenomExp` on H-1's input;
- a forged `yes` (wrong `m`) and a zero witness, both rejected;
- `no` passing through.

*Still prose:* `specialDenomExp` with `c = 0` and with `b = 0, c = 1/t` (H-1's second input;
computing `ordT (1/t)` by `simp` was not attempted), and the CancelExp and `intExpX` forgeries.

**Item 3, honest-input controls (corrected; owed as machine-checked tests at implementation):**
- `η = −1/x²`, `α = 2/x²`: **yes**, `m = −2`, `z = 1` (M-1);
- `η = 1`, `α = −1/x²`: **no**, because of the double pole (M-1; Example 6.3.3, p.201);
- Example 6.2.1 (p.190), `α = −1` at `θ = eˣ`: **yes**, `m = −1`;
- P7.5 §12's `α = 1`: **yes**, `m = 1`;
- Example 7.3.1 (p.254, `j ≥ 1`): candidate `M = 3`, then `IsLogDerivElt ((5t+1)/(2tx))` fails:
  **no**;
- `∫ eˣ(1 + x)`: `integral`.

**Item 5, path coverage (corrected).** On `ℚ(x)(θ)` the RDE runs at `ℚ(x)`, P8's base pipeline,
so no new RDE stage runs. The new stages run on exp-over-exp towers:

| input | path | expected |
|---|---|---|
| `∫ x·eˣ` | base `rdeX`: `Dv + v = x`, `v = x − 1` (old stages only) | `integral` |
| `∫ eˣ/x` | base `rdeX`: `Dv + v = 1/x`. Normal denominator `h = 1` (L-3), then no polynomial solution of the bounded degree | `notElementary` |
| P7.5 §10 `∫ φ`, `ℚ(x)(θ)(φ)` | `rdeX` at `ℚ(x)(θ)`: `specialDenomExp`, then `boundExp` asks `−1/2` at `j = 0`: decided no; bound `0`; SPDE; no solution | `notElementary` (L-4) |
| P7.5 §12 `∫ x·ψ` | `boundExp` asks `1`: yes, `m = 1`; bound `1`; no solution | `notElementary` |
| Rothstein's (7.43) | the question `11` at `j = 0`: yes, `m = 11`; degree-11 solution | `integral` |
| a `j ≥ 1` question | three exp steps, "failed" at `j = 1` | `unknown` (constructed at implementation) |

**Still owed before sign-off:** item 5's end-to-end test, one exp-over-exp example (the §10
control) through every new stage, with hand-supplied outputs as item-6 stand-ins. It was not run
tonight.

**Failure-site table (v2):**

| # | failure site | excluded by |
|---|---|---|
| 1 | exp step: log part `none`, or a root sum failing `rootOkG` | `expLogStage_ne_err` |
| 2 | exp step: remainder not Laurent after a passing residue test | `expLogRem_laurent`, `laurentEntryX_isSome` |
| 3 | `rdeX`: a stage witness rejected | `rdeX_ne_err` |
| 4 | special denominator rejects an honest `yes`, or its output is not polynomial | `specialDenomExp_isSome`, `specialDenomExp_poly` |
| 5 | CancelExp / `cancelExpZero` `reject` (a `some` failing substitution) | `cancelExpStage_spec`, `intExpX_spec`, `rdeX_ne_err` |
| 6 | a log level's integer limited integration failing | `rdeX_ne_err`, `limitedIntegrateX_ne_fail` |
| 7 | `down` on `a₀`, and the run at any level | `runU_total` |
| 8 | `notYetImplemented` or `internalError` on a P11a tower | `rischU_ne_internalError` |
| 9 | the `j = 0` question `undecided` | `expLogDerivX_base_decided` |
| 10 | `risch`'s certificate check on an `int` answer (M-3.1) | `runU_int_check` |
| 11 | `risch`'s mapping of `undecided qs` to `UnknownReason'` (`hb`, `hj` carried by `PLDQ`, so nothing to check; M-3.2) | `runU_undecided` |
| 12 | Lemma 7.3.1's linear solve and the integer test on `s` (M-3.4) | `expLogDerivX_correct` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11.9
Revision after the independent review" --draft ~/scratch/p11/Draft.lean`:
`failure-site check passed (12 rows, …)`. Every row prints `ok`.

**Negative control:** the same table against v1 (`--draft ~/scratch/p11/Draft_v1.lean`) fails
(exit 1). Rows 4, 5, 7, 8, 10 and 11 cite lemmas v1 does not declare, and the checker reports
them as `FAIL`.

The script checks names only, not truth: H-1's false row passed it in v1. That is why item 2's
machine-checked tests matter.

### P11.10 Checklist completion on draft v3 (2026-11-04, lead's decision 2)

Lead (2026-11-04): P11 is not signed off yet. Complete the checklist on v2, run a second
fresh-context review (`~/scratch/review-p11-2/`), resolve it, and bring the sign-off package
(P11.11).

**Draft v3** (`~/scratch/p11/Draft.lean`; v2 kept as `Draft_v2.lean`; Appendix J now holds v3).
No v2 statement changed. The changes are:
- **bodies** for `cancelExpStage` (p.213, with its "no" branch `cancelExpLoop`), `intExpX`,
  `cancelExpZero` and the helper `Ans3.all`, so their exits can be machine-checked;
- **two new statements**, `cancelExpStage_ne_reject` and `cancelExpZero_ne_reject` (no `reject`
  on honest inputs). They cover the `reject` exits the bodies add: a failed substitution, and
  loop fuel running out. Failure-site rows 5 and 13 below cite them.

`lake env lean`: 0 errors, `sorry` only in the draft's statements and the six oracle and driver
bodies still unwritten (`rdeX`, `logDerivX`, `derivX`, `expLogDerivX`, the exp step, `runU`).

**How the tests run.** The draft is compiled to an `.olean` (`~/scratch/p11/run.sh`). The tests
import it, so they exercise the draft's own definitions, not copies (v2's `SpecialDenomTests.lean`
copied them). Every test file elaborates with 0 errors. Every computed stage output depends only
on `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`). The path compositions also
depend on `sorryAx`, through the draft stage lemmas they compose (stand-in S-5 below).

**Item 2, degenerate settings: now machine-checked** (`StageTests.lean`; `k = ℚ`, `D = 0`,
`η₀ = 1`, where the honest level-below oracles are explicit):

| row (v2: prose or missing) | test | result |
|---|---|---|
| `specialDenomExp` with `c = 0` | `sd_c_zero` | `(1, 0, 0, −1)` with the honest `yes (−1) 1`; `θ⁻¹` solves the input |
| `specialDenomExp` with `b = 0`, `c = 1/θ` | `sd_b_zero` (via `ordT_X_inv = −1`) | `(1, −1, 1, −1)`; `−θ⁻¹` solves the input |
| CancelExp, forged `yes` (wrong `m`) | `cancel_yes_forged_m` | `reject` |
| CancelExp, zero witness `z = 0` | `cancel_yes_zero_z` | `reject` |
| CancelExp, forged integration answer `q = 7θ` | `cancel_yes_forged_q` | `reject` (substitution) |
| CancelExp, lying level-below RDE (`s = 5` always) | `cancel_rde_forged` | `reject` |
| `cancelExpZero`, lying `deriv` | `zero_forged_deriv` | `reject` (substitution) |
| CancelExp on `undecided` (H-2) | `cancel_undecided_solves`, `cancel_undecided_no` | the "no" branch's solution is used; its "no" becomes `undecided [ask b]` |
| `boundExp`, forged `yes` | `bound_yes_forged` | `none` |

*Still prose:*
- the characteristic-`p` and zero-derivation rows (excluded by `[CharZero k]` and by
  `¬ IsLogDerivRadical η₀`, as in v2);
- the witness forgeries of the stages whose bodies are still `sorry` (`rdeX`, `derivX`,
  `expLogDerivX` at `j ≥ 1`). They are implementation tests.

**Item 3, honest-input controls: now machine-checked.**
- *Stage level* (`StageTests.lean`):
  - `cancel_no_branch_solves`: the "no" branch finds `q = 2θ` for `Dq + q/2 = 3θ`;
  - `cancel_yes_honest`: the yes branch passes the checks and returns `(3/2)θ`;
  - `intExp_honest`, `intExp_neg_m_solves`: `intExpX` with `m = 1` and `m = −1`;
  - `zero_solves`: `cancelExpZero` on `Dq = 3θ`;
  - `bound_yes_raises`: an honest `yes 3` raises the bound from 2 to 3;
  - `sd_c_zero`, and v2's `h1_fixed`: an honest `yes` to `specialDenomExp`.
- *S31 on `ℚ(x)`* (`ControlTests.lean`, `D = d/dx`):
  - **yes:** `yes_m1` (`α = 2/x²`, `η = −1/x²`, `m = −2`); `yes_621` (Example 6.2.1);
    `yes_s12` (P7.5 §12); `rde_exp_one_plus_x` (`∫ eˣ(1 + x)`: `v = x`).
  - **no, machine-checked:** `no_s10` (P7.5 §10's `−1/2`) and `no_two_x` (`−2x`). In both,
    `α − m` is a nonzero polynomial, and no nonzero polynomial is a logarithmic derivative in
    `ℚ(x)` (`logDeriv_ne_algebraMap_polynomial`).
- *Still prose:*
  - `η = 1`, `α = −1/x²` answers **no** (Example 6.3.3, p.201). The argument is the double
    pole. A machine check needs "a logarithmic derivative in `ℚ(x)` has simple poles", which the
    project does not have yet.
  - Example 7.3.1 (`j ≥ 1`).

**Item 5, path coverage: end-to-end path tests** (`PathE1.lean`, `PathE2.lean`, `PathE5.lean`).
Each runs a real example through the new stages. The bodied stages are **computed** on the
example's data. Each composition then chains the draft's stage lemmas to the answer.

| test | input | stages it runs (computed unless marked) | answer |
|---|---|---|---|
| E1 | P7.5 §10: `∫ φ`, `Dφ = (1/2 − 1/θ)φ`; RDE `Dv + (1/2 − 1/θ)v = 1` over `ℚ(x)(θ)` | weak normalization and normal denominator (S-1); `specialDenomExp` (`sd_E1`: `ν_θ(b) = −1`, no question, `(θ, θ/2 − 1, θ, 0)`); `boundExp` (`bd_E1`: question `−1/2`, answer **no** checked by `no_half`; bound `0`); SPDE and NoCancel1 (S-2, replaced by the direct check `no_const_sol`); composed by `specialDenomExp_sound` and `boundExp_sound` | `E1_no_special`: no solution with special denominator, hence (S-1) none in `k(θ)`. This agrees with `Test/UnknownIffControl.lean`'s fully proved `phi_not_elementary` |
| E2 | `∫ θ·e^{x²}`; RDE `Dv + 2x·v = θ` | `specialDenomExp` (`sd_E2`: question `−2x`, **no** by `no_neg_b2`; `(1, 2x, θ, 0)`); `boundExp` (`bd_E2`: bound `1`); `cancelExpStage`'s "no" branch (`cancel_E2`; `ansb = no` by `no_b2`; level-0 query `Ds + (2x + 1)s = 1`, S-4) | `E2_no_special` (via `cancelExpStage_spec`): no solution |
| E3 | `Dy + y = xθ` | `specialDenomExp` (`sd_E3`: question `−1`, honest **yes** `(−1, 1)`: `n = −1`, `b̄ = 0`, `c̄ = xθ²`); `boundExp` (`bd_E3`: `b = 0`, no question, bound `2`); `cancelExpZero` (`zero_E3`: `rde 2 x = x/2 − 1/4`, checked, S-4) | `E3_sol` (via `cancelExpZero_spec` and `specialDenomExp_sound`'s recovery): `y = (x/2 − 1/4)θ`; `E3_direct` checks it with no draft lemma |
| E4 | `Dy − y = xθ` | `specialDenomExp` (`sd_E4`: question `1`, yes, `n` stays `0`); `boundExp` (`bd_E4`: question `1`, yes, bound `1`); `cancelExpStage`'s **yes** branch (`cancel_E4`) with `intExpX` (`int_E4`: `D(θ⁻¹q) = x` via `deriv x = x²/2`, checked, S-4) | `E4_sol` (via `cancelExpStage_spec`, `intExpX_spec`, recovery): `y = (x²/2)θ` |
| E5 | `∫ (θ/(θ+1) + θ/(θ+1)² + 1/θ)` on `Lvl 1` (`Tower.base.snoc (.exp x)`), **executable** | Hermite with `η = Db·θ` (reused, computed: `g = −1/(θ+1)`); residue inputs and `R` (`rtResultantF`, computed: root `1`); log part (S-3: `[(1, θ+1)]`); Laurent remainder (computed: `θ⁻¹`, so `s = {−1}`); `Dv − v = 1` at level 0 (S-4, `v = −1`, checked) | the assembled `−1/(θ+1) + log(θ+1) − θ⁻¹` passes the real `checkTowerIntegral`. **Negative control:** the same without the Laurent term fails |

*(Corrected in P11.12, review 2 M-3: the claim below is overstated; see P11.12's "not run"
list.)* Together E1–E5 run the new **bodied** stages of P11.2's exp column: `specialDenomExp` (with no question,
a "no" and a "yes"), `boundExp` (no question, "no", "yes"), CancelExp's "no" and "yes" branches,
`intExpX` (through `rde` and through `deriv`), `cancelExpZero`, and the exp step's Hermite,
residue, Laurent and assembly. E5 is the only one through `checkTowerIntegral`.

*Not run:*
- **E6** (a log level below an exp step, P9b): `∫ log(x)·eˣ` on `ℚ(x)(t)(θ)`, by hand. The RDE
  `Dv + v = t` is at a log level. `boundPrim` asks whether `−1` is a logarithmic derivative in
  `ℚ(x)` (P9b, **no**), giving bound `2`. `cancelPrimStage` then needs level-0 RDEs: `q₁ = 1`, then
  `Dq₀ + q₀ = −1/x`, which has no solution in `ℚ(x)`. Answer **notElementary** (true:
  `eˣ log x − Ei(x)`). These are P9's off-path statements (ADR "P9 status", Appendix: `boundPrim`
  has a body, `cancelPrimStage` is `sorry`), assigned to P11a. Not machine-run.
- **E7** (an `undecided` question at `j ≥ 1`): needs `expLogDerivX`'s body (Lemma 7.3.1's
  "failed" exit). The channel is covered at stage level (`cancel_undecided_no`) and by the stated
  specs. The example is owed at implementation.

**Item 6, stand-ins** (each re-run with computed outputs before P11a's completeness is signed
off):

| id | where | stand-in for |
|---|---|---|
| S-1 | E1–E4 | P8's weak normalization and normal denominator (signed off). Hand-supplied `h = 1`; the special denominators of `b` and `c` are checked |
| S-2 | E1 | P8's SPDE and NoCancel1. Replaced by the direct check `no_const_sol` |
| S-3 | E5 | `expLogInputs`, `logPartE`, `expLogRem`, `laurentEntryX` (draft `sorry`). The log part is hand-supplied; the remainder is computed and checked |
| S-4 | E2–E5 | the level-below oracles (`rdeX`, `derivX` at level 0). E3–E5 use hand-supplied answers checked by substitution; every other query gets the true answer (`idealRde`, Classical). E2's "no" is the hypothesis `hS4`, not checked |
| S-5 | E1–E4 compositions | the draft lemmas `specialDenomExp_sound`, `boundExp_sound`, `cancelExpStage_spec`, `cancelExpZero_spec`, `intExpX_spec` (`sorry`) |

**Item 7, failure-site table (v3):**

| # | failure site | excluded by |
|---|---|---|
| 1 | exp step: log part `none`, or a root sum failing `rootOkG` | `expLogStage_ne_err` |
| 2 | exp step: remainder not Laurent after a passing residue test | `expLogRem_laurent`, `laurentEntryX_isSome` |
| 3 | `rdeX`: a stage witness rejected | `rdeX_ne_err` |
| 4 | special denominator rejects an honest `yes`, or its output is not polynomial | `specialDenomExp_isSome`, `specialDenomExp_poly` |
| 5 | CancelExp / `cancelExpZero` `reject`: a forged `yes`, a level-below `some` failing its check, an integration answer failing substitution | `cancelExpStage_ne_reject`, `cancelExpZero_ne_reject` |
| 6 | a log level's integer limited integration failing | `rdeX_ne_err`, `limitedIntegrateX_ne_fail` |
| 7 | `down` on `a₀`, and the run at any level | `runU_total` |
| 8 | `notYetImplemented` or `internalError` on a P11a tower | `rischU_ne_internalError` |
| 9 | the `j = 0` question `undecided` | `expLogDerivX_base_decided` |
| 10 | `risch`'s certificate check on an `int` answer | `runU_int_check` |
| 11 | `risch`'s mapping of `undecided qs` to `UnknownReason'` | `runU_undecided` |
| 12 | Lemma 7.3.1's linear solve and the integer test on `s` | `expLogDerivX_correct` |
| 13 | `cancelExpLoop`'s fuel (`deg c + 2`) running out (v3 body) | `cancelExpStage_ne_reject` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11.10
Checklist completion" --draft ~/scratch/p11/Draft.lean`: `failure-site check passed (13 rows, …)`,
with every row `ok`. **Negative control:** the same table against v2 (`--draft
~/scratch/p11/Draft_v2.lean`) exits 1, with rows 5 and 13 `FAIL` (v2 declares neither
`_ne_reject` lemma).

### P11.11 The sign-off package (2026-11-04)

What the lead is asked to decide, stated against the code in `Risch/` as it is now (`main` at
`da1952a`, draft v4). Nothing here is implemented.

**1. The split** (P11.1). Two parts:
- **P11a** covers towers with `T.IsLogBelowExp`, i.e. no log step above an exp step (draft
  `Tower.IsLogBelowExp`). Its exp steps need only the non-parametric RDE one level down (p.162),
  and every log level of such a tower is a log tower.
- **P11b** covers log steps above exp steps. Their IntegratePrimitivePolynomial needs limited
  integration over an exp level, i.e. the parametric exp stages.

The estimates are P11a 6,000–10,000 lines and P11b 3,000–5,000 (P11.7). P11a gains 300–600
lines for the `j = 0` procedure with free `m` (review 2 L-4: residues over `ℚ̄` with a parameter, a
bivariate resultant; its stage lemma and witness format are owed before P11a's sign-off).

**2. U2: `notYetImplemented` for log-above-exp towers until P11b.** Today `risch` answers
`unknown .notYetImplemented` on every tower with an exp step (`Risch/Run/Risch.lean`: `if
T.isLogB then … else .unknown .notYetImplemented`, and `runX`'s exp branch). After P11a, it does
so only on towers that are not `IsLogBelowExp`. `rischU_ne_internalError` (P11a headline) is
stated for `IsLogBelowExp` towers only. The alternative, Q2's condition (no
`notYetImplemented` anywhere before P11 is "done"), means doing P11a and P11b before either is
merged.

This **amends a signed-off condition** (review 2 I-1): P10.6's Q2 said "P11 removes the
constructor; P11's sign-off checks that it is gone". Under U2 that check moves to P11b.

**3. The S17 change (U1 (a), review 1 H-4).** Today (`Risch/Run/Risch.lean`, signed off as S17
and amended after the v0.4 review):

```lean
| parametricLogDeriv (j : ℕ) (hj : j + 1 ≤ n) (hexp : T.IsExpStepAt j) (α : Lvl j)
    (n₀ : Option ℕ)
```

Proposed (draft `UnknownReason'`, `PLDQ`):

```lean
| parametricLogDeriv (qs : List (PLDQ T)) (hne : qs ≠ [])
-- PLDQ T: j, hj : j + 1 ≤ n, b : Lvl j, hb : T.stepAt j hj = .exp b, α : Lvl j,
--         site : Site (specialDenom | degreeBound | cancel), bound : ℤ
```

- *Why:* one RDE can ask several questions, at different stages and levels. The corollary
  ("if every cited question is unsolvable, `∫ f` is not elementary", `risch_unknown_sound`) needs
  all of them (review 1 H-4). `bound : ℤ` replaces `n₀ : Option ℕ`, which could not hold the
  special-denominator site's negative order bound (review 1 L-1). `hb` names the step's `b`, so
  `PLDQ.Holds` can state the question, which `IsExpStepAt` alone cannot.
- *What it touches* (review 2 L-3):
  - `Test/UnknownReasonShape.lean` must be rewritten (its `r0`, `r0'`);
  - `Tower.IsExpStepAt` becomes unused, unless kept with a bridge lemma
    `T.stepAt j hj = .exp b → T.IsExpStepAt j` (proposed: keep it, add the bridge);
  - the S17 docstring in `Risch/Run/Risch.lean` changes. No proved statement in `Risch/`
  inspects the payload: `parametricLogDeriv` is never constructed by the current run (grep:
  only `Risch/Run/Risch.lean` and that test mention it).
- *Headlines:* `risch_sound`, `risch_correct_logTower` and `risch_ne_unknown_of_logTower` do not
  mention the payload, so their statements are unchanged.

**4. The run's types and the top level.**
- **`RunResG` stays as it is.** On a P11a tower every log step's prefix is a log tower, so a log
  step's `down` never returns `undecided` (draft `runU_logTower`). So `stepRunG`, `RunResG`, and
  every P10 statement about them are unchanged. *Correction to P11.3 item 6*, which said that
  `RunResG` gains `undecided`: the draft instead has a new Lvl-level type `RunResU T`, with
  `undecided (qs : List (PLDQ T))`, used by the exp branch.
- **`runX` stays as it is** for log towers. A new `runU` (draft) calls the existing log-step code
  (`stepRunG`, as `runX` does) on log steps, and the exp step `stepExpX` on exp steps. That makes
  `runU T f` and `runX T f` the same answer on log towers, which is the lemma P11a must prove to
  keep the P10 headlines.
- **`risch` (signed-off definition) changes its body:** on `IsLogBelowExp` towers it calls
  `runU`; `undecided qs` (with `qs ≠ []`, `runU_undecided`) becomes
  `unknown (parametricLogDeriv qs hne)`; the certificate check is unchanged. On log towers the
  result is unchanged (by `runU = runX` there), so the P10 headlines keep their proofs up to that
  rewrite.

**5. U3: how to prove `rde_baseChange`** (draft:
`(∃ y : MO C n, y′ + emb f·y = emb g) ↔ ∃ y : Lvl n, T.D y + f·y = g` on regular towers).
- **(a) Directly, by linear disjointness** of `C` and `Lvl n` over `ℚ` (as `paramAns_spec`'s
  spanning proof in P10b). A solution over `MO C n` is a `C`-combination of `Lvl n`-solutions:
  write `y` in a `ℚ`-basis of `C`, and note that the coefficients solve the same equation, since
  `f` and `g` are defined over `ℚ`. The stage lemmas then run on `k = Lvl n` itself; they are
  generic in `k`. Only `expPoly_no` (which needs `ConstantsAlgClosed`) is applied in `MO C n`,
  through this lemma. Estimate: 400–700 lines. **Recommended.**
- **(b) Run every stage lemma in `MO C n`** on the images of the run's data (as P10b's
  `pipeline_spec`). This needs no base-change lemma, but every stage's data must be transported
  (`emb` of each witness and output). Estimate: 1,000–1,800 lines.

**6. Definitions for sign-off** (unchanged from P11.3 except as noted):
- S31 (`IsExpLogDerivElt`, `ExpLogDerivAns`, `yesOk`, `AnsOk`);
- `Ans3` with `Ans3.Spec` and `Ans3.all` (v3);
- `ordT`, `alphaSD`, `specialDenomExp`, `boundExp`;
- `SolOutU`, and `cancelExpLoop`, `cancelExpStage`, `intExpX`, `cancelExpZero` (v3 bodies);
- `Tower.IsLogBelowExp`, `prefix`, `lastStep`, `stepAt`;
- `Site`, `PLDQ`, `PLDQ.Holds`;
- **new in v4:** `boundExp_isSome`, `rischU_cited_undecided`, `expLogDerivX_zero`,
  `not_isLogDerivRadical_emb`, `isLogBelowExp_of_isLogTower`; `specialDenomExp_poly` gains `hη`;
  `Ans3.Spec`'s `undecided` requires a nonempty list; `rde_baseChange` at `C : Type u`;
- P9's off-path stages on P11a's path: `boundPrim`, `boundPrim_sound` (Appendix G), and
  `cancelPrimStage`, `cancelPrimStage_spec` (Appendix G, copied into the draft) with the new
  `cancelPrimStage_ne_reject`;
- `RdeOutX`, `RunResU`, and the bodies still to be written (`rdeX`, `logDerivX`, `derivX`,
  `expLogDerivX`, the exp-step stages, `runU`, `rischU`), whose behaviour is fixed by their
  stated lemmas.

**7. What `unknown` must mean at P11a's exit** (review 2 H-2). Options:
- (a) **state the §8.4 iff in P11a**: a run-computed `openInstance T f` and
  `rischU T f = .inr (.parametricLogDeriv qs _) → (elementary ↔ the cited instance is solvable)`.
  This is P7.5 §9's approved target and PLAN's exit criterion. It needs the cited RDE as data (U1)
  and adds an estimated 800–1,500 lines.
- (b) **accept the corollary plus `rischU_cited_undecided` as P11a's exit**, with the iff moved
  to a later milestone. This **weakens PLAN.md's Phase 3 exit**, which must then be amended (your
  decision; not edited here).
- Related (review 2 I-2): on exp-only towers over `ℚ(x)`, p.253's "failed" exit could itself be
  decided via (7.40) and Exercise 7.1. That would make P11a complete there, not only on one or two
  exp steps. Its cost is not estimated.

**8. Whether a third review is wanted.** Review 2 found two High findings on a draft that had
passed the checklist. Both are fixed in v4, but the fixes add five statements (all `sorry`).

### P11.12 Second review and draft v4 (2026-11-04; `notes/reviews/2026-11-04-p11-2.md`)

The second fresh-context review (rule 10; `~/scratch/review-p11-2/REPORT.md`) found **2 High,
5 Medium, 4 Low, 4 Info**. Both High findings come with machine-checked Lean files (three
standard axioms). All findings are adopted in **draft v4** (`~/scratch/p11/Draft.lean`; v3 kept
as `Draft_v3.lean`; Appendix J holds v4). v4 elaborates with 0 errors, and every test file below
elaborates with 0 errors.

| ID | finding | resolution in v4 |
|---|---|---|
| H-1 | `specialDenomExp_poly` false without regularity (`η₀ = 0`, `b = 1/(t − 1)`) | `hη : ¬ IsLogDerivRadical η₀` added. The reviewer's counterexample is a permanent test (`CE1.lean`, `specialDenomExp_poly_false`, three standard axioms) |
| H-2 | the `unknown` statements hold for a run citing trivially solvable questions (`CE2.lean`, `fakeRischU`) | (1) **new** `rischU_cited_undecided`: every cited question is one `expLogDerivX` answered `undecided`. Also **new** `expLogDerivX_zero`: it decides `α = 0`. `CE2.lean` gains `fake_excluded`, showing the fake run violates the new statement (via `expLogDerivX_zero`). (2) **The iff is a decision for the lead** (P11.11 item 7): state §8.4's iff in P11a, or accept the corollary plus (1) as P11a's exit and record that weakening in PLAN.md. Not decided here |
| M-1 | no rows for `boundExp`'s `none` and `cancelPrimStage`'s `reject` | **new** `boundExp_isSome`. P9's `cancelPrimStage` (signature and spec from Appendix G) is copied into the draft with **new** `cancelPrimStage_ne_reject`. Rows 14 and 15 below. P9's off-path stages are added to the statement list (P11.11 item 6), with their two-valued oracles explained: below a log level of a P11a tower there are only log levels |
| M-2 | P11.2–P11.4 still describe v1; old failure tables remain | P11.2–P11.4, P11.6's table and P11.9's table are **superseded**; the note at the head of "P11 design" says so. The sign-off list is P11.11 item 6 (v4 names) |
| M-3 | item 5's claim "E1–E5 run every new stage" is overstated; the undecided continuation is untested | P11.10's claim is corrected. Added `PathE1.lean`'s `bd_E1_undecided` and `E1_undecided_no_special`: an `undecided` answer at `boundExp` continues with the "no" bound and reaches "no" in the corollary's regime. The "not run" list is completed below |
| M-4 | `Tower.IsLogBelowExp` untested | sanity tests in the draft: two positive (`ℚ(x)(log x)(eˣ)`, `ℚ(x)(eˣ)(e^{x²})`), two negative (`ℚ(x)(eˣ)(log x)` and the same with an exp step on top), and `isLogBelowExp_of_isLogTower` |
| M-5 | `rde_baseChange` only for `C : Type` | `C : Type u` |
| L-1 | `undecided []` allowed | `Ans3.Spec`'s `undecided qs` now requires `qs ≠ []`; so do the `undecided` cases of `cancelExpStage_spec` and `cancelExpZero_spec` |
| L-2 | `PLDQ.site`, `bound` unconstrained | docstring: informational until the §8.4 iff |
| L-3 | S17 change's consequences not listed | listed in P11.11 item 3 |
| L-4 | `j = 0` with free `m` has no stated sub-lemma | recorded as owed: a stated stage lemma with its witness format (`m` and the residue witnesses), with its cost added to P11.11 item 1 (300–600 lines) |
| I-1 | U2 amends Q2's signed-off condition | recorded as an amendment in P11.11 item 2 |
| I-2 | exp-only towers over `ℚ(x)` could be complete via (7.40), Ex. 7.1 | noted as an option for the lead (P11.11 item 7) |
| I-3 | model regularity of the exp step not stated | **new** `not_isLogDerivRadical_emb` |
| I-4 | p.213 `k(t)` vs `k⟨t⟩` | comment at `intExpX` |

**Item 5, corrected.** Computed by the tests: the five bodied stages (`specialDenomExp`,
`boundExp`, `cancelExpStage`, `intExpX`, `cancelExpZero`) and, in E5, the reused P10 code
(Hermite, `residueInputsX`, `rtResultantF`, `checkTowerIntegral`). **Not run by any test**, and
owed before P11a's completeness is signed off:
- the new exp-step definitions (`expLogInputs`, `logPartE`, `expLogRem`, `laurentEntryX`,
  `expLogStage`; E5's remainder is a hand formula);
- `rdeX`'s dispatch, and SPDE and NoCancel1 at an exp level (E1 replaces them with
  `no_const_sol`);
- every oracle body (`expLogDerivX`, `derivX`, `logDerivX`);
- the run-level accumulation of questions and "a definite no wins" across coefficients (E7);
- E6 (P9's off-path stages).

The new `undecided` composition in E1 covers only the stage-level continuation.

**Failure-site table (v4)** (rows 1–13 as in P11.10, plus):

| # | failure site | excluded by |
|---|---|---|
| 1 | exp step: log part `none`, or a root sum failing `rootOkG` | `expLogStage_ne_err` |
| 2 | exp step: remainder not Laurent after a passing residue test | `expLogRem_laurent`, `laurentEntryX_isSome` |
| 3 | `rdeX`: a stage witness rejected | `rdeX_ne_err` |
| 4 | special denominator rejects an honest `yes`, or its output is not polynomial | `specialDenomExp_isSome`, `specialDenomExp_poly` |
| 5 | CancelExp / `cancelExpZero` `reject` | `cancelExpStage_ne_reject`, `cancelExpZero_ne_reject` |
| 6 | a log level's integer limited integration failing | `rdeX_ne_err`, `limitedIntegrateX_ne_fail` |
| 7 | `down` on `a₀`, and the run at any level | `runU_total` |
| 8 | `notYetImplemented` or `internalError` on a P11a tower | `rischU_ne_internalError` |
| 9 | the `j = 0` question `undecided` | `expLogDerivX_base_decided` |
| 10 | `risch`'s certificate check on an `int` answer | `runU_int_check` |
| 11 | `risch`'s mapping of `undecided qs` to `UnknownReason'` | `runU_undecided` |
| 12 | Lemma 7.3.1's linear solve and the integer test on `s` | `expLogDerivX_correct` |
| 13 | `cancelExpLoop`'s fuel running out | `cancelExpStage_ne_reject` |
| 14 | `boundExp` returns `none` on an honest `yes` | `boundExp_isSome` |
| 15 | `cancelPrimStage` `reject` at a log level below an exp step | `cancelPrimStage_ne_reject` |

`python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P11.12
Second review" --draft ~/scratch/p11/Draft.lean`: `failure-site check passed (15 rows, …)`.
**Negative control:** against v3 (`Draft_v3.lean`) rows 14 and 15 `FAIL`. As the reviewer notes,
the script checks names, not truth (H-1's row 4 passed while its lemma was false), so it does not
replace items 2 and 3.

### P11.13 The lead's decisions on the sign-off package (2026-11-04)

1. **`unknown`: the full guarantee is kept.** `∫ f` is elementary iff the cited element-form
   instance is solvable, with the bound. PLAN.md's exit is **not** amended. The iff is scheduled as
   its own task, **P11-iff**, required before the Phase 3 exit; P11a's implementation can proceed
   first (PLAN.md, Phase 3). This decides P11.11 item 7, option (a), as a separate task.
2. **Signed off:**
   - the P11a/P11b split (P11.11 item 1);
   - `notYetImplemented` for log-above-exp towers until P11b (item 2; the log-tower theorem is
     unaffected). This amends Q2's condition (review 2 I-1);
   - `unknown` citing a list (the S17 change, item 3);
   - the `risch` body change (item 4);
   - `rde_baseChange` proved directly (item 5, U3 (a)).
3. **A narrow third review** (fresh context, `~/scratch/review-p11-3/`) of only the five
   unknown-related statements: try to construct fake runs that satisfy them. Its findings are
   resolved before those statements are implemented. Scope as briefed:
   - `rischU_cited_undecided` and `expLogDerivX_zero` (new in v4);
   - `risch_unknown_sound`, `runU_undecided` and `rdeX_undecided`, which they qualify.
4. **`dynGcd`:** keep it as the proved fallback, and add a fast unverified path in front of it
   (e.g. evaluation over ℚ). Its output is checked by `rootOkG`, falling back to `dynGcd` on
   failure. Totality and soundness are unchanged. Then re-run the five slow fuzz cases.

Then proceed with P11a after the review, under the same rules.
### P11.14 Third review (narrow): provenance of cited questions; proposal for sign-off (2026-11-04)

The narrow third review (fresh context, `~/scratch/review-p11-3/REPORT.md`;
`notes/reviews/2026-11-04-p11-3.md`) attacked only the five `unknown` statements. It found
**2 High, 2 Medium, 1 Low, 2 Info**, with machine-checked fakes (`CE3.lean`; re-run here:
0 errors). The pure constructions use the three standard axioms; the relative ones use `sorryAx`
only through the draft's own `sorry` objects.

**The finding.** The statements do not tie a cited question to `f`:
- **H-1:** an oracle undecided on every `α ≠ 0` at `j ≥ 1` satisfies every oracle lemma.
  `fake1` then cites the solvable `α = Dx/x` for every `f`, and satisfies every `rischU`
  statement, including v4's `rischU_cited_undecided`.
- **H-2:** `fake2` turns every decided answer into `unknown`, citing a question whose truth
  matches the honest answer. It also satisfies the natural form of P11-iff.
- **M-1:** `runU_undecided` and `rdeX_undecided` have no oracle tie.
- **M-2:** "a definite no wins" is only a docstring.
- **L-1:** `bound` is free, so the iff "with its bound" is vacuous unless the stage fixes it.
- **I-1** (by hand): even the honest p.253 heuristic answers "failed" on trivially solvable
  questions at `j ≥ 1`. Strengthening the oracle cannot close H-1; only **provenance** can.

**Resolution: proposed (needs your sign-off: it adds definitions and fixes the drivers' shape).**
- **P1** (no new definition; follows from the signed-off `risch` body change; **added in draft
  v5**): `rischU_undecided_iff`, `rischU_no_iff` and `rischU_int_iff`, tying `rischU`'s answers to
  `runU`'s.
- **P2** (`runU`'s exp branch as a stated equation): on `T'.snoc (.exp b)`, `runU` is
  `expLogStage`, then `rdeX T' (i·Db) aᵢ` for each `i ∈ s` and `runU T' a₀`, with:
  - a definite `no` among them giving `no` (M-2);
  - otherwise `undecided` exactly with the concatenation of their lifted lists.

  New definition: **`PLDQ.lift`** (same question, taller tower; sketched in v5, one `sorry` in
  its `hb` proof).
- **P3** (`rdeX`'s exp branch as a stated equation): weak normalization and the normal
  denominator (P8, at `Lvl`), then `specialDenomExp`, `boundExp`, SPDE, and NoCancel1 /
  `cancelExpStage` / `cancelExpZero`. The oracle answers are `expLogDerivX` on the
  **stage-computed** `α` (`alphaSD a b`, `−lc b/lc a`, the cancellation `b`). The cited question
  is built by a new **`askAt`** with `site` and the stage's own `bound` (L-1). Recursive calls
  `rdeX T'` happen only on stage-computed `(β, γ)`.

  New definitions: `askAt`, and names for the `Lvl`-level pre-stages (`rdeExpPre`).
- **Recommended way to state P2 and P3:** write `rdeX`'s and `runU`'s exp-branch **bodies**
  (P11a's first step), so that P2 and P3 are their defining equations (`rfl`). Provenance, and
  rule 9c at the driver level, then hold by construction, as the reviewer suggests.
  `rischU_cited_undecided` becomes a consequence.
- **P11-iff** (scheduled, P11.13) must then be stated about the instance **computed by these
  stages** (`openInstance T f` from P2/P3), not about questions the run chooses (H-2: a free
  choice defeats the iff).

Not done: P2 and P3 are not written, and no driver body is written. Both need your sign-off on
`PLDQ.lift`, `askAt` and `rdeExpPre`, and on the "bodies as specification" approach.
### P11.15 The lead's decisions on P11.14 (2026-11-04)

1. **Signed off:**
   - `PLDQ.lift`, `askAt`, and the named exp-level pre-stages;
   - writing the `runU`/`rdeX` exp-branch **bodies first**, so that P2/P3 hold by definition;
   - **P11-iff is stated about the instance the stages compute.**

   Rule 9c in CLAUDE.md is extended: any output that cites or depends on a sub-problem
   (certificates, `unknown` reasons) must use sub-problems computed by the run from `f`, never
   chosen.
2. **Profile** cases 10, 11, 17 and 26, and propose options in the same pattern (fast path,
   strong check, proved fallback). **Report; don't implement.**

Then start P11a with the provenance definitions, under the same rules.
## P10c status 12 (2026-11-04): the resultant (M-1 remainder), profiled; fix needs sign-off

Overnight item 2 (lead, 2026-11-04): profile `rtResultantM` at level 1, then fix it if the fix is a
faster routine proved equal to the existing one, with no definition or statement change.
**Result: the fast routine exists and is ~5,000× faster on the reproducer, but wiring it in needs
a definition change. So this item stops here, with the proposal below.**

**Profile** (fuzz case 21, `deg d = 6`, `deg a = deg B = 5`, coefficients in `ℚ(x)`;
interpreted; scratch `~/scratch/m1/prof6.lean`). One Euclidean resultant `resultantMN d (a − 3B)`,
step by step:

| remainder step | time | `deg_t` of remainder | max `x`-degree of its coefficients | max bits |
|---|---|---|---|---|
| 0 | 16 ms | 4 | 4 | 19 |
| 1 | 53 ms | 3 | 9 | 43 |
| 2 | 0.6 s | 2 | 17 | 65 |
| 3 | 12.9 s | 1 | 30 | 107 |
| 4 | 128 s | 0 | 45 | 133 |

The resultant itself has `x`-degree 16. The cost is coefficient swell in the Euclidean remainder
sequence over `ℚ(x)`: every `Frac ℚ` operation normalizes by a gcd over `ℚ[x]`, and the
remainders' coefficients reach `x`-degree 45. That is intrinsic to the method, not to one
operation (`divR` in place of `/` gives 158 s against 211 s). `rtResultantM` does this at
`deg d + max(deg a, deg B) + 1 = 12` points: about 40 minutes.

**The fast routine** (prototype, `~/scratch/m1/prof7.lean`, unverified). It works for any
`k = Frac K` with `K` of characteristic 0, because the resultant is the determinant of the
fixed-size Sylvester matrix:
1. Clear denominators: `f = F / L_f`, `g = G / L_g` with `F, G ∈ K[x][t]`, where `L` is the lcm
   of the coefficient denominators.
2. Then `resultant f g m n = L_f^{-n} · L_g^{-m} · resultant F G m n`
   (Mathlib `resultant_C_mul_left/right`).
3. `resultant F G m n ∈ K[x]` has `x`-degree at most `D = n·deg_x F + m·deg_x G`. This is a
   determinant-degree bound, by columns.
4. Evaluate at `x = 0, 1, …, D`. Each value is a resultant over `K` at the same sizes
   (Mathlib `resultant_map_map` with the evaluation hom; sizes are fixed, so no leading-coefficient
   condition is needed). Interpolate (`Lagrange.eq_interpolate_of_eval_eq`, as in
   `toPoly_rtResultantM`). Over `K = Lvl n` the inner resultant recurses, so the same routine
   serves level 2 and above.

Measured: **37 ms** per evaluation, against 211 s (resultant x-degree 16, as expected; the value
at `z = 2` is `0`, and 2 is a residue of `2·Dlog(t² + x)`). **0.6 s for all 12 points** of
`rtResultantM`, against about 40 minutes. Equality with the existing routine on the same input:
**equal** (`==` on the reduced `Frac ℚ` values is `true`; this is a test, not a proof).

**Why it needs a definition change.** `rtResultantM`, `logInputs`, `logStageB`, `logStage` and
`stepRunG` are generic in the coefficient field `K` (`[Field K] [DecidableEq K] [CharZero K]
[ToRat K] [Differential K]`). The fast routine needs to know that `K = Frac K'`, and Lean has no
way to dispatch on that inside a generic definition. Every way to pass it in changes a signed-off
definition:
- **(a) recommended: extend `ToRat`** (signed off as a class in "P10c status 5") with a resultant
  routine and its correctness proof as a field. The class would become
  `class ToRat (K) [Field K] [DecidableEq K]` with `toRat?`, `res : Poly K → Poly K → ℕ → ℕ → K`
  and `res_eq : ∀ f g m n, f.natDegree ≤ m → g.natDegree ≤ n → res f g m n = Poly.resultantMN f g m n`.
  - Instances: `ToRat ℚ` with `res := Poly.resultantMN`, and `ToRat (Frac K)` with the fast
    routine (inner resultants by `ToRat.res` on `K`).
  - `logInputs` calls `rtResultantF` (the same interpolation, with `ToRat.res` at each point).
    `rtResultantF_eq : rtResultantF a B d = rtResultantM a B d` comes from `res_eq`, so every
    lemma about `logInputs` goes through by one rewrite.
  - **No statement text changes:** every binder `[ToRat K]` stays as written. The class's type
    changes, and `logInputs`'s body changes (as O3 changed `pipeline`'s).
  - Semantics: `ToRat` stays "no correctness assumed" for `toRat?`; `res` is correct by its
    proof field, so no new trust.
- **(b) a new class `ResultantImpl K`** with the same two fields. It leaves `ToRat` alone, but adds
  a binder `[ResultantImpl K]` to every generic statement that reaches `logInputs`: about 40
  statements, a mechanical but large diff. The `Lvl n` headlines are unchanged.
- **(c) leave it:** the README states the limit (done in status 11).

**Proof cost of the routine** (either option): clearing denominators in `Frac K`, the
determinant-degree bound for the Sylvester matrix, evaluation through `resultant_map_map`,
interpolation. About 400–700 lines, 1–2 days. **Asked of the lead:** (a), (b) or (c).

## P10c status 11 (2026-11-03): v0.5 review resolutions

Review: `notes/reviews/2026-11-03-v05.md` (no High; one Medium, four Low, one Info). Branch
`m1-gcdu`.

**M-1 (Hermite / resultant running time), diagnosed; Hermite fixed, the resultant reported.**
- *Diagnosis.* `hermiteReduceM` used CompPoly's `gcdMonic` in `RatFn.normalize`, `yun` and
  `specialPart` (and CompPoly's `xgcd` in `bezout`). On the reproducer
  `1/((t − x)(t² + x)(t³ − 2))` over `ℚ(x)(log x)` (interpreted, `lake env lean --run`):
  `gcdMonic d d′` > 600 s (stopped), `gcdU d d′` 0.3 s; `yun` with `gcdU` 0.4 s, `specialPart`
  with `gcdU` 0.9 s; `bezout` (`xgcd`) 0.04 s and `hlist` 0.03 s (the denominator is squarefree
  and normal, so neither does work). On fuzz case 21's input (numerator of degree 5)
  `normalize` (`gcdMonic`) did not finish in 10 minutes, `normalizeR` 1.1 s.
- *Fix (a swap with existing equality lemmas, as the lead allowed):* `yun`, `yunLoop`,
  `specialPart` call `gcdU` (`gcdU_eq`), and `hermiteReduceM` normalizes with `normalizeR`
  (`normalizeR_eq`), as the `Frac` layer already does. New helper lemmas `specialPart_eq`,
  `hermiteReduceM_isReduced`; **no statement changes** (`hermiteReduceM_spec` and every caller
  build unchanged in type). `hermiteReduceM` on the reproducer: > 300 s → 4 s; on case 21's
  input 4.6 s. Permanent timed test `Test/HermiteGcdU.lean` (budget 120 s in
  `scripts/run_tests.py`).
- *Not fixed: the resultant.* After Hermite, the time is in `rtResultantM`: it interpolates the
  Euclidean resultant `resultantMN d (a − i·B)` at `deg d + max(deg a, deg B) + 1 = 12` points. One
  evaluation for case 21 (`deg a = deg B = 5`, `deg d = 6`) takes 211 s as implemented, and 158 s
  with `divR` in place of `/` (coefficient swell in `ℚ(x)` along the remainder sequence), so about
  40 minutes in all. This needs a different algorithm (subresultants, or evaluation in `x` as well),
  not a swap; recorded in the README's known limits. Reruns of the six cases: case 34 now answers
  `notElementary` (correct) in 5 s; cases 10, 11, 17, 21, 26 still give no answer within 900 s (case
  21 profiled: the time is in `rtResultantM`; the others not profiled).

**L-1.** `monicConstB_of_natDegree_eq_zero`'s generalization is recorded as revision 3 in status 10
and in RISCH-68.

**L-2.** The signed-off binder names are restored: `paramAns_isSome`, `lvlToRat_sound`,
`rootSumsB_prod`, `solveArrQ_inl_mem` are one-line wrappers (named binders) of the recursive
`…_aux` proofs; `logStage_ne_err` has `hT` again (unused; the linter is silenced for that
declaration). `dynGcd_ne_fail` already had its names (checked by printing the binders). Types
unchanged.

**L-3.** `Test/P10cTotality.lean`: `isRegularTower_Texp` (from `IsRegularTower.snoc_exp` and
`not_isLogDerivRadical_D_x`), so the `notYetImplemented` controls are on a regular tower.

**L-4.** `Test/P10cProducer.lean`: on `ℚ(x)(log 1)` `risch` answers `unknown .internalError` on
`1/t` and `1/(t² − 2)`; controls `t`, `1/x` (`integral`) and `1/t` on `ℚ(x)(log x)`
(`notElementary`). Irregularity is checked by `#guard` (`Dt = 0`, `lvlToRat t = none`; with
`lvlToRat_ratCast`, `t` is not rational); a kernel proof (`decide`) does not reduce `Frac`
equality.

**I-1.** RISCH-52 and RISCH-58 now point to the totality rows (RISCH-64, RISCH-72–74).

## P10c status 10 (2026-11-03): P10c done (`risch_correct_logTower` proved)

Branch `p10c-impl`. **All 37 statements of Appendix I v2 are proved**, as signed off with the two
revisions of status 9, and so are the P0 headlines `risch_ne_unknown_of_logTower` and
`risch_correct_logTower`. Their statements match P0's text exactly (compared token by token), and
`#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` under `Risch/`.

**The 16 owed in status 8:**

| statement | file |
|---|---|
| `dynGcd_spec` | `Risch/Run/DynGcdSpec.lean` |
| `dynGcd_ne_fail` (revised, status 9) | `Risch/Run/DynGcdTotal.lean` |
| `rootSumsB_root_gcd` | `Risch/Run/LeafSpec.lean` |
| `rootSumsB_rootOk` | `Risch/Run/RootOkSpec.lean` |
| `rootSumsB_isSome` (revised, status 9) | `Risch/Run/RootSumIsSome.lean` |
| `logInputs_eval_zero`, `rtResultantM_deg_zero` | `Risch/Run/ResultantSide.lean` |
| `logPartB_logs_ne_zero`, `logPartB_isSome` | `Risch/Run/LogPartSpec.lean` |
| `logPartB_rem_poly` (M-3 (a); revised, status 9) | `Risch/Run/RemPolySpec.lean` |
| `logStage_ne_err` | `Risch/Run/LogStageTotal.lean` |
| `logStage_base_ok` (M-3 (e)) | `Risch/Run/LogStageBase.lean` |
| `runX_total` | `Risch/Run/RunTotal.lean` |
| `runX_int_check` | `Risch/Run/IntCheck.lean` |
| `risch_ne_unknown_of_logTower`, `risch_correct_logTower` | `Risch/Run/Headline.lean` |

**Revisions of signed-off statements, complete list:** the two of status 9, both decided by the
lead: (1) `dynGcd_ne_fail` and `rootSumsB_isSome` gain `deg a < deg d` and `deg B < deg d`;
(2) `logPartB_rem_poly` gains `hreg'`. Each has a machine-checked counterexample in
`Test/P10cProducer.lean`. **No revision was made under the standing authorization.**
(3) *Added after the v0.5 review (L-1):* `monicConstB_of_natDegree_eq_zero` is proved in a more
general form than signed off: `{K} [Field K] [DecidableEq K] [Differential K]`, without the draft
§5 section variables `[CharZero K] [ToRat K]`. It is strictly more general (no caller loses
anything), but it is a difference and belongs on this list.
*Binder names (v0.5 review L-2):* this section first said only `logStage_ne_err`'s `hT` was
renamed (to `_hT`). In fact four more statements, proved by pattern matching, had anonymous
hypothesis binders: `paramAns_isSome`, `lvlToRat_sound`, `rootSumsB_prod`, `solveArrQ_inl_mem`.
Since status 11 all five carry the signed-off names (see there).

**How the proofs went (for the record):**

- **M-3 (a)** is proved once, generically, as `logRem_mem_range_gen`: for any differential
  embedding `φ : K →+* k` with `ConstantsAlgClosed k` and `ModelNoNewConstants (C (φ η₀))`. The
  root sums are taken over `Constants k`, so the covering set of `rothsteinTrager_sum_normalize`
  is the image of the roots of `Rq` there. `exists_root_dvd`'s residue then lies in it directly,
  because its monic lift is `Rm` mapped to `Constants k`. `logPartB_rem_poly` instantiates it at
  `emb C n` (`constantsAlgClosed_MO hreg`, `MO_log_noNewConstants hreg'`). `logStage_base_ok`
  instantiates it at `algebraMap ℚ C` into `C(x)`, with `C = AlgebraicClosure ℚ` and the zero
  derivation (`constantsAlgClosed_zero`, `modelNoNewConstants_of_primitive`).
- **Level 0 needs the totality chain over `ℚ`.** `unitTest_ne_fail`, `dynGcd_ne_fail`,
  `rootSumsB_isSome` and `logPartB_isSome` are stated on `Lvl n`, and level 0 runs over `K = ℚ`.
  So each now has a `_gen` form over any field with three reader facts as hypotheses:
  - monic divisors of rational polynomials are rational;
  - their monic part is read;
  - the reader is sound.

  The signed-off `Lvl n` statements are one-line instances (textually unchanged, checked by
  script). Over `ℚ` the three facts are trivial. T-1's `BadQ` fails the second, as it should.
- **`runX_int_check`** follows the plan of row 10. It goes through generic identities:
  - `logStage_ok_eq`: `f = v₀′ + Σ logs + Σ roots + p`, from `ippEntryX`;
  - `ippLoop_done_eq`: `p = acc′ + a₀`;
  - `deriv_polyIntQ`: `(∫p)′ = p` at level 0.

  They are applied at `Lvl` with `exact` (defeq). Restating them at `Lvl` mixes `Lvl n` and
  `Frac (Lvl n)` terms, and instance search fails on that.
- **Pitfall:** `cases h : logStage (T.D u / u) f` on a concrete `Lvl` goal times out in `whnf`
  (abstracting the term). The case splits on the stages are done in generic lemmas
  (`stepRunG_total`, `stepRunG_int`), where they are instant.

**Failure-site table (status 7): every row is done.**
- Rows 1–4: status 8.
- Row 5: `readMonic_isSome`, `rtResultantM_deg_zero`, `readMonic_base`.
- Row 6: `rootSumsB_isSome` and `logPartB_isSome`.
- Row 7: `rootSumsB_rootOk`, via `logPartB_roots_ok`.
- Row 8: `logPartB_rem_poly` with `ippEntryX_isSome`.
- Row 9: `logStage_base_ok`.
- Row 10: `runX_int_check`.
- Row 11: `runX_exp`.

**Checks run:** `lake build` (2915 jobs, green); `scripts/check_axioms.sh` (passed, 3227
declarations); `python3 scripts/check_imports.py` (127 files); `#print axioms` on the
headlines; `scripts/fullsuite.sh` (exit 0, "suite passed", 2 min 48 s; tests fail=0; mutants killed).

**Not done:** the deprecation warnings (`if_neg`, `if_pos`) in older files are left as they are.
P11 (exp towers, `risch_unknown_spec`) is next.

## P10c status 9 (2026-11-03): revision of two signed-off statements (lead's decision, option 1)

**Found false during the proofs:** `dynGcd_ne_fail` and `rootSumsB_isSome` as signed off in
Appendix I v2 (arbitrary `a`, `B`). Counterexample at `Lvl 0`: `R = z − 1` (monic, degree 1,
squarefree), `d = t² + 1` (monic, degree 2), `a = t³`, `B = 0`, fuel `deg d + 2 = 4`:
`dynGcd` returns `fail` and `rootSumsB` returns `none`. When `deg a > deg d` the first Euclid step
only swaps the operands, and the remainder sequence `t² + 1, −t, 1, 0` needs one more step than
the fuel. **Controls:** fuel 5 succeeds; inputs of the call-site shape (`deg a, deg B < deg d`)
succeed at fuel 4. Permanent test: `Test/P10cProducer.lean` (flipping its guard makes it fail).
The run is unaffected: at the only call site `a` is a remainder modulo `d` and `B = Dd` with `d`
monic in a primitive extension, so both have degree below `deg d`.

**Revision (lead, 2026-11-03, option 1):** both statements gain the hypotheses
`a.natDegree < d.natDegree` and `B.natDegree < d.natDegree`; the definitions are unchanged. The
hypotheses are proved at the call site (`residueInputsX` for `a`; the degree drop of `Dd` for
monic `d`).

**Second revision (lead, 2026-11-03):** `logPartB_rem_poly` (M-3 (a)) as signed off assumes
`IsRegularTower T` but not regularity of the new step. Counterexample: `T = base`, `u = 1`
(`Dt = 0`, so `t` is special), `f = 1/t`: `logPartB` succeeds with no logs (`deg d = 0`, the
residue hypothesis is vacuous) and the remainder `1/t` is not a polynomial (`ippEntryX` is `none`).
Control: the regular step `log x` with `f = 1/(x·t)` is entered. Permanent test in
`Test/P10cProducer.lean`. **Fix:** add `hreg' : IsRegularTower (T.snoc (.log u hu))`; its only
caller, `logStage_ne_err`, already has it. No definition changes.

**Standing authorization (lead, 2026-11-03):** for the rest of P10c a signed-off statement found
false may be fixed without stopping if (a) a machine-checked counterexample is kept as a permanent
test, (b) the fix only adds a hypothesis every caller already has, (c) no definition changes, and
(d) no headline statement changes; each such revision is recorded here and listed in the final
report.

**Process:** CLAUDE.md checklist item 2 now also covers inputs outside the call-site shape.

## P10c status 8 (2026-11-03): implementation, first merge (merge conditions met)

Branch `p10c-impl`. **Merge conditions of status 7, all met:** T-1, T-2, T-3 exist and pass
(`Test/P10cProducer.lean`, 5 s; flipping a T-1 or T-2 guard makes it fail); the three fuzz targets
of `Test/P10cTotality.lean` answer `integral` (certificates checked by `risch`); the full suite
passes (`scripts/fullsuite.sh`, exit 0).

**Implemented (signed-off definitions):** the (b′) producer in `Risch/Run/Run.lean` (`unitTest`,
`dynRem`, `dynGcd`, `rootSumsB`, `rootSumOfS`, `logPartB`, `monicQ`, `factorWitnessOk`,
`factorsOf`, `linQ`, `restQ`, `readMonic`, `logInputs`, `logRem`), `logStageB`, and
`logStage := logStageB η₀ (fun R => [R])`. `logPartX` stays (used by two older tests).
`RischSound.lean` adapted (two proofs unfold the new layer); soundness is unchanged.

**Proved (statements as signed off; axiom audit passes):**

| statement | file |
|---|---|
| `lvlToRat_ratCast`, `lvlToRat_sound` | `Risch/Run/ToRatSpec.lean` |
| `solveArrQ_inl_mem`, `liSolve_const`, `limitedIntegrateX_sol` | `Risch/Run/LimIntXSpec.lean` |
| `paramAns_isSome` (H v5), `limitedIntegrateX_ne_fail`, `ippLoop_ne_err` | `Risch/Run/ParamAnsTotal.lean` |

Supporting producer correctness (row 1): `xgcdUFuel_spec`, `gcdWit_check`, `gcdWit_monic`
(`GcdWitSpec.lean`); `squarefree_div_gcd_derivative`, `dvd_div_gcd_derivative`,
`isNormalPoly_of_squarefree_prim`, `splitWit_check` (`SplitWitSpec.lean`); `lcmX_spec`,
`ndWit_checkLI` (`NdWitSpec.lean`); `pipeData_linCons`, `stepsWit_spec` (the chain ends at
`(1, 0)`, drops `≤ deg h`, so `nB ≥ 0`), `pipeData_checks`, `liouRunX_isSome`
(`PipeTotal.lean`); `ansRowsX_map`, `basisX_map`, `ChainEv.ansRows_const`, `pipeline_isSome`
(`PipelineTotal.lean`; `W` exists through the model's `chain_hvec`). Rows 1–4 of the
failure-site table are done. A fuzz of `paramAns` (162 inputs, levels 0–1) found no `none`.

**Second batch (proved):** `monic_dvd_toK_rat` (core 2, `Core2.lean`); `unitTest_spec`,
`rootSumsB_prod`, `factorsOf_spec`, `readMonic_base`, `monicConstB_of_natDegree_eq_zero`,
`runX_exp` (`ProducerSpec.lean`); `unitTest_ne_fail` (`UnitTestTotal.lean`); `readMonic_isSome`,
`logInputs_den_monic`, `ippEntryX_isSome`, `readMonic_spec` (`SideSpec.lean`); `sqfreeQ_spec`,
`restQ_spec` (`SqfreeSpec.lean`). **21 of the 37 statements of Appendix I v2 are proved.**

**Still owed (16):** `dynGcd_spec`, `dynGcd_ne_fail`, `rootSumsB_rootOk`, `rootSumsB_root_gcd`,
`rootSumsB_isSome` (cores 3–4: Euclid over `K[z]/(R)` and D5's evidence), `logInputs_eval_zero`,
`rtResultantM_deg_zero`, `logPartB_logs_ne_zero`, `logPartB_isSome`, `logPartB_rem_poly`
(M-3 (a)), `logStage_ne_err`, `logStage_base_ok` (M-3 (e)), `runX_total`, `runX_int_check`,
`risch_ne_unknown_of_logTower`, `risch_correct_logTower`. No signed-off statement was found
false so far.

## P10c status 7 (2026-11-03): part 2 revised after review, signed off

**Signed off (lead, 2026-11-03):** (1) the (b′) producer definitions, `logStageB` replacing
`logStage`'s body, and the helper definitions; (2) the new statements of Appendix I v2, §1–§8;
(3) the order of work. **Conditions for merging the implementation:** T-1, T-2 and T-3 exist and
pass; the three fuzz targets of `Test/P10cTotality.lean` flip from `internalError` to
`integral`; the full suite passes. A signed-off statement found false during the proofs is
reported with a counterexample, not adjusted.

Branch `p10c-review2` (from `p10c-part2`, `main` merged in). Review:
`notes/reviews/2026-11-03-p10c2.md` (copied verbatim, with resolutions). The lead adopted every
finding (H-1, H-2, M-1–M-4, L-1–L-4). Draft v2: `~/scratch/p10c2/Part2.lean`, copied as
**Appendix I v2** (v1: git `0f2a38f`, `~/scratch/p10c2/Part2v1.lean`). It elaborates with 0 errors
and 39 `sorry` warnings (36 statements, 3 producer bodies; scratch only), and 24 `#guard`s pass.

### What changed from status 6

- **H-1.** The producer's lemmas are stated, and rows 6–8 cite them instead of
  `logStage_ne_err`:
  - `unitTest_spec`: a `unit` is checked to be an inverse modulo `R`. A `split G H` is checked to
    be monic, with `0 < deg G < deg R` and `G·H = R` (L-3).
  - `unitTest_ne_fail`, `dynGcd_ne_fail`: totality on `Lvl n`.
  - `dynGcd_spec`: core 3, Euclid half. At every root `α` of `R`, under any `φ` into any field,
    the gcd evaluates to the monic gcd of the evaluated inputs.
  - `rootSumsB_isSome`: totality for **every** monic squarefree nonconstant `R`, so any accepted
    witness is harmless.
  - `rootSumsB_rootOk`: core 4, the output passes `rootOkG`.
  - `rootSumsB_root_gcd`: core 3, leaf form; `S(α) = gcd(d, a − α·Dd)`, monic.
- **H-2.** `logPartB_isSome_iff` is withdrawn. `logPartB_isSome` replaces it: on `Lvl n`, for
  every factor source `Rs`, once the residue test passed. The review's counterexample becomes
  owed test T-1 (below).
- **M-1.** `solveArrQ_inl_mem` and `liSolve_const` (the LI solve output lies in
  `Constants (Lvl n)`). `limitedIntegrateX_sol`'s statement is unchanged; row 3's discharge now
  supplies `IsConstVec`.
- **M-2.** Row 5 cites:
  - `readMonic_isSome` (`monicConstB` + `IsRegularTower` + `lvlToRat_ratCast`);
  - for `deg d = 0`: `rtResultantM_deg_zero` (`R` is a nonzero constant) and
    `monicConstB_of_natDegree_eq_zero`;
  - at level 0: `readMonic_base`.
- **M-3.** M-3 (a) is planned in `MO C n` at every level:
  - `logPartB_rem_poly` (proof plan in its docstring: `constantsAlgClosed_MO`,
    `rothsteinTrager_monomial` over `MO C n`, the inputs carried by `emb C n`);
  - `ippEntryX_isSome`, the converse of `ippEntryX_some`.

  Re-estimated below.
- **M-4.** The side conditions are stated:
  - `logInputs_den_monic`;
  - `logInputs_eval_zero` (`R(0) ≠ 0`);
  - `sqfreeQ_spec`;
  - `restQ_spec`: `rest` is monic, which is the `hR` of `rootSumsB_prod` at the call;
  - `factorsOf_spec`;
  - `logPartB_logs_ne_zero`;
  - `lvlToRat_sound`.
- **L-1.** Fuel is a split depth, and `deg R ≤ fuel` suffices. The call uses `deg Rᵢ`.
- **L-2.** P10.9 L-2's rule is adopted:
  - factors are made monic before comparing;
  - the product is compared with **`rest`** (after the rational linear factors), not
    `sqfree(R)`; the invariant over all pieces is `linQ · Π leaves = Rq`
    (`restQ_spec`, `factorsOf_spec`, `rootSumsB_prod`).
- **L-3.** The properness check is in `unitTest`, and `split` carries the cofactor `H`.
- **L-4.**
  - `risch_correct_logTower` is restated in the draft. The module doc gives its assembly
    (`exists_realization` + `risch_sound` + `risch_ne_unknown_of_logTower`).
  - `runX_int_check` drops `hT` and `hreg`.
  - The measure is `deg R` for the split recursion, and `deg_t` inside one `dynGcd`.
  - **`ToRat (Lvl (n+1))`** resolves to `lvlToRat (n+1)` or to the `Frac` instance; they are
    defeq. A proof that rewrites with `lvlToRat_ratCast` inside `logStageB` may need a `show`.
- **Found while revising.** v1 stated `logStage_ne_err` and `logStage_base_ok` about the current
  `logStage`, which calls `logPartX` and reaches `err` on the three fuzz targets, so they were
  false as written.
  - v2 defines **`logStageB`**: `logStage`'s body with `logPartB` in place of `logPartX`, and the
    factor source as a parameter. It states both lemmas about `logStageB`.
  - At implementation `logStageB` **replaces** `logStage`'s body, and `runX_total`,
    `runX_int_check` and the headlines are about the run after that switch.
  - Small new helper definitions name the stage's data: `logInputs`, `logRem`, `readMonic`,
    `restQ`, `linQ`, `monicQ`, `factorsOf`, and `evalAt` (statements only).

### Everything P10c still owes (v2)

Each row's "excluded by" names lemmas of the draft. Checked by `scripts/check_failure_sites.py`
(checklist item 7).

| # | failure site | excluded by | status |
|---|---|---|---|
| 1 | `pipeline`: `liouRunX` fails, `h = 0`, `solveSel` returns `inr`, `pipeChecks` (incl. `nB ≥ 0`) or `ansCheckX` false | `paramAns_isSome` (H v5, signed off); sub-items as in status 6 | owed |
| 2 | `limitedIntegrateX = fail` | `limitedIntegrateX_ne_fail` (from `paramAns_isSome`, `limitedIntegrateX_fail`) | owed |
| 3 | `ippCheckX` false on a `sol` | `limitedIntegrateX_sol` by `ParamRdeAns.sound`, with `IsConstVec` from `liSolve_const` and `solveArrQ_inl_mem` (M-1) | owed |
| 4 | IPP fuel runs out | `ippLoop_ne_err` (`ipp_next`: the degree drops) | owed |
| 5 | `logPartB`: the monic part of `R` is not read | `readMonic_isSome` (`monicConstB`, `IsRegularTower`, `lvlToRat_ratCast`); `deg d = 0`: `rtResultantM_deg_zero`, `monicConstB_of_natDegree_eq_zero`; level 0: `readMonic_base` (M-2) | owed |
| 6 | the root-sum producer meets a zero divisor, a failed read or a failed `xgcd` | `rootSumsB_isSome` (from `dynGcd_ne_fail`, `unitTest_ne_fail`, `unitTest_spec`, core 2 `monic_dvd_toK_rat`); for every factor source `logPartB_isSome` with `factorsOf_spec` (H-1, H-2) | owed; **fails today** (fuzz) |
| 7 | `rootOkG` false on the producer's output | `rootSumsB_rootOk` (core 4), its hypotheses from `restQ_spec`, `sqfreeQ_spec`, `factorsOf_spec`, `logInputs_eval_zero`, `logInputs_den_monic` (M-4) | owed |
| 8 | `ippEntryX = none` (non-polynomial remainder) | `logPartB_rem_poly` (M-3 (a), in `MO C n`) with `ippEntryX_isSome`, `rootSumsB_root_gcd`, `dynGcd_spec`, `rootSumsB_prod` | owed |
| 9 | level 0: `logStageB` answers `no` or `err` | `logStage_base_ok` (M-3 (e), the producer in `C(x)`) | owed |
| 10 | `risch`: the run's `int` certificate fails `checkTowerIntegral` | `runX_int_check` (no log-tower or regularity hypothesis), with `logPartB_logs_ne_zero`, `lvlToRat_sound`, `rootSumsB_rootOk`, and Q3's `logStage_ok_cond`, `ippEntryX_some`, `checkTowerIntegral_up`, `polyIntQ` | owed |
| 11 | an exp step | `runX_exp` (proved by definitional unfolding; test in `Test/P10cTotality.lean`) | **done** |

Assembled by `logStage_ne_err` (rows 5–8, every factor source), `runX_total` (rows 1–9, 11) and
`risch_ne_unknown_of_logTower` (with row 10 and `isLogB_iff`). Not P10c: the irregular-tower
answer (P7), `parametricLogDeriv` and `risch_unknown_spec` (P11).

### Pre-sign-off checklist (v2)

1. **Rule 9c.**

   | stage / checker | input | kind |
   |---|---|---|
   | `logStageB` | `f` | problem data |
   | `logInputs` | `a, B, d` (Hermite, `residueInputsX`), `R` (`rtResultantM`) | computed from `f` |
   | `readMonic`, `sqfreeQ`, `restQ` | `Rm`, `Rq`, `rest` | computed |
   | `logPartB` | factor list `Rs rest` | **witness**, checked by `factorWitnessOk`; else `[rest]` |
   | `unitTest` | `c` (a leading coefficient, computed); output `inv` / `G, H` | **witnesses**, checked by multiplication and degrees (L-3) |
   | `dynGcd` | `p = tConst d`, `q = tRT R a B` | computed |
   | `rootSumsB` | `R` (a factor or a split, each checked); D5 evidence | **witness**, checked by `rootOkG` in the run |
   | `liSolve_const` | the `solveSel` reader's rational matrix | **witness**, checked by `ratWitnessOk` |

   No problem data is supplied: the factor source is a function of `rest` only, and every
   lemma about `logPartB` holds **for every `Rs`**.
2. **Degenerate settings.**

   | setting | row / statement | test |
   |---|---|---|
   | empty, zero, unit, constant, repeated, extra or wrong-product factor lists | `factorWitnessOk` rejects, `factorsOf` falls back to `[rest]` | **12 `#guard`s** in the draft (§10): 9 rejections, 3 fallbacks |
   | non-monic factorization (L-2) | accepted after `monicQ` | `#guard` (`2z² − 1/4`, `z²/2 − 1/24`) |
   | `monicQ 0` | stays `0` (cannot pose as a unit) | `#guard` |
   | `rest = 1` (all residues rational; P10.7's example) | `logPartB` returns no root sums | `#guard restQ ((z−1)(z−2)) = 1` |
   | `deg d = 0` (M-2) | `rtResultantM_deg_zero`, `monicConstB_of_natDegree_eq_zero` | `#guard readMonic 5 = some 1`; the run's rows `0`, `3` (fuzz) |
   | `R = 0`, constant `R` in core 2 | `hR`; `G = 1` | stated |
   | `deg R = 1` (no split possible) | `rootSumsB_isSome`, fuel `≥ 1` | at implementation (T-2's base case) |
   | `fuel = deg R − 1` (L-1) | `hfuel` | T-2 (owed) |
   | a reader that rejects a rational (H-2) | the replacement needs the `Lvl n` reader | T-1 (owed) |
   | `f = 0`, `f ∈ k`, repeated factors; `p = 0` in IPP; `Dℚ = 0` | as in status 6 | fuzz rows; existing P10b rows |
   | characteristic `p` | not applicable (`Lvl n` has characteristic 0) | — |

3. **Honest-input controls** (owed at implementation, unchanged):
   - the three `internalError` targets of `Test/P10cTotality.lean` must become `integral`;
   - their controls stay `integral`;
   - the `notElementary` rows (`1/t`, `t/(x+1)`, `∫ log(log x)`) must not change;
   - honest witnesses are accepted (`#guard`s above).
4. **Stated lemmas:** every stage and definition has one (Appendix I v2). Item 7 checks the table
   mechanically.
5. **Path coverage:** every exit of `runX` on log towers is a row above (Q4 of the review: none is
   missing). End-to-end paths: the fuzz rows and the three (b′) targets at levels 0 and 1, run at
   implementation.
6. **Stand-ins:** none in path tests. Owed tests, to be added with the producer bodies (rule 9b):
   - **T-1** (H-2): a type synonym of `ℚ` whose `ToRat` rejects `−1/8`. On F1, the trivial witness
     gives `none` and `[z² − 1/8, z² − 1/12]` gives `some`. On `Lvl n`, `logPartB_isSome` holds.
   - **T-2** (L-1): a split chain with irrational residues, nested quadratics with gcd degrees 1,
     2 and 3. Fuel `deg R` passes; `deg R − 1` fails.
   - **T-3**: the review's leaf-verifier controls (a leaf with another leaf's `S`; one leaf's `S`
     on all of `rest`), rejected by `rootOkG`.
7. **Failure-site table (new item):**
   `python3 scripts/check_failure_sites.py notes/decisions/0005-phase3-design.md --section "P10c status 7" --draft ~/scratch/p10c2/Part2.lean`
   passes on all 11 rows. Its first run failed rows 10 and 11: hypothesis names (`hT`/`hreg`
   as code) and `rfl` were cited as if they were lemmas; the cells were reworded. On v1 (status 6
   against `Part2v1.lean`) it fails rows 6, 7, 8 (H-1) and 11.

### Estimate (re-estimated, M-3)

| item | lines |
|---|---|
| (b′) producer with cores 1–4 (P10.10), plus `rootSumsB_isSome` for every divisor and the checked `unitTest` | 1,350–2,250 |
| producer correctness on `Lvl n` (division, extended gcd, `solve`, array kernel) | 300–600 |
| **M-3 (a) in `MO C n` at every level**: transfer of logs and root sums by `psiF (emb C n)`, the root partition (`linQ · Π leaves = Rq`), RT over `MO C n` with `constantsAlgClosed_MO`, `ippEntryX_isSome` (was 100–200) | 300–550 |
| M-3 (e), the level-0 producer in `C(x)` | 100–200 |
| M-1: `solveArrQ_inl_mem`, `liSolve_const` | 100–200 |
| M-2: `readMonic_isSome`, `rtResultantM_deg_zero`, `monicConstB_of_natDegree_eq_zero`, `readMonic_base` | 80–150 |
| M-4: `logInputs_*`, `sqfreeQ_spec`, `restQ_spec`, `factorsOf_spec`, `logPartB_logs_ne_zero`, `lvlToRat_sound` | 200–350 |
| remaining totality lemmas, `runX_int_check`, `lvlToRat_ratCast` | 300–500 |
| owed tests T-1–T-3 | 100–150 |
| **total** | **2,830–4,950** |

That is about 9–16 weeks at P10.4's rate (310 lines a week). Status 6 had 2,100–3,650.

**Asked of the lead:**
1. Sign off the (b′) definitions of Appendix I v2:
   - `factorWitnessOk` (monic comparison with `rest`), `factorsOf`, `unitTest` (checked, with
     `split G H`), `dynGcd`, `rootSumsB` (fuel convention), `logPartB`;
   - `logStageB`, which replaces `logStage`'s body;
   - the helper definitions `logInputs`, `logRem`, `readMonic`, `restQ`, `linQ`, `monicQ`,
     `evalAt`.
2. Sign off the new statements: §1–§8 of Appendix I v2. The signed-off ones (`paramAns_isSome`,
   `risch_ne_unknown_of_logTower`, `risch_correct_logTower`) are unchanged.
3. Order of work (unchanged from status 6), with T-1–T-3 alongside the producer.

## P10c status 6 (2026-11-03): part 2 design (totality, the (b′) producer), for sign-off

**Superseded by P10c status 7** (revised after review; its draft v1 is no longer Appendix I).

Branch `p10c-part2`. Draft: `~/scratch/p10c2/Part2.lean`, copied as **Appendix I**. It elaborates
with 0 errors and 17 `sorry` warnings (statements and producer bodies, scratch only).

**Merged before this:** `p10c-tests-back` (full suite passed): the four checks are back in
`Test/`, and CI has no native build.

### Fuzz batch: where totality fails today

The runs are in scratch (`~/scratch/p10c/Fuzz.lean`, `Fuzz2.lean`), interpreted:

| batch | inputs | result |
|---|---|---|
| level 0 | 16 rational functions (non-rational residues `1/(x²−2)`, `1/(x³−2)`, `1/(x⁴+1)`, `1/(x⁶−1)`; repeated factors; P10.7's rational blocking example `1/x + 2/(x−1) + 2/(x−2)`; `0`, `3`) | all `integral` |
| level 1 (`t = log x`) | 24 (`t`, `t²`, `t³`, `1/t`, `1/(x t)`, `1/(x(t²−2))`, `t/(x+1)`, `1/(x²t)`, repeated factors, …) | 21 `integral`, 3 `notElementary` (`1/t`, `t/(x+1)`, `1/(x²t)`) |
| targeted | P10.7's reducible-modulus case with **non-rational** residues | **3 × `internalError`** (below) |
| level 2 (`s = log log x`) | 6 (`s`, `1/s`, `1/(x t s)`, `s/(x t)`, `s²/(x t)`, `1/(x t (s²−2))`) | all `integral`/`notElementary`; about 300 s for the six |

**The `internalError` inputs** are now permanent tests in `Test/P10cTotality.lean`, to flip
to `integral`:
- `1/(x²−2) + 1/((x−1)²−2) + 1/(x²−3)` (level 0);
- `1/(x²−2) + 1/((x−1)²−2) + 1/(x²−8)` (level 0);
- the first one in `t` with the factor `1/x` (level 1).

The squarefree non-rational part of `R` is `(z² − 1/8)(z² − 1/12)` (respectively
`(z² − 1/8)(z² − 1/32)`). The gcd `gcd(d, a − α·Dd)` has degree 2 at the roots of the first
factor and degree 1 at those of the second. So Euclid modulo the reducible `R` meets a leading
coefficient that vanishes at some roots only. This is the case P10.7 predicted, and the reason
for (b′). Controls: the same shapes without the mismatch answer `integral`.

### Everything P10c still owes

The run's failure sites on log towers, each with the statement that excludes it (Appendix I):

| # | failure site | excluded by | status |
|---|---|---|---|
| 1 | `pipeline`: `liouRunX` fails, `h = 0`, `solveSel` returns `inr`, `pipeChecks` (incl. `nB ≥ 0`) or `ansCheckX` false | `paramAns_isSome` (H v5, signed off). Sub-items: producer correctness of division, extended gcd, `solve` and the array kernel; `exists_W` on the executable data; `nB ≥ 0` (P10b point 6) | owed |
| 2 | `limitedIntegrateX = fail` | `limitedIntegrateX_ne_fail` (from 1) | owed |
| 3 | `ippCheckX` false on a `sol` | `limitedIntegrateX_sol` (`Check` in `Lvl n` from `paramAns_spec` and the injective `emb`, then `ParamRdeAns.sound`) | owed |
| 4 | IPP fuel runs out | `ipp_next` (degree drops); part of `ippLoop_ne_err` | owed |
| 5 | `logPartX`: a coefficient of `R`'s monic part is not read as a rational | core 2 (`monic_dvd_toK_rat`; no regularity, L-1) and **`lvlToRat_ratCast` (new)** | owed |
| 6 | the root-sum producer meets a zero divisor or a failed `xgcd` | **(b′)** (`rootSumsB`, dynamic evaluation; core 3, core 4) | owed; **fails today** (fuzz) |
| 7 | `rootOkG` false on the producer's output | cores 3–4 | owed |
| 8 | `ippEntryX = none` (non-polynomial remainder) | M-3 (a): core 3 with `rothsteinTrager_monomial` | owed |
| 9 | level 0: `logStage` answers `no` or `err` | `logStage_base_ok`; M-3 (e), the producer in the model `C(x)` | owed |
| 10 | `risch`: the run's `int` certificate fails `checkTowerIntegral` | **`runX_int_check` (new; not listed before)** | owed |
| 11 | an exp step | outside log towers: `notYetImplemented` (test added) | test done |

Not P10c: the irregular-tower answer (P7, `Test/IrregularTower.lean`), `parametricLogDeriv` and
`risch_unknown_spec` (P11).

**Observation (I-6):** level 2 is slow interpreted, about 300 s for six integrands. It is not a
totality item.

### The (b′) producer (new definitions, for sign-off)

As in P10.7, with L-2's two conditions:
- **`factorWitnessOk R Rs`:** `Rs` is nonempty, each factor is monic with `deg ≥ 1`, and
  `Π Rs = R`. A failing witness is discarded, and the run uses `[R]` (never `unknown`).
- **`unitTest R c`:** an extended gcd of `c` and `R` in `K[z]`. The result is:
  - `unit inv` (Bézout with `gcd = 1`);
  - `split G`: a proper monic divisor, read in `ℚ[z]` by `ToRat` and checked by multiplication
    (core 2 makes it rational on every tower);
  - `fail`: the reader failed, impossible by core 2 and `lvlToRat_ratCast`.
- **`dynGcd R`:** Euclid in `(K[z]/(R))[t]`. Coefficients are reduced modulo `R` and zero
  leading coefficients are stripped (L-2.1). Each leading coefficient is unit-tested, and the
  result is the monic gcd `S` or a `split`.
- **`rootSumsB η₀ a B d fuel R`:**
  - on `split G`, it recurses on `G` and `R/G`; the measure is `(deg R, deg_t)`, and the fuel is
    `deg R` splits;
  - on `gcd S`, it builds D5's evidence exactly as `rootSumX` does now.

  Invariant (`rootSumsB_prod`): the leaves multiply to `R`.
- **`logPartB`:** rational residues as now (`fastRationalRoots`), then `rootSumsB` on each factor
  of the checked witness of the rest. `logPartB_isSome_iff`: the witness affects only speed and
  output shape. In P10c the factor source is the trivial `[rest]`, as P10.7 recommended; a real
  factorizer is optional code.
- `logStage` uses `logPartB` in place of `logPartX`. The output type `RootSumG` (D5) and S14′
  are **unchanged**, so soundness (`risch_sound`) is untouched.

### Pre-sign-off checklist

1. **Rule 9c.** The producer's inputs are `a, B, d` (computed by Hermite and `residueInputsX`) and
   `R` (computed by `rtResultantM`). The witnesses are the factor list (checked by
   `factorWitnessOk`), Bézout coefficients (checked by multiplication), the splits `G` (checked by
   multiplication) and the root-sum evidence (checked by `rootOkG`). No problem data is
   supplied.
2. **Degenerate settings:**

   | setting | row | test |
   |---|---|---|
   | `q = 0`, negative, non-integer `q` at levels 0–2; non-rationals | `lvlToRat_ratCast` | `Test/P10cTotality.lean` (**done**, with controls `x`, `t`, `x + 1/2`) |
   | `R` constant (`deg 0`) in core 2 | `G = 1`, rational | at implementation |
   | `R = 0` in core 2 | excluded by `hR` (everything divides 0) | stated |
   | `R` not monic in `rootSumsB_prod` | the leaves are monic, so `hR : R` monic is needed | **added** to the statement |
   | empty, constant or zero factor list | rejected by `factorWitnessOk` (`Rs ≠ []`, `deg ≥ 1`, monic; zero is not monic) | at implementation (L-6) |
   | a factor list with the wrong product | rejected | at implementation |
   | `f = 0`, `f ∈ k`, repeated factors | `logStage_ne_err` | fuzz rows `0`, `3`, `1/((x²−2)²)`, `1/(x(t²−2)²)` |
   | `p = 0` or constant in IPP | `ippLoop_ne_err` holds for **any** `p` (LI answers `sol` or `no`) | existing P10b rows |
   | the zero derivation (level 0, `Dℚ = 0`) | `logStage_base_ok`: the residue test passes trivially | fuzz level 0 |
   | an exp step | `notYetImplemented` | `Test/P10cTotality.lean` (**done**) |
   | characteristic `p` | not applicable: `Lvl n` has characteristic 0 | — |

3. **Honest-input controls:**
   - the three `internalError` targets must become `integral`;
   - their controls already answer `integral`;
   - the existing `notElementary` rows (`1/t`, `t/(x+1)`, `∫ log(log x)`) must not change.
4. **Stated lemmas:** Appendix I.
5. **Path coverage:** every exit of `runX` on log towers is in the table above; each row is a
   stated lemma of this task. The end-to-end paths are the fuzz rows and the three (b′) targets
   at levels 0 and 1.
6. **Stand-ins:** none.

**Estimate** (P10.10's figures, minus what is done): the (b′) producer with cores 1–4 takes
1,300–2,150 lines. Producer correctness on `Lvl n` takes 300–600, M-3 (a) and (e) 200–400, and
the remaining totality lemmas with `runX_int_check` and `lvlToRat_ratCast` 300–500. Total
**2,100–3,650 lines**.

**Asked of the lead:**
1. Sign off the (b′) definitions as described: `factorWitnessOk`, `unitTest`, `dynGcd`,
   `rootSumsB`, `logPartB`, with `logStage` switched to `logPartB`.
2. Sign off the new statements in Appendix I:
   - `lvlToRat_ratCast`;
   - `monic_dvd_toK_rat`;
   - `rootSumsB_prod`;
   - `logPartB_isSome_iff`;
   - `limitedIntegrateX_ne_fail`;
   - `limitedIntegrateX_sol`;
   - `logStage_ne_err`;
   - `logStage_base_ok`;
   - `ippLoop_ne_err`;
   - `runX_total`;
   - `runX_int_check`.

   The signed-off ones (`paramAns_isSome`, `risch_ne_unknown_of_logTower`,
   `risch_correct_logTower`) are unchanged.
3. Order of work: I propose `lvlToRat_ratCast` and the IPP/LI lemmas (2–4) first, then
   `paramAns_isSome`, then (b′) with cores 1–4, then the assembly.

## P10c status 5 (2026-11-03): lead's decisions on P10c status 4

1. **`p10c-o34` merged** (full suite passed at `dc521b1`; afterwards only this docstring and ADR
   text changed, and `lake build` was rerun). Deviations 1–4 accepted.
   - **Deviation 5:** `ToRat` (`Risch/Run/ToRat.lean`) is **signed off as a new class**. The
     basis is that no correctness of the reader is assumed: `solveSel_eq` holds for any rational
     reader, and the other uses check its output (`rootOkG`, `ratWitnessOk` in `reduceX`).
     This is stated in `ToRat`'s docstring.
   - The `[CharZero K] [ToRat K]` binders on `pipeline`, `pipeline_eq_some` and `pipeline_spec`
     stand.
2. **The four `slowtests` checks move back to `Test/`** (100 s interpreted). The native build and
   cache leave CI. `Scripts/SlowTests.lean` (`lake exe slowtests`) stays as an opt-in tool, not
   run in CI.
   Done:
   - `Test/P10cAccept.lean` restored (36 s);
   - `Test/P10cF1.lean`'s level-1 `#guard` restored (file 23 s);
   - `Test/IrregularTower.lean`'s `risch` `#guard` restored (file 30 s);
   - negative control: a copy of `P10cAccept` expecting `integral` fails (rc 1);
   - the CI cache step and the two `slowtests` steps removed; the lakefile target kept, with a
     comment marking it opt-in.
3. **The acceptance test is signed off as complete** (computed path, no stand-ins). P10c
   continues with:
   - `paramAns_isSome`;
   - the root-sum producer (b′) and its correctness, including level 0;
   - `risch_ne_unknown_of_logTower` with the `notYetImplemented` test;
   - `risch_correct_logTower`.

## P10c status 4 (2026-11-03): O3 and O4 implemented; remeasurement

Branch `p10c-o34` (from `main` after the `p10c-exe-main` merge). **Not merged.**

**O3** (`Risch/Linear/ArrQ.lean`):
- `solveArrQ ι` runs `solveArr`'s recursion with the matrix over `ℚ` (pivot and multipliers in
  `ℚ`); only the right-hand side and the back substitution are computed in `K`.
- `ratWitnessOk` checks a rational witness entrywise. `solveSel` uses `solveArrQ` on a passing
  witness (read by the unverified `ToRat.toRat?`), and `solveArr` otherwise.
- Proved: `solveArrQ_map` (agreement with P6's `solve` on the mapped matrix), `solveArrQ_eq`,
  `solveSel_eq` (agreement with `solveArr` for **any** reader), `ratWitnessOk_toMatrix`.
- Call sites: the pipeline's final solve and `limitedIntegrateX`'s solve. `limitedIntegrateX_no`
  rewrites by `solveSel_eq`.
- `ToRat`/`lvlToRat` moved unchanged from `Risch/Run/Run.lean` to `Risch/Run/ToRat.lean`.

**O4** (`Risch/Run/Reduce.lean`):
- `reduceAns`, `SelOk` (as signed off: a constant `P` with `P·V = I`).
- Proved: `reduceAns_check`, `reduceAns_spans`, `reduceAns_map`, `deriv_ratCast`, and
  `reduceX_spec`: for **any** ring hom `ψ` into a characteristic-0 differential field, if the
  mapped answer passes `Check` and spans, so does the mapped `reduceX` answer.
- `paramAns` applies `reduceX g` to every `pipeline` answer. `paramAns_spec` (statement
  unchanged) adds `reduceX_spec` at both cases.

**Deviations from the drafts:**
1. **`reduceAns` takes `(r′ : ℕ) (V : Fin r′ → …)`** instead of a `List`. Mapping a list changes
   its length only propositionally, so `reduceAns_map` (needed for the model transfer) would
   need heterogeneous equalities. Same meaning; `hspan` uses `Set.range V`.
2. **The kernel is computed over `ℚ`** (`kernelArr` on the rational witness checked by
   `ratWitnessOk`); `V` is its image. In the model, `kernel_map` identifies the mapped `V` with
   the kernel of the mapped matrix, and `kernel_mem_subfield` shows its vectors are constant.
   The draft said "`V := kernel` of the answer's `A`" without fixing the field; eliminating
   over `Lvl n` would cost what O3 saves.
3. **No `ansCheckX` re-check of the reduced answer.** `reduceX_spec` proves `Check` and `Spans`
   with no hypothesis on `ψ` (not even `hD`), so the re-check would be redundant. The checklist
   tests run `ansCheckX` on reduced answers anyway.
4. **The executable selector** is over `ℚ`:
   - `selQ` gives the free-column candidate, unverified;
   - `selOkQ` checks `P·V = I` by multiplication;
   - its image is constant by `deriv_ratCast`.
5. **`pipeline`, `pipeline_eq_some` and `pipeline_spec` gain `[CharZero K] [ToRat K]` binders**
   (for `Rat.castHom` and the reader). Their conclusions are unchanged. `paramAns_spec`,
   `limitedIntegrateX_no`, `risch_sound` and the other signed-off statements are textually
   unchanged.

**Checklist results:**
1. **Rule 9c:**
   - O3: the rational matrix is a witness checked by `ratWitnessOk`; `solveSel_eq` holds for any
     reader.
   - O4: `V` is computed (the kernel); `P` is a witness checked by `selOkQ`; `ans` and `g` are the
     stage's own data.
   - No problem data is supplied.
2. **Degenerate cases, machine-checked:**
   - O3 (`Test/P10cO3.lean`):
     - `m = 0`, `n = 0`, the zero matrix (with zero and nonzero right-hand sides), a zero first
       column;
     - a non-rational entry (fallback);
     - forged witnesses (rule 9b): a lying reader rejected; a short row hiding a nonzero entry
       rejected; a short row over a zero entry accepted correctly; extra entries beyond `n`
       ignored with the same answer;
     - a negative control for the agreement test itself.
   - O4 (`Test/P10cO4.lean`):
     - an empty kernel (`r′ = 0`, row `c₀ = 0`);
     - `r = 0`, `s = 0` (kept), `m = 0`;
     - a non-rational entry (kept) against its rational control (reduced);
     - forged selectors rejected;
     - a non-kernel `V` making `ansCheckX` fail, so the kernel hypothesis is needed.
3. **Honest controls:**
   - O3: a consistent system (solution checked) and an inconsistent one, both on the `ℚ` path.
   - O4: four level-0 pipeline answers, reduced (for example `r = 5, s = 7` to `r′ = 1, s′ = 2`)
     and still passing `ansCheckX`.
   - LimitedIntegrate(`1/(x+1)`, `1/x`) is still `no` (`Test/P10bPath.lean`), and
     LimitedIntegrate(`1`, `1/(x log x)`) is still `sol` (`slowtests`).
4. **Stated lemmas:** RISCH-60, RISCH-61 in the lemma map.
5. **Path:** `∫ log(log x)` through both solves and `reduceX` at levels 0 and 1 (`slowtests`).
6. **Stand-ins:** none.

**Remeasurement** (quiet machine, sequential, `scripts/proclimit.py`):

| | compiled `slowtests` (4 checks) | interpreted `∫ log(log x)` + control | interpreted, all 4 checks |
|---|---|---|---|
| `main` (O2) | 189–191 s | 474 s | ≈ 32 min (8 + 13 + 11, "P10c status 2") |
| + O3 | **55 s** (19.2 / 1.4 / 18.7 / 15.5 s) | **155 s** | not measured |
| + O3 + O4 | **10 s** (3.2 / 1.4 / 2.5 / 2.9 s), peak RSS 74 MB | **37 s** | **100 s** (one file, with a negative-control guard) |

The interpreted runs include about 10 s of import and elaboration. With O3 and O4, the 5-minute
bound is met **interpreted** as well (37 s). The lead's decision (c) may therefore be revisited:
moving the four checks back to `Test/` would cost about 100 s of interpreted CI time and remove the
native build (≈ 7 min cold).

**Asked of the lead (P10c sign-off point):**
1. Review and merge `p10c-o34` (O3 + O4, with the deviations above).
2. Keep the compiled runner (c), or move the four checks back to `Test/` now that they take
   100 s interpreted.
3. Sign off the completeness of the P10c acceptance (`∫ log(log x)` → `notElementary`, computed
   path, no stand-ins), or name what P10c still owes.

## P10c status 3 (2026-11-03): the compiled slow tests (decision (c))

**Lead's decisions** (after "P10c status 2"):
1. Compiled code: **option (c)**. Move `P10cAccept`, `P10cF1`'s level-1 test and `IrregularTower`'s
   `risch` call into the compiled runner, with its wrong-answer negative control; everything else
   stays interpreted. CI caches the native objects; the cold-build cost is recorded. Option (b) is
   not adopted.
2. O3 and O4 signed off: implement O3, then O4, with their checklist tests, and remeasure both
   interpreted and compiled (below, and "P10c status 4").
3. O1 dropped.

`p10c-f1` and `p10c-perf` were merged into `main` (full suite passed at `07a0478`, "P10c status
2").

**The runner** (`Scripts/SlowTests.lean`, `lake exe slowtests`, lakefile target `slowtests`).
Four checks, each comparing a computed answer with the expected one, as the `#guard`s they
replace did:

| check | computation | expected | formerly |
|---|---|---|---|
| `accept` | `risch` on `∫ log(log x)` | `notElementary` | `Test/P10cAccept.lean` (removed) |
| `accept-control` | `risch` on `∫ Ds = ∫ 1/(x log x)` | `integral` | `Test/P10cAccept.lean` |
| `li-level1` | LimitedIntegrate(`1`, `1/(x log x)`) at level 1, the solution checked | `sol, checked` | last `#guard` of `Test/P10cF1.lean` |
| `irregular` | `risch` on `∫ κ/(x+1)` over `ℚ(x)(log x)(log x²)` | `notElementary` (the current **wrong** answer; P7 flips it to `invalidTower`) | last `#guard` of `Test/IrregularTower.lean` |

- The fast checks stay in `Test/`: `P10cF1`'s degenerate rows, and `IrregularTower`'s `D κ = 0`,
  `κ ≠ 0`.
- **Negative control** (rule 9): `slowtests --wrong` compares every check with a deliberately
  wrong expectation and must exit 1. CI and the full suite run `slowtests --wrong --only
  li-level1` and fail unless the exit code is 1. All four mismatches were observed (exit 1).
- `set_option compiler.extract_closed false` in the runner, and `liCheck` takes a `Unit`
  argument. Otherwise the closed terms are evaluated at program start: `--only` would not
  select, and the timers print 0 ms (seen in measurement (c) of "P10c status 2", and again for
  `liCheck` before the fix).
- Like `#guard`, these checks are evaluated, not kernel proofs. They are compiled instead of
  interpreted.

**Times** (quiet machine, `scripts/proclimit.py`, 4 cores), without O3/O4 (`main` + runner):

| check | time |
|---|---|
| `accept` | 64.6 s |
| `accept-control` | 1.4 s |
| `li-level1` | 63.6 s |
| `irregular` | 60.7 s |
| total | **191 s**, peak RSS 76 MB |

**Cold build of the runner** (the `.c` files from the Mathlib cache; all native objects of the
dependencies and of Risch moved aside first): **407 s** for 5,745 jobs, about 2,866 of which
compile C objects; peak RSS 4.2 GB; 4 cores. The objects come to about 400 MB (28,698 files,
counting the `.hash`/`.trace` files). A warm rebuild after a Risch change takes 13 s plus the
changed modules.

**CI** (`.github/workflows/ci.yml`):
- After the lean-action build step, `actions/cache@v4` restores
  `.lake/packages/*/.lake/build/ir/**/*.c.o*`, keyed on `lean-toolchain` and `lake-manifest.json`.
  It is restored after the packages exist, because lake would not clone into a partly restored
  directory. It is saved at the end of a job whose key was new.
- Steps "Compiled slow tests" (`lake build slowtests`, then the runner) and its negative control.
- CI impact: about 7 min for the first run per dependency pin, plus about 3 min for the run
  (10 s with O3/O4, "P10c status 4"). Afterwards, the cache restore (about 400 MB) and the run.
  Not yet observed on GitHub: the first CI run after the merge will show the real numbers.

## P10c status 2 (2026-11-03): O2, O1, the remeasurement, compiled code, and the O3/O4 drafts

Branch `p10c-perf` (from `p10c-f1`). The measurement branches are `p10c-compiled` and `p10c-exe`.
They change the lakefile and are **not on `main`**.

### O2 (done) and O1 (measured: no effect, not committed)

- **O2.** `solveArr` computes its row multipliers once, as an array. `solveArr_eq` is re-proved;
  no statement changes.
- **O1 at the call sites: no measurable effect,** so no code was committed. Microbenchmarks
  (scratch `~/scratch/p10c/Inst*.lean`):

  | test | without binding | instances bound once (`letI`) |
  |---|---|---|
  | 8 × 8 solve over `Lvl 1` at generic `n` | 43.7 s | 44.0 s |
  | 10 equality tests at generic `n = 2` | 2.8 s | 3.0 s |
  | 10 steps `b + a − a` at generic `n = 2` | 7.9 s | 7.6 s |

  A `levelData` variant with the recursive call bound once (`levelDataB`) is **slower**: one
  level-2 operation takes 3.2 s against 2.1 s.
- **Cost per level.** One small operation (`(x + 3)/(x + 1)`) takes:

  | level | time |
  |---|---|
  | 1 | 57 ms |
  | 2 | 2.1–2.4 s |
  | 3 | 84 s |

  That is about 40× per level. Even `decide (a = a)` at level 2 takes 276 ms, and so does
  constructing `0`.
- **Where the overhead is.** The concrete/generic gap (P10c status 1, R1) is therefore not
  instance construction at the call sites. It is the cost of interpreting the nested
  `Frac`/`CPolynomial` operations, which compiled code removes (below).

### Remeasurement and compiled code (quiet machine, sequential, `scripts/proclimit.py`)

`ps` before each run showed only two idle Claude sessions (< 3% CPU).

| | how | `∫ log(log x)` + control | extra build | notes |
|---|---|---|---|---|
| **(a)** interpreted, with O2 | `lake env lean Test/P10cAccept.lean` | **474 s** (was 13–18 min) | none | peak RSS 3.9 GB |
| **(b)** `precompileModules = true` | `lake lean Test/P10cAccept.lean` | **81 s** (elaboration and dynlib loading included) | **≈ 24 min:** the first `lake build` was killed at 1226 s by the 13 GB RSS limit (4 threads); the rebuild with `LEAN_NUM_THREADS=2` finished in 212 s, peak 7.4 GB. 19,211 jobs, because Lake compiles **every dependency** (Mathlib, CompPoly) to shared libraries. `.lake/packages/mathlib/.lake/build/lib` is 6.3 GB | negative control: a copy expecting `integral` fails (rc 1, guard error) |
| **(c)** compiled runner `lake exe accept` (`Scripts/Accept.lean`) | `.lake/build/bin/accept` | **66 s** (peak RSS 76 MB) | 274 s for 5,745 jobs, **after (b)**, so Mathlib's C objects already existed. A cold build compiles the C code of every imported Mathlib module (not measured; at least (b)'s order) | the runner exits 1 unless the answers are `notElementary` and `integral`; its internal timers print 0 ms because the closed terms are evaluated at initialization |

**CI impact** (GitHub `ubuntu-latest`; CI uses the Mathlib olean cache, which has no C objects or
dynlibs):
- **(a):** no build change. The test step grows by about 8 min (`P10cAccept`), plus 13 min
  (`P10cF1`) and 11 min (`IrregularTower`).
- **(b):** every CI run must compile Mathlib's C code and dynlibs (≈ 20–30 min on 4 cores, at a
  memory peak near the runner's 16 GB unless the thread count is limited). After that, every
  `Test/*.lean` with `#eval`/`#guard` runs natively. Cacheable with `actions/cache` on `.lake`
  (several GB).
- **(c):** the same C compilation, once, for the executable only. The tests stay interpreted, and
  only the acceptance check moves into the exe. A slow-job candidate.

**The 5-minute bound** is reached by (b) and (c), not by (a) alone (474 s). With O3 and O4, (a)
may get under it; not measured, since they are not implemented. The fallback (`Test/Slow/`) is
therefore **not** executed: (b) or (c) reaches the bound, and the choice is the lead's.

**Full suite** (`~/scratch/fullsuite.sh` on `p10c-perf`, with O2), exit 0:
- build: 2880 jobs; no `sorry`;
- imports: 94 files;
- axiom audit: 2863 declarations;
- lemma map: 114 rows;
- array timing: 5.9 s;
- proclimit tests passed;
- `Test/*.lean`: 0 failures, **including `Test/P10cAccept.lean`** (a `ps` watcher saw the suite
  run it at 18:24:42);
- both mutation checks: PASS.

### O3 draft (for sign-off): elimination with the constant matrix over `ℚ`

Scratch: `~/scratch/p10c/O34.lean`; the statements elaborate, with `sorry` only there.

```lean
def solveArrQ (ι : ℚ →+* K) : (m n : ℕ) → Array (Array ℚ) → Array K → Array K ⊕ Array K
  -- solveArr's recursion: the pivot is chosen and the multipliers computed in ℚ;
  -- the right-hand side is updated in K by `U i − ι (c i) * U p`
def ratWitnessOk (ι : ℚ →+* K) (m n : ℕ) (A : Array (Array K)) (B : Array (Array ℚ)) : Bool :=
  decide (∀ i : Fin m, ∀ j : Fin n, ι ((B.getD i #[]).getD j 0) = (A.getD i #[]).getD j 0)
theorem solveArrQ_eq (ι) (m n A B u) (hB : ratWitnessOk ι m n A B = true) :
    (solveArrQ ι m n B u).map (Arr.toVec n) (Arr.toVec m) =
      (solveArr m n A u).map (Arr.toVec n) (Arr.toVec m)
def solveSel (ι : ℚ →+* K) (toQ : K → Option ℚ) (m n : ℕ) (A : Array (Array K)) (u : Array K) :
    Array K ⊕ Array K   -- solveArrQ on a passing witness `A.mapM (·.mapM toQ)`, else solveArr
theorem solveSel_eq (ι toQ m n A u) :
    (solveSel ι toQ m n A u).map (Arr.toVec n) (Arr.toVec m) =
      (solveArr m n A u).map (Arr.toVec n) (Arr.toVec m)
```

- **Call sites:** the pipeline's final solve (the rows are constants of `K`), and
  `limitedIntegrateX`'s solve (`liMat`, constants of `Lvl n`). Both use `solveSel` with `ι` the
  cast and `toQ = ToRat.toRat?`.
- **Proofs:** they rewrite once by `solveSel_eq`. `pipeline_eq_some`, `pipeline_spec` and
  `limitedIntegrateX_no` keep their statements.
- **Checklist:**
  1. **Rule 9c.** `B` is a witness produced by the unverified `ToRat` and checked entrywise
     (`ratWitnessOk`). `solveSel_eq` holds for **any** `toQ`, so a wrong `ToRat` changes only
     speed.
  2. **Degenerate cases:**
     - `m = 0`, `n = 0` and the zero matrix: the same recursion as `solveArr`;
     - a non-rational entry, or a forged `B`: the fallback `solveArr`;
     - a zero pivot in `ℚ` exactly when it is zero in `K`, since `ι` is injective (char 0) and
       the pivot choice is the same.

     To be machine-checked: `#guard`s comparing `solveSel` with `solveArr` on these, plus a
     forged-witness control that must fall back.
  3. **Honest controls:** the existing path tests, unchanged in outcome.
  4. **Stated lemmas:** `solveArrQ_eq`, `solveSel_eq`.
  5. **Path:** `∫ log(log x)` (both solves).
- **Estimate:** 200–350 lines.

### O4 draft (for sign-off): re-encode each oracle answer by its kernel

```lean
def reduceAns {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m)
    (V : List (Fin (m + ans.r) → k)) : ParamRdeAns k m :=
  ⟨V.length, fun i => ∑ j, V[i] (Fin.natAdd m j) * ans.f j, m,
    fun l => Fin.append (Pi.single l 1) (fun i => -(V[i] (Fin.castAdd ans.r l))),
    fun l => -g l⟩
def SelOk {N : ℕ} (V : List (Fin N → k)) (P : Fin V.length → Fin N → k) : Prop :=
  (∀ i j, (P i j)′ = 0) ∧ ∀ i i', ∑ j, P i j * V[i'] j = if i = i' then 1 else 0
theorem reduceAns_check (b g ans) (h : ans.Check b g) (V)
    (hV : ∀ v ∈ V, IsConstVec v ∧ ∀ l, ∑ j, ans.A l j * v j = 0) :
    (reduceAns g ans V).Check b g
theorem reduceAns_spans (b g ans) (hs : ans.Spans b g) (V) (hV : …)
    (hspan : ∀ x, (∀ l, ∑ j, ans.A l j * x j = 0) → x ∈ Submodule.span k {v | v ∈ V})
    (P) (hP : SelOk V P) :
    (reduceAns g ans V).Spans b g
```

- **Meaning.** A solution `(c, y)` corresponds to a constant kernel vector `(c ; d)` of `A`
  (old `Spans`). That vector is `Σ λᵢ·Vᵢ` with `λ = P·(c ; d)`, constant because `P` and `(c ; d)`
  are constant and `P·V = I`. Then `c = Σ λᵢ·Vᵢ[..m]` (the new rows) and
  `y = Σ dⱼ fⱼ = Σ λᵢ f′ᵢ`.
- **`Check`:**
  - the first `m` columns give `Σ_l (−g_l)·δ = −g`;
  - column `i` gives `Σ_l g_l Vᵢ[l] = Σ_j Vᵢ[m+j](Df_j + b f_j)`, from the old `Check` and
    `A·Vᵢ = 0`.
- **In `paramAns`:**
  - after each `pipeline` answer, `V := kernel` of the answer's `A` (computed, with `kernel_spec`
    for `hspan`);
  - `P` is the free-column selector, a witness checked by multiplication;
  - the reduced answer is kept only when `V.length < ans.r`, else `ans`; both are sound;
  - `ansCheckX` re-checks it.
  - `paramAns_spec`'s statement is unchanged. Its proof adds `reduceAns_spans`, and `kernel_map`
    for the model transfer.
- **Expected effect:** at level 1, `r = 28`, `s = 32` becomes `r′ = dim ker ≤ 30 − rank`, `s′ = 2`.
  The two solves, the Liouvillian state and the level-2 query shrink with it.
- **Checklist:**
  1. **Rule 9c.** `V` is computed (not supplied); `P` is a witness checked by `SelOk`.
  2. **Degenerate cases:**
     - an empty kernel (`r′ = 0`): the rows force `c = 0`, which is correct when only the
       trivial solution exists;
     - `m = 0`;
     - `r = 0`;
     - `s = 0`: the kernel is everything, `V.length = m + r ≥ r`, so `ans` is kept;
     - a selector that is not a left inverse: rejected, and `ans` is kept.

     To be machine-checked.
  3. **Honest controls:** LimitedIntegrate(`1`, `1/(x log x)`) still `sol`;
     LimitedIntegrate(`1/(x+1)`, `1/x`) still `no`; all path tests unchanged.
  4. **Stated lemmas:** `reduceAns_check`, `reduceAns_spans`.
  5. **Path:** `∫ log(log x)` at every level.
- **Estimate:** 300–500 lines.

**Asked of the lead:**
1. **Compiled code:** choose (b), (c), or neither, for `main` and CI.
2. **Sign off O3 and O4** (or one of them) for implementation.
3. **O1:** confirm dropping the call-site version; the data shows no gain.

## P10c status 1 (2026-11-03): F-1 implemented; the acceptance test profiled

**F-1 (signed off) is implemented** on branch `p10c-f1`:
- **Model:** `ChainEv.rawConsRows`, `ChainEv.consRows` (ConstantSystem, using classical
  decidability in the model) and `ChainEv.rows` built from `consRows`, in `Risch/Run/Chain.lean`.
  New lemmas: `consRows_const` (every row constant) and `consRows_iff` (the same constant
  solutions). `rows_iff` now takes `hc : ∀ i, (c i)′ = 0`; all three call sites have it.
- **Executable:** `consRowsX` (the array ConstantSystem) and `innerRowsX` using it, in
  `Risch/Run/Pipeline.lean`. `consRowsX_map` gives the agreement (`constantSystemArr_eq`,
  `constantSystem_map`). `innerRowsX_mem` now takes `hD`.
- **`constantSystem_rhs_zero`** (Lemma 7.1.2, "if `u = 0` then `v = 0`") is in
  `Risch/Linear/ConstantSystem.lean`.
- **Signed-off statements unchanged:** `chain_sound`, `chain_hsound`, `chain_hvec`,
  `pipeline_spec`, `paramAns_spec`, `limitedIntegrateX_no`, `risch_sound`.
- Lemma map: RISCH-59.
- **`t ≠ 0`:** the scratch axiom is gone. The tests use `Lvl.t_ne_zero`, which already existed
  (`Risch/Tower/Level.lean:73`, proved). The scratch timeout came from writing `Lvl.x_ne_zero 1`
  instead.
- **Tests:**
  - `Test/P10cF1.lean`: the degenerate rows (machine-checked), the negative control (the raw row
    `(0, −1/x)` is not constant), and LimitedIntegrate(`1`, `1/(x log x)`) at level 1 answering
    `sol` with the identity checked. About 13 min.
  - `Test/P10cAccept.lean`: the acceptance test, `risch` on `∫ log(log x)` answering
    `notElementary`, with the honest control `∫ Ds` answering `integral`. It passes, 0 errors,
    in **17 min 53 s** (`lake env lean Test/P10cAccept.lean`, run alongside the full suite). The
    5-minute bound is **not yet met**.
- **CLAUDE.md:** checklist item 6 added (stand-ins are temporary).

**Full suite** (`~/scratch/fullsuite.sh` on `p10c-f1`, 2026-11-03), exit 0:
- build: 2880 jobs; no `sorry`;
- imports: 94 files;
- axiom audit: 2863 declarations;
- lemma map: 114 rows;
- array timing: 11.2 s (run alongside the acceptance test);
- proclimit tests passed;
- `Test/*.lean`: 0 failures;
- both mutation checks: PASS.

`Test/P10cAccept.lean` was also run on its own (above).

### The profile (scratch: `~/scratch/p10c/Prof*.lean`, `IO.monoMsNow` around each stage)

The run is interpreted: `#eval` runs the IR interpreter, since `precompileModules` is off and the
lakefile is pinned. Timings vary by ±20% between runs.

| stage | time |
|---|---|
| **`risch T2 s` (`∫ log(log x)`) total** | **700–781 s** |
| level 2: `logStage` (Hermite, residue inputs, resultant, IPP entry) | 6.3 s |
| level 2: `down`, i.e. `runX T1 (−1/t)` (the residue exit) | 0.2 s |
| **level 1: LimitedIntegrate(`1`, `1/(x log x)`), the rest** | **≈ 700–880 s** |
| — `paramAns T1 ![1, −w]` (the level-1 pipeline), total | 195–245 s |
| —— `pipeData` (normal denominator, LinearConstraints, steps) | 0.4 s |
| —— Liouvillian rounds (`liouRunX`, `nB + 1 = 2` rounds) | 17 s |
| ——— level-0 oracle calls (`paramAns T0`): `M = 2` → `r = 6`; `M = 8` → `r = 18` | 5.7 s, 10.1 s |
| —— the answer's rows and `vec` | 1.2 s |
| —— **the pipeline's `solveArr`** (32 rows × 30 unknowns over `Frac (Lvl 0)`) | **143 s** |
| —— `pipeChecks` / `ansCheckX` | 0.9 s / 25 s |
| — **the LI solve** (`solveArr`, 32 × 29 over `Lvl 1`), concrete `Lvl 1` instances | **123–169 s** |
| — the same solve **at a generic level `n` (= 1)**, as inside `limitedIntegrateX` | **520 s** |
| reading `ans.A`, `ans.f`, `ans.W` (closures) | ≈ 10 ms per entry; not a cost |

**Where the time goes:**
1. **R1, generic-level arithmetic: a 3.4× overhead** (520 s against 151 s for the same solve). At
   a generic `n`, the field instances of `Lvl n = Frac (Lvl (n−1))` are rebuilt from `n` at
   runtime. Every operation in `solveArr` goes through them. This explains why
   `limitedIntegrateX` (736–887 s) costs about twice `paramAns` plus a concrete solve (≈ 330–420 s).
   `paramAns` itself is generic too, so its 195–245 s probably carries the same overhead.
2. **R2, Gaussian elimination over rational-function fields:** two solves, 143 s + 151–520 s.
   - Both matrices have **constant** entries: the answer's `A` and `liMat` are constants. Only the
     right-hand side genuinely lives in `Frac K`. But `solveArr` does every operation in the
     field, with gcd normalization of `RatFn`.
   - The multiplier `c i` is a closure, recomputed for every column: `m·n` field divisions where
     `m` would do.
3. **R3, answer size:** a 2-column query gives `r = 28`, `s = 32`. The level-0 answers already
   have `r = 6` and `r = 18`. Nothing reduces the basis or removes dependent rows, so the systems
   are larger than the problem (`rank` is at most `m = 2` plus the kernel dimension).
4. Not a cost: Hermite, the resultant, the residue exit, `down`, and the closure reads.

### Proposed optimizations (decision asked; none implemented)

| item | change | expected effect | sign-off needed? |
|---|---|---|---|
| **O1** | specialize the levels: compute the `Lvl n` instances once per run (one instance value passed down, or `@[specialize]`/`@[inline]` on the recursive instance), instead of rebuilding them per operation | up to the measured 3.4× on the solves | the `Lvl` instances are S11 definitions: **yes**, if their definition changes; no, if only the call sites change |
| **O2** | `solveArr` with the multiplier array memoized (`c` as an `Array`) | `m·n` → `m` divisions per pivot step | no (same function, `solveArr_eq` re-proved) |
| **O3** | eliminate the constant matrix over `ℚ` (its entries are rational on these towers) and carry the right-hand side along as `Frac K` combinations | the field operations on the matrix become rational; only `O(m·n)` RHS updates in `Frac K` | yes: a new executable `solve` variant with an agreement lemma |
| **O4** | reduce each oracle answer: drop dependent rows of `A` and the basis elements that no constraint uses (row-reduce `A` once, over the constants) | smaller `r`, `s` at every level, compounding up the tower | yes: it changes the shape of `paramAns`'s answers (`paramAns_spec`'s statement is unchanged) |

**Recommendation:** O2 first (no definition change), then O1 at the call sites, then remeasure.
O1 and O2 together should bring the acceptance test to about 4–6 minutes: the LI solve goes from
520 s to about 150 s or less. O3 and O4 are likely needed for margin under 5 minutes and for
deeper towers.
- **If under 5 minutes is not reached within P10c:** move `Test/P10cAccept.lean`, and the other
  tests over 5 min (`Test/P10cF1.lean`'s level-1 query, `Test/IrregularTower.lean`), into a
  separate **slow CI job** (`Test/Slow/`, run by a `fullsuite --slow` step), not drop them.
- **Not proposed:** `precompileModules` (a lakefile change; compiled code could be several times
  faster than the interpreter). It is the lead's call.

**Asked of the lead:**
1. Approve the order O2 → O1 (call sites) → remeasure.
2. Decide whether to draft O3 and O4 for sign-off now.

## P10c design, part 1: the acceptance test and a missing ConstantSystem (draft for sign-off, 2026-11-03)

P10c (totality) starts from its acceptance test, `∫ log(log x)` answering `notElementary`
(P10.3 item 5). On `v0.4-sound` it answers `unknown .internalError`. The cause is a definition
gap, not only a missing proof. Fixing it changes signed-off definitions (`ChainEv.rows`, and
through it `ansRows`; the executable `innerRowsX` and `ansRowsX`). **This is P10c's first
sign-off point.** The rest of P10c (part 2: the totality statements and the root-sum producer
(b′)) is outlined in P10c.4 and will be drafted after this decision.

### P10c.1 Diagnosis (scratch: `~/scratch/p10c/Diag.lean`, `Diag2.lean`)

On `ℚ(x)(t = log x)(s = log t)`, `f = s`:
- level 1, `runX T1 (−1/t)`: `no`. The `down` step and the residue exit are fine;
- level 1, `limitedIntegrateX T1 1 (1/(x t))`: **`fail`**, because `paramAns T1 ![1, −1/(x t)]`
  is `none`.

Inside that pipeline (K = `Lvl 0`, `η₀ = 1/x`, oracle `paramAns T0`):
- every check before the answer passes: `pipeChecks = true` (`nB = 1`, no SPDE or divide steps,
  `deg d = 1`);
- the Liouvillian rounds succeed (`liouRunX`: `M = 26`, 26 rows);
- `solveArr` finds `W`;
- **`ansCheckX` fails**, in its first conjunct. Row 30 of 31 is not constant. It is the one
  `polyRowsX r` row: `r = (0, −1/x)`, the LinearConstraints remainder (Lemma 7.1.1, p.223), whose
  coefficient row `(0, −1/x)` has a non-constant entry.

**The gap.** Bronstein p.223 forms the matrix `M` of (7.8) from the coefficients of the `rᵢ`,
"with coefficients in `k`". Then p.224: "Since we are interested only in the constant solutions of
(7.8), we need to reduce it to an equivalent system with coefficients in `Const(k)`", which is
ConstantSystem (Lemma 7.1.2, pp.224–225). P9's `ChainEv.rows` and P10b's `innerRowsX` use the
coefficient rows of `r` and of the divide-by-`g` cofactors `tq` directly. The model statements
are still true: `chain_hsound` and `chain_hvec` quantify over constant vectors, for which the
raw rows are correct. But the answer's `A` is then not constant, so `ParamRdeAns.Check` fails.

- **Soundness was never at risk.** The pipeline checks `ansCheckX`, so a non-constant row gives
  `none`, which becomes `internalError` (H-1).
- **But `paramAns_isSome` (stated) is false as the definitions stand.** Any query whose `r` or
  `tq` has a non-constant coefficient fails. `∫ log(log x)` is the first such path.

### P10c.2 Proposed change F-1

Apply ConstantSystem (right-hand side 0) to the LinearConstraints and divide-by-`g` rows before
they enter the answer, both in the model and in the executable:

```lean
-- model (Risch/Run/Chain.lean)
noncomputable def ChainEv.consRows (ev : ChainEv k m) : List (Fin m → k) :=
  (Risch.Linear.constantSystem
    (((polyRows ev.r) ++ (stepsCons ev.steps).flatMap polyRows).map fun v => (v, 0))).map (·.1)

noncomputable def ChainEv.rows (ev : ChainEv k m) : List (Fin (m + ev.o.r) → k) :=
  List.ofFn ev.o.A ++ ev.consRows.map fun v => Fin.append v 0      -- was: the raw polyRows

-- executable (Risch/Run/Pipeline.lean), likewise
def consRowsX {m : ℕ} (r : Fin m → Poly K) (steps : List (ChainStepX K m)) : List (Fin m → K) :=
  (Risch.Linear.constantSystemArr m
    (((polyRowsX r) ++ (stepsConsX steps).flatMap polyRowsX).map fun v => (Array.ofFn v, 0))).map
    fun e => Risch.Linear.Arr.toVec m e.1
-- innerRowsX uses consRowsX in place of the raw rows; ansRowsX is unchanged in form
```

- **The statements of every signed-off lemma stay the same:** `chain_sound`, `chain_hsound`,
  `chain_hvec`, `pipeline_spec`, `paramAns_spec`, `limitedIntegrateX_no` and `risch_sound`. Only
  the definitions of the rows change, and the proofs of `chain_hsound`/`chain_hvec` (and the row
  agreement inside `pipeline_spec`) are redone.
- **Proof route:**
  - `constantSystem_spec` (RISCH-22): on constant `c ∈ k`, `Sat (constantSystem E) c ↔ Sat E c`.
    In `chain_hsound` the constant `x ∈ RatFunc k` are images of constants of `k` (`hnc`,
    `constVec_preimage`), so the rows' meaning on them is unchanged;
  - `constantSystem_map` (A15, proved) and `constantSystemArr_eq` (P10a.1) give the executable
    agreement, exactly as for the `highEqsX` rows of `liouInitX`;
  - the new conclusion that matters for totality is the first half of `constantSystem_spec`:
    every row is constant, so the `A` part of `Check` holds.
- **Estimate:** 150–300 lines (proof repairs in `Chain.lean` and `PipelineSpec.lean`, plus tests).

**Experiment** (`~/scratch/p10c/Fix.lean`: scratch copies `pipeline'`, `paramAns'`, `li'`, `runX'`
with F-1; one scratch `axiom` for `t ≠ 0`, scratch only):

| input | P10b | with F-1 | time with F-1 |
|---|---|---|---|
| LimitedIntegrate(`1`, `1/(x log x)`) at level 1 | `fail` | **`sol`** | 880 s |
| `runX` on `∫ log(log x)` at level 2 | `internalError` | **`no`** (so `risch` answers `notElementary`) | 781 s |
| honest control `∫ D s = ∫ 1/(x log x)` at level 2 | `int` | `int` | 5.6 s |

### P10c.3 Pre-sign-off checklist for F-1

1. **Rule 9c.** The new rows are computed, by the pipeline and by `ChainEv`, from `r` and the
   step cofactors. Those are witnesses that `pipeChecks` (`linConsCheckX`, `stepsOkX`) checks
   against `g`. No problem data is supplied.
2. **Degenerate settings,** machine-checked in `~/scratch/p10c/CsRows.lean` (5 `#guard`s, all
   pass; they move to `Test/` with the implementation):
   - ∫ log(log x)'s row `(0, −1/x)` becomes `(0, 1), (0, 0)` (the constraint `c₂ = 0`);
   - constant rows are unchanged;
   - `r = 0` gives zero rows, which stay zero;
   - an empty list stays empty;
   - the zero derivation (level 0, `ℚ`) is the identity.

   Characteristic `p` is excluded by `CharZero` as before. A zero right-hand side stays zero
   (Lemma 7.1.2, "if `u = 0` then `v = 0`"), so `no_const_solution` cannot fire on these rows.
3. **Honest controls:** the level-2 `∫ D s` (above). After implementation, every existing path
   test (`Test/P10bPath.lean`, `Test/P10bS14.lean`) re-runs unchanged in outcome.
4. **No unstated signatures:** `consRows`/`consRowsX` are the only new definitions. Their meaning
   is `constantSystem_spec`.
5. **Path coverage:** `∫ log(log x)` flows through every stage:
   - IPP's reduce step at level 2;
   - LimitedIntegrate at level 1, through the pipeline with F-1 and the Liouvillian rounds over
     the level-0 oracle;
   - `down` to `∫ −1/log x`;
   - the residue exit at level 1.

### P10c.4 Performance (v0.4 review I-6), and the rest of P10c

- **Cost.** With F-1 the acceptance test takes about 13 minutes, and one level-1
  LimitedIntegrate about 15. P10b's irregular-tower test takes 11 min (it is now in
  `Test/IrregularTower.lean`). The 26-row Liouvillian state at level 1 suggests that the level-0
  oracle answers grow the basis quickly; profiling comes first. **Proposed acceptance bound:**
  `∫ log(log x)` in `Test/` under 5 minutes, measured by the full suite. Please confirm or set
  one.
- **Part 2 (next sign-off), outline:**
  - `paramAns_isSome` (stated) and LimitedIntegrate totality;
  - the root-sum producer (b′) with its evidence format and core lemmas 1–4 (P10.7);
  - M-3 (a), the dead `ippEntryX = none` branch, and (e), the level-0 producer in the model;
  - the IPP loop's fuel and `ippCheckX`;
  - `nB ≥ 0` (P10b point 6);
  - `baseRun` never failing;
  - `risch_ne_unknown_of_logTower` and `risch_correct_logTower` with the new `UnknownReason`;
  - the tests: `∫ log(log x)` (acceptance), the (b′) witness controls (L-6), and
    `notYetImplemented` with its exp control.

**Asked of the lead:**
1. Sign off F-1: `ChainEv.consRows` and the changed `ChainEv.rows`; `consRowsX` and the changed
   `innerRowsX`; signed-off statements unchanged.
2. The performance bound for the acceptance test (proposed: 5 minutes).

## v0.4 review (2026-11-03): resolutions

The lead's independent review of the proved P10b statements is in
`notes/reviews/2026-11-03-v04.md`. It found no soundness defect. Decisions (lead, 2026-11-03):

- **M-1, S17 changed before tagging (signed off).** `UnknownReason.parametricLogDeriv` now cites
  an exp-step index and the element-form datum:

  ```lean
  def Tower.IsExpStepAt : {n : ℕ} → Tower n → ℕ → Prop
    | 0, .base, _ => False
    | n + 1, .snoc T s, j => (j = n ∧ ∃ b, s = .exp b) ∨ T.IsExpStepAt j

  inductive UnknownReason {n : ℕ} (T : Tower n) where
    | parametricLogDeriv (j : ℕ) (hj : j + 1 ≤ n) (hexp : T.IsExpStepAt j) (α : Lvl j)
        (n₀ : Option ℕ)
    | internalError
    | notYetImplemented      -- P10's Q2; removed in P11
  ```

  - `j` fixes `θ = Lvl.t j` and `Dθ/θ = D b` (step `j` is `exp b`). Level 0 can be cited (the
    review's §10 control `(−1/2, eˣ)` is `Test/UnknownReasonShape.lean`'s `r0`).
  - `Tower.IsExpStepAt` is the helper that makes "exp-step index" a Prop. Its sanity tests, in
    `Test/UnknownReasonShape.lean`, cover an exp step at level 0 and below the top, with negative
    controls at a log step, past the top, and on the base tower.
  - The spec `risch_unknown_sound` stays in P11: the run did not decide the element-form question
    `α = m·Dθ/θ + Dz/z`, `z ∈ (Lvl j)*`, on that payload. That is, the heuristic answered `failed`
    or gave a solution with `n ≠ 1` (§11.2). The §8.4 corollary is stated on the same payload. This
    replaces P0's `risch_unknown_spec`, whose `= .failed` conclusion contradicts §11.2.
  - **Nothing proved changes:** P10 never constructs `parametricLogDeriv`, and
    `Holds (.unknown _) = True`. `Risch/Run/RischSound.lean` builds unchanged, and
    `risch_sound`'s axioms are unchanged.
  - This supersedes the D6 and Appendix A text of `UnknownReason` and P10b status point 1.
- **L-1, kept as a permanent test.** `Test/IrregularTower.lean` holds the irregular tower
  `ℚ(x)(log x)(log x²)` and `f = κ/(x + 1)`, `κ = t₂ − 2t₁`. It guards `D κ = 0`, `κ ≠ 0` and
  P10b's current answer `notElementary`, which is wrong. **P7's tower check must answer
  `invalidTower` there** (flip the guard). The README now says that an irregular tower can
  produce a wrong `notElementary`.
- **L-2:** Appendix H v5's `gcdEv_check_map` is **withdrawn**, superseded by the generic
  `GcdEvX.check_map` (CompPoly witnesses, any differential ring hom `φ`), which is what the run
  uses. Nothing depends on it.
- **I-6, for P10c:** the reviewer's level-2 batch (`Fuzz2.lean`) took **12 min 49 s**, against
  33 s at level 1. Level-2 performance is a P10c item, together with `∫ log(log x)` (P10b
  status, "Not covered").

## P10b status (2026-11-03)

**Signed off (lead, 2026-11-03):** the statements of Appendix H v5: `paramAns` with its failure
channel and the conditional `paramAns_spec`; `rootSumOk`, `contrib`, `contrib_sound`; the query
agreement and `oracleL` (with `junkAns`); `ChainEv` and the chain lemmas; the normalization lemmas;
the per-level instantiation lemmas; the revised A3, A5, A6, A8, A10, A11. *Lead, mid-task:* the
witness producers' gcds use the project's `gcdU`/`normalizeR`, not CompPoly's `gcdMonic`.

**Implemented. Every signed-off statement is proved, sorry-free, with the standard axioms only.**
`risch` and `risch_sound` (P0's statement, S17 as amended) are proved too. Not merged and not
tagged: the lead reviews the proved statements before `v0.4-sound`.

| module | contents |
|---|---|
| `Risch/Run/Map.lean`, `Witness.lean`, `Stages.lean` | `pm`, `rm`; A0–A12: the executable witnesses (`GcdEvX`, `SplitEvX`, `ParamNormalDenomEvX`, rescaled A3/A5 with no `hnorm`), LinearConstraints, the bound, the divide-by-`g`/SPDE steps (`ChainStepX`), with check transfer and agreement |
| `Risch/Run/Liou.lean` | A13–A22: `kernel_map`, `solve_map`, `constantSystem_map`, `liouInitX_agree`, `ansCheckX`, `ParamRdeAns.check_map_iff`, `junkAns`, `oracleL(_spec)`, `LStateX.next_agree`, `liouRunX_agree`, `liouQueriesX_agree`, `LStateX.toOut_agree` (equality form, via `HEq` on the row count), `reencodeX_agree`, `findW_agree`, `constFieldAns_map` |
| `Risch/Run/Chain.lean` | the composite chain (M-2): `ChainEv`, `chain_sound`, `chain_hsound`, `chain_hvec` |
| `Risch/Run/Pipeline.lean`, `PipelineSpec.lean` | the executable pipeline (failure channel; producers with `gcdU`/`divR` and an unscaled extended Euclid `xgcdUFuel`); `pipeline_spec`: a returned answer, mapped to any model, passes `Check` and spans, given that the oracle's answers span |
| `Risch/Run/ParamAns.lean` | `paramAns` (base: `η₀ = 1`, oracle `constFieldAns 0`; log step: the pipeline with `paramAns` of the prefix; exp: `none`); `paramAns_spec` by induction; `MO_log_not_deriv`, `MO_log_noNewConstants`, `MO_exp_noNewConstants`, `MO_constantsAlgClosed` |
| `Risch/Run/LimIntX.lean` | `LIAnswer`, `limitedIntegrateX` (array-based `solveArr` on the answer's rows with `c₀ = 1`), `limitedIntegrateX_fail`, `limitedIntegrateX_no`; `IPPStep`, `ippFromLI(_fail, _notElementary)` |
| `Risch/Run/Residue.lean` | `rtResultantM`, `toPoly_rtResultantM`; `rm_num_denom_of_isReduced`, `hermiteReduceM_map` (A23), `residueInputsX(_spec)`, `ippEntryX(_some)`, `ippFromEntry(_none)`, `ippCheckX_map` (A24), `ippNextX_agree` (A25) |
| `Risch/Run/PowerSums.lean`, `RootSum.lean`, `S14.lean` | S14′ on `Lvl n` and its soundness (done earlier on this branch) |
| `Risch/Run/Run.lean` | the run: `logStage` (Hermite, the residue exit, the log part, the IPP entry), `ippLoop`, `stepRunG`, `baseRun`, `runX`; the **unverified** log-part producer `logPartX` |
| `Risch/Run/Risch.lean` | S17 as amended (`UnknownReason` with `notYetImplemented`, `RischResult` with a certificate-free `notElementary`), `risch` |
| `Risch/Run/RischSound.lean` | `logStage_no`, `logStage_ok`, `ippLoop_spec`, `stepRunG_no` (generic model `k(t)`), `runX_no` (the models, by induction), `integral_holds`, `RischResult.Holds`, **`risch_sound`** |

**Points for the review.**
1. *(Superseded by the v0.4 review, M-1: the payload changed; see "v0.4 review".)*
   **`UnknownReason`'s `parametricLogDeriv` payload** follows P0 (`(m) (hm : m + 1 ≤ n) (f w)`),
   plus Q2's `notYetImplemented`. Appendix H v5 wrote an argument-free `UnknownReasonP10`. P10
   never produces `parametricLogDeriv`, and P11 settles its payload. Please confirm the P0 shape.
2. **The residue "no" exit also requires `deg d > 0`.** That is `toPoly_rtResultantM`'s
   hypothesis `deg a < deg d`. A constant `d` has no log part, so nothing is lost.
3. **The log-part producer is unverified** (P10.8: allowed until P10c):
   - rational residues (by `fastRationalRoots`) give rational logs `(c, gcd(d, a − c·Dd))`;
   - the remaining cofactor becomes one root sum, computed by a gcd over `K[z]/(R)` as if `R`
     were irreducible;
   - the root sums are checked by `rootOkG` inside the run, so `contribG_sound` applies;
   - a zero divisor or a failed check answers `internalError`.
4. **`rtResultantM` interpolates at `deg d + N + 1` points**, with `N = max(deg a, deg B)`. The
   proved bound on `deg_z` is `deg d + N` (the Sylvester matrix is affine in `z`). The draft said
   "≥ deg d + 1 points".
5. **Soundness does not use the IPP check.** `ippLoop_spec` needs only `ippNextX_agree`:
   subtracting a derivative never changes elementarity. `ippCheckX` only guarantees that the
   degree decreases.
6. **Unchanged from P10.13:** the chain needs `nB = N − drop ≥ 0`; otherwise the run answers
   `internalError` (a P10c totality item).

**Tests** (the merge conditions). Commands: `lake env lean Test/P10bPath.lean` (about 55 s) and
`lake env lean Test/P10bS14.lean` (about 20 s), with 0 errors in each.
- **Both path tests run through P10b's real stages and the real S14′ check**
  (`Test/P10bPath.lean`):
  - `∫ log x/(x + 1)`: LimitedIntegrate(`1/(x+1)`, `1/x`) answers **no**, and `risch` answers
    `notElementary`. Honest controls: `∫ log x` (the `sol` answer, checked) and `∫ (log x)²`
    answer `integral`.
  - **M-1**, `∫ (1/(x((log x)² − 2)) + log x/(x + 1))`, with **Hermite executed at level 1**:
    - Hermite returns `g = 0`, `r = 0` and `h = f`: the polynomial part stays in `h`, whose
      denominator `t² − 2` is normal;
    - `residueInputsX` splits `h` into `q = t/(x+1)`, `a = 1/x`, `d = t² − 2`;
    - `rtResultantM` has the monic part `z² − 1/8`, with constant coefficients;
    - the producer's root sum passes the real `rootSumOk`, and its `contrib` is the log part;
    - the remainder is `t/(x+1)`;
    - IPP's LimitedIntegrate answers no, and `risch` answers `notElementary`.

    Honest control: `∫ 1/(x((log x)² − 2))` answers `integral`, with one root sum that passes
    `checkTowerIntegral`.
- **Forced failures answer `internalError`:**
  - a failing LimitedIntegrate on the input that otherwise gives `no` (control: the real one
    gives `no`);
  - a broken oracle, and a wrong oracle answer (`junkAns`), make the pipeline fail (control: the
    proved oracle succeeds).

  Observation: LimitedIntegrate(`1/(x+1)`, `1/x`) queries only `y = 0`, on which `junkAns` is a
  correct answer. That test therefore uses LimitedIntegrate(`1`, `1/x`), which queries
  `(1, 0, −1)`.
- **Degenerate rows:**
  - `f = 0` at levels 0 and 1;
  - `1/(x² − 2)` at level 0 (a root sum);
  - `f ∈ k` at level 1 (straight to `down`);
  - `∫ 1/(x log x)` (a rational log);
  - an exp step (`notYetImplemented`).
- **S14′ on the real check** (`Test/P10bS14.lean`):
  - the honest certificates and their negative controls;
  - the degenerate log terms;
  - the L-3 forgeries `R = z`, `R = 1` and `(z − 1)²`, rejected. Each comes with a control:
    a test-local copy of `rootOkG` with that one check switched off accepts the forgery;
  - L-4's V1 and V2: accepted (sound), and rejected by `producerShape`;
  - the producer's level-0 root sum, which is producer-shaped;
  - M-1's root sum at level 1;
  - `checkTowerIntegral_up` on a lifted certificate.
- **Not covered:** P10.3's `∫ log(log x)` (`notElementary` through `down`) answers
  `internalError` at level 2, which is sound but not the intended answer, and it takes about
  2 minutes. It is left to P10c's totality work, and is not in the test files.
- Lemma-map rows RISCH-50..58. The CompPoly bridge list gains F2's `X_toPoly`, `coeff_toPoly`
  and `toPoly_neg`, and the run's `monic_toPoly_iff`, `toPoly_eq_zero_iff`,
  `coeff_eq_zero_of_natDegree_lt`, `modByMonic_toPoly_eq_modByMonic` and `toPoly_mapRingHom`.

**Full suite** (`~/scratch/fullsuite.sh` on `p10b-impl`, 2026-11-03), exit 0:
- build: 2880 jobs;
- no `sorry`;
- import check: 94 files;
- axiom audit: 2850 declarations and 25 CompPoly bridge declarations;
- lemma map: 113 proved rows;
- array timing: 6.8 s against the 30 s bound; the closure control timed out;
- proclimit tests passed;
- `Test/*.lean`: 0 failures;
- both mutation checks: PASS.

**Next:** stop before tagging `v0.4-sound`. The lead runs an independent review of the proved
statements.

## P10a status (2026-11-03)

**Signed off (lead, 2026-11-03):**
- P10a's statements: `ipp_no`, `ipp_next`, `hasElemAny_sub_deriv`, `hasElemAny_sub_logDeriv`,
  `down_iff`, `exists_W`, `findW_inl`, `monoRTResultant_map`, `monicConstCoeffs_map_iff`, and the
  array definitions with their agreement lemmas;
- an array-based `solve`, added to P10a.1 with its agreement lemma and the timing test;
- L-5: the recorded disagreement (P10.9) stays in the ADR, and no paper note is written.

**Done. Every statement is proved, sorry-free, with the standard axioms only, as signed off.**

| module | contents |
|---|---|
| `Risch/Rde/IPP.lean` | `ipp_next`; `ipp_no`, via P5's `reduced_integral_form`: in the primitive case special polynomials are constants (`natDegree_eq_zero_of_isSpecialPoly_prim`) and reduced elements are polynomials (`eq_algebraMap_num_of_isReducedElt_prim`). A coefficient comparison gives `deg v ≤ m + 1`, using `hη₀`, and then `(b, c) = (v_m, (m+1)·v_{m+1})` |
| `Risch/Monomial/ElemExtend.lean` | `IsElementaryOver.map`; `ElementaryTower.snocLog` (an elementary tower extends by `log u`, `u ∈ F`); `hasElemAny_sub_deriv`, `hasElemAny_add_logDeriv`, `hasElemAny_sub_logDeriv`. No hypothesis on the constants is needed |
| `Risch/Tower/Down.lean` | `hasElemAny_up` (Liouville form and its converse); `hasElemAny_down_log`, `hasElemAny_down_exp` (H3's `exists_liouville_form_log/exp`, Phase 2); `down_iff` on `MO C m`. The model step is identified with `MonomialExt (MO C m) η` by `RingEquiv.refl` and `hasElementaryIntegralAnyConstants_congr`. It holds for log and exp steps |
| `Risch/Monomial/ResultantMap.lean` | `implicitDeriv_map`, `monoRTResultant_map` (via Mathlib's `resultant_map_map`), `monicConstCoeffs_map_iff` |
| `Risch/Rde/ExistsW.lean` | `kernel_mem_subfield` (P6's `kernel` of a matrix over a subfield returns vectors over it); `findW_inl`, `exists_W`. An inconsistency vector from `solve` lies in the kernel, which constant vectors span, so it contradicts `hvec` |
| `Risch/Linear/Arr.lean` | `kernelArr`, `solveArr`, `csStepArr`, `csAuxArr`, `constantSystemArr`. They follow P6's recursion and materialize each eliminated matrix with `Array.ofFn`. The agreement lemmas `kernelArr_eq`, `solveArr_eq` and `constantSystemArr_eq` are proved by the same recursion, so P6's `kernel_spec`, `solve_spec` and `constantSystem_spec` carry over |

**Observations.**
- `ipp_next` also holds for `deg p = 0`, so its hypothesis `hm` is not needed mathematically.
  *Lead, 2026-11-03 (signed off): dropped, since the proof did not use it (branch
  `p10a-ipp-next-hm`; test `deg p = 0` in `Test/P10a.lean`).*
- `hasElemAny_sub_logDeriv`'s `hu` is used, since the adjoined `log u` needs `u ≠ 0`. With
  `u = 0` the statement is trivially true (`logDeriv 0 = 0`).

**Tests.**
- **`Test/ArrayTiming.lean`, the timing test** (P9's 10-column system over `ℚ(x)`):
  - `constantSystemArr` runs on the **whole** system, which P9's test could not afford. Its output
    is checked constant.
  - `kernelArr` returns `[sol, e₇]`, where `sol` is P9's witness solution and `e₇` is the free
    unknown. Every kernel vector has `c₁ = 0`, `e₂ = 0`, `e₆ = c₀` (P9's certified
    constraints).
  - `solveArr` solves a consistent right side and returns a checked inconsistency vector for an
    inconsistent one.
  - Negative controls: a wrong kernel vector and a wrong solution are rejected.
- **`scripts/array_timing.py`** (in CI and the full suite) runs that file under a 30 s bound; it
  takes about 7 s, of which about 4 s is `import Risch`. **Negative control:**
  `scripts/fixtures/ClosureTiming.lean`, the same system through P6's closure versions, must
  exceed the same bound. It timed out at 30 s, and also at 60 s in a manual run.
- **`Test/P10a.lean`:**
  - the IPP step, executed with P4's `polyDM` over `ℚ(x)(log x)`:
    - for `∫ log x`, witness `(x, 0)`: `p − Dq₀ = −1`;
    - for `∫ (log x)²`: `p − Dq₀ = −2t`;
    - **degenerate witnesses** (review L-6): `(0, 0)` is rejected by the IPP check and gives no
      reduction; a non-constant `c` is rejected;
  - the honest-input control for `ipp_no` on `∫ log x`, proved;
  - **`exists_W`'s `hA` is load-bearing**: for `A = (1  x)` and `vec = (0, 1)`, `hvec` holds and no
    `W` exists, proved;
  - array versus P6 cross-checks: `kernel`, `solve` (consistent and inconsistent), and
    `constantSystem` over `ℚ(x)`.
- Lemma-map rows RISCH-43..49.

**Full suite** (`~/scratch/fullsuite.sh` on `p10a`, 2026-11-03):
- build: 2861 jobs;
- no `sorry`;
- import check: 78 files;
- axiom audit: 1958 declarations;
- lemma map: 104 rows;
- array timing: 6.6 s against the 30 s bound; the closure control timed out;
- proclimit tests passed;
- `Test/*.lean`: 0 failures;
- both mutation checks: PASS.

**Not done in P10a:** `ipp_no`'s positive path test (`∫ log x/(x + 1)`). It needs the executable
LimitedIntegrate "no" on `ℚ(x)`, and is planned with P10b's path tests (P10.3 item 5).

**Next: P10b's sign-off.** The draft statements are in Appendix H v2: `paramAns_spec`,
`LStateX.next_agree`, `rtResultantM` and `toPoly_rtResultantM`, S14′ v2, `checkTowerIntegral_up`.
Before sign-off they need P10b's pre-sign-off checklist: the rule 9c table, degenerate rows
(including the L-3 forgeries), honest controls, and path coverage. It has not been run yet.

## P9 status (2026-11-02)

P9 (the parametric RDE on the limited-integration path, option 1) is implemented on branch
`p9-impl`, as signed off (P9.8–P9.10). Nothing in `Risch/Rde/` uses `sorry`; all axioms are the
three allowed.

| module | content (all proved) |
|---|---|
| `Risch/Rde/Param.lean` | S28–S30; `PSound`, `PSoundBounded`, `.trans`, `.constrain`; `ParamRdeAns` with `Check`, `Spans`, `sound`; `ParamPolyOut`; `limInt_iff_param`; the invariant chain (`invariant_init`, `_divGcd`, `_spde`, `_final`, `invariant_run`, `invariant_chain`); `polyParam_neg`; `intLim_of_limInt` |
| `Risch/Rde/LimInt.lean` | `ParamNormalDenomEv`, `Check`, `CheckLI` (monic `h`); the local lemma `limInt_valuation_mul_h_le_one`; `limIntNormalDenom_sound` |
| `Risch/Rde/LimIntStages.lean` | `paramSpecial_prim` (rational `gᵢ`), `linearConstraints_sound`, `divGcd_sound`, `parSpde_sound`, `limIntBound_sound` (with `implicitDeriv_C_natDegree_ge`: `deg DP ≥ deg P − 1` when `η₀` is not a derivative) |
| `Risch/Rde/Liouvillian.lean` | `LState`, `LState.Rel`, `LState.next`, `liouRound` (one round is exact), `liouRun`, `liouQueries`, `liouRun_spec`; `liouInit` (coefficients above `n` through P6's `constantSystem`), `liouInit_rel`; `LState.toOut`, `toOut_sol`; **`paramLiouvillian`, `paramLiouvillianQueries`, `paramLiouvillian_spec`**, `paramLiouvillian_rowsConst` |
| `Risch/Rde/Reencode.lean` | `findW_spec`, `reencode_spans`; **`constFieldAns`** (computable), `constFieldAns_spec`, `paramRde_constField`; `boundBase_mono`, `boundBase_param_sound` |

**Departures from the signed-off stage list (for the lead to confirm).**
1. **Level 0 uses `paramLiouvillian`, not `paramNoCancel2`.** At the bottom of the tower
   (`ℚ(x)` over `ℚ`, `D = d/dx`, `b = 0`), `t = x` is primitive with `η₀ = 1`, and `1` is not a
   derivative in `(ℚ, 0)`. So `paramLiouvillian` with `constFieldAns` as its oracle, and
   `limIntBound_sound`, cover level 0. The restricted `paramNoCancel2` is then not needed on the
   path. It is not implemented; with the general `paramNoCancel1/2` it moves to P11.
   `boundBase_param_sound` is proved but is likewise not needed on the path.
   *Lead, 2026-11-03: P9 accepted, including this departure.*
2. **Unused hypotheses.** The proofs do not use three hypotheses of the signed-off statements:
   - `hη₀` of `paramLiouvillian_spec`. The degree argument that needs it lives in
     `limIntBound_sound`.
   - `hh` and `hA` of `reencode_spans`.

   *Lead, 2026-11-03 (signed off):* dropped from the statements, not kept renamed
   (branch `p9-drop-unused-hyps`). Both lemmas are stronger as stated now.
3. **Off-path stages move to P11**, with P9b:
   - `boundPrim`, `boundPrim_param_sound`;
   - `cancelPrimStage` and `RdeNoneCorrect`;
   - the general `paramNoCancel1/2`;
   - the parametric normal denominator with `f ≠ 0`;
   - the forgery F2.

   Their signed-off drafts stay in `~/scratch/p9/Draft.lean` (Appendix G).

**The end-to-end path tests** (`Test/LimIntE2E.lean`, 47 `#guard`s, all pass; merge condition).
In the table:
- **E** means executed: the stage's check and its computed next problem run as code.
- **W** means a witness was supplied by hand and checked by the stage's check.
- **T** means run by an executable twin of the proved definition (`roundX`/`runX`/`outRows` for
  `LState.next`/`liouRun`/`LState.toOut`). The twins' agreement lemmas are P10 work, as for P8.
- **—** means not exercised.

| stage (lemma) | test 1: `LimitedIntegrate(1, 1/(x t₁))` | test 2: `LimitedIntegrate(1/t₁², 1/(x t₁))` |
|---|---|---|
| normal denominator, `f = 0`, monic `h` (`limIntNormalDenom_sound`) | W+E: `e = t₁`, `h = 1` | W+E: `e = t₁²`, **`h = t₁`** |
| special part, primitive (`paramSpecial_prim`) | E (no-op: `b = 0`) | E: `b = −1/x` polynomial |
| LinearConstraints (`linearConstraints_sound`) | E: `d = t₁`, row `c₁·(−1/x) = 0` | E: `d = 1`, no rows |
| bound (`limIntBound_sound`) | E: `μ = 0`, `N = 1` | E: `μ = 1`, `N = 1` |
| ParSPDE (`parSpde_sound`) | — (`a = 1`) | **W+E**: `a = t₁`, `b = −1/x`, `r = (−x, 0)`, `z = (0, −1/x)` |
| divide-by-`g` (`divGcd_sound`) | — | **W+E**: `g = t₁`, row `c₀ − c₁/x = 0` |
| invariant `b = 0` (`invariant_chain`) | E (trivially) | E: `t₁ ↦ 1`, ending at `a = 1`, `b = 0` |
| Liouvillian rounds, level 1 (`paramLiouvillian_spec`) | **T**: rounds `j = 1, 0`; queries `(0, 0)` and `(1, 0, −1/x)` | **T**: round `j = 0`; query `(0, 0)` |
| level 0: normal denominator, LinearConstraints, bound | W+E | E (trivial: `e = 1`) |
| level 0: Liouvillian rounds, `η₀ = 1` over `(ℚ, 0)` | **T**: `j = 1, 0` | **T**: `j = 0` |
| **constant-field answer** (`constFieldAns_spec`) | **E: the proved `constFieldAns`**, checked | **E: the proved `constFieldAns`**, checked |
| output rows (`LState.toOut`) | T | T |
| `W` (`findW_spec`) | E: P6's `solve`, then `ParamRdeAns.Check` | E: likewise |
| ConstantSystem (P6) | E on the non-constant row; kernel certified by witnesses | E likewise |
| result | `v = x` (up to a constant), `c = 0` | no solution (`c₀ = c₁ = 0` forced) |

Negative controls in the same file:
- an oracle answer for the wrong `b` fails `ansCheck`, so the round rejects;
- the basis `2x` in place of `x` admits no `W`;
- a wrong solution and a wrong row combination are rejected;
- without the divide-by-`g` row, `c₀ = 1` is admitted.

**Finding (P6, not fixed; reported per rule 6).** P6's `kernel` and `constantSystem` build their
eliminated matrices as nested closures (`fun i j => A (p.succAbove i) j.succ − …`). The cost of an
entry is therefore exponential in the elimination depth. On the path tests' 10-column system
over `ℚ(x)`, `kernel` did not finish in 10 minutes. The tests:
- apply `constantSystem` only to the non-constant row (equivalent by `constantSystem_spec`, since
  the output rows are constant);
- certify the kernel by witnesses: a solution, and row combinations `yᵀA = φ`, all checked by
  multiplication.

An executable pipeline (P10) needs a materialized (array-based) elimination, with its agreement
lemma.

**Full CI-equivalent suite on `p9-impl`** (`~/scratch/fullsuite.sh`), all passing:
- `lake build`: 2855 jobs;
- no `sorry`;
- the import check (72 files) and the axiom audit (1899 declarations), each with its self-test;
- the proclimit tests;
- all `Test/*.lean` (0 failures, including `Test/LimIntE2E.lean` and `Test/Param.lean`);
- `mutation_iic` (mutant killed) and `mutation_checkers` (every mutant killed).

Other tests: `Test/Param.lean` holds the draft's degenerate settings, F1, `yes_unique` and the
degenerate witnesses, proved against the implemented definitions.

## P7 status and design draft (2026-11-01, for the lead)

**Done** (branch `p7-tower`, sorry-free, standard axioms): Bronstein Thms 5.1.1–5.1.2
(p.130) in full on towers, `Risch/Tower/RegularIff.lean`.
- `IsRegularTower.snoc_log_iff`: on a regular `T`, `T.snoc (log u)` is regular iff `u′/u` is
  not a derivative in `Lvl n`.
- `IsRegularTower.snoc_exp` (H2b on towers) and `snoc_exp_iff`: `T.snoc (exp b)` is regular
  iff `b′` is not the logarithmic derivative of a radical of `Lvl n`.
- The converses of H2a/H2b, `not_isRegularTower_snoc_log` and
  `not_isRegularTower_snoc_exp`, need no regularity of `T`. They produce the new constant:
  `t − v`, resp. `tᵏ/w`.
- Tests (`Test/RegularIff.lean`): `log x` regular; **`exp(log x)` irregular**; **`log(exp x)`
  irregular** (S13's sanity list, with `log x, log x²` in `Test/Realization.lean`).

**Not done: `checkTower` and `checkTower_eq_none_iff`.** *Landed in ADR 0006 (2026-11-06; A5): `checkTower : (T : Tower n) → TowerCheck T` with S6 `checkTower_regular_iff`, S7 `checkTower_ne_failed`, and this statement kept as S6b through `TowerCheck.toOption`; Thm 9.3.1 by tower descent (S1), not Kähler differentials.* By Thms 5.1.1–5.1.2, deciding one step
is an in-field question at the level below:
- `log u`: is `u′/u` a derivative in `Lvl n`?
- `exp b`: is `b′` the logarithmic derivative of an `Lvl n`-radical?

Bronstein decides both by Cor. 9.3.1 (p.284): a ℚ-linear system (9.8)/(9.9) over the
earlier generators, solved by Lemma 7.1.2 and linear algebra (both P6, done). Cor. 9.3.1 rests
on Thm 9.3.1 (p.283). Thm 9.3.1 rests on **Rosenlicht's Cor. 9.2.2** (§9.2, pp.279–282), a
transcendence-degree statement whose proof is the Kähler-differential argument. This is
the research-scale part of P7.

**Options for the lead:**
- **R. The structure-theorem route** (as planned): formalize Rosenlicht 9.2.1/Cor. 9.2.2 with
  Mathlib's `KaehlerDifferential`, then Lemma 9.3.1, Thm 9.3.1 and Cor. 9.3.1.
  - `checkTower` is then pure ℚ-linear algebra, for log *and* exp steps.
  - New definitions needing sign-off: the index sets `E_{K/k}`, `L_{K/k}` (9.6)/(9.7), stated
    on `Tower`. These are cheap, because the tower records which steps are logs and exps.
    The statements of Thm 9.3.1 and Cor. 9.3.1 also need sign-off.
  - Estimate 8–14 weeks (task table), most of it in §9.2.
- **I. The in-field-integration route for log steps**: decide "is `u′/u` a derivative in
  `Lvl n`" with the integration algorithm itself, on the (regular, by induction) lower tower
  (§5.12, in-field integration).
  - No structure theorem is needed.
  - It needs `risch` on level `n` to be complete for in-field integration. So it comes
    after P13, which agrees with Q3 ("`checkTower` is a separate milestone after the
    exit").
  - Exp steps need "logarithmic derivative of a radical" (§5.12), the same parametric
    problem as §7.3. That is class B: possibly `unknown` (D7). Exp steps would therefore
    stay heuristic without route R.
- **Hybrid**: I for log steps (complete on log towers, matching D7's totality claim for log
  towers), R deferred for exp steps.

**Recommendation: the hybrid, after the exit (Q3).** Log towers get a complete tower check
with no new theory, and route R stays a separate research milestone.

**Lead's decision (2026-11-01): hybrid, after the Phase 3 exit.** Log steps are decided by
integration one level down (route I), once P13 exists. Route R (Rosenlicht §9.2, Thm 9.3.1,
Cor. 9.3.1) is deferred as a separate milestone, which also makes exp steps complete. The
finished part of P7 (Thms 5.1.1–5.1.2 on towers) is merged now.

*Sequencing note.* The lead's instruction ("continue to P6 and P7") meets decision Q3, which
puts P7 after the exit, and neither route can finish `checkTower` before P13 (I) or without
§9.2 (R). The independent part of P7 (Thms 5.1.1–5.1.2) is done now. The rest waits for the
lead's choice of route, which also sets the sign-off items (R: index sets and Thm 9.3.1/
Cor. 9.3.1; I: only `checkTower`'s body, against the signed-off `checkTower_eq_none_iff`).

## P6 status (2026-11-01)

P6 is done on branch `p6-linear`: sorry-free, standard axioms only, no new definitions that a
signed-off statement depends on. The format that carries an inconsistency vector inside a
negative certificate is P7.5's (sign-off there).
- `Risch/Linear/Solve.lean`, over a field with decidable equality:
  - `solve`: elimination on the first column, removing the pivot row with `Fin.succAbove`.
    `solve_spec`: the result is a solution, or an inconsistency vector `y` (`yᵀA = 0`,
    `y·u ≠ 0`). So for every input exactly one of the two holds, and no `internalError`
    path is needed.
  - `kernel`: `kernel_spec` says the list lies in the kernel and spans it.
- `Risch/Linear/ConstantSystem.lean`, over a differential field: `constantSystem`
  (Bronstein Lemma 7.1.2).
  - `constantSystem_spec`: the coefficients are constants, and the constant solutions are
    the original system's.
  - `no_const_solution`: a non-constant right-hand side means no constant solution.
  - The columns are processed left to right. The invariant "columns `< j` are constant"
    (`csStep_colsConst`) proves termination, which Bronstein only asserts (p.225). No
    row-echelon form is needed first.
- `Test/Linear.lean`:
  - a runtime validator, `#guard`ed on consistent, inconsistent, underdetermined and
    zero-column systems;
  - negative controls: a wrong solution, `yᵀA ≠ 0`, the adversarial `y = 0`, and a `y` on a
    consistent system are all rejected (a flipped control fails);
  - kernel counts;
  - ConstantSystem over `ℚ(x)` (`Frac ℚ` with `d/dx`, test-local `letI`): `x₀ + x·x₁ = 0`
    has only the constant solution 0; `x₀ − x₁ = 0` keeps `(1, 1)`; `x₀ = x` has no constant
    solution.

## P5 status (2026-11-01)

The lead signed off S24 and the three statements on 2026-11-01, with the conditions below.
- **"No new constants": Bronstein's standing assumptions** (lead's item 1). Ch. 5 does
  *not* assume `Const(k(t)) = Const(k)`. §5.6 opens with only "let `(k, D)` be a
  differential field and `t` a monomial over `k`" (p.147), and Def. 3.4.1 of a monomial
  (transcendental, `Dt ∈ k[t]`) says nothing about constants.
  - Thm 5.7.1 (p.155) works with `C = Const(k(t))` explicitly.
  - Lemma 5.6.2 (p.148) applies Thm 5.5.1 to `k(t)` and concludes `residue ∈ Const(k)`.
    That identifies `Const(k(t))` with `Const(k)` without saying so.
  - Our `hnc` makes the identification an explicit hypothesis. It holds in every regular
    tower.
- **`r ≠ 0`** (lead's condition): `monoRTResultant_ne_zero` (for coprime `a, d`; normality
  is not needed) is used in `rothsteinTrager_monomial`, the theorem that consumes
  `MonicConstCoeffs`. Tests: `MonicConstCoeffs 0` holds trivially; `r ≠ 0` on a test
  input; **control: without coprimality `r = 0` occurs** (`a = d = t`, `Dt = 0`).

**Proved, sorry-free, standard axioms only** (`Risch/Monomial/ResidueCriterion.lean`):
- S24: `monoRTResultant`, `MonicConstCoeffs`, `monoRTResultant_ne_zero`.
- **`rothsteinTrager_monomial`** (P5-RT), as signed off. The signature matches the
  signed-off text; `hdeg` is accepted but not needed.
- **`reduced_integral_form`** (P5-7.1), as signed off.
- `residue_criterion_of_constantsAlgClosed`: P5-ii **with the extra hypothesis
  `ConstantsAlgClosed k`**. *(Renamed `residue_criterion` after decision A; noted 2026-11-03, P10 review Info.)*
- Supporting lemmas:
  - `map_monoRTResultant`: the product formula `r = lc(d)ᴺ·∏ (a(β) − z·Dd(β))` over a
    splitting field;
  - `monicConstCoeffs_of_roots`;
  - `valuation_sub_logDeriv_le_one_iff`: the pole test, "residue `c` at `p` iff
    `p ∣ a − c·Dd`";
  - `exists_const_residue`: Lemmas 5.6.1–5.6.2 by Phase 2's valuations, with no residue
    rings;
  - `exists_root_residue`, `exists_root_dvd`;
  - `constantsAlgClosed_monomialExt`;
  - `squarefree_of_isNormalPoly`.

**Tests** (`Test/ResidueCriterion.lean`): the S24 tests, the `r ≠ 0` tests, a
Rothstein–Trager instance (`∫ (1/x)/log x`), and **`li_not_elementary`**: `∫ 1/log x`
has no elementary integral over `Q̄(x)(log x)`, by the criterion.

**Not proved: the signed-off general `residue_criterion` (without `ConstantsAlgClosed`).**
The proof needs Bronstein's constant-extension step (p.146): pass from `k(t)` to
`C̄k(t)` and carry the elementary integral (S8) across.
- Phase 2's H7 does this only when the constants are already algebraically closed.
- In general, the constants of the elementary extension `L` (or of
  `M = k(t)⟮Const L⟯`) must be shown algebraic over `Const(k)` after specialization, and
  `M` must be identified with a model `k'(t)` (`t` transcendental over `k'`) before the
  valuation argument applies.
- This is new infrastructure, roughly 2–4 weeks. My P5 draft underestimated it: it said
  the finite splitting field of `r·d` would suffice, but that handles only the roots of
  `r`, not Liouville's constants.

Nothing downstream needs the general form:
- negative results are about realizations over an algebraically closed `C`
  (`risch_sound`, `checkNonElem_sound`);
- completeness (P13) runs on models over such `C`;
- the `li` example is over `Q̄`.

**Asked of the lead** (a change to a signed-off statement, so I stopped here):
- **A (recommended).** Amend `residue_criterion` to take `ConstantsAlgClosed k`, as
  already proved (`residue_criterion_of_constantsAlgClosed`). The general form becomes
  an optional later task.
- **B.** Keep the general statement and build the constant-extension step now
  (about 2–4 weeks; it would get its own short design note).

**Lead's decision (2026-11-01): A.** `residue_criterion` is amended to take
`hC : ConstantsAlgClosed k` (after `hnc`); the rest of the signed-off statement is
unchanged. *Reason:* the general form needs Bronstein's constant-extension step (p.146),
and no downstream statement needs it. The general form is an **optional later task**.
That task needs:
- Bronstein's constant extension `K ↦ C̄K` (p.146), carrying an elementary integral (S8)
  across it;
- the observation that Lemma 5.6.2 (p.148) identifies `Const(k(t))` with `Const(k)`
  silently (recorded in `notes/paper-notes.md`).

The proved theorem is now `Risch.residue_criterion`, with the amended signature. `hcop`
and `hdeg` are part of the statement; the proof does not need them.

**`li` example: signed off (2026-11-01) in model form**, in
`Risch/Examples/Li.lean`:
- `li_not_elementary`: over `Q̄(x)(log x)`, `¬ HasElementaryIntegralAnyConstants … (1/t)`,
  the plain meaning. It needs no hypotheses and uses statement-level `letI`, like H6c.
- the positive control `loglog_elementary`: `HasElementaryIntegral … ((1/x)/t)`, by H8 with
  `log t`.
- the general-`C` forms `li_not_elementary_model` and `loglog_elementary_model`.

The realization form comes after the I-4 invariance lemma.

*Earlier proposal, for the record:* **Proposed for `Examples/` (needs sign-off; lead's note).** "`li` is not elementary":
1. Model form, now:
   ```lean
   theorem li_not_elementary :
       letI : Differential (AlgebraicClosure ℚ) := ⟨0⟩
       ¬ HasElementaryIntegralAnyConstants
         (MonomialExt (RatFunc (AlgebraicClosure ℚ)) (C (1 / RatFunc.X)))
         (RatFunc.X⁻¹ : RatFunc (RatFunc (AlgebraicClosure ℚ)))
   ```
   This is proved in `Test/ResidueCriterion.lean`, where it uses section variables
   `[Differential Q̄] [Fact (∀ c, c′ = 0)]`. The `Examples/` form would fix the zero
   derivation as above.
2. Realization form, once the invariance under differential `C`-isomorphisms (I-4,
   P7.5/P8) exists: for the tower `log x` and every realization `ρ` over an algebraically
   closed `C`, `¬ HasElementaryIntegralAnyConstants L (ρ.ρ (1/t))`. It transfers form 1
   through `Realization.equivModel`.

## P4 status (2026-11-01)

P4 is done on branch `p4-hermite`. Both signed-off statements are proved, sorry-free,
and use only the three standard axioms:
- `Risch.RatFn.hermiteReduceM_spec`, the executable agreement;
- `Risch.hermite_exists`, the model form, for any `k` of characteristic 0.
  `hermite_exists` follows from the executable spec, run on a representative of `f`
  with classical decidable equality on `k`. No separate noncomputable proof was
  needed.

**Library.**
- `Risch/Monomial/Hermite.lean`:
  - the S23 definitions, as signed off;
  - `IsNormalPoly.mul`, `IsNormalPoly.of_dvd` (Thm 3.4.1(i), p.93);
  - `IsSpecialPoly.mul`, `.pow`, `.of_dvd` (Thm 3.4.1(ii)–(iii); `of_dvd` needs
    char 0, through the multiplicity of an irreducible factor);
  - `split_squarefree` (Thm 3.5.1(ii), p.99).
- `Risch/Monomial/HermiteReduce.lean`:
  - `hermite_step_eq` (p.138, with `D` for `d/dt`);
  - the executable `hermiteReduceM`: Yun's factorization, then the
    special/normal split `sᵢ = gcd(qᵢ, Dqᵢ)`, then a Bézout split, then
    Hermite steps;
  - specs `hstep_spec`, `hinner_spec`, `hlist_spec`, `split_spec`, and the
    two headline statements.

The algorithm uses no `SplitFactor` recursion (Thm 3.5.1(i)) and no irreducible
factorization. Yun's factorization is total by Phase 1, and on a squarefree factor
the split is one gcd. So Lemma 3.4.4 is needed only in its two-factor form, inside
the proofs of the closure lemmas.

**Tests.**
- `Test/MonomialHermite.lean`: the S23 sanity tests, including the lead's controls
  "`t` not special in `log x`" and "`t + 1` not special in `exp x`".
- `Test/MonomialHermiteReduce.lean`: a runtime validation harness `valid`. It
  recomputes `f − (Dg + h + r)`, checks that `h` is simple and `r` reduced, and
  checks the divisibility clauses.
  - Positive: 10 inputs over `ℚ` (`Dt = 1`, `t`, `1 + t²`), plus expected shapes.
  - Negative controls, each rejected:
    - the trivial decompositions `(0, f, 0)` and `(0, 0, f)`;
    - a sign-flipped `g`;
    - `h` and `r` swapped;
    - `g` perturbed by `t`;
    - the output checked against the wrong `η`;
    - an adversarial `g + 1/(t−1)` with a compensating `h` (the identity still
      holds; rejected because `h` is not simple).
  - Flipping a control makes its `#guard` fail (checked).
  - The library's `Differential ℚ` is noncomputable, so the tests use a
    computable zero derivation on `ℚ`. `t` is then a monomial over the
    constants. Tests over `ℚ(x)` with a nonzero base derivation are proofs, not
    evaluations, as in P2.

**Differences from Bronstein to note for P5.** `hermiteReduceM` does not split off
the polynomial part: `h = a/∏ nᵢ` may have `deg a ≥ deg ∏ nᵢ`. Bronstein puts the
quotient into `r` (p.139, `PolyDivide(a, uv)`), which is allowed because
polynomials are reduced. The signed-off spec does not ask for a proper `h`. If P5's
residue criterion needs one, P5 adds the division and a properness lemma; the
change does not touch the signed-off statements. Bronstein's `μ(g) < μ(f)` clause
is omitted, as decided.

## P3 status (2026-10-31)

Library code on branch `p3-realizations`, all sorry-free, only the three standard
axioms:
- `Risch/Tower/MapDeriv.lean`: `ratFuncMap_monomialDeriv`. A field hom
  commuting with the base derivations carries `monomialDeriv w` to
  `monomialDeriv (ratFuncMap φ w)`. This reuses Phase 1's `ratFuncMap`.
- `Risch/Tower/ModelOver.lean`: the model `MO F n` over any field `F` of
  characteristic 0, the embedding `emb F n`, and the model derivation `MD F T`,
  defined independently as Phase 2's `monomialDerivation` at each step. `emb_D`
  proves that `emb` carries `T.D` to `MD`.
- `Risch/Tower/Model.lean`: `Model n := MO ℚ n` and `toModel := emb ℚ n`
  (bijective). **`toModel_D`, the S11 test deferred from P2, is proved.**
- `Risch/Tower/Realization.lean`:
  - `Realization` (S12, as signed off);
  - `MD_algC`: constants have derivative 0;
  - `emb_gen`: generation;
  - **`MO_constants`**: on a regular tower the constants of the model are `C`,
    by T14's `eq_zero_of_sum_const_mul` with a ℚ-basis of `Lvl n`, as planned
    in follow-ups item 3;
  - **`exists_realization`**, as signed off, and the stronger
    `exists_realization_of_charZero`, which drops `IsAlgClosed`;
  - **`isRegularTower_of_realization`** (review H-1). `ℚ` is algebraically
    closed in every level, by Lüroth's `isAlgebraic_adjoin_simple_X`.
  - **`Realization.algebraicIndependent`**. `Lvl.algebraicIndependent_gens`
    over `ℚ` comes from `sumElim_comp`; the step to `C` is T14.
- `Risch/Tower/Regular.lean`: sufficient conditions for regularity, from
  Phase 2's `modelNoNewConstants_of_primitive`:
  - `IsRegularTower.base`;
  - `IsRegularTower.snoc_log`;
  - `1/x` is not a derivative in `ℚ(x)`.
- Tests:
  - `Test/Tower.lean` gains the `toModel_D` tests.
  - `Test/Realization.lean`:
    - `ℚ(x)` and `log x` regular;
    - `log x` realized over `Q̄`;
    - no realization sends `t` to a constant;
    - `log x, log x²` irregular (`t₂ − t₁ − t₁` is a new constant) with no
      realization over `Q̄`.

**S12 tests and uniqueness (2026-10-31, lead's question before merging P3).**
Is "extend a realization by a transcendental step" needed later? Yes. Positive
claims (an integral found in the model) transfer to a realization through `ρ`
alone, but negative ones do not:
- `checkNonElem_sound_real` (P7.5, P12);
- the `notElementary` case of `risch_sound` (P8);
- the "∫f elementary iff the instance is solvable" half of `risch_unknown_sound`.

Each has to carry non-integrability from the model `MO C n` to an arbitrary
realization `L`. That needs a differential `C`-isomorphism `MO C n ≃ L`
compatible with `ρ`, i.e. uniqueness of realizations. It was built in P3,
`Risch/Tower/Uniqueness.lean`. Instead of extending one step at a time, it
matches independent generating families: `algEquivOfIndep`, `algHomOfIndep`
through `AlgebraicIndependent.aevalEquivField`, with
`Realization.algebraicIndependent` and `Lvl.adjoin_gens` (`x, t₁, …, tₙ`
generate `Lvl n`).
- `Realization.equivModel hreg ρ : MO C n ≃ₐ[C] L`, with `equivModel_emb`
  (extends `ρ`) and `equivModel_MD` (carries `MD C T` to `′`). Both are proved
  by equalizer subfields: `ringHom_eq_of_adjoin` and `deriv_eq_of_adjoin`.
- `Realization.equiv`, `equiv_ρ`, `equiv_deriv`: any two realizations of a
  regular tower are isomorphic.

The two S12 tests are in `Test/Realization.lean`:
- two realizations of `log x` are isomorphic (`Realization.equiv`);
- the irregular `log x, log x²` is realized in the model of `log x` over any
  `C` with `c` transcendental over `ℚ`, by `t₂ ↦ 2t + c` (`irrRealization`).
  This is instantiated over the algebraically closed
  `C = AlgebraicClosure (RatFunc ℚ)`, `c = X`. The realizations for `c` and
  `c + 1` are matched by no `C`-algebra map (`irr_not_equiv`).

**Permanent control.** The irregular-tower realization is the permanent
control for the necessity of `IsRegularTower` in `risch_sound` and in
`Realization.equivModel`. Without regularity, realizations exist over large
`C` but are not unique, so a negative claim proved in one model says nothing
about another. Over `Q̄` they do not exist at all (`isRegularTower_of_realization`).

**Review P2–P3 resolutions (2026-10-31; `notes/reviews/2026-10-31-p2p3.md`).**
- **Global instance `instAlgebraMO : Algebra C (MO C n)`** (M-1). Signed off by the
  lead under the ADR 0003 §4 policy (propositional equality). At `C = ℚ` it is a
  ℚ-algebra diamond with `DivisionRing.toRatAlgebra`: equal only by
  `Subsingleton.elim`, not by `rfl`, and neither is `smul`. Pinned in
  `Test/ModelOverDiamond.lean` and recorded in `notes/mathlib-diamond.md`. No
  `Algebra ℤ` overlap: the instance needs `[Field C]`. Reminder (D2): a new global
  instance needs sign-off *before* it is added.
- **Hypotheses dropped from signed-off texts** (L-3). Both results are strictly more
  general, and the signed-off forms follow by instantiation:
  - `Realization.algebraicIndependent` drops `[IsAlgClosed C] [CharZero C]` from the
    headline `variable` line;
  - `exists_realization_of_charZero` drops `[IsAlgClosed C]`. The signed-off
    `exists_realization` keeps it and is proved from the general form.
- **New lemmas** (I-2, I-3):
  - `Tower.D_unique`: a derivation of `Lvl n` agreeing with `T.D` on `x, t₁, …, tₙ`
    is `T.D`. This makes the local-instance policy for `Tower.D` checkable.
  - `MD_log_t`, `MD_exp_t`, `MD_up`: the model derivation's values, stated in the
    model alone.
- **New tests** (L-1, L-2):
  - negative controls `MO_constants_needs_regular` and
    `algebraicIndependent_needs_regular` on the irregular tower;
  - a positive independence test on `log x`;
  - `Lvl (n+1) = Lvl n` rejected by `rfl` (`fail_if_success`);
  - `toModel` agrees with the `ℚ`-casts.
- **Task added to P7.5/P8** (I-4): invariance of `HasElementaryIntegralAnyConstants`
  under a differential `C`-isomorphism.

## P2 status (2026-10-31)

Library code, all sorry-free, built and passing the import and axiom audits
(1,101 declarations):
- `Risch/Tower/Frac.lean`: reduced fractions over a computable field on
  `normalizeR`.
  - A computable `Field`, axiom by axiom through `toRF_injective`.
  - `CharZero`, `Frac.C`, `Frac.X`, `X_ne_C`.
  - `Frac.derivation tp`, the derivation of `K(t)` with `t′ = tp`. Its spec is
    `toRF_derivation`: on representatives it is Phase 2's `monomialDeriv`.
- `Risch/Tower/Level.lean`: `Lvl n` (recursive bundling with `Field`,
  `DecidableEq`, `CharZero`), `Lvl.up`/`x`/`t`/`gens`, `Step`, `Tower`,
  `Tower.D`, `IsLogTower`, `IsRegularTower`, `TowerRelation`.
  - Value lemmas: `D x = 1`, `D t = up(D u/u)`, `D t = up(D b)·t`,
    `D (up a) = up (D a)`.
  - Facts: `t ≠ up a` (transcendence), `x ≠ 0`, `t ≠ 0`.
- `Risch/Tower/Model.lean`: `Model n` (iterated `RatFunc`) and
  `toModel : Lvl n ≃+* Model n`, by `Frac.toRFEquiv` and
  `IsFractionRing.ringEquivOfRingEquiv`.
- `Test/Tower.lean`: S11 sanity tests, proved through the value lemmas (not by
  kernel evaluation):
  - definitional unfolding;
  - `1/2 = 2/4`;
  - `x′ = 1` at levels 0–2, `(log x)′ = 1/x`, `(exp x²)′ = up(2x)·exp x²`,
    `(log log x)′ = 1/(x·log x)`;
  - negative controls `(log x)′ ≠ 0`, `(log x)′ ≠ 1`, `x′ ≠ 0`, `t ≠ up a`.

**Local instances in a definition (approved by the lead, 2026-10-31).**
`Tower.D` supplies the previous level's derivation to `Frac.derivation` as a
local `letI : Differential (Lvl n) := ⟨T.D⟩` inside the definition body. It
does not escape the definition: no global `Differential` instance exists.
**Policy:** local instances in definition bodies are acceptable when the
definition's behavior is fixed by proved spec lemmas, here the value lemmas
`Tower.D_base_x`, `D_log_t`, `D_exp_t`, `D_up` and `Frac.toRF_derivation`.
Global instances still need sign-off (D2).

**Not yet done.**
- The S11 test "`toModel` commutes with `D`" is deferred to P3 (lead,
  2026-10-31) and is part of P3's exit criterion.
- The full test suite has not been re-run since these commits (deferred while a
  side session benchmarks). It is required before merging.

## P1b review 2 revisions (2026-10-31)

Review: `notes/reviews/2026-10-30-p1b-2.md` (verbatim, with resolutions). No
forgery was accepted. As directed by the lead:

- **M-1 (controls that miss single-check forgeries).**
  - The checkers are now defined as `(checkDerivKParts …).all id` and
    `(checkRootKParts …).all id`.
  - Every negative test in `Test/KroneckerCheckers.lean` asserts both
    `check … = false` and the exact conjunct list, so it names the check that
    fired.
  - F4 is replaced by F4′, and `1/(x − x)` by `0/(x − x)` (D2).
  - Added:
    - D1: `vden = 0`, also with trailing zeros;
    - D3: invalid towers `log(0/1)`, `log(x/0)`, `exp(x/[0,0])`, and nested
      `log(t/0)`;
    - R1: an invalid tower on `checkRootK`;
    - R2: `0/(x − x)` on `checkRootK`;
    - R3: `B` zero with trailing zeros;
    - single-identity forgeries: perturbed `Q` (only id₁), perturbed `H`
      (only id₂), wrong integrand (only id₃).
  - **`scripts/mutation_checkers.py`** (new CI step) deletes each of the 13
    conjuncts in turn. Result:
    - the unmutated file passes;
    - every mutant is killed, each by the forgery aimed at that conjunct (for
      example, without `lc R ≠ 0` only F4′ fails; without `e ≠ 0` only F3).
- **M-2.** `ITower.toTower` has its body (recursion on the descriptor; `u ≠ 0`
  from `nonzero_iff` and `denote_ne_zero`; junk `log 1` per invalid step).
  Statement-level tests `logXI.toTower = logX` and `gaussI.toTower = gauss`
  are added; their proofs need P2.
- **L-1.** Documented in "How to read them", in the `ITower.valid` docstring,
  and in the README.
- **L-2.** D5 now says "no polynomial gcd".
- **L-3.** Producer note in the `RootSumK` docstring.
- **L-4.** The reviewer's positive tests are in the test file:
  - root sums at levels 0 and 2;
  - `checkDerivK` on `exp(1/x)`, `exp(t₁)`, `exp(t₁/x)`, `log((t₁+1)/(t₁−1))`
    and `log log log x`, each with a rejected flip.
- **L-5.** Noted in the P12 row.

**Checks run.**
- `lake build`.
- `Test/KroneckerCheckers.lean`: passes in about 9 s, every test by
  `decide +kernel`.
- `scripts/mutation_checkers.py`: PASS, 13 of 13 mutants killed, about
  2 min 20 s.
- `~/scratch/p2k3/FlatK3.lean`: the meanings and statements, with
  `toTower`'s body, against the library module; no errors.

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

*Note (ADR 0006 A5, 2026-11-06):* in the file above, `checkTower` is superseded by
`checkTower : (T : Tower n) → TowerCheck T`, and `checkTower_eq_none_iff` by S6, S7 (its text
kept as S6b via `TowerCheck.toOption`).

## Appendix B: S18–S22 meanings and statements (`~/scratch/p2k3/FlatK3.lean`, the part after the P0 file)

The computable checker code is in the library, `Risch/Certificate/Kronecker.lean`.
This scratch part (with `sorry`) gives the meanings in `Lvl n` and the end-to-end
statements. Elaborated 2026-10-31 against the P0 statements of appendix A and the
library module.

```lean
/-! ## S18–S22: meanings and end-to-end statements (after review 2)

The computable checker code is `Risch/Certificate/Kronecker.lean` (in the library).
This scratch part gives the meanings in the reference level `Lvl n` and the
soundness statements. -/

open Risch.Kronecker

/-- **S19.** Meaning in the reference level, through `toMv`. -/
noncomputable def _root_.Risch.Kronecker.IPoly.toLvl (n : ℕ) (p : IPoly n) : Lvl n :=
  MvPolynomial.aeval (Lvl.gens n) (IPoly.toMv n p)

/-- **S19.** Meaning of an expression. -/
noncomputable def _root_.Risch.Kronecker.IExpr.denote {n : ℕ} (e : IExpr n) : Lvl n :=
  MvPolynomial.aeval (Lvl.gens n) e.toMv

/-- *Internal.* Kronecker injectivity with the checker's own bounds, at the polynomial
level; includes the short-degree-list lemma. -/
theorem ident_sound {n : ℕ} {lhs rhs : IExpr n} (h : ident lhs rhs = true) :
    lhs.toMv = rhs.toMv := sorry

/-- *Internal.* `nonzero` is exact. -/
theorem nonzero_iff {n : ℕ} (e : IExpr n) : nonzero e = true ↔ e.toMv ≠ 0 := sorry

/-- *Internal.* A nonzero polynomial has a nonzero meaning (the generators of `Lvl n`
are algebraically independent over `ℤ`). -/
theorem IExpr.denote_ne_zero {n : ℕ} {e : IExpr n} (h : e.toMv ≠ 0) : e.denote ≠ 0 := sorry

/-- **S20 (review 2, M-2).** The meaning of an integer descriptor: the `Lvl` tower with
`u = toLvl un / toLvl ud` (`u ≠ 0` from `nonzero`) and `b = toLvl bn / toLvl bd`.
Junk per step: an invalid `log` step means `log 1` (every checker checks `valid`). -/
noncomputable def _root_.Risch.Kronecker.ITower.toTower : {n : ℕ} → ITower n → Tower n
  | 0, .base => .base
  | _, .snoc T (.log un ud) =>
    if h : nonzero (.p un) = true ∧ nonzero (.p ud) = true then
      .snoc T.toTower (.log (IPoly.toLvl _ un / IPoly.toLvl _ ud)
        (div_ne_zero (IExpr.denote_ne_zero ((nonzero_iff _).1 h.1))
          (IExpr.denote_ne_zero ((nonzero_iff _).1 h.2))))
    else .snoc T.toTower (.log 1 one_ne_zero)
  | _, .snoc T (.exp bn bd) => .snoc T.toTower (.exp (IPoly.toLvl _ bn / IPoly.toLvl _ bd))

/-- **S20.** The spec, on valid descriptors: `σ ≠ 0` and `δ = σ·D`. -/
theorem ITower.scaled_spec {n : ℕ} (T : ITower n) (hT : T.valid = true) :
    T.scaled.σ.denote ≠ 0 ∧
      ∀ e, (T.scaled.δ e).denote = T.scaled.σ.denote * T.toTower.D e.denote := sorry

/-- **S21.** Meaning of the readable integrand. -/
noncomputable def _root_.Risch.Kronecker.FExpr.denote {n : ℕ} : FExpr n → Lvl n
  | .x => Lvl.x n
  | .t i => Lvl.gens n i.succ
  | .int k => (k : Lvl n)
  | .add a b => a.denote + b.denote
  | .sub a b => a.denote - b.denote
  | .mul a b => a.denote * b.denote
  | .div a b => a.denote / b.denote
  | .pow a k => a.denote ^ k

/-- *Internal.* The `numDen` invariant. -/
theorem FExpr.denote_numDen {n : ℕ} (f : FExpr n) (h : f.wellDefined = true) :
    f.numDen.2.denote ≠ 0 ∧ f.denote = f.numDen.1.denote / f.numDen.2.denote := sorry

/-- **S22.** The trace term in `Lvl n`, from `R` and `S` only. -/
noncomputable def _root_.Risch.Kronecker.RootSumK.traceLvl {n : ℕ} (T : Tower n) (r : RootSumK n) :
    Lvl n :=
  let toP : List (Lvl n) → Polynomial (Lvl n) :=
    fun l => l.foldr (fun c p => Polynomial.C c + Polynomial.X * p) 0
  let Rp := toP (r.R.map fun k : Int => (k : Lvl n))
  let Sp := toP (r.S.map (IPoly.toLvl n))
  let DSp := toP (r.S.map fun s => T.D (IPoly.toLvl n s))
  Algebra.trace (Lvl n) (AdjoinRoot Rp)
    (AdjoinRoot.root Rp * AdjoinRoot.mk Rp DSp * Ring.inverse (AdjoinRoot.mk Rp Sp))

/-- The value of a root sum in a realization (roots with multiplicity). -/
noncomputable def _root_.Risch.Kronecker.RootSumK.eval {n : ℕ} {T : Tower n} {C L : Type u}
    [Field C] [CharZero C] [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L)
    (r : RootSumK n) : L :=
  ((((r.R.map (fun k : Int => (k : ℚ))).foldr (fun c p => Polynomial.C c + Polynomial.X * p) 0 :
      Polynomial ℚ).map (algebraMap ℚ C)).roots.map fun α =>
    algebraMap C L α * Differential.logDeriv
      ((r.S.map fun s => ρ.ρ (IPoly.toLvl n s)).foldr
        (fun c acc => c + algebraMap C L α * acc) 0)).sum

/-! **S22** packed evidence and the whole certificate: no bodies yet (P12; review 2, L-5:
the body must check `q ≠ 0`, `un ≠ 0`, `ud ≠ 0`, `vden ≠ 0`, each with a forgery). -/
structure Packed where
  data : Nat
structure IntegralDataK (n : ℕ) where
  vnum : IPoly n
  vden : IPoly n
  logs : List (Int × Nat × IPoly n × IPoly n)
  roots : List (RootSumK n)
def decodeIntegral (n : ℕ) (c : Packed) : Option (IntegralDataK n) := sorry
def checkTowerIntegralK {n : ℕ} (T : ITower n) (f : FExpr n) (c : Packed) : Bool := sorry

section EndToEndAnyC
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

theorem checkDerivK_sound {n : ℕ} (T : ITower n) (f : FExpr n) (vnum vden : IPoly n)
    (h : checkDerivK T f vnum vden = true) :
    f.denote = T.toTower.D (IPoly.toLvl n vnum / IPoly.toLvl n vden) := sorry

theorem checkDerivK_sound_real {n : ℕ} (T : ITower n) (f : FExpr n) (vnum vden : IPoly n)
    (h : checkDerivK T f vnum vden = true) (ρ : Realization T.toTower C L) :
    ρ.ρ f.denote = (ρ.ρ (IPoly.toLvl n vnum / IPoly.toLvl n vden))′ := sorry

end EndToEndAnyC

section EndToEnd
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

theorem checkRootK_sound {n : ℕ} (T : ITower n) (f : FExpr n) (r : RootSumK n)
    (h : checkRootK T f r = true) : f.denote = r.traceLvl T.toTower := sorry

theorem checkRootK_sound_real {n : ℕ} (T : ITower n) (f : FExpr n) (r : RootSumK n)
    (h : checkRootK T f r = true) (ρ : Realization T.toTower C L) :
    ρ.ρ f.denote = r.eval ρ := sorry

theorem checkTowerIntegralK_sound_real {n : ℕ} (T : ITower n) (f : FExpr n) (c : Packed)
    (h : checkTowerIntegralK T f c = true) (ρ : Realization T.toTower C L) :
    ∃ d, decodeIntegral n c = some d ∧
      ρ.ρ f.denote = (ρ.ρ (IPoly.toLvl n d.vnum / IPoly.toLvl n d.vden))′ +
        (d.logs.map fun l => ((l.1 : L) / (l.2.1 : L)) *
          Differential.logDeriv (ρ.ρ (IPoly.toLvl n l.2.2.1 / IPoly.toLvl n l.2.2.2))).sum +
        (d.roots.map (RootSumK.eval ρ)).sum := sorry

end EndToEnd

/-! Statement-level sanity tests (review 2, M-2); proofs need P2's `Lvl` bodies. -/
def logXI : ITower 1 := .snoc .base (.log (IPoly.x 0) (IPoly.const 0 1))
def gaussI : ITower 1 := .snoc .base (.exp ([0, 0, 1] : List Int) (IPoly.const 0 1))
example : logXI.toTower = logX := sorry
example : gaussI.toTower = gauss := sorry
example : (FExpr.div (.int 1) .x : FExpr 1).denote = 1 / Lvl.x 1 := sorry

end Risch.P0
```

## Appendix C: the P4 draft (`~/scratch/p4/Draft.lean`)

Elaborated 2026-10-31 against `main` at `8e84cbd`: no errors; three `sorry`
warnings (the two statements and the placeholder body of `hermiteReduceM`).

```lean
import Risch

/-! P4 draft: normal/special polynomials and simple/reduced elements (Bronstein Defs
3.4.2, 3.5.2). Scratch only, for sign-off. -/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k]

/-- Def 3.4.2: `p` is normal w.r.t. the derivation of `k[t]` with `Dt = η`:
`gcd(p, Dp) = 1`. -/
def IsNormalPoly (η p : k[X]) : Prop := IsCoprime p (Differential.implicitDeriv η p)

/-- Def 3.4.2: `p` is special: `p ∣ Dp`. -/
def IsSpecialPoly (η p : k[X]) : Prop := p ∣ Differential.implicitDeriv η p

/-- Def 3.5.2: `f` is simple: its (monic, reduced) denominator is normal. -/
def IsSimpleElt (η : k[X]) (f : RatFunc k) : Prop := IsNormalPoly η f.denom

/-- Def 3.5.2: `f` is reduced: its denominator is special. -/
def IsReducedElt (η : k[X]) (f : RatFunc k) : Prop := IsSpecialPoly η f.denom

end Risch

namespace Risch.P4Draft
open Risch Polynomial
open scoped Differential Risch

abbrev k := RatFunc ℚ
noncomputable def x : k := RatFunc.X

-- log x: `Dt = 1/x`: `t` is normal; `t²` is not
example : IsNormalPoly (C (1 / x)) (X : k[X]) := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  refine ⟨0, C x, ?_⟩
  rw [Differential.implicitDeriv_X, zero_mul, zero_add, ← C_mul, mul_one_div_cancel hx, C_1]

example : ¬ IsNormalPoly (C (1 / x)) (X ^ 2 : k[X]) := by
  intro h
  have hd1 : (X : k[X]) ∣ X ^ 2 := dvd_pow_self X two_ne_zero
  have hd2 : (X : k[X]) ∣ Differential.implicitDeriv (C (1 / x)) (X ^ 2) := by
    rw [Derivation.leibniz_pow, Differential.implicitDeriv_X, nsmul_eq_mul, smul_eq_mul, pow_one]
    exact ⟨(2 : ℕ) * C (1 / x), by ring⟩
  exact not_isUnit_X (h.isUnit_of_dvd' hd1 hd2)

-- exp x: `Dt = t`: `t` is special, not normal
example : IsSpecialPoly (C 1 * X) (X : k[X]) := by
  simp [IsSpecialPoly]

example : ¬ IsNormalPoly (C 1 * X) (X : k[X]) := by
  intro h
  exact not_isUnit_X (h.isUnit_of_dvd' dvd_rfl (by simp))

-- tan x: `Dt = 1 + t²`: `t² + 1` is special
example : IsSpecialPoly (1 + X ^ 2) (X ^ 2 + 1 : k[X]) := by
  refine ⟨2 * X, ?_⟩
  simp only [map_add, Derivation.leibniz_pow, Differential.implicitDeriv_X, smul_eq_mul]
  rw [show (1 : k[X]) = C 1 from C_1.symm, Differential.implicitDeriv_C, Derivation.map_one_eq_zero]
  simp; ring

-- polynomials are simple and reduced; `1/t` is simple for log, reduced and not simple for exp
example (η p : k[X]) : IsSimpleElt η (algebraMap _ _ p) ∧ IsReducedElt η (algebraMap _ _ p) := by
  simp [IsSimpleElt, IsReducedElt, IsNormalPoly, IsSpecialPoly, RatFunc.denom_algebraMap,
    isCoprime_one_left]

theorem denom_inv_X : (RatFunc.X⁻¹ : RatFunc k).denom = X := by
  rw [← one_div, ← RatFunc.algebraMap_X, ← map_one (algebraMap k[X] (RatFunc k)),
    RatFunc.denom_div _ X_ne_zero]
  simp

example : IsSimpleElt (C (1 / x)) (RatFunc.X⁻¹ : RatFunc k) := by
  rw [IsSimpleElt, denom_inv_X]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  refine ⟨0, C x, ?_⟩
  rw [Differential.implicitDeriv_X, zero_mul, zero_add, ← C_mul, mul_one_div_cancel hx, C_1]

example : IsReducedElt (C 1 * X) (RatFunc.X⁻¹ : RatFunc k) ∧
    ¬ IsSimpleElt (C 1 * X) (RatFunc.X⁻¹ : RatFunc k) := by
  rw [IsReducedElt, IsSimpleElt, denom_inv_X]
  exact ⟨by simp [IsSpecialPoly], fun h => not_isUnit_X (h.isUnit_of_dvd' dvd_rfl (by simp))⟩

end Risch.P4Draft

/-! ## Statements (draft, `sorry` in scratch only) -/
namespace Risch
open Polynomial
open scoped Differential Risch

section Spec
variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)

/-- **P4-H (spec).** Bronstein Thm 5.3.1 (pp.138–139), existence form: for any monomial
derivation `Dt = η` on `k(t)`, every `f` is `Dg + h + r` with `h` simple, `r` reduced,
and the denominators of `g, h, r` dividing that of `f`. -/
theorem hermite_exists (η : k[X]) (f : RatFunc k) : ∃ g h r : RatFunc k,
    f = (Δ η) g + h + r ∧ IsSimpleElt η h ∧ IsReducedElt η r ∧
      g.denom ∣ f.denom ∧ h.denom ∣ f.denom ∧ r.denom ∣ f.denom := sorry

end Spec

section Exec
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Differential K]

local notation "Δ" η => monomialDerivation (algebraMap (Polynomial K) (RatFunc K) η)

/-- Executable Hermite reduction in `K(t)`, `Dt = η` (placeholder body in scratch). -/
noncomputable def hermiteReduceM (η : Poly K) (f : RatFn K) : RatFn K × RatFn K × RatFn K :=
  sorry

/-- **P4-H (executable agreement).** -/
theorem hermiteReduceM_spec (η : Poly K) (f : RatFn K) :
    let (g, h, r) := hermiteReduceM η f
    f.toRatFunc = (Δ (CompPoly.CPolynomial.toPoly η)) g.toRatFunc + h.toRatFunc + r.toRatFunc ∧
      IsSimpleElt (CompPoly.CPolynomial.toPoly η) h.toRatFunc ∧
      IsReducedElt (CompPoly.CPolynomial.toPoly η) r.toRatFunc ∧
      g.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      h.toRatFunc.denom ∣ f.toRatFunc.denom ∧
      r.toRatFunc.denom ∣ f.toRatFunc.denom := sorry

end Exec
end Risch

namespace Risch.P4Draft
open Risch Polynomial
open scoped Differential Risch

theorem denom_inv_X_sq : ((RatFunc.X ^ 2)⁻¹ : RatFunc k).denom = X ^ 2 := by
  rw [← one_div, ← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap k[X] (RatFunc k)),
    RatFunc.denom_div _ (pow_ne_zero 2 X_ne_zero)]
  simp

/-- Non-vacuity of the Hermite spec: `1/t²` in `log x` is neither simple nor reduced. -/
example : ¬ IsSimpleElt (C (1 / x)) ((RatFunc.X ^ 2)⁻¹ : RatFunc k) ∧
    ¬ IsReducedElt (C (1 / x)) ((RatFunc.X ^ 2)⁻¹ : RatFunc k) := by
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hD : Differential.implicitDeriv (C (1 / x)) (X ^ 2 : k[X]) = C (2 / x) * X := by
    rw [Derivation.leibniz_pow, Differential.implicitDeriv_X, nsmul_eq_mul, smul_eq_mul, pow_one]
    rw [show (2 / x : k) = 2 * (1 / x) by ring, C_mul]; simp only [one_div, map_ofNat]; ring
  rw [IsSimpleElt, IsReducedElt, denom_inv_X_sq, IsNormalPoly, IsSpecialPoly, hD]
  refine ⟨fun h => not_isUnit_X (h.isUnit_of_dvd' (dvd_pow_self X two_ne_zero)
    (dvd_mul_left _ _)), fun h => ?_⟩
  have := natDegree_le_of_dvd h (mul_ne_zero (C_ne_zero.mpr (by simp [hx])) X_ne_zero)
  rw [natDegree_C_mul_X _ (by simp [hx])] at this
  simp at this
end Risch.P4Draft
```

## Appendix D: the P5 draft (`~/scratch/p5/Draft.lean`)

Elaborated 2026-11-01 against `main` at `4dd1ec0`: no errors; three `sorry`
warnings (the three statements).

```lean
import Risch

/-! P5 draft (scratch, for sign-off): the Rothstein–Trager resultant in `k(t)`, the
residue criterion (Bronstein Thm 5.6.1), Rothstein–Trager in `k(t)`, and the integration
of reduced elements (Thm 5.7.1). Statements carry `sorry`; definitions and sanity tests
are proved. -/

namespace Risch

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η
local notation "ι" => algebraMap k[X] (RatFunc k)

/-- **S24 (proposed).** `r(z) = res_t(d, a − z·Dd)` in `k[z]`, with `D` the monomial
derivation `Dt = η` (Bronstein Thm 5.6.1, p.149). The outer `Polynomial` is in `t`, the
inner one (`k[X]` as coefficients) is `k[z]`; `C X` is `z`. Sizes: `deg d` and the
`t`-degree of `a − z·Dd`. -/
noncomputable def monoRTResultant (η a d : k[X]) : k[X] :=
  resultant (d.map C) (a.map C - C X * ((𝒟 η) d).map C) d.natDegree
    (a.map C - C X * ((𝒟 η) d).map C).natDegree

/-- `r` has a monic multiple with constant coefficients (Bronstein: `rₙ ∈ k`, p.149;
"the monic part of `rₛ` always has constant coefficients", p.151). -/
def MonicConstCoeffs (r : k[X]) : Prop := ∀ i, (r.coeff i / r.leadingCoeff)′ = 0

variable [CharZero k]

/-- **P5-ii (proposed).** Residue criterion, Bronstein Thm 5.6.1(ii), p.149, negative
direction: if `p + a/d + h` (`a/d` proper with normal `d`, `h` reduced) has an elementary
integral over `k(t)` (any constants), the Rothstein–Trager resultant has a monic multiple
with constant coefficients. Hypothesis `hnc` (no new constants in `k(t)`): see the ADR. -/
theorem residue_criterion (η : k[X]) (hnc : ModelNoNewConstants η) {a d p : k[X]}
    (hd : IsNormalPoly η d) (hcop : IsCoprime a d) (hdeg : a.degree < d.degree)
    {h : RatFunc k} (hh : IsReducedElt η h)
    (hint : HasElementaryIntegralAnyConstants (MonomialExt k η)
      (ι p + ι a / ι d + h : RatFunc k)) :
    MonicConstCoeffs (monoRTResultant η a d) := sorry

/-- **P5-RT (proposed).** Rothstein–Trager in `k(t)` (Thm 5.6.1(i)–(ii) with the formula
(5.8), pp.149–150) when the constants of `k` are algebraically closed: if `r` has a monic
multiple with constant coefficients, then `a/d − Σ c·Du/u ∈ k[t]` with `c` running over
the roots of `r` (constants) and `u = gcd(d, a − c·Dd)`. -/
theorem rothsteinTrager_monomial (η : k[X]) (hC : ConstantsAlgClosed k) {a d : k[X]}
    (hd : IsNormalPoly η d) (hcop : IsCoprime a d) (hdeg : a.degree < d.degree)
    (hr : MonicConstCoeffs (monoRTResultant η a d)) :
    ∃ cs : List (k × k[X]), (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧
        -- `cu.2` is a gcd of `d` and `a − c·Dd`
        cu.2 ∣ d ∧ cu.2 ∣ a - C cu.1 * (𝒟 η) d ∧
        ∀ w, w ∣ d → w ∣ a - C cu.1 * (𝒟 η) d → w ∣ cu.2) ∧
      ι a / ι d - (cs.map fun cu => RatFunc.C cu.1 *
        (monomialDerivation (ι η) (ι cu.2) / ι cu.2)).sum ∈ (algebraMap k[X] (RatFunc k)).range :=
  sorry

/-- **P5-7.1 (proposed).** Bronstein Thm 5.7.1, p.155, with algebraically closed constants
and no new constants: a reduced `f` with an elementary integral over `k(t)` is
`Δv + Σ cᵢ·Δuᵢ/uᵢ` with `v` reduced, `cᵢ` constants and `uᵢ` special. -/
theorem reduced_integral_form (η : k[X]) (hnc : ModelNoNewConstants η) (hC : ConstantsAlgClosed k)
    {f : RatFunc k} (hf : IsReducedElt η f)
    (hint : HasElementaryIntegralAnyConstants (MonomialExt k η) (f : RatFunc k)) :
    ∃ (v : RatFunc k) (cs : List (k × k[X])), IsReducedElt η v ∧
      (∀ cu ∈ cs, cu.1′ = 0 ∧ cu.2 ≠ 0 ∧ IsSpecialPoly η cu.2) ∧
      f = monomialDerivation (ι η) v +
        (cs.map fun cu => RatFunc.C cu.1 * (monomialDerivation (ι η) (ι cu.2) / ι cu.2)).sum :=
  sorry

end Risch

/-! ## Sanity tests for S24 -/
namespace Risch.P5Draft
open Risch Polynomial
open scoped Differential Risch

/-- For `d = t` and `Dt = c ∈ k`: `r = a₀ − c·z`. -/
theorem rt_deg_one {k : Type*} [Field k] [Differential k] (a0 c : k) :
    monoRTResultant (C c) (C a0) X = C a0 - C c * X := by
  have e : ((C a0 : k[X]).map C - C X * ((Differential.implicitDeriv (C c)) X).map C : k[X][X]) =
      C (C a0 - C c * X) := by
    rw [Differential.implicitDeriv_X, Polynomial.map_C, Polynomial.map_C, ← C_mul, ← C_sub,
      mul_comm]
  rw [monoRTResultant, e, natDegree_C, resultant_zero_right_deg, natDegree_X, coeff_C_zero, pow_one]

/-- `t = x` over `ℚ`, `∫ 1/t`: `r = 1 − z`, monic part `z − 1` (positive). -/
example : MonicConstCoeffs (k := ℚ) (monoRTResultant (C 1) (C 1) X) := by
  rw [rt_deg_one]; intro i; exact rat_deriv_eq_zero _

abbrev K := RatFunc ℚ
noncomputable def x : K := RatFunc.X

/-- `log x`, `∫ 1/log x`: `r = 1 − z/x`, monic part `z − x` (not constant): the residue
criterion will prove `∫ 1/log x` (`li`) non-elementary. -/
example : ¬ MonicConstCoeffs (monoRTResultant (C (1 / x)) (C 1) X) := by
  rw [rt_deg_one]
  intro h
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have h0 := h 0
  have hlc : (C 1 - C (1 / x) * X : K[X]).leadingCoeff = -(1 / x) := by
    rw [sub_eq_add_neg, ← neg_mul, ← C_neg, add_comm, leadingCoeff_linear (by simpa using hx)]
  rw [hlc] at h0
  have : (C 1 - C (1 / x) * X : K[X]).coeff 0 = 1 := by simp
  rw [this, show (1 : K) / -(1 / x) = -x by field_simp] at h0
  rw [Derivation.map_neg, neg_eq_zero] at h0
  have hX : x′ = 1 := deriv_X
  rw [hX] at h0
  exact one_ne_zero h0

/-- `log x`, `∫ (1/x)/log x = log log x`: `r = 1/x − z/x`, monic part `z − 1` (positive). -/
example : MonicConstCoeffs (monoRTResultant (C (1 / x)) (C (1 / x)) X) := by
  rw [rt_deg_one]
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hlc : (C (1 / x) - C (1 / x) * X : K[X]).leadingCoeff = -(1 / x) := by
    rw [sub_eq_add_neg, ← neg_mul, ← C_neg, add_comm, leadingCoeff_linear (by simpa using hx)]
  intro i
  rw [hlc]
  rcases i with _ | _ | i
  · simp only [coeff_sub, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, sub_zero]
    rw [show (1 / x) / -(1 / x) = (-1 : K) by field_simp]
    simp
  · simp only [coeff_sub, coeff_C_succ, coeff_C_mul, zero_add, coeff_X_one, mul_one, zero_sub]
    rw [show -(1 / x) / -(1 / x) = (1 : K) by field_simp]
    simp
  · simp
end Risch.P5Draft
```

## Appendix E: the P7.5 drafts, revised after review (`~/scratch/p75/`)

Elaborated 2026-11-02 against `main` at `ecff7f8`, with 0 errors. `sorry` appears only in the draft statements and placeholder bodies; `Invariance.lean` is sorry-free. The first drafts are in `~/scratch/p75/v1/`, the first revision in `~/scratch/p75/v2/`. **Updated after review 2 (2026-11-02):** H-4 only (`checkResidue_baseChange` corrected and moved to `Tree.lean`; `stepEta_log_ne_zero`; R4 and the exclusion tests); the rest awaits §8's decision. `TreeFull.lean` is `ResidueNode.lean` (up to its forgeries) followed by `Tree.lean`.

### `Tree.lean`

```lean
import Risch

/-!
P7.5 draft, revised after review (scratch, for sign-off): the negative certificate tree
(S16), the `unknown` reduction chain, and their statements. Sub-instance data is computed by
the node's type (review H-1); the constant-residue node `logPart` is added (H-2);
solvability is stated in the image of the cited level (H-3); `LimIntNo` has a recursive
parametric-RDE node, the degree-bound evidence carries the oracle's negative certificate, and
the cancellation node requires a "not a logarithmic derivative" certificate by typing (M-1);
the chain is tied to `risch` (M-2) and indexed by level (L-4).
-/

namespace Risch.P75

open Risch CompPoly
open scoped Differential

universe u

/-! ## Data computed from the step -/

/-- `Dt` as a polynomial in `t` over `Lvl m`: `u′/u` for `log u`, `b′·t` for `exp b`. The
residue and constant-residue nodes use this `η`; it is never supplied (review H-1). -/
def stepEta {m : ℕ} (T : Tower m) : Step m → Poly (Lvl m)
  | .log u _ => CPolynomial.C (T.D u / u)
  | .exp b => CPolynomial.C (T.D b) * CPolynomial.X

/-- The coefficient of `tⁱ` in `pos(t) + neg(1/t)·(1/t)` (a Laurent polynomial, exp steps). -/
def laurentCoeff {m : ℕ} (pos neg : Poly (Lvl m)) : ℤ → Lvl m
  | (i : ℕ) => pos.coeff i
  | .negSucc j => neg.coeff j

/-- Iterated `up`: level `k` inside level `n ≥ k`. -/
def Lvl.upTo : {k n : ℕ} → k ≤ n → Lvl k →+* Lvl n
  | k, 0, h => (Nat.le_zero.mp h) ▸ RingHom.id (Lvl k)
  | k, n + 1, h =>
    if hk : k = n + 1 then hk ▸ RingHom.id (Lvl k)
    else Lvl.up.comp (Lvl.upTo (n := n) (by omega))

/-- The remainder of a residue/constant-residue node, as an element of the level. -/
def restLvl {m : ℕ} (ev : NonElem.ResidueEv (Lvl m)) : Lvl (m + 1) := Frac.mk (NonElem.restOf ev)

/-! ## Evidence records (fields fixed per node in P8–P11, each with its own forgery list) -/

/-- The Hermite link `f = Δg + rest` (P4), checked by cross-multiplication. -/
structure LinkEv (n : ℕ) where
  g : Lvl n
/-- RDE stage data: weak normalization, normal denominator, SPDE with Bézout evidence (P8). -/
structure RdeStageEv (n : ℕ) where
  data : List (Lvl n)
/-- ConstantSystem rows and an inconsistency vector (P6). -/
structure LinearNoEv where
  inconsistency : List ℚ

mutual
/-- **S16 (revised).** `f ∈ Lvl n` has no elementary integral over the tower. -/
inductive NonElemCert : {n : ℕ} → Tower n → Lvl n → Type where
  /-- Thm 5.6.1(ii) at the top monomial; `η = stepEta T s` (the residue evidence of
  `ResidueNode.lean`, `ResidueEv (Lvl m)`). -/
  | residue {m : ℕ} {T : Tower m} {s : Step m} {f : Lvl (m + 1)}
      (ev : NonElem.ResidueEv (Lvl m)) : NonElemCert (T.snoc s) f
  /-- **Constant residues** (review H-2): `f = Δg + a/d + rest` with `d` normal, `a, d`
  coprime, `a/d` proper, `rest` reduced; then `¬∫ rest ⇒ ¬∫ f`. `rest` is computed from the
  evidence. -/
  | logPart {m : ℕ} {T : Tower m} {s : Step m} {f : Lvl (m + 1)}
      (ev : NonElem.ResidueEv (Lvl m))
      (sub : NonElemCert (T.snoc s) (restLvl ev)) : NonElemCert (T.snoc s) f
  /-- Log step, polynomial part `p` (link `f = Δg + p`): (5.13) has no solution; the
  sub-instance `(lc p, u′/u)` is computed (review H-1, T1). -/
  | primPoly {m : ℕ} {T : Tower m} {u : Lvl m} {hu : u ≠ 0} {f : Lvl (m + 1)}
      (link : LinkEv (m + 1)) (p : Poly (Lvl m)) (hdeg : 0 < p.natDegree)
      (sub : LimIntNo T p.leadingCoeff (T.D u / u)) : NonElemCert (T.snoc (.log u hu)) f
  /-- Exp step, Laurent polynomial part (link `f = Δg + p`): the RDE for the coefficient of `tⁱ`,
  `Dv + i·b′·v = pᵢ`, has no solution; the sub-instance is computed (review H-1, T2). -/
  | expPoly {m : ℕ} {T : Tower m} {b : Lvl m} {f : Lvl (m + 1)}
      (link : LinkEv (m + 1)) (pos neg : Poly (Lvl m)) (i : ℤ) (hi : i ≠ 0)
      (sub : RdeNo T ((i : Lvl m) * T.D b) (laurentCoeff pos neg i)) :
      NonElemCert (T.snoc (.exp b)) f
  /-- The remainder `a₀ ∈ k` (link `f = Δg + a₀`): p.136, recurse one level down. -/
  | down {m : ℕ} {T : Tower m} {s : Step m} {f : Lvl (m + 1)}
      (link : LinkEv (m + 1)) (a0 : Lvl m) (sub : NonElemCert T a0) : NonElemCert (T.snoc s) f

/-- `Dy + b·y = c` has no solution `y ∈ Lvl n` (P8, P10). -/
inductive RdeNo : {n : ℕ} → Tower n → Lvl n → Lvl n → Type where
  /-- Stages, a degree bound (carrying the oracle's negative answer, review M-1), ConstantSystem
  and an inconsistency vector. -/
  | system {n : ℕ} {T : Tower n} {b c : Lvl n} (stages : List (RdeStageEv n))
      (bound : BoundEv T b c) (ev : LinearNoEv) : RdeNo T b c
  /-- Primitive cancellation (p.212): recursive `RischDE(b, lc c)` one level down. Sound only
  when `b` is not a logarithmic derivative of a `k`-radical: required by typing (review M-1;
  counterexample `Dq = t/x`, `RischDE(0, 1/x)`). -/
  | cancelPrim {m : ℕ} {T : Tower m} {u : Lvl m} {hu : u ≠ 0} {b c : Lvl (m + 1)}
      (stages : List (RdeStageEv (m + 1))) (b' c' : Lvl m) (hb : b = Lvl.up b')
      (notLD : NotLogDerivRad T b') (sub : RdeNo T b' c') : RdeNo (T.snoc (.log u hu)) b c

/-- No `y ∈ Lvl n` and constant `c` with `a = Dy + c·w` (§7.2, P9). -/
inductive LimIntNo : {n : ℕ} → Tower n → Lvl n → Lvl n → Type where
  | system {n : ℕ} {T : Tower n} {a w : Lvl n} (stages : List (RdeStageEv n))
      (bound : BoundEv T a w) (ev : LinearNoEv) : LimIntNo T a w
  /-- Parametric-RDE cancellation and NoCancel2's hand-back, one level down (review M-1). -/
  | paramCancel {m : ℕ} {T : Tower m} {s : Step m} {a w : Lvl (m + 1)}
      (stages : List (RdeStageEv (m + 1))) (a' w' : Lvl m) (sub : LimIntNo T a' w') :
      LimIntNo (T.snoc s) a w

/-- A degree bound; when it depends on a recognition oracle (RdeBoundDegreePrim,
ParamRdeBoundDegreePrim, pp.198, 228), the oracle's **negative** answer is certified (review
M-1: a wrong "no" gives a too-small bound and a false "no solution"). -/
inductive BoundEv : {n : ℕ} → Tower n → Lvl n → Lvl n → Type where
  | plain {n : ℕ} {T : Tower n} {b c : Lvl n} (B : ℤ) : BoundEv T b c
  | oracle {n : ℕ} {T : Tower n} {b c : Lvl n} (B : ℤ) (q : Lvl n)
      (no : NotLogDerivRad T q) : BoundEv T b c

/-- `b` is not the logarithmic derivative of an `Lvl n`-radical (§5.12; on log towers by
integration one level down, P7's route I; on exp towers by Cor. 9.3.1, route R). -/
inductive NotLogDerivRad : {n : ℕ} → Tower n → Lvl n → Type where
  | system {n : ℕ} {T : Tower n} {b : Lvl n} (stages : List (RdeStageEv n)) (ev : LinearNoEv) :
      NotLogDerivRad T b
end

def checkNotLogDerivRad {n : ℕ} {T : Tower n} {b : Lvl n} (c : NotLogDerivRad T b) : Bool :=
  sorry

/-- Soundness of the oracle certificate (route I on log towers, route R on exp towers). -/
theorem checkNotLogDerivRad_sound {n : ℕ} {T : Tower n} {b : Lvl n} (c : NotLogDerivRad T b)
    (h : checkNotLogDerivRad c = true) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ¬ IsLogDerivRadical b := sorry

def checkNonElem {n : ℕ} {T : Tower n} {f : Lvl n} (c : NonElemCert T f) : Bool := sorry

/-! ## Soundness -/

/-- **L-1.** A prefix of a regular tower is regular. -/
theorem IsRegularTower.of_snoc {n : ℕ} {T : Tower n} {s : Step n}
    (h : IsRegularTower (T.snoc s)) : IsRegularTower T := fun a ha => by
  obtain ⟨q, hq⟩ := h (Lvl.up a) (by rw [Tower.D_up, ha, map_zero])
  exact ⟨q, Lvl.up_injective (by rw [hq, map_ratCast])⟩

/-- **L-1, the `down` lemma (p.136), model form.** For a regular tower and its top step,
`f ∈ MO C m` has an elementary integral over `MO C (m+1)` iff it has one over `MO C m`. -/
theorem down_iff {m : ℕ} {T : Tower m} {s : Step m} (hreg : IsRegularTower (T.snoc s))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : MO C m) :
    (letI : Differential (MO C (m + 1)) := ⟨MD C (T.snoc s)⟩;
      HasElementaryIntegralAnyConstants (MO C (m + 1)) (RatFunc.C f : RatFunc (MO C m))) ↔
    (letI : Differential (MO C m) := ⟨MD C T⟩; HasElementaryIntegralAnyConstants (MO C m) f) :=
  sorry

/-- **L-3, corrected after review 2 (H-4).** A residue-node check on `Lvl m` data, with `η`
computed from the step and the extended tower regular, proves non-elementarity in the model
`MO C (m+1)` over any algebraically closed `C`. Normality, coprimality and properness transport
by `emb`; a non-constant coefficient stays non-constant because `emb` is injective and
differential; `IsRegularTower (T.snoc s)` gives the model no new constants (P3), which
`checkResidue_sound` needs. The first draft took any `η` and only `IsRegularTower T`, and was
false (review 2, R4: `η = 0`). -/
theorem checkResidue_baseChange {m : ℕ} {T : Tower m} {s : Step m}
    (hreg : IsRegularTower (T.snoc s)) (f : RatFn (Lvl m)) (ev : NonElem.ResidueEv (Lvl m))
    (h : letI : Differential (Lvl m) := ⟨T.D⟩; NonElem.checkResidue (stepEta T s) f ev = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C (m + 1)) := ⟨MD C (T.snoc s)⟩
    ¬ HasElementaryIntegralAnyConstants (MO C (m + 1)) (emb C (m + 1) (Frac.mk f)) := sorry

/-- R4's `η = 0` cannot come from a log step of a regular tower. -/
theorem stepEta_log_ne_zero {m : ℕ} {T : Tower m} {u : Lvl m} {hu : u ≠ 0}
    (hreg : IsRegularTower (T.snoc (.log u hu))) : stepEta T (.log u hu) ≠ 0 := by
  intro h0
  have hc : T.D u / u = 0 := by
    have := congrArg CompPoly.CPolynomial.toPoly h0
    rwa [stepEta, CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_zero,
      Polynomial.C_eq_zero] at this
  exact not_isRegularTower_snoc_log hu (v := 0) (by rw [map_zero, hc]) hreg

theorem checkNonElem_sound_model {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {f : Lvl n}
    (c : NonElemCert T f) (h : checkNonElem c = true) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

/-- The signed-off form: every realization (through `equivModel`, I-4 and the L-2 glue). -/
theorem checkNonElem_sound {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {f : Lvl n}
    (c : NonElemCert T f) (h : checkNonElem c = true) {C L : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-! ## The `unknown` chain, indexed by level (review L-4) -/

/-- (7.37), p.250, at level `j ≤ n` of a realization: `n·g = v′/v + k·w` with `n ≠ 0` and `v`
in the image of level `j` (review H-3). -/
def PLDSolvable {n : ℕ} {T : Tower n} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (ρ : Realization T C L) {j : ℕ} (hj : j ≤ n) (g w : Lvl j) : Prop :=
  ∃ (e k : ℤ) (v : L), e ≠ 0 ∧ v ≠ 0 ∧
    v ∈ IntermediateField.adjoin C (Set.range (ρ.ρ.comp (Lvl.upTo hj))) ∧
    (e : L) * ρ.ρ (Lvl.upTo hj g) = Differential.logDeriv v + (k : L) * ρ.ρ (Lvl.upTo hj w)

/-- A chain from `f ∈ Lvl n` to the PLD instance `(g, w)` at level `j`; every step is an iff
(Hermite link, Rothstein–Trager pass, exp coefficients, `down`, RDE stages, the PLD step). -/
inductive Chain : {n : ℕ} → Tower n → Lvl n → (j : ℕ) → Lvl j → Lvl j → Type where
  | pld {n : ℕ} {T : Tower n} {f g w : Lvl n} (ev : List (RdeStageEv n)) : Chain T f n g w
  | hermite {n : ℕ} {T : Tower n} {f : Lvl n} {j : ℕ} {g w : Lvl j}
      (link : LinkEv n) (f' : Lvl n) (sub : Chain T f' j g w) : Chain T f j g w
  | rtPass {m : ℕ} {T : Tower m} {s : Step m} {f : Lvl (m + 1)} {j : ℕ} {g w : Lvl j}
      (ev : NonElem.ResidueEv (Lvl m)) (sub : Chain (T.snoc s) (restLvl ev) j g w) :
      Chain (T.snoc s) f j g w
  | expCoeff {m : ℕ} {T : Tower m} {b : Lvl m} {f : Lvl (m + 1)} {j : ℕ} {g w : Lvl j}
      (link : LinkEv (m + 1)) (pos neg : Poly (Lvl m)) (i : ℤ) (hi : i ≠ 0)
      (sub : Chain T ((i : Lvl m) * T.D b) j g w) : Chain (T.snoc (.exp b)) f j g w
  | down {m : ℕ} {T : Tower m} {s : Step m} {f : Lvl (m + 1)} {j : ℕ} {g w : Lvl j}
      (link : LinkEv (m + 1)) (a0 : Lvl m) (sub : Chain T a0 j g w) : Chain (T.snoc s) f j g w

def checkChain {n : ℕ} {T : Tower n} {f : Lvl n} {j : ℕ} {g w : Lvl j}
    (c : Chain T f j g w) : Bool := sorry

/-- The level of a chain's instance is at most the tower's. -/
theorem Chain.le {n : ℕ} {T : Tower n} {f : Lvl n} {j : ℕ} {g w : Lvl j} (c : Chain T f j g w) :
    j ≤ n := by
  induction c with
  | pld => exact le_rfl
  | hermite _ _ _ ih => exact ih
  | rtPass _ _ ih => exact ih
  | expCoeff _ _ _ _ _ _ ih => exact ih.trans (Nat.le_succ _)
  | down _ _ _ ih => exact ih.trans (Nat.le_succ _)

/-- The chain's iff, in every realization; `HasElementaryIntegralAnyConstants` is used (review
M-2): over algebraically closed `C` it is equivalent to `HasElementaryIntegral`
(`hasElementaryIntegral_iff_anyConstants`, H7/H8), and it is the form that I-4 and H7 transfer. -/
theorem checkChain_sound {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {f : Lvl n} {j : ℕ}
    {g w : Lvl j} (c : Chain T f j g w) (h : checkChain c = true) {C L : Type u} [Field C]
    [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ PLDSolvable ρ c.le g w := sorry

/-! ## `risch_unknown_sound` (review M-2): tied to `risch` -/

/-- The heuristic's outcome (p.253) and the results, as in the signed-off S17; `risch` and the
heuristic's spec are P11's. -/
inductive PLDOutcome (m : ℕ) where
  | failed
  | noSolution
  | solution (e k : ℤ) (v : Lvl m)

noncomputable def paramLogDerivHeuristic {j : ℕ} (g w : Lvl j) : PLDOutcome j := sorry

inductive UnknownReason {n : ℕ} (T : Tower n) where
  | parametricLogDeriv (j : ℕ) (hj : j ≤ n) (g w : Lvl j)
  | internalError

noncomputable def rischUnknown? {n : ℕ} (T : Tower n) (f : Lvl n) : Option (UnknownReason T) :=
  sorry

/-- **`risch_unknown_sound`** (replaces `risch_unknown_spec`): when `risch` answers `unknown`,
the reason cites an instance, the heuristic failed on it, a checked chain leads from `f` to it,
and `∫ f` is elementary in a realization iff the instance is solvable there. -/
theorem risch_unknown_sound {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (r : UnknownReason T) (h : rischUnknown? T f = some r) :
    ∃ (j : ℕ) (hj : j ≤ n) (g w : Lvl j) (c : Chain T f j g w),
      r = .parametricLogDeriv j hj g w ∧ paramLogDerivHeuristic g w = .failed ∧
      checkChain c = true ∧
      ∀ {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
        [Algebra C L] (ρ : Realization T C L),
        HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔ PLDSolvable ρ hj g w := sorry

end Risch.P75
```

### `ResidueNode.lean`

```lean
import Risch

/-!
P7.5 draft: the residue node of the negative certificate, with an executable checker
(compiled code; the kernel/integer encoding is P12) and its soundness statement.
-/

namespace Risch.NonElem

open Risch CompPoly CPolynomial Poly
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- `D f` on `K(t)` with `Dt = η`, by the quotient rule (unnormalized). -/
def derivR (η : Poly K) (f : RatFn K) : RatFn K :=
  ⟨polyDM η f.num * f.den - f.num * polyDM η f.den, f.den * f.den,
    Poly.mul_ne_zero f.den_ne_zero f.den_ne_zero⟩

/-- `r(z₀) = res_t(d, a − z₀·Dd)` at the generic sizes. -/
def rtValue (η a d : Poly K) (z₀ : K) : K :=
  resultantMN d (a - CPolynomial.C z₀ * polyDM η d) d.natDegree
    (max a.natDegree (polyDM η d).natDegree)

/-- `r = res_t(d, a − z·Dd)` by interpolation through `z = 0, …, deg d` (`deg_z r ≤ deg d`). -/
def rtResultantM (η a d : Poly K) : Poly K :=
  CLagrange.interpolate (Finset.range (d.natDegree + 1)) (fun i : ℕ => (i : K))
    (fun i : ℕ => rtValue η a d (i : K))

/-- **Evidence of a residue node** (Thm 5.6.1(ii)), for `f ∈ K(t)`:
`f = Δg + q + a/d + hn/hd` (P4's Hermite link, checked by cross-multiplication), `d` normal
(Bézout `u·d + v·Dd = 1`), `a, d` coprime (Bézout `s·a + w·d = 1`), `deg a < deg d`, `hd`
special (`D hd = hd·m`), and an index `i` at which the monic part of `r` has a non-constant
coefficient. -/
structure ResidueEv (K : Type*) [Field K] [DecidableEq K] where
  g : RatFn K
  q : Poly K
  a : Poly K
  d : Poly K
  hn : Poly K
  hd : Poly K
  u : Poly K
  v : Poly K
  s : Poly K
  w : Poly K
  m : Poly K
  i : ℕ

/-- `rest = q + hn/hd`, the part after the simple part (a reduced element). -/
def restOf (ev : ResidueEv K) : RatFn K :=
  RatFn.ofPoly ev.q + (if h : ev.hd = 0 then 0 else ⟨ev.hn, ev.hd, h⟩)

/-- The conjuncts shared by the residue node and the **constant-residue node** `logPart`
(review H-2): the link `f = Δg + a/d + rest`, `d` normal, `a, d` coprime, `a/d` proper, and
`rest` reduced. (Conjuncts `d ≠ 0` and `r ≠ 0` are dropped, review: they are implied by the
normality Bézout identity and by the non-constant-coefficient check, `conj3_imp_d_ne_zero`,
`conj8_imp_r_ne_zero`.) -/
def logPartParts (η : Poly K) (f : RatFn K) (ev : ResidueEv K) : List Bool :=
  let D := polyDM η
  let simple : RatFn K := if h : ev.d = 0 then 0 else ⟨ev.a, ev.d, h⟩
  let rhs := derivR η ev.g + simple + restOf ev
  [ decide (ev.hd ≠ 0),                                        -- 0: hd ≠ 0
    decide (f.num * rhs.den = rhs.num * f.den),                -- 1: link
    decide (ev.u * ev.d + ev.v * D ev.d = 1),                  -- 2: d normal
    decide (ev.s * ev.a + ev.w * ev.d = 1),                    -- 3: a, d coprime
    decide (ev.a.natDegree < ev.d.natDegree ∨ ev.a = 0),       -- 4: a/d proper
    decide (D ev.hd = ev.hd * ev.m) ]                          -- 5: rest reduced (hd special)

/-- The constant-residue node's checker (its subtree certifies `rest`). -/
def checkLogPart (η : Poly K) (f : RatFn K) (ev : ResidueEv K) : Bool :=
  (logPartParts η f ev).all id

/-- The residue node's conjuncts: `logPartParts` and a non-constant coefficient. -/
def residueParts (η : Poly K) (f : RatFn K) (ev : ResidueEv K) : List Bool :=
  let r := rtResultantM η ev.a ev.d
  logPartParts η f ev ++
    [decide ((r.coeff ev.i / r.leadingCoeff)′ ≠ 0)]           -- 6: non-constant coefficient

def checkResidue (η : Poly K) (f : RatFn K) (ev : ResidueEv K) : Bool :=
  (residueParts η f ev).all id

/-- **Soundness of the residue node** (draft statement; proof from `residue_criterion` plus the
agreement of `rtResultantM` with `monoRTResultant`, to be written in P8/P12): with no new
constants and algebraically closed constants, a checked node proves that `f` has no
elementary integral over `K(t)`, new constants allowed. -/
theorem checkResidue_sound [CharZero K] (η : Poly K)
    (hnc : ModelNoNewConstants (CompPoly.CPolynomial.toPoly η)) (hC : ConstantsAlgClosed K)
    (f : RatFn K) (ev : ResidueEv K) (h : checkResidue η f ev = true) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt K (CompPoly.CPolynomial.toPoly η))
      (f.toRatFunc : RatFunc K) := sorry

/-- **Soundness of the constant-residue node** (draft statement; the reviewer's argument:
if `f` is elementary, Thm 5.6.1(ii) makes the residues of the simple part `a/d` constant, so
`∫ a/d` is elementary, so `∫ rest` is; contrapositively `¬∫ rest ⇒ ¬∫ f`. The constancy check
is not needed for soundness). -/
theorem checkLogPart_sound [CharZero K] (η : Poly K)
    (hnc : ModelNoNewConstants (CompPoly.CPolynomial.toPoly η)) (hC : ConstantsAlgClosed K)
    (f : RatFn K) (ev : ResidueEv K) (h : checkLogPart η f ev = true)
    (hrest : ¬ HasElementaryIntegralAnyConstants (MonomialExt K (CompPoly.CPolynomial.toPoly η))
      ((restOf ev).toRatFunc : RatFunc K)) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt K (CompPoly.CPolynomial.toPoly η))
      (f.toRatFunc : RatFunc K) := sorry

/-! The two dropped conjuncts are implied (reviewer's `Redundant.lean`), kept as tests. -/

theorem polyDM_zero' (η : Poly K) : polyDM η (0 : Poly K) = 0 := by
  apply CPolynomial.toPoly_injective
  rw [polyDM, toPoly_add, toPoly_mul, derivative_toPoly]
  simp only [CPolynomial.toPoly_zero, Polynomial.derivative_zero, MulZeroClass.zero_mul, add_zero]
  ext i
  rw [← coeff_toPoly, coeff_ofArray]
  have hv : ((0 : Poly K).val) = #[] := rfl
  simp [hv]

/-- The normality Bézout identity forces `d ≠ 0` (old conjunct 0). -/
theorem conj3_imp_d_ne_zero (η : Poly K) (ev : ResidueEv K)
    (h3 : ev.u * ev.d + ev.v * polyDM η ev.d = 1) : ev.d ≠ 0 := by
  rintro h0
  rw [h0, polyDM_zero', MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero] at h3
  exact zero_ne_one h3

omit [DecidableEq K] in
/-- A non-constant coefficient of `r/lc r` forces `r ≠ 0` (old conjunct 7). -/
theorem conj8_imp_r_ne_zero (r : Poly K) (i : ℕ) (h8 : (r.coeff i / r.leadingCoeff)′ ≠ 0) :
    r ≠ 0 := by
  rintro rfl
  apply h8
  rw [CPolynomial.coeff_zero, zero_div, map_zero]

end Risch.NonElem

/-! ## Base change (review L-3): tower data to the model (P8's agreement list) -/

namespace Risch.NonElem
open Risch
open scoped Differential

/- `checkResidue_baseChange` moved to `Tree.lean` (review 2, H-4): it needs `η = stepEta T s`
and `IsRegularTower (T.snoc s)`, which are defined there. The first statement here took any `η`
and was false (forgery R4 below). -/

end Risch.NonElem

/-! ## Forgeries against the draft checker, over `ℚ(x)(t)` -/

namespace Risch.NonElemForgeries

open Risch Risch.NonElem CompPoly CPolynomial
open scoped Differential

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body

def x : k := Frac.X
def P (l : List k) : Poly k := CPolynomial.ofArray l.toArray
def mk (a b : Poly k) : RatFn k := if h : b = 0 then 0 else ⟨a, b, h⟩
/-- `Dt = 1/x` (`t = log x`), `Dt = t` (`t = exp x`). -/
def logη : Poly k := P [1 / x]
def expη : Poly k := P [0, 1]

def ev (g : RatFn k) (q a d hn hd u v s w m : Poly k) (i : ℕ) : ResidueEv k :=
  ⟨g, q, a, d, hn, hd, u, v, s, w, m, i⟩

/-- Genuine: `∫ 1/log x` (`f = 1/t`; `u·t + v·(1/x) = 1` with `u = 0, v = x`). -/
def li : ResidueEv k := ev 0 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [1]) 0 0 0
#guard withDx (checkResidue logη (mk (P [1]) (P [0, 1])) li)
#guard withDx (residueParts logη (mk (P [1]) (P [0, 1])) li) == List.replicate 7 true
-- Genuine, non-canonical encoding: `2/(2t)`
#guard withDx (checkResidue logη (mk (P [2]) (P [0, 2]))
  (ev 0 0 (P [2]) (P [0, 2]) 0 (P [1]) 0 (P [x / 2]) (P [1 / 2]) 0 0 0))

/-! Forgeries (each must be rejected; the comment names the conjunct expected to fire). -/
-- F1. Integrable `(1/x)/t = (log log x)′`, honest link: `r` has constant monic part (8)
#guard withDx ((List.range 3).all fun i => !checkResidue logη (mk (P [1 / x]) (P [0, 1]))
  (ev 0 0 (P [1 / x]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [x]) 0 0 i))
-- F2. Integrable `(1/x)/t` with the evidence of `1/t` (link lie) (2)
#guard withDx (!checkResidue logη (mk (P [1 / x]) (P [0, 1])) li)
-- F3. Compensating `h = (1/x − 1)/t`, claimed reduced: link holds, `t` is not special (6)
def f3 : ResidueEv k :=
  ev 0 0 (P [1]) (P [0, 1]) (P [1 / x - 1]) (P [0, 1]) 0 (P [x]) (P [1]) 0 (P [1 / x]) 0
#guard withDx ((residueParts logη (mk (P [1 / x]) (P [0, 1])) f3)[1]! &&
  !checkResidue logη (mk (P [1 / x]) (P [0, 1])) f3)
-- F4. Compensating polynomial part: `q` cannot absorb a pole (2)
#guard withDx (!checkResidue logη (mk (P [1 / x]) (P [0, 1]))
  (ev 0 (P [1 / x - 1]) (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [1]) 0 0 0))
-- F5. Non-normal `d = t²` (`∫ 1/log² x`) with zero Bézout data (3)
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 0, 1]))
  (ev 0 0 (P [1]) (P [0, 0, 1]) 0 (P [1]) 0 0 (P [1]) 0 0 0))
-- F6. Not coprime: `a = d = t` (`r = 0` would make the criterion vacuous) (4, 5)
#guard withDx (!checkResidue logη (mk (P [0, 1]) (P [0, 1]))
  (ev 0 0 (P [0, 1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) 0 0 0 0))
-- F7. Coefficient index out of range: `i = 5` reads a zero coefficient (8)
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 1]))
  (ev 0 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [1]) 0 0 5))
-- F8. Exponential monomial: `1/t` is reduced, `t` special, so no normal `d` exists (3)
#guard withDx (!checkResidue expη (mk (P [1]) (P [0, 1]))
  (ev 0 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [1]) (P [1]) 0 0 0))
-- F9. Exponential, `1/t` moved into `h` (reduced): `d = 1`, `r` constant (8)
#guard withDx (!checkResidue expη (mk (P [1]) (P [0, 1]))
  (ev 0 0 0 (P [1]) (P [1]) (P [0, 1]) (P [1]) 0 0 (P [1]) (P [1]) 0))
-- F10. Improper `a/d`: `a = t + 1`, `d = t` (5)
#guard withDx (!checkResidue logη (mk (P [1, 1]) (P [0, 1]))
  (ev 0 0 (P [1, 1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [1]) (P [-1]) 0 0))
-- F11. Zero denominators: `d = 0`, `hd = 0` (0, 1)
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 1]))
  (ev 0 0 (P [1]) 0 0 (P [1]) 0 (P [x]) (P [1]) 0 0 0))
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 1]))
  (ev 0 0 (P [1]) (P [0, 1]) 0 0 0 (P [x]) (P [1]) 0 0 0))
-- F12. A wrong `g` (non-zero derivative added to the link) (2)
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 1]))
  (ev (mk (P [0, 1]) (P [1])) 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [1]) 0 0 0))

-- F13. Genuine `1/t` with wrong normality Bézout data `(0, 1)`: only (3)
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 1]))
  (ev 0 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [1]) (P [1]) 0 0 0))
-- F14. Genuine `1/t` with wrong coprimality Bézout data `(0, 0)`: only (4)
#guard withDx (!checkResidue logη (mk (P [1]) (P [0, 1]))
  (ev 0 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) 0 0 0 0))

/-! ## Review re-run: A1–A8 (each `f` IS elementary; all must be rejected) -/
def rejAll (η : Poly k) (f : RatFn k) (mkEv : ℕ → ResidueEv k) (n : ℕ) : Bool :=
  withDx ((List.range n).all fun i => !checkResidue η f (mkEv i))
def a1 (i : ℕ) := ev 0 0 (P [1]) (P [-1, 1]) 0 (P [1]) (P [-1]) (P [1]) (P [1]) 0 0 i
#guard rejAll expη (mk (P [1]) (P [-1, 1])) a1 4
def a2 (i : ℕ) := ev 0 0 (P [1 / x]) (P [1, 1]) 0 (P [1]) 0 (P [x]) (P [x]) 0 0 i
#guard rejAll logη (mk (P [1 / x]) (P [1, 1])) a2 4
def a3 (i : ℕ) := ev 0 0 (P [2 / x]) (P [-2, 0, 1]) 0 (P [1]) (P [-1 / 2]) (P [0, x / 4]) (P [x / 2]) 0 0 i
#guard rejAll logη (mk (P [2 / x]) (P [-2, 0, 1])) a3 4
def a8 (i : ℕ) := ev 0 (P [2]) (P [-2]) (P [1, 0, 1]) 0 (P [1]) (P [1]) (P [-1 / 2]) (P [-1 / 2]) 0 0 i
#guard rejAll expη (mk (P [0, 0, 2]) (P [1, 0, 1])) a8 4
def a5 (i : ℕ) := ev 0 0 (P [1]) (P [0, 1]) (P [-1, 1 / x]) (P [0, 1]) 0 (P [x]) (P [1]) 0 0 i
#guard rejAll logη (mk (P [1 / x]) (P [1])) a5 4
def a6 (i : ℕ) := ev 0 0 0 (P [1]) (P [1]) (P [-1, 1]) (P [1]) 0 0 (P [1]) (P [1]) i
#guard rejAll expη (mk (P [1]) (P [-1, 1])) a6 4
def a7 (i : ℕ) := ev (mk (P [x - 1]) (P [0, 1])) 0 (P [1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) (P [1]) 0 0 i
#guard rejAll logη (mk (P [1 / x]) (P [0, 1])) a7 4

/-! ## The constant-residue node `logPart` (review H-2) and its forgeries

Honest: the reviewer's `f = (1/x)/t + t/(x+1)` (log x): the simple part `(1/x)/t` has constant
residues, `rest = t/(x+1)` (a polynomial in `t`) goes to the subtree. -/
def hEx : RatFn k := mk (P [x + 1, 0, x]) (P [0, x * (x + 1)])
def lpHonest : ResidueEv k := ev 0 (P [0, 1 / (x + 1)]) (P [1 / x]) (P [0, 1]) 0 (P [1]) 0 (P [x])
  (P [x]) 0 0 0
#guard withDx (checkLogPart logη hEx lpHonest)
-- the residue node rejects the same evidence (constant residues): routing, not soundness
#guard withDx (!checkResidue logη hEx lpHonest)

/-! Forgeries: an elementary `f` with a non-elementary `rest` handed to the subtree. -/
-- LP1. `f = 0`, simple part `1/t` (li), `rest = −1/t` claimed reduced: `t` not special (5)
#guard withDx (!checkLogPart logη (mk 0 (P [1]))
  (ev 0 0 (P [1]) (P [0, 1]) (P [-1]) (P [0, 1]) 0 (P [x]) (P [1]) 0 0 0))
-- LP2. exp, `f = 0`, simple part `1/t²` (`d = t²` not normal), `rest = −1/t²` (special) (2)
#guard withDx (!checkLogPart expη (mk 0 (P [1]))
  (ev 0 0 (P [1]) (P [0, 0, 1]) (P [-1]) (P [0, 0, 1]) 0 0 (P [1]) 0 (P [2]) 0))
-- LP3. log, `f = 0`, `a/d = t/t` (not coprime, improper), `rest = −1` (3, 4)
#guard withDx (!checkLogPart logη (mk 0 (P [1]))
  (ev 0 (P [-1]) (P [0, 1]) (P [0, 1]) 0 (P [1]) 0 (P [x]) 0 0 0 0))
-- LP4. log, link lie: `f = (1/x)/t` with `rest = t/(x+1)` (non-elementary) (1)
#guard withDx (!checkLogPart logη (mk (P [1 / x]) (P [0, 1])) lpHonest)
-- LP5. log, the elementary `f = (1/x)(1/t − 1/(t−1))` with the normal pole at `t − 1` hidden
-- in `rest` as "reduced" (5)
#guard withDx (!checkLogPart logη (mk (P [-1 / x]) (P [0, -1, 1]))
  (ev 0 0 (P [1 / x]) (P [0, 1]) (P [-1 / x]) (P [-1, 1]) 0 (P [x]) (P [x]) 0 0 0))
-- LP6. `hd = 0` (0)
#guard withDx (!checkLogPart logη (mk (P [1 / x]) (P [0, 1]))
  (ev 0 0 (P [1 / x]) (P [0, 1]) 0 0 0 (P [x]) (P [x]) 0 0 0))


/-! ## Review 2, R4 (permanent): the checker alone does not know `η`

With `η = 0` (`Dt = 0`, so `t` is a new constant), `f = x/(t − x)` passes every conjunct, yet
`f = D(−x − t·log(x − t))` is elementary over `K(t)`. Soundness therefore needs `η` computed
from a step of a regular tower (`checkResidue_baseChange` in `Tree.lean`; `η = 0` is excluded
there by `stepEta_log_ne_zero` and the `log 2` test in `TreeChecks.lean`). -/
def zeroη : Poly k := 0
-- `d = t − x`, `Dd = −1`: Bézout `(0, −1)`; `a = x`: coprimality `(1/x, 0)`; `r = z + x`
def r4 : ResidueEv k := ev 0 0 (P [x]) (P [-x, 1]) 0 (P [1]) 0 (P [-1]) (P [1 / x]) 0 0 0
#guard withDx (checkResidue zeroη (mk (P [x]) (P [-x, 1])) r4)
-- control: with the log step's `η = 1/x` the same data fails normality (conjunct 2) only
#guard withDx (residueParts logη (mk (P [x]) (P [-x, 1])) r4) ==
  [true, true, false, true, true, true, true]

end Risch.NonElemForgeries
```

### `Invariance.lean`

```lean
import Risch

/-! P7.5 draft: the I-4 invariance lemma. -/

namespace Risch

open scoped Differential

universe u

/-- A ring isomorphism compatible with the derivations carries constants to constants. -/
theorem constantsAlgClosed_of_equiv {F F' : Type u} [Field F] [Differential F] [Field F']
    [Differential F'] (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′) (hC : ConstantsAlgClosed F) :
    ConstantsAlgClosed F' := by
  have : IsAlgClosed (Constants F) := hC
  have hmem : ∀ c : Constants F, e c ∈ Constants F' := fun c => by
    rw [mem_constants_iff, ← he, show (c : F)′ = 0 from c.2, map_zero]
  let φ : Constants F ≃+* Constants F' :=
    { toFun := fun c => ⟨e c, hmem c⟩
      invFun := fun c => ⟨e.symm c, by
        rw [mem_constants_iff]
        apply e.injective
        rw [he, RingEquiv.apply_symm_apply, map_zero]; exact c.2⟩
      left_inv := fun c => Subtype.ext (e.symm_apply_apply c)
      right_inv := fun c => Subtype.ext (e.apply_symm_apply c)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  exact IsAlgClosed.of_ringEquiv _ _ φ

/-- A Liouville form is carried along a ring isomorphism compatible with the derivations. -/
theorem liouvilleForm_map {F F' : Type*} [Field F] [Differential F] [Field F'] [Differential F']
    (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′) {f : F}
    (h : ∃ (ι : Type) (_ : Fintype ι) (c : ι → F) (_ : ∀ i, (c i)′ = 0) (u : ι → F) (v : F),
      f = ∑ i, c i * Differential.logDeriv (u i) + v′) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → F') (_ : ∀ i, (c i)′ = 0) (u : ι → F') (v : F'),
      e f = ∑ i, c i * Differential.logDeriv (u i) + v′ := by
  obtain ⟨ι, _, c, hc, u, v, rfl⟩ := h
  refine ⟨ι, inferInstance, fun i => e (c i), fun i => by rw [← he, hc i, map_zero],
    fun i => e (u i), e v, ?_⟩
  simp only [map_add, map_sum, map_mul, Differential.logDeriv, map_div₀, he]

/-- **I-4** (review P2–P3; ADR 0005 P7.5/P8): `HasElementaryIntegralAnyConstants` is invariant
under a ring isomorphism compatible with the derivations, when the constants are algebraically
closed (the case of the model `MO C n` and of every realization over an algebraically closed
`C`). Through Phase 2's H7/H8: both sides are equivalent to a Liouville form. -/
theorem hasElementaryIntegralAnyConstants_congr {F F' : Type u} [Field F] [CharZero F]
    [Differential F] [Field F'] [Differential F'] (e : F ≃+* F') (he : ∀ x, e (x′) = (e x)′)
    (hC : ConstantsAlgClosed F) (f : F) :
    HasElementaryIntegralAnyConstants F f ↔ HasElementaryIntegralAnyConstants F' (e f) := by
  have : CharZero F' := ⟨fun a b h => Nat.cast_injective (R := F) (by
    simpa only [map_natCast] using congrArg e.symm h)⟩
  have hC' := constantsAlgClosed_of_equiv e he hC
  have he' : ∀ x, e.symm (x′) = (e.symm x)′ := fun x => by
    apply e.injective; rw [he, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  constructor
  · intro h
    exact (hasElementaryIntegral_of_liouville
      (liouvilleForm_map e he (liouville_anyConstants hC h))).anyConstants
  · intro h
    have := (hasElementaryIntegral_of_liouville
      (liouvilleForm_map e.symm he' (liouville_anyConstants hC' h))).anyConstants
    rwa [RingEquiv.symm_apply_apply] at this

/-- **L-2 (glue).** On a regular tower over an algebraically closed `C`, the model's constants
(`MD C T`) are algebraically closed: they are `algC C n (C)` (`MO_constants`, `MD_algC`). -/
theorem constantsAlgClosed_MO {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ConstantsAlgClosed (MO C n) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have hmem : ∀ c : C, algebraMap C (MO C n) c ∈ Constants (MO C n) := fun c => by
    rw [mem_constants_iff]; exact MD_algC C T c
  let φ : C →+* Constants (MO C n) :=
    (algebraMap C (MO C n)).codRestrict (Constants (MO C n)) hmem
  have hbij : Function.Bijective φ := by
    refine ⟨fun a b h => (algebraMap C (MO C n)).injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨c, hc⟩ := MO_constants C T hreg y.1 y.2
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv C (Constants (MO C n)) (RingEquiv.ofBijective φ hbij)

/-- **Negative transfer** (the reviewer's `transfer_negative`, now with the glue lemma and no
extra hypothesis): a model-form non-elementarity holds in every realization. -/
theorem transfer_negative {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) {C L : Type u}
    [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : Realization T C L) (f : Lvl n)
    (hmodel : letI : Differential (MO C n) := ⟨MD C T⟩;
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  let _ : Differential (MO C n) := ⟨MD C T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  intro hL
  apply hmodel
  have key := hasElementaryIntegralAnyConstants_congr (ρ.equivModel hreg).toRingEquiv
    (fun y => ρ.equivModel_MD hreg y) (constantsAlgClosed_MO hreg C) (emb C n f)
  rw [key]
  change HasElementaryIntegralAnyConstants L (ρ.equivModel hreg (emb C n f))
  rwa [ρ.equivModel_emb hreg]

end Risch
```

### `TreeChecks.lean` (the tests appended to `TreeFull.lean`)

```lean
/-! ## Review re-run: tree-level checks -/

namespace Risch.P75Checks
open Risch Risch.P75 CompPoly
open scoped Differential

def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))
def expX : Tower 1 := .snoc .base (.exp (Lvl.x 0))

/-- Composition (reviewer): a `down` node cannot take a subtree for a different lower tower. -/
example (sub : NonElemCert expX (0 : Lvl 1)) : True := by
  fail_if_success
    have := @NonElemCert.down 1 logX (.log (Lvl.t 0) (Lvl.t_ne_zero 0)) 0 ⟨0⟩ 0 sub
  trivial

/-- Level 0 has no certificate (reviewer). -/
example (c : NonElemCert Tower.base (0 : Lvl 0)) : False := by
  cases c

/-! T1 (H-1): the forged limited-integration target `w = 0` no longer typechecks. -/
def forgedLim : LimIntNo Tower.base (1 / Lvl.x 0) 0 := .system [] (.plain 0) ⟨[]⟩

example (f : Lvl 1) (p : Poly (Lvl 0)) (hdeg : 0 < p.natDegree) : True := by
  fail_if_success
    have := @NonElemCert.primPoly 0 Tower.base (Lvl.x 0) (Lvl.x_ne_zero 0) f ⟨0⟩ p hdeg forgedLim
  trivial

/-- Control: the honest sub-instance `(lc p, x′/x)` typechecks. -/
example (f : Lvl 1) (p : Poly (Lvl 0)) (hdeg : 0 < p.natDegree)
    (sub : LimIntNo Tower.base p.leadingCoeff (Tower.base.D (Lvl.x 0) / Lvl.x 0)) :
    NonElemCert logX f :=
  @NonElemCert.primPoly 0 Tower.base (Lvl.x 0) (Lvl.x_ne_zero 0) f ⟨0⟩ p hdeg sub

/-- T1's facts (reviewer): `log x / x` is elementary; the forged claim is true; the honest one
is solvable. -/
theorem T1_elementary : logX.D (Lvl.t 0 ^ 2) = 2 * (Lvl.t 0 * Lvl.up (1 / Lvl.x 0)) := by
  rw [Derivation.leibniz_pow, logX, Tower.D_log_t, Tower.D_base_x]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
theorem T1_forgedSub (y : Lvl 0) (c : ℚ) : 1 / Lvl.x 0 ≠ Tower.base.D y + (c : Lvl 0) * 0 := by
  rw [mul_zero, add_zero]; exact (Tower.base_D_ne_inv_x y).symm

/-! T2 (H-1): the forged RDE `Dv + 0·v = 1/x` no longer typechecks for the exp step. -/
def forgedRde : RdeNo Tower.base 0 (1 / Lvl.x 0) := .system [] (.plain 0) ⟨[]⟩

example (f : Lvl 1) (pos neg : Poly (Lvl 0)) : True := by
  fail_if_success
    have := @NonElemCert.expPoly 0 Tower.base (Lvl.x 0) f ⟨0⟩ pos neg 1 one_ne_zero forgedRde
  trivial

theorem T2_elementary : expX.D (Lvl.t 0) = Lvl.t 0 := by
  rw [expX, Tower.D_exp_t, Tower.D_base_x, map_one, one_mul]

/-! M-1: the cancellation premise. `Dq + 0·q = t/x` is solvable (`q = t²/2`, `T1_elementary`)
but `RischDE(0, 1/x)` is not (`T1_forgedSub` with `c = 0`); `b = 0` is a logarithmic derivative
(`0 = 1′/1`), so no checked `NotLogDerivRad` certificate for `0` exists. -/
theorem zero_isLogDerivRadical :
    letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
    IsLogDerivRadical (0 : Lvl 0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [Differential.logDeriv]⟩

example (c : NotLogDerivRad Tower.base (0 : Lvl 0)) (h : checkNotLogDerivRad c = true) : False :=
  checkNotLogDerivRad_sound c h zero_isLogDerivRadical

/-! H-3: the naive "`v` anywhere in `L`" is false. With `g = 1`, `w = 0`: in the model of
`ℚ(x)(eˣ)` over `C`, `v = eˣ` gives `1 = v′/v`; in the image of level 0 (`C(x)`), `1` is not the
logarithmic derivative of any radical. -/
example (C : Type) [Field C] [CharZero C] :
    letI : Differential (MO C 1) := ⟨MD C expX⟩
    Differential.logDeriv (show MO C 1 from (RatFunc.X : RatFunc (MO C 0))) = 1 := by
  let _ : Differential (MO C 1) := ⟨MD C expX⟩
  have hX : (show MO C 1 from (RatFunc.X : RatFunc (MO C 0))) ≠ 0 := RatFunc.X_ne_zero
  have hD : MD C Tower.base (emb C 0 (Lvl.x 0)) = 1 := by
    rw [← emb_D, Tower.D_base_x, map_one]
  have hM : MD C expX (show MO C 1 from (RatFunc.X : RatFunc (MO C 0))) =
      (show MO C 1 from (RatFunc.X : RatFunc (MO C 0))) := by
    have := MD_exp_t C Tower.base (Lvl.x 0)
    rw [hD, map_one] at this
    exact this.trans (one_mul _)
  change MD C expX _ / _ = 1
  rw [hM]
  exact div_self hX

example (C : Type) [Field C] [CharZero C] [Differential C] [Fact (∀ c : C, c′ = 0)] :
    ¬ IsLogDerivRadical (1 : RatFunc C) := by
  have := not_isLogDerivRadical_algebraMap_polynomial (K := C) (r := 1) one_ne_zero
  simpa using this


/-! ## Review 2, H-4: R4's `η = 0` is excluded by the corrected hypotheses -/

/-- `η = 0` arises from `log 2` (`2′/2 = 0`), and that step is irregular (`t − 0` is a new
constant), so the corrected `checkResidue_baseChange` does not apply to R4. -/
example : ¬ IsRegularTower (Tower.base.snoc (.log (2 : Lvl 0) two_ne_zero)) :=
  not_isRegularTower_snoc_log two_ne_zero (v := 0) (by
    rw [map_zero, show (2 : Lvl 0) = ((2 : ℕ) : Lvl 0) by norm_num, Derivation.map_natCast,
      zero_div])

example : stepEta Tower.base (.log (2 : Lvl 0) two_ne_zero) = 0 := by
  rw [stepEta, show (2 : Lvl 0) = ((2 : ℕ) : Lvl 0) by norm_num, Derivation.map_natCast,
    zero_div, CompPoly.CPolynomial.C_zero]

/-- The positive side: `log x` is a regular step, so its `η = 1/x` is admissible (and nonzero). -/
example : stepEta Tower.base (.log (Lvl.x 0) (Lvl.x_ne_zero 0)) ≠ 0 :=
  stepEta_log_ne_zero (IsRegularTower.base.snoc_log (Lvl.x_ne_zero 0) fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v)

end Risch.P75Checks
```

## Appendix F: the P8 drafts, revised after reviews 1–2 (`~/scratch/p8/`)

Elaborated 2026-11-02 against `main`, with 0 errors. `Draft.lean` has 16 `sorry` warnings, all in
statements. `Exec.lean` has 39 `#guard`s, all passing. v1 and v2 are in `~/scratch/p8/v1/` and
`~/scratch/p8/v2/`.

### `Draft.lean`

```lean
import Risch

/-!
# P8 draft v2 (for sign-off): RDE shared stages in witness-passing form

ADR 0005, P8; rule 9c; revised after `notes/reviews/2026-11-02-p8.md`.

`Dy + f·y = g` over the model `k(t)` (`t′ = η(t)`), `k` of **characteristic 0** (review H-1).
The sources are in Bronstein Ch. 6 (printed pages):
* weak normalization: Thm 6.1.1, p.182; WeakNormalizer, p.183;
* normal denominator: Thm 6.1.2, p.184; Cor. 6.1.1, p.185; RdeNormalDenominator, p.185;
* the special part, primitive case (trivial; the exponential case is P11): §6.2;
* the base-case degree bound: Lemma 6.3.1, p.193; RdeBoundDegreeBase, p.199;
* SPDE: Thm 6.4.1, p.202; SPDE, p.203;
* no cancellation: Lemma 6.5.1, p.206; PolyRischDENoCancel1–2, pp.208–209.

Every stage reads witnesses and checks them, and its lemma holds for **any** witness that passes.
The next problem is computed from the current one and the witnesses. `Exec.lean` has the
executable twins of the checks and runs the honest-input controls and forgeries.
-/

namespace Risch.P8

open Polynomial
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-! ## S25: the problems -/

/-- **S25.** `Dy + f·y = g` has a solution in `k(t)` ((6.1), p.181). -/
def RdeSolvable (η : k[X]) (f g : RatFunc k) : Prop :=
  ∃ y : RatFunc k, (Δ η) y + f * y = g

/-- **S25.** `q ∈ k⟨t⟩`: the denominator of `q` is special (no normal pole; p.184). -/
def HasSpecialDenom (η : k[X]) (q : RatFunc k) : Prop := IsSpecialPoly η q.denom

/-- **S25 (review M-2).** `a·Dq + b·q = c` has a solution `q ∈ k⟨t⟩` ((6.2), p.185). -/
def RdeSolvableSpecial (η a : k[X]) (b c : RatFunc k) : Prop :=
  ∃ q : RatFunc k, HasSpecialDenom η q ∧ φ a * (Δ η) q + b * q = c

/-- **S25.** `a·Dq + b·q = c` has a solution `q ∈ k[t]` with `deg q ≤ n` (only `q = 0` for `n < 0`;
(6.12)). -/
def PolyRdeSolvable (η a b c : k[X]) (n : ℤ) : Prop :=
  ∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ a * (𝒟 η) q + b * q = c

/-! ## S26: witnesses, each with its check (multiply, compare, divide; no gcds) -/

/-- **S26.** `g` is a gcd of `a, b`: `g ∣ a`, `g ∣ b` by quotients, plus a Bézout identity. -/
structure GcdEv (k : Type*) [Field k] where
  g : k[X]
  qa : k[X]
  qb : k[X]
  s : k[X]
  t : k[X]

def GcdEv.Check (a b : k[X]) (e : GcdEv k) : Prop :=
  a = e.g * e.qa ∧ b = e.g * e.qb ∧ e.s * a + e.t * b = e.g

/-- **S26 (review H-3).** A splitting factorization `d = d_s·d_n` (Def. 3.5.1, **p.99**): `d_s`
special by a quotient, and every squarefree factor of `d_n` normal. That is witnessed by a
squarefree part `s` (`s ∣ d_n`, `d_n ∣ s^N`) with `s` normal by Bézout. `d_n` may have
multiplicities. -/
structure SplitEv (k : Type*) [Field k] where
  ds : k[X]
  dn : k[X]
  s : k[X]
  qs : k[X]
  N : ℕ
  qn : k[X]
  u : k[X]
  v : k[X]
  w : k[X]

def SplitEv.Check (η d : k[X]) (e : SplitEv k) : Prop :=
  d = e.ds * e.dn ∧ e.dn = e.s * e.qs ∧ e.s ^ e.N = e.dn * e.qn ∧
    e.u * e.s + e.v * (𝒟 η) e.s = 1 ∧ (𝒟 η) e.ds = e.ds * e.w

/-- What a passing `SplitEv` gives: every irreducible factor of `d_n` is normal, and `d_s` is
special. -/
theorem SplitEv.sound {η d : k[X]} {e : SplitEv k} (h : e.Check η d) :
    (∀ p : k[X], Irreducible p → p ∣ e.dn → IsNormalPoly η p) ∧ IsSpecialPoly η e.ds := sorry

/-- **S26 (review L-2).** The decidable form of "no positive integer root" over `ℚ`: `r₀ ≠ 0`, and
`r₀(n) ≠ 0` for `1 ≤ n ≤ B`, where `B = 1 + ⌈Σ_{i<d} |c_i / c_d|⌉` is Cauchy's bound. -/
noncomputable def cauchyBound (r : ℚ[X]) : ℕ :=
  ⌈(∑ i ∈ Finset.range r.natDegree, |r.coeff i / r.leadingCoeff|)⌉₊ + 1

def NoPosIntRootQ (r : ℚ[X]) : Prop :=
  r ≠ 0 ∧ ∀ n ∈ Finset.Icc 1 (cauchyBound r), r.eval (n : ℚ) ≠ 0

/-- The decidable form is equivalent to the infinite statement. -/
theorem noPosIntRootQ_iff (r : ℚ[X]) :
    NoPosIntRootQ r ↔ r ≠ 0 ∧ ∀ n : ℕ, 0 < n → r.eval (n : ℚ) ≠ 0 := sorry

/-- **S26.** "No root of `r ∈ k[z]` is a positive integer", via the constants (route (a)): a
positive integer is a constant, so a root of `r` is also a root of `κ_D r`. The witness is
`r₀ ∈ ℚ[z]` with `r₀ = A·r + B·κ_D r` and `NoPosIntRootQ r₀`. Complete for **squarefree** `r`
over `Lvl m` (constants `ℚ`), review M-1. The stage below makes `r` squarefree first. -/
structure NoPosIntRootEv (k : Type*) [Field k] where
  r₀ : ℚ[X]
  A : k[X]
  B : k[X]

def NoPosIntRootEv.Check (r : k[X]) (e : NoPosIntRootEv k) : Prop :=
  e.r₀.map (algebraMap ℚ k) = e.A * r + e.B * Differential.mapCoeffs r ∧ NoPosIntRootQ e.r₀

/-- Sound for any witness (the review's proof, adapted to the decidable form). -/
theorem NoPosIntRootEv.sound {r : k[X]} (e : NoPosIntRootEv k) (h : e.Check r) (n : ℕ)
    (hn : 0 < n) : r.eval (n : k) ≠ 0 := by
  intro h0
  obtain ⟨hid, hq⟩ := h
  have hroots := ((noPosIntRootQ_iff _).mp hq).2
  have hD : (Differential.mapCoeffs r).eval (n : k) = 0 := by
    have := Differential.deriv_aeval_eq (A := k) (R := k) (n : k) r
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_eq_eval_map, Polynomial.map_id, h0,
      map_zero, Derivation.map_natCast, mul_zero, add_zero] at this
    exact this.symm
  have h1 : (e.r₀.map (algebraMap ℚ k)).eval (n : k) = 0 := by
    rw [hid, eval_add, eval_mul, eval_mul, h0, hD, mul_zero, mul_zero, add_zero]
  rw [eval_map, eval₂_at_natCast] at h1
  exact hroots n hn ((algebraMap ℚ k).injective (by rw [h1, map_zero]))

/-! ## S27: weak normality -/

/-- **S27.** `f` is weakly normalized (Def. 6.1.1, p.181): at every normal irreducible `p` where `f`
has a simple pole, the residue `a/(d′·Dp) mod p` (`f = a/(p·d′)`) is not a positive integer, i.e.
`p ∤ a − n·Dp·d′` for every `n ∈ ℤ_{>0}`. Off simple poles the residue is `0`. -/
def IsWeaklyNormalized (η : k[X]) (f : RatFunc k) : Prop :=
  ∀ p : k[X], Irreducible p → IsNormalPoly η p → ¬ (p ^ 2 ∣ f.denom) → p ∣ f.denom →
    ∀ n : ℕ, 0 < n → ¬ (p ∣ f.num - C (n : k) * (𝒟 η) p * (f.denom / p))

/-! ## The stage form (review M-3) -/

/-- A stage's outcome: a computed next problem, "no solution", or a witness that failed its
checks (a producer bug, `internalError`). -/
inductive Outcome (P : Type*) where
  | next (p : P)
  | no
  | reject

/-- The lemma form of an **exact** stage, for every witness:
- `next` preserves solvability (`⇔`);
- `no` refutes it;
- `reject` claims nothing.

Used where the next problem is equivalent to the current one (weak normalization; the normal
denominator, with `k⟨t⟩`). -/
def Outcome.Sound {P P' : Type*} (S : P → Prop) (S' : P' → Prop) (p : P) : Outcome P' → Prop
  | .next p' => (S p ↔ S' p')
  | .no => ¬ S p
  | .reject => True

/-- **The lemma form of a bounded stage** (review 2, H-2), for every witness. Here `S` is the
bounded problem (`deg ≤ n`), `S'` the computed next problem with its own bound, and `Sinf` the
unbounded problem. Then:
- `next` gives **`S p → S' p′`**, which is all a "no" downstream needs;
- and **`S' p′ → Sinf p`**, the recovery: a solution of the next problem yields a solution of the
  original, possibly above the bound `n`;
- `no` refutes `S p`;
- `reject` claims nothing.

`⇔` would be false: review 2's S2 has `S' p′` true and `S p` false. -/
def Outcome.SoundBounded {P P' : Type*} (S Sinf : P → Prop) (S' : P' → Prop) (p : P) :
    Outcome P' → Prop
  | .next p' => (S p → S' p') ∧ (S' p' → Sinf p)
  | .no => ¬ S p
  | .reject => True

/-! ## Stage 1: weak normalization -/

/-- **Thm 6.1.1 (p.182)**, for **any** `q ≠ 0`: `Dy + f·y = g ⇔ Dz + (f − Dq/q)·z = q·g`. -/
theorem weakNorm_iff (η : k[X]) (f g : RatFunc k) (q : k[X]) (hq : q ≠ 0) :
    RdeSolvable η f g ↔ RdeSolvable η (f - (Δ η) (φ q) / φ q) (φ q * g) := sorry

/-- **Review H-2: the weak-normality check.** All its data is computed from `f` and witnesses:
* the splitting `den f = d_s·d_n` (`sp`);
* `g₁ = gcd(d_n, D d_n)` and `d* = d_n/g₁` (`g1.qa`);
* `g₂ = gcd(d*, g₁)` and `d₁ = d*/g₂` (`g2.qa`): the product of the simple normal factors,
  complete by construction (WeakNormalizer, p.183);
* `den f = d₁·c` and `num f = a·c + b·d₁` (so `f = a/d₁ + b/c`);
* `r = res_t(a − z·D d₁, d₁)`, **computed**;
* its squarefree part `r/gcd(r, r′)` (`rs`, review M-1);
* `NoPosIntRootEv` on that part.

At this level `f.num, f.denom` are reduced by construction. The executable twin reads a `RatFn`
as given, so it also checks a Bézout witness that `num, den` are coprime (`Exec.lean`, conjunct 7;
the agreement lemma uses it). -/
structure WeakNormEv (k : Type*) [Field k] where
  sp : SplitEv k
  g1 : GcdEv k
  g2 : GcdEv k
  c : k[X]
  a : k[X]
  b : k[X]
  rs : GcdEv k
  np : NoPosIntRootEv k

/-- `r(z) = res_t(d₁, a − z·D d₁) ∈ k[z]`, computed (the executable twin interpolates). -/
noncomputable def weakNormRes (η a d₁ : k[X]) : k[X] :=
  resultant (d₁.map C) (a.map C - Polynomial.C X * ((𝒟 η) d₁).map C)

def WeakNormEv.Check (η : k[X]) (f : RatFunc k) (e : WeakNormEv k) : Prop :=
  e.sp.Check η f.denom ∧ e.g1.Check e.sp.dn ((𝒟 η) e.sp.dn) ∧ e.g2.Check e.g1.qa e.g1.g ∧
    f.denom = e.g2.qa * e.c ∧ f.num = e.a * e.c + e.b * e.g2.qa ∧
    e.rs.Check (weakNormRes η e.a e.g2.qa) (derivative (weakNormRes η e.a e.g2.qa)) ∧
    e.np.Check e.rs.qa

/-- **The weak-normality stage is sound** for any passing witness. The proof goes through
Thm 4.4.3: each residue at a simple normal pole is a root of `r`, hence of its squarefree
part. -/
theorem weakNormCheck_sound (η : k[X]) (f : RatFunc k) (e : WeakNormEv k)
    (h : e.Check η f) : IsWeaklyNormalized η f := sorry

/-! ## Stage 2: normal denominator -/

/-- Witnesses for RdeNormalDenominator (p.185): the splittings of `den f`, `den g`;
`c₀ = gcd(d_n, e_n)`, `c₁ = gcd(e_n, D e_n)`, `c₂ = gcd(c₀, D c₀)`; `h` with `c₁ = h·c₂`
(Thm 6.1.2, with `D` for `d/dt`, departure L-1). The executable twin also checks that `f` and `g`
are reduced. An unreduced `g = (x+1)/(x²(x+1))` would otherwise give a false "no"
(`Exec.lean`). -/
structure NormalDenomEv (k : Type*) [Field k] where
  sd : SplitEv k
  se : SplitEv k
  c₀ : GcdEv k
  c₁ : GcdEv k
  c₂ : GcdEv k
  h : k[X]

def NormalDenomEv.Check (η : k[X]) (f g : RatFunc k) (e : NormalDenomEv k) : Prop :=
  e.sd.Check η f.denom ∧ e.se.Check η g.denom ∧ e.c₀.Check e.sd.dn e.se.dn ∧
    e.c₁.Check e.se.dn ((𝒟 η) e.se.dn) ∧ e.c₂.Check e.c₀.g ((𝒟 η) e.c₀.g) ∧
    e.c₁.g = e.h * e.c₂.g

/-- **Cor. 6.1.1(i) (p.185), the next problem**: with `f` weakly normalized,
`Dy + f·y = g` is solvable in `k(t)` iff `d_n h·Dq + (d_n h f − d_n Dh)·q = d_n h² g` is solvable
in `k⟨t⟩`, with `q = y·h`. -/
theorem normalDenom_next (η : k[X]) (f g : RatFunc k) (hwn : IsWeaklyNormalized η f)
    (e : NormalDenomEv k) (he : e.Check η f g) :
    RdeSolvable η f g ↔ RdeSolvableSpecial η (e.sd.dn * e.h)
      (φ (e.sd.dn * e.h) * f - φ (e.sd.dn * (𝒟 η) e.h)) (φ (e.sd.dn * e.h ^ 2) * g) := sorry

/-- **Cor. 6.1.1(ii) (p.185), the "no" exit.** The review (M-2) argues that `hwn` is not needed
here. It is **kept and marked**: dropped if the proof does not use it. -/
theorem normalDenom_no (η : k[X]) (f g : RatFunc k) (_hwn : IsWeaklyNormalized η f)
    (e : NormalDenomEv k) (he : e.Check η f g) (hnd : ¬ e.se.dn ∣ e.sd.dn * e.h ^ 2) :
    ¬ RdeSolvable η f g := sorry

/-! ## Stage 3: the special part, primitive case -/

/-- When every special polynomial is a constant (`t` primitive with no new constants),
`k⟨t⟩ = k[t]`. The polynomial `b, c` are **computed** (review 2, L-1; rule 9c): their reduced
denominators must be `1`. The executable twin divides exactly by a constant denominator and
rejects otherwise. -/
theorem special_prim (η a : k[X]) (b c : RatFunc k) (hsp : ∀ p : k[X], IsSpecialPoly η p →
    p ≠ 0 → p.natDegree = 0) (hb : b.denom = 1) (hc : c.denom = 1) :
    RdeSolvableSpecial η a b c ↔ ∃ n : ℤ, PolyRdeSolvable η a b.num c.num n := sorry

/-- In the primitive case the normal-denominator stage's `b, c` do have denominator `1`
(review 2, L-1: `d_s` is a constant, so `d_n·f ∈ k[t]`, and `e_n ∣ d_n h²`). This is the glue
lemma, so the executable `reject` is unreachable for honest inputs. -/
theorem normalDenom_next_prim_denom (η : k[X]) (f g : RatFunc k)
    (hsp : ∀ p : k[X], IsSpecialPoly η p → p ≠ 0 → p.natDegree = 0)
    (e : NormalDenomEv k) (he : e.Check η f g) (hdiv : e.se.dn ∣ e.sd.dn * e.h ^ 2) :
    (φ (e.sd.dn * e.h) * f - φ (e.sd.dn * (𝒟 η) e.h)).denom = 1 ∧
      (φ (e.sd.dn * e.h ^ 2) * g).denom = 1 := sorry

/-! ## Stage 4: the base-case degree bound (`D = d/dt` on `ℚ[t]`, level 0) -/

/-- RdeBoundDegreeBase (p.199), all computed, no witnesses. The integrality of `−lc b/lc a` is
decided over `ℚ`. **`deg 0 = −∞`** (pre-sign-off checklist, item 2): with `b = 0` the term `deg b`
drops out of the `max`. Reading `natDegree 0 = 0` instead under-bounds `q′ = 1` (`a = 1`,
`b = 0`, `c = 1`) at `0`, although `q = t`. -/
noncomputable def boundBase (a b c : ℚ[X]) : ℤ :=
  let da : ℤ := a.natDegree
  let db : ℤ := b.natDegree
  let dc : ℤ := c.natDegree
  let n := max 0 (dc - (if b = 0 then da - 1 else max db (da - 1)))
  if b ≠ 0 ∧ db = da - 1 ∧ (-b.leadingCoeff / a.leadingCoeff).den = 1 then
    max n (max (-b.leadingCoeff / a.leadingCoeff).num (dc - db))
  else n

/-- **Lemma 6.3.1 (p.193)**: every polynomial solution of `a·q′ + b·q = c` has
`deg q ≤ boundBase a b c`. -/
theorem boundBase_sound (a b c q : ℚ[X]) (ha : a ≠ 0) (hq : a * derivative q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ boundBase a b c := sorry

/-! ## Stage 5: SPDE (Thm 6.4.1, p.202; SPDE, p.203) -/

/-- Witnesses for one SPDE step: `g = gcd(a, b)`, `c = g·qc`; then `r, z` with
`qc = (a/g)·z + (b/g)·r` and `deg r < deg(a/g)`. -/
structure SpdeEv (k : Type*) [Field k] where
  g : GcdEv k
  qc : k[X]
  r : k[X]
  z : k[X]

def SpdeEv.Check (a b c : k[X]) (e : SpdeEv k) : Prop :=
  e.g.Check a b ∧ c = e.g.g * e.qc ∧ e.qc = e.g.qa * e.z + e.g.qb * e.r ∧
    (e.r = 0 ∨ e.r.natDegree < e.g.qa.natDegree)

/-- **"No" exit**: if a common divisor of `a, b` does not divide `c`, there is no solution of any
degree (the remainder is computed, not supplied). -/
theorem spde_no (η a b c : k[X]) (n : ℤ) (g : GcdEv k) (hg : g.Check a b) (hnd : ¬ g.g ∣ c) :
    ¬ PolyRdeSolvable η a b c n := sorry

/-- **Next problem, bounded part (Thm 6.4.1, p.202; SPDE's output spec, p.203)**: for `a ≠ 0`
(Bronstein's hypothesis; review 2, H-1), `a′ = a/g`, `b′ = b/g` and `0 < deg a′`, a solution of
degree `≤ n` gives one of `a′·Dh + (b′ + Da′)·h = z − Dr` of degree `≤ n − deg a′`
(`h = (q − r)/a′`). -/
theorem spde_next_bounded (η a b c : k[X]) (n : ℤ) (ha0 : a ≠ 0) (e : SpdeEv k)
    (he : e.Check a b c) (ha : 0 < e.g.qa.natDegree) :
    PolyRdeSolvable η a b c n → PolyRdeSolvable η e.g.qa (e.g.qb + (𝒟 η) e.g.qa)
      (e.z - (𝒟 η) e.r) (n - e.g.qa.natDegree) := sorry

/-- **Next problem, recovery (Thm 6.4.1, converse)**: any solution `h` of the next problem, of
any degree, gives the solution `q = a′h + r` of the original, unbounded. -/
theorem spde_next_recover (η a b c : k[X]) (ha0 : a ≠ 0) (e : SpdeEv k) (he : e.Check a b c)
    (m : ℤ) :
    PolyRdeSolvable η e.g.qa (e.g.qb + (𝒟 η) e.g.qa) (e.z - (𝒟 η) e.r) m →
      ∃ n : ℤ, PolyRdeSolvable η a b c n := sorry

/-! ## Stage 6: no cancellation (Lemma 6.5.1, p.206; PolyRischDENoCancel1–2, pp.208–209) -/

/-- **`D = d/dt`** (review 2, M-1): the derivation is zero on `k` and `Dt = 1`. This is Bronstein's
"base case" (level 0 of a tower: `ℚ(x)`, `x′ = 1`). -/
def IsDdt (η : k[X]) : Prop := η = 1 ∧ ∀ c : k, c′ = 0

/-- `δ(t) = deg Dt`. -/
def delta (η : k[X]) : ℤ := η.natDegree

/-- PolyRischDENoCancel1 (p.208): all computed (leading terms), no witnesses. Its executable twin
is `noCancel1E` in `Exec.lean`. The bound is `n : ℤ` where Bronstein allows `+∞` (review 2,
L-2): callers supply a finite bound (`boundBase`, `special_prim`'s `∃ n`). -/
noncomputable def noCancel1 (η b c : k[X]) (n : ℤ) : Option k[X] := sorry

/-- The domain is Bronstein's (p.208; Lemma 6.5.1(i)): `b ≠ 0`, and **`D = d/dt` or
`deg b > max(0, δ(t) − 1)`** (review 2, M-1). -/
theorem noCancel1_spec (η b c : k[X]) (n : ℤ) (hb : b ≠ 0)
    (hdom : IsDdt η ∨ (b.natDegree : ℤ) > max 0 (delta η - 1)) :
    (∀ q, noCancel1 η b c n = some q → (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧
      (𝒟 η) q + b * q = c) ∧
    (noCancel1 η b c n = none → ¬ PolyRdeSolvable η 1 b c n) := sorry

/-- PolyRischDENoCancel2 (p.209): "no", a solution, or a hand-back `(h, b₀, c₀)` to `k` (the
cancellation case, P9). -/
inductive NoCancel2Out (k : Type*) [Field k] where
  | no
  | sol (q : k[X])
  | handBack (h : k[X]) (b₀ c₀ : k)

noncomputable def noCancel2 (η b c : k[X]) (n : ℤ) : NoCancel2Out k := sorry

/-- The domain is Bronstein's (p.209): **`deg b < δ(t) − 1` and (`D = d/dt` or `δ(t) ≥ 2`)**,
with `deg 0 = −∞` (review 2, M-1). On log/exp towers that is `b = 0` with `D = d/dt`. -/
theorem noCancel2_spec (η b c : k[X]) (n : ℤ)
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η)) :
    match noCancel2 η b c n with
    | .no => ¬ PolyRdeSolvable η 1 b c n
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 η) q + b * q = c
    | .handBack h b₀ c₀ => ∀ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) →
        (𝒟 η) q + b * q = c → ∃ y : k, q - h = C y ∧ y′ + b₀ * y = c₀ := sorry

/-! ## N1 (review H-1), permanent: the stages need characteristic 0

`k = ZMod 3` with the zero derivation, `η = 1`, `f = t²`, `g = t⁻¹`: `y = t⁻³` is a solution, since
`D(t³) = 3t² = 0`. All of v1's `normalDenom_no` hypotheses held, so v1 proved `False`. Now the
stage statements require `[CharZero k]`, and they do not apply. -/

section N1

local instance instDiffZMod3 : Differential (ZMod 3) := ⟨0⟩

local notation "ψ" => algebraMap (ZMod 3)[X] (RatFunc (ZMod 3))
local notation "Δ3" => monomialDerivation (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) 1)

/-- `RdeSolvable` without `CharZero` (same body, since S25's definitions carry the section's
`CharZero`). -/
def RdeSolvable3 (f g : RatFunc (ZMod 3)) : Prop := ∃ y, Δ3 y + f * y = g

lemma N1_D_X3 : Δ3 (ψ (X ^ 3)) = 0 := by
  rw [monomialDerivation_algebraMap_eq_implicitDeriv, Derivation.leibniz_pow,
    Differential.implicitDeriv_X]
  have : ((3 : ℕ) : (ZMod 3)[X]) = 0 := by
    rw [← map_natCast C 3, show ((3 : ℕ) : ZMod 3) = 0 from rfl, map_zero]
  simp only [Nat.reduceSub, smul_eq_mul, mul_one, nsmul_eq_mul, this, zero_mul, map_zero]

theorem N1_solvable : RdeSolvable3 (ψ (X ^ 2)) (ψ X)⁻¹ := by
  refine ⟨(ψ (X ^ 3))⁻¹, ?_⟩
  rw [Derivation.leibniz_inv, N1_D_X3, smul_zero, zero_add]
  have hX : (ψ (X : (ZMod 3)[X])) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact X_ne_zero
  simp only [map_pow]
  field_simp

theorem not_charZero_zmod3 : ¬ CharZero (ZMod 3) := fun h =>
  absurd (h.cast_injective (show ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) from rfl)) (by norm_num)

/-- The stage statements no longer apply at `ZMod 3`: the instance is missing. -/
example : True := by
  fail_if_success have := @normalDenom_no (ZMod 3) _ inferInstance
  trivial

end N1

/-! ## Review 2: S1 and S2, permanent (over `ℚ(x)`, `t = x`, `η = 1`) -/

section SPDE
open scoped Risch

lemma R2_D (p : ℚ[X]) : Differential.implicitDeriv (1 : ℚ[X]) p = derivative p := by
  ext i
  simp [Differential.implicitDeriv]
  rfl

/-- **S1** (H-1): `a = b = c = 0`, `n = 0`. `g = 0` passes with the free quotient `qa = x`; the
problem is solvable (`q = 0`) but the computed next problem is not. Now excluded by `a ≠ 0`. -/
noncomputable def S1 : SpdeEv ℚ := ⟨⟨0, X, 0, 0, 0⟩, X, 0, 1⟩

theorem S1_check : S1.Check (0 : ℚ[X]) 0 0 := by
  refine ⟨⟨by simp [S1], by simp [S1], by simp [S1]⟩, by simp [S1], by simp [S1], Or.inl rfl⟩

theorem S1_ha : 0 < S1.g.qa.natDegree := by simp [S1]

theorem S1_lhs : PolyRdeSolvable (k := ℚ) 1 0 0 0 0 := ⟨0, Or.inl rfl, by simp⟩

theorem S1_rhs : ¬ PolyRdeSolvable (k := ℚ) 1 S1.g.qa (S1.g.qb + Differential.implicitDeriv 1 S1.g.qa)
    (S1.z - Differential.implicitDeriv 1 S1.r) (0 - S1.g.qa.natDegree) := by
  rintro ⟨q, hq, h⟩
  simp only [S1, R2_D, natDegree_X] at hq h
  rcases hq with rfl | hq
  · simp at h
  · omega

/-- **S2** (H-2): `x²·Dq + q = x² + x`, `n = 0`; `g = 1`, `r = x`, `z = 1`. There is no solution
of degree `≤ 0`, but `h = 0` solves the next problem: the bounded `⇔` is false. The bounded form
holds (`⇒` vacuously), and the recovery gives `q = x²·0 + x = x`, of degree 1 > 0. -/
noncomputable def S2 : SpdeEv ℚ := ⟨⟨1, X ^ 2, 1, 0, 1⟩, X ^ 2 + X, X, 1⟩

theorem S2_check : S2.Check (X ^ 2 : ℚ[X]) 1 (X ^ 2 + X) := by
  refine ⟨⟨by simp [S2], by simp [S2], by simp [S2]⟩, by simp [S2], by simp [S2], Or.inr ?_⟩
  simp [S2]

theorem S2_lhs : ¬ PolyRdeSolvable (k := ℚ) 1 (X ^ 2) 1 (X ^ 2 + X) 0 := by
  rintro ⟨q, hq, h⟩
  have hq0 : q.natDegree = 0 := by
    rcases hq with rfl | hq
    · simp
    · omega
  rw [eq_C_of_natDegree_eq_zero hq0, R2_D] at h
  have := congrArg (fun p => p.coeff 1) h
  simp at this

theorem S2_rhs : PolyRdeSolvable (k := ℚ) 1 S2.g.qa (S2.g.qb + Differential.implicitDeriv 1 S2.g.qa)
    (S2.z - Differential.implicitDeriv 1 S2.r) (0 - S2.g.qa.natDegree) :=
  ⟨0, Or.inl rfl, by simp [S2, R2_D]⟩

/-- The recovered solution: `q = x` solves `x²·Dq + q = x² + x` at bound 1. -/
theorem S2_recovered : PolyRdeSolvable (k := ℚ) 1 (X ^ 2) 1 (X ^ 2 + X) 1 :=
  ⟨X, Or.inr (by simp), by simp⟩

/-- So the old bounded `⇔` is refuted (kept as a statement-level control). -/
theorem S2_not_iff : ¬ (PolyRdeSolvable (k := ℚ) 1 (X ^ 2) 1 (X ^ 2 + X) 0 ↔
    PolyRdeSolvable (k := ℚ) 1 S2.g.qa (S2.g.qb + Differential.implicitDeriv 1 S2.g.qa)
      (S2.z - Differential.implicitDeriv 1 S2.r) (0 - S2.g.qa.natDegree)) :=
  fun h => S2_lhs (h.mpr S2_rhs)

end SPDE

end Risch.P8
```

### `Exec.lean`

```lean
import Risch

/-!
# P8 draft v2: executable checks, honest-input controls and forgeries (pre-sign-off checklist)

Executable twins (on `Poly`/`RatFn`, compiled code) of the checks in `Draft.lean`. They are run on:
* `k = ℚ` (zero derivation), `t = x` (`η = 1`), i.e. `ℚ(x)`;
* `k = ℚ(x)` (`d/dx`), `t = log x` (`η = 1/x`).

Each `#guard` is a permanent test once the stages exist.
-/

namespace Risch.P8Exec

open Risch CompPoly CPolynomial Risch.Poly
open scoped Differential

section Checks

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- `r(z₀) = res_t(d, a − z₀·Dd)`. -/
def rtValue (η a d : Poly K) (z₀ : K) : K :=
  resultantMN d (a - CPolynomial.C z₀ * polyDM η d) d.natDegree
    (max a.natDegree (polyDM η d).natDegree)

/-- `r = res_t(d, a − z·Dd)` by interpolation through `z = 0, …, deg d`; **computed**. -/
def rtRes (η a d : Poly K) : Poly K :=
  CLagrange.interpolate (Finset.range (d.natDegree + 1)) (fun i : ℕ => (i : K))
    (fun i : ℕ => rtValue η a d (i : K))

structure GcdE (K : Type*) [Field K] [DecidableEq K] where
  g : Poly K
  qa : Poly K
  qb : Poly K
  s : Poly K
  t : Poly K

def GcdE.check (a b : Poly K) (e : GcdE K) : Bool :=
  a == e.g * e.qa && b == e.g * e.qb && e.s * a + e.t * b == e.g

structure SplitE (K : Type*) [Field K] [DecidableEq K] where
  ds : Poly K
  dn : Poly K
  s : Poly K
  qs : Poly K
  N : ℕ
  qn : Poly K
  u : Poly K
  v : Poly K
  w : Poly K

def SplitE.check (η d : Poly K) (e : SplitE K) : Bool :=
  d == e.ds * e.dn && e.dn == e.s * e.qs && e.s ^ e.N == e.dn * e.qn &&
    e.u * e.s + e.v * polyDM η e.s == 1 && polyDM η e.ds == e.ds * e.w

/-- Cauchy's bound for the roots of `r ∈ ℚ[z]`. -/
def cauchyB (r : Poly ℚ) : ℕ :=
  ⌈((List.range r.natDegree).map fun i => |r.coeff i / r.leadingCoeff|).sum⌉₊ + 1

/-- The decidable positive-integer-root exclusion over `ℚ` (L-2). -/
def noPosIntRootQ (r : Poly ℚ) : Bool :=
  r != 0 && (List.range (cauchyB r)).all fun i => CPolynomial.eval ((i + 1 : ℕ) : ℚ) r != 0

def mapQ [CharZero K] (r₀ : Poly ℚ) : Poly K :=
  CPolynomial.ofArray (Array.map (β := K) (fun c : ℚ => ((c : ℚ) : K)) (r₀.val : Array ℚ))

/-- `κ_D`: the coefficientwise derivative. -/
def kappa (p : Poly K) : Poly K := CPolynomial.ofArray (p.val.map (·′))

structure NoPosE (K : Type*) [Field K] [DecidableEq K] where
  r₀ : Poly ℚ
  A : Poly K
  B : Poly K

def NoPosE.check [CharZero K] (r : Poly K) (e : NoPosE K) : Bool :=
  mapQ e.r₀ == e.A * r + e.B * kappa r && noPosIntRootQ e.r₀

/-- `num, den` coprime (Bézout `s·num + t·den = 1`): the representation is reduced. The checks read
`den` as given (`RatFn` equality is representational), so an unreduced input is a forgery class
(rule 9b). -/
structure CopE (K : Type*) [Field K] [DecidableEq K] where
  s : Poly K
  t : Poly K

def CopE.check (f : RatFn K) (e : CopE K) : Bool := e.s * f.num + e.t * f.den == 1

structure WeakNormE (K : Type*) [Field K] [DecidableEq K] where
  cf : CopE K
  sp : SplitE K
  g1 : GcdE K
  g2 : GcdE K
  c : Poly K
  a : Poly K
  b : Poly K
  rs : GcdE K
  np : NoPosE K

/-- The conjuncts of the weak-normality check; `d₁ = g2.qa` and `r` are computed. -/
def weakNormParts [CharZero K] (η : Poly K) (f : RatFn K) (e : WeakNormE K) : List Bool :=
  let d₁ := e.g2.qa
  let r := rtRes η e.a d₁
  [ e.sp.check η f.den,                                   -- 0 splitting of den f
    e.g1.check e.sp.dn (polyDM η e.sp.dn),                -- 1 g₁ = gcd(d_n, D d_n)
    e.g2.check e.g1.qa e.g1.g,                            -- 2 g₂ = gcd(d*, g₁); d₁ = d*/g₂
    f.den == d₁ * e.c,                                    -- 3 den f = d₁·c
    f.num == e.a * e.c + e.b * d₁,                        -- 4 f = a/d₁ + b/c
    e.rs.check r (CPolynomial.derivative r),              -- 5 squarefree part of r
    e.np.check e.rs.qa,                                   -- 6 no positive integer root
    e.cf.check f ]                                        -- 7 reduced representation

def weakNormCheck [CharZero K] (η : Poly K) (f : RatFn K) (e : WeakNormE K) : Bool :=
  (weakNormParts η f e).all id

structure NormDenE (K : Type*) [Field K] [DecidableEq K] where
  cf : CopE K
  cg : CopE K
  sd : SplitE K
  se : SplitE K
  c₀ : GcdE K
  c₁ : GcdE K
  c₂ : GcdE K
  h : Poly K

inductive Out (P : Type*) where
  | next (p : P)
  | no
  | reject
deriving Repr

/-- RdeNormalDenominator (p.185) in witness-passing form; the next problem `(a, b, c)` and the
"no" test are **computed**. -/
def normDenStage (η : Poly K) (f g : RatFn K) (e : NormDenE K) :
    Out (Poly K × RatFn K × RatFn K) :=
  let ok := e.cf.check f && e.cg.check g && e.sd.check η f.den && e.se.check η g.den && e.c₀.check e.sd.dn e.se.dn &&
    e.c₁.check e.se.dn (polyDM η e.se.dn) && e.c₂.check e.c₀.g (polyDM η e.c₀.g) &&
    e.c₁.g == e.h * e.c₂.g
  if !ok then .reject
  else if (e.sd.dn * e.h ^ 2) % e.se.dn != 0 then .no
  else .next (e.sd.dn * e.h, RatFn.ofPoly (e.sd.dn * e.h) * f - RatFn.ofPoly (e.sd.dn * polyDM η e.h),
    RatFn.ofPoly (e.sd.dn * e.h ^ 2) * g)


/-- RdeBoundDegreeBase (p.199) over `ℚ`, with `deg 0 = −∞` (see `Draft.boundBase`). -/
def boundBaseE (a b c : Poly ℚ) : ℤ :=
  let da : ℤ := a.natDegree
  let db : ℤ := b.natDegree
  let dc : ℤ := c.natDegree
  let n := max 0 (dc - (if b == 0 then da - 1 else max db (da - 1)))
  let m := -b.leadingCoeff / a.leadingCoeff
  if b != 0 && db == da - 1 && m.den == 1 then max n (max m.num (dc - db)) else n

/-- The `natDegree 0 = 0` reading, kept as a negative control. -/
def boundBaseNaive (a b c : Poly ℚ) : ℤ :=
  max 0 ((c.natDegree : ℤ) - max (b.natDegree : ℤ) ((a.natDegree : ℤ) - 1))

structure SpdeE (K : Type*) [Field K] [DecidableEq K] where
  g : GcdE K
  qc : Poly K
  r : Poly K
  z : Poly K

/-- One SPDE step (Thm 6.4.1, p.202): `no` when `g ∤ c` (remainder computed); otherwise the next
problem `(a/g, b/g + D(a/g), z − Dr, n − deg(a/g))`. -/
def spdeStep (η a b c : Poly K) (n : ℤ) (e : SpdeE K) : Out (Poly K × Poly K × Poly K × ℤ) :=
  if a == 0 then .reject                       -- Bronstein's `a ≠ 0` (p.202; review 2, H-1)
  else if !(e.g.check a b) then .reject
  else if c % e.g.g != 0 then .no
  else if !(c == e.g.g * e.qc && e.qc == e.g.qa * e.z + e.g.qb * e.r &&
      (e.r == 0 || decide (e.r.natDegree < e.g.qa.natDegree))) then .reject
  else .next (e.g.qa, e.g.qb + polyDM η e.g.qa, e.z - polyDM η e.r, n - e.g.qa.natDegree)

/-- PolyRischDENoCancel1 (p.208), `D = d/dt` or `deg b > max(0, δ − 1)`, `b ≠ 0`: leading terms
only, all computed. `none` is "no solution of degree `≤ n`". The fuel is `deg c + 2`; each round
lowers `deg c`. -/
def noCancel1E (η b c : Poly K) (n : ℤ) : Option (Poly K) :=
  go (c.natDegree + 2) 0 c n
where
  go : ℕ → Poly K → Poly K → ℤ → Option (Poly K)
    | 0, _, _, _ => none
    | fuel + 1, q, c, n =>
      if c == 0 then some q
      else
        let m : ℤ := (c.natDegree : ℤ) - b.natDegree
        if n < 0 || m < 0 || m > n then none
        else
          let p := CPolynomial.C (c.leadingCoeff / b.leadingCoeff) * CPolynomial.X ^ m.toNat
          go fuel (q + p) (c - polyDM η p - b * p) (m - 1)

/-- The special part, primitive case (review 2, L-1): the polynomial `b, c` are **computed** by
exact division by a constant denominator; any other denominator rejects. -/
def specialPrimStage (b c : RatFn K) : Out (Poly K × Poly K) :=
  if b.den.natDegree == 0 && c.den.natDegree == 0 then
    .next (CPolynomial.C (b.den.leadingCoeff)⁻¹ * b.num, CPolynomial.C (c.den.leadingCoeff)⁻¹ * c.num)
  else .reject

/-- `x ≡ y` as fractions (cross-multiplication). -/
def feq (x y : RatFn K) : Bool := x.num * y.den == y.num * x.den

end Checks

/-! ## `k = ℚ`, `t = x` -/

/-- The zero derivation on `ℚ` (computable; the scoped `Risch.instDifferentialRat` is not). -/
def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

section Q

/-- Local to this test section: `ℚ` with the zero derivation. -/
local instance : Differential ℚ := ⟨zeroDer⟩

def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩
def η1 : Poly ℚ := P [1]

/-- **N3 (review H-2), permanent**: `f = 1 + 1/x` has residue `1` at `x`, so it is not weakly
normalized. With the computed `d₁ = x` and `r = 1 − z` (root `1`), the check fails only at
conjunct 6. -/
def n3 : WeakNormE ℚ :=
  ⟨⟨1, -1⟩, ⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩, ⟨1, P [0, 1], 1, 0, 1⟩, ⟨1, P [0, 1], 1, 0, 1⟩,
    1, 1, 1, ⟨1, rtRes η1 1 (P [0, 1]), -1, 0, -1⟩, ⟨rtRes η1 1 (P [0, 1]), 1, 0⟩⟩
#guard weakNormParts η1 (mk (P [1, 1]) (P [0, 1])) n3 == [true, true, true, true, true, true, false, true]
-- N3 forgery: claim `d₁ = 1` via `g₂ = x` (`gcd(x, 1) = x`): conjunct 2 fails
#guard !weakNormCheck η1 (mk (P [1, 1]) (P [0, 1]))
  { n3 with g2 := ⟨P [0, 1], 1, 0, 0, 1⟩, a := P [1, 1], b := 0 }
-- N3, the reviewer's form: `d₁ = 1` through a wrong split (`d_n = 1`): conjunct 0 fails
#guard !weakNormCheck η1 (mk (P [1, 1]) (P [0, 1]))
  { n3 with sp := ⟨P [0, 1], 1, 1, 1, 1, 1, 1, 0, 0⟩ }

/-- Positive control: after WeakNormalizer (`q = x`), `f̃ = f − q′/q = 1` passes. -/
def triv (num : Poly ℚ) : WeakNormE ℚ :=
  ⟨⟨0, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩, ⟨1, 1, 0, 1, 0⟩, ⟨1, 1, 1, 1, 0⟩, 1, 0, num,
    ⟨1, rtRes η1 0 1, 0, 1, 0⟩, ⟨P [1], 1, 0⟩⟩
#guard weakNormCheck η1 (mk (P [1]) (P [1])) (triv 1)
-- and `f = −1/x` (residue `−1`) passes: `r = −1 − z`, no positive root
def negx : WeakNormE ℚ :=
  ⟨⟨-1, 0⟩, ⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩, ⟨1, P [0, 1], 1, 0, 1⟩, ⟨1, P [0, 1], 1, 0, 1⟩,
    1, -1, 0, ⟨1, rtRes η1 (-1) (P [0, 1]), -1, 0, -1⟩, ⟨rtRes η1 (-1) (P [0, 1]), 1, 0⟩⟩
#guard weakNormCheck η1 (mk (P [-1]) (P [0, 1])) negx

/-- **`∫ −1/x²`, must not reject (review H-3)**: `Dy + 0·y = −1/x²`. The splitting of `x²`
(`d_n = x²`, squarefree part `x`) is accepted (the replaced test said "rejects `t²`"). Then
`h = x ≠ 1`, `x² ∣ 1·x²`, and the next problem is `x·Dq − q = −1`, solved by `q = 1 = y·h`. -/
def ndX2 : NormDenE ℚ :=
  ⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩,                          -- den f = 1
    ⟨1, P [0, 0, 1], P [0, 1], P [0, 1], 2, 1, 0, 1, 0⟩,   -- den g = x² = 1·x², s = x
    ⟨1, 1, P [0, 0, 1], 1, 0⟩,                             -- gcd(1, x²) = 1
    ⟨P [0, 1], P [0, 1], 2, 0, P [1 / 2]⟩,                 -- gcd(x², 2x) = x
    ⟨1, 1, 0, 1, 0⟩,                                       -- gcd(1, 0) = 1
    P [0, 1]⟩                                              -- h = x
#guard (ndX2.se.check η1 (P [0, 0, 1]))                    -- accepts t²
#guard match normDenStage η1 (mk 0 1) (mk (P [-1]) (P [0, 0, 1])) ndX2 with
  | .next (a, b, c) => a == P [0, 1] && feq b (mk (P [-1]) 1) && feq c (mk (P [-1]) 1) &&
      -- q = 1 solves a·Dq + b·q = c
      feq (RatFn.ofPoly (a * polyDM η1 1) + b * RatFn.ofPoly 1) c
  | _ => false
-- forgeries: `h = 1` (conjunct `c₁ = h·c₂` fails), and `gcd(x², 2x) = 1` (Bézout fails): reject
#guard match normDenStage η1 (mk 0 1) (mk (P [-1]) (P [0, 0, 1])) { ndX2 with h := 1 } with
  | .reject => true | _ => false
#guard match normDenStage η1 (mk 0 1) (mk (P [-1]) (P [0, 0, 1]))
    { ndX2 with c₁ := ⟨1, P [0, 0, 1], P [0, 2], 0, 0⟩, h := 1 } with
  | .reject => true | _ => false
-- honest "no": `Dy = 1/x` (e_n = x, d_n = 1, h = gcd(x, 1)/1 = 1, x ∤ 1)
#guard match normDenStage η1 (mk 0 1) (mk 1 (P [0, 1]))
    ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩, ⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩,
      ⟨1, 1, P [0, 1], 1, 0⟩, ⟨1, P [0, 1], 1, 0, 1⟩, ⟨1, 1, 0, 1, 0⟩, 1⟩ with
  | .no => true | _ => false

/-! The decidable root check (L-2). -/
#guard !noPosIntRootQ (P [1, -1])        -- 1 − z: root 1
#guard noPosIntRootQ (P [1, 1])          -- 1 + z
#guard !noPosIntRootQ (P [-6, 1])        -- z − 6: root 6 (inside the bound)
#guard noPosIntRootQ (P [1, 0, 2])       -- 1 + 2z²
#guard !noPosIntRootQ 0                  -- zero data rejected


/-! Repeated factors in `den f` (checklist item 2): `d₁` is the simple part only. -/
-- `f = 1/x²`: `g₁ = gcd(x², 2x) = x`, `d* = x`, `g₂ = gcd(x, x) = x`, so `d₁ = 1`: no simple pole
def dbl : WeakNormE ℚ :=
  ⟨⟨1, 0⟩, ⟨1, P [0, 0, 1], P [0, 1], P [0, 1], 2, 1, 0, 1, 0⟩, ⟨P [0, 1], P [0, 1], 2, 0, P [1 / 2]⟩,
    ⟨P [0, 1], 1, 1, 0, 1⟩, P [0, 0, 1], 0, 1, ⟨1, rtRes η1 0 1, 0, 1, 0⟩, ⟨P [1], 1, 0⟩⟩
#guard weakNormCheck η1 (mk (P [1]) (P [0, 0, 1])) dbl
-- `f = 1/(x²(x+1))` (`= −1/x + 1/x² + 1/(x+1)`): `d₁ = x + 1`, residue `1` there, so rejected at 6
def mix : WeakNormE ℚ :=
  let r := rtRes η1 1 (P [1, 1])
  ⟨⟨1, 0⟩, ⟨1, P [0, 0, 1, 1], P [0, 1, 1], P [0, 1], 2, P [1, 1], P [-4], P [1, 2], 0⟩,
    ⟨P [0, 1], P [0, 1, 1], P [2, 3], P [-9 / 2], P [1 / 2, 3 / 2]⟩,
    ⟨P [0, 1], P [1, 1], 1, 0, 1⟩,
    P [0, 0, 1], 1, P [1, -1], ⟨1, r, -1, 0, -1⟩, ⟨P [1, -1], 1, 0⟩⟩
#guard weakNormParts η1 (mk (P [1]) (P [0, 0, 1, 1])) mix ==
  [true, true, true, true, true, true, false, true]

/-! Base-case bound, degenerate `b = 0` (checklist item 2) and honest controls. -/
#guard boundBaseE (P [1]) 0 (P [1]) == 1          -- q′ = 1: q = t, bound 1
#guard boundBaseNaive (P [1]) 0 (P [1]) == 0      -- the naive reading under-bounds (control)
#guard boundBaseE (P [1]) (P [0, -2]) (P [1]) == 0 -- the Gaussian q′ − 2t·q = 1: bound 0 (Ex. 6.3.2)
#guard boundBaseE (P [0, 1]) (P [-3]) (P [0, 0, 0, 1]) == 3 -- t·q′ − 3q = t³: the cancellation case, m = −lc b/lc a = 3

/-! SPDE step: honest input not rejected, and the "no" exit. -/
-- the `−1/x²` next problem `x·Dq − q = −1`: `gcd(x, −1) = 1`, `−1 = x·0 + (−1)·1` (`r = 1`);
-- next `(x, 0, 0, n − 1)`, solved by `h = 0`, so `q = x·0 + 1 = 1`
#guard match spdeStep η1 (P [0, 1]) (P [-1]) (P [-1]) 0 ⟨⟨1, P [0, 1], P [-1], 0, -1⟩, -1, 1, 0⟩ with
  | .next (a, b, c, n) => a == P [0, 1] && b == 0 && c == 0 && n == -1
  | _ => false
-- `x²·Dq + x·q = 1`: `gcd(x², x) = x ∤ 1`, so "no" (honest: no polynomial solution)
#guard match spdeStep η1 (P [0, 0, 1]) (P [0, 1]) 1 5 ⟨⟨P [0, 1], P [0, 1], 1, 0, 1⟩, 0, 0, 0⟩ with
  | .no => true | _ => false
-- forgery: claim `gcd(x², x) = 1` to avoid "no": Bézout fails, so reject
#guard match spdeStep η1 (P [0, 0, 1]) (P [0, 1]) 1 5 ⟨⟨1, P [0, 0, 1], P [0, 1], 0, 0⟩, 1, 0, 0⟩ with
  | .reject => true | _ => false

/-! Zero derivation on `k[t]` (`η = 0`, `t` constant; checklist item 2): `t` is special, not normal. -/
#guard !((⟨1, P [0, 1], P [0, 1], 1, 1, 1, 0, 1, 0⟩ : SplitE ℚ).check 0 (P [0, 1]))  -- d_n = t: Bézout fails
#guard ((⟨P [0, 1], 1, 1, 1, 1, 1, 1, 0, 0⟩ : SplitE ℚ).check 0 (P [0, 1]))           -- d_s = t: accepted


/-! Non-canonical encodings (rule 9b): an unreduced `RatFn`. -/
-- `f = x/x²` (`= 1/x`, residue 1): with `den = x²` every other conjunct passes; only 7 rejects
def unred : WeakNormE ℚ :=
  ⟨⟨0, 0⟩, ⟨1, P [0, 0, 1], P [0, 1], P [0, 1], 2, 1, 0, 1, 0⟩, ⟨P [0, 1], P [0, 1], 2, 0, P [1 / 2]⟩,
    ⟨P [0, 1], 1, 1, 0, 1⟩, P [0, 0, 1], 0, P [0, 1], ⟨1, rtRes η1 0 1, 0, 1, 0⟩, ⟨P [1], 1, 0⟩⟩
#guard weakNormParts η1 (mk (P [0, 1]) (P [0, 0, 1])) unred ==
  [true, true, true, true, true, true, true, false]
-- `g = (x+1)/(x²(x+1))` (`= 1/x²`, solvable by `y = −1/x`): read as given, `e_n = x²(x+1)` and
-- `h = x`, so `e_n ∤ h²` would give a false "no"; the coprimality conjunct rejects instead
def ndUnred (cg : CopE ℚ) : NormDenE ℚ :=
  ⟨⟨0, 1⟩, cg, ⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩,
    ⟨1, P [0, 0, 1, 1], P [0, 1, 1], P [0, 1], 2, P [1, 1], P [-4], P [1, 2], 0⟩,
    ⟨1, 1, P [0, 0, 1, 1], 1, 0⟩, ⟨P [0, 1], P [0, 1, 1], P [2, 3], P [-9 / 2], P [1 / 2, 3 / 2]⟩,
    ⟨1, 1, 0, 1, 0⟩, P [0, 1]⟩
#guard match normDenStage η1 (mk 0 1) (mk (P [1, 1]) (P [0, 0, 1, 1])) (ndUnred ⟨0, 0⟩) with
  | .reject => true | _ => false
-- control: the false "no" the conjunct prevents (`x²(x+1) ∤ x²`)
#guard (P [0, 0, 1]) % (P [0, 0, 1, 1]) != 0


/-! Review 2, permanent: S1 (`a = 0` rejected) and S2 (the bounded next problem). -/
-- S1: `a = b = c = 0`, `g = ⟨0, x, 0, 0, 0⟩`, `qc = x`, `r = 0`, `z = 1`: v2 returned `next (x, 1, 1, −1)`
#guard match spdeStep η1 0 0 0 0 ⟨⟨0, P [0, 1], 0, 0, 0⟩, P [0, 1], 0, 1⟩ with
  | .reject => true | _ => false
-- S2: `x²·Dq + q = x² + x`, `n = 0`: next `(x², 1 + 2x, 0, −2)`, solved by `h = 0`; the recovered
-- `q = x²·0 + x = x` solves the original but has degree `1 > n` (so only `⇒` holds at the bound)
#guard match spdeStep η1 (P [0, 0, 1]) 1 (P [0, 1, 1]) 0 ⟨⟨1, P [0, 0, 1], 1, 0, 1⟩, P [0, 1, 1], P [0, 1], 1⟩ with
  | .next (a, b, c, n) => a == P [0, 0, 1] && b == P [1, 2] && c == 0 && n == -2 &&
      (P [0, 0, 1] * polyDM η1 (P [0, 1]) + 1 * P [0, 1] == P [0, 1, 1])
  | _ => false

/-! No cancellation (review 2, M-1): the `D = d/dt` domain, and honest controls. -/
-- `q′ + q = x` (from `∫ x·eˣ`; `b = 1`, degree 0, `D = d/dt`): `q = x − 1`
#guard noCancel1E η1 1 (P [0, 1]) 1 == some (P [-1, 1])
-- at bound 0 the honest answer is "no" (the only solution has degree 1)
#guard noCancel1E η1 1 (P [0, 1]) 0 == none
-- `Dq + t·q = t² + 1` (`b = t`): `q = t` (the P8.7 control, now executable)
#guard noCancel1E η1 (P [0, 1]) (P [1, 0, 1]) 3 == some (P [0, 1])

/-! The special part, primitive case (review 2, L-1). -/
#guard match specialPrimStage (mk (P [2, 4]) (P [2])) (mk (P [1]) (P [3])) with
  | .next (b, c) => b == P [1, 2] && c == P [1 / 3] | _ => false
#guard match specialPrimStage (mk (P [1]) (P [0, 1])) (mk (P [1]) 1) with
  | .reject => true | _ => false

end Q

/-! ## `k = ℚ(x)`, `t = log x` -/

section LogX

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body

def x : k := Frac.X
def Q (l : List k) : Poly k := CPolynomial.ofArray l.toArray
def mkk (a b : Poly k) : RatFn k := if h : b = 0 then 0 else ⟨a, b, h⟩
def ηlog : Poly k := Q [1 / x]

/-- **The review's M-1 example, must not reject**: `f = (2t − 3)/((t − 1)(t − 2))` over
`ℚ(x)(log x)`. Both residues are `x`, so `r = −(1 − z/x)²`. Its squarefree part `−1 + z/x`
admits `r₀ = 1 = (−1)·(−1 + z/x) + (−x)·κ(−1 + z/x)`. -/
def m1 : WeakNormE k :=
  let d := Q [2, -3, 1]
  ⟨⟨Q [-3, 2], Q [-4]⟩, ⟨1, d, d, 1, 1, 1, Q [-4], Q [-3 * x, 2 * x], 0⟩, ⟨1, d, Q [-3 / x, 2 / x], Q [-4], Q [-3 * x, 2 * x]⟩,
    ⟨1, d, 1, 0, 1⟩, 1, Q [-3, 2], 0,
    ⟨Q [1, -1 / x], Q [-1, 1 / x], Q [2 / x], 0, Q [x / 2]⟩, ⟨P [1], Q [-1], Q [-x]⟩⟩
#guard withDx (weakNormParts ηlog (mkk (Q [-3, 2]) (Q [2, -3, 1])) m1) ==
  List.replicate 8 true
-- the squarefree step is needed: the same `(A, B)` on `r` itself fails conjunct 6
#guard withDx (!(m1.np.check (rtRes ηlog (Q [-3, 2]) (Q [2, -3, 1]))))

end LogX

end Risch.P8Exec
```

## Appendix G: the P9 draft and path test, revised after reviews 1–2 (`~/scratch/p9/`)

Elaborated 2026-11-02 against `p9-review-fixes`, with 0 errors. `Draft.lean` has 24 `sorry`s,
all statements or definition bodies. The invariant lemmas, composition and stability lemmas,
`polyParam_neg` and the tests are proved. `E2E.lean` has 19 `#guard`s, all passing. v1 and v2 are
in `~/scratch/p9/v1/` and `~/scratch/p9/v2/`.

### `Draft.lean`

```lean
import Risch

/-!
# P9 draft (for sign-off): parametric RDE, limited integration, primitive bounds and cancellation

ADR 0005, P9; witness-passing (rule 9c), building on P8 (`Risch/Rde/`). Sources (Bronstein, printed
pages):
* parametric normal denominator: Thm 7.1.1, p.218; Cor. 7.1.1, p.219;
* the special part, primitive case: p.220;
* linear constraints: Lemma 7.1.1, p.223 (LinearConstraints); ConstantSystem, Lemma 7.1.2, p.224
  (P6);
* primitive degree bounds: Lemmas 6.3.2–6.3.3, pp.196–197; RdeBoundDegreePrim, p.198;
  ParamRdeBoundDegreePrim, p.228;
* parametric SPDE: Thm 7.1.2, p.230; ParSPDE, p.231;
* limited integration: (7.30), p.245; Cor. 7.2.1, p.247;
* primitive cancellation: PolyRischDECancelPrim, p.212.

**Standing assumption of Ch. 7** (p.218, review L-2): `Const(k(t)) = Const(k)`. It holds on regular
towers, and the parameters are constants of `k` (`IsConstVec`).

Revised after `notes/reviews/2026-11-02-p9.md` (H-1, M-1, M-2, L-1, L-2). The first draft is in
`~/scratch/p9/v1/`.

**New in P9 (for sign-off).**
1. S28, the parametric problems. They describe solution **spaces** (the trivial solution
   `c = 0, y = 0` always exists), so there is no "no" exit.
2. The parametric stage forms `PSound` and `PSoundBounded`. They relate solution spaces through an
   explicit computed map.
3. The oracle interface for the primitive bounds and cancellation. Questions are computed at the
   level below; a "yes" answer is a checked witness; a "no" answer's correctness is a hypothesis
   (`OracleCorrect`), discharged by P10's induction on the tower level.
-/

namespace Risch.P9

open Polynomial Risch.Rde
open scoped Differential

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-! ## S28: the parametric problems -/

/-- **S28.** A vector of constants of `k`. -/
def IsConstVec {m : ℕ} (c : Fin m → k) : Prop := ∀ i, (c i)′ = 0

/-- **S28.** A solution of the parametric RDE (7.1), p.217: constants `c` and `y ∈ k(t)` with
`Dy + f·y = Σ cᵢ·gᵢ`. -/
def ParamRdeSol (η : k[X]) (f : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k) (c : Fin m → k)
    (y : RatFunc k) : Prop :=
  IsConstVec c ∧ (Δ η) y + f * y = ∑ i, algebraMap k (RatFunc k) (c i) * g i

/-- **S28.** The same with `a·Dq + b·q = Σ cᵢ·gᵢ` and `q ∈ k⟨t⟩` ((7.2)–(7.3), pp.219–220). -/
def ParamRdeSolSpecial (η a : k[X]) (b : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k)
    (c : Fin m → k) (q : RatFunc k) : Prop :=
  IsConstVec c ∧ HasSpecialDenom η q ∧
    φ a * (Δ η) q + b * q = ∑ i, algebraMap k (RatFunc k) (c i) * g i

/-- **S28.** The polynomial parametric problem (7.7), p.223: `p ∈ k[t]`, `deg p ≤ n`. -/
def PolyParamRdeSol (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ) (c : Fin m → k)
    (p : k[X]) : Prop :=
  IsConstVec c ∧ (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ a * (𝒟 η) p + b * p = ∑ i, C (c i) * q i

/-- **S28.** Limited integration (7.30), p.245: constants `c` and `v ∈ k(t)` with
`f = Dv + Σ cᵢ·wᵢ`. -/
def LimIntSol (η : k[X]) (f : RatFunc k) {m : ℕ} (w : Fin m → RatFunc k) (c : Fin m → k)
    (v : RatFunc k) : Prop :=
  IsConstVec c ∧ f = (Δ η) v + ∑ i, algebraMap k (RatFunc k) (c i) * w i

/-- **S28, oracle question (element form; P7.5 §10–11).** `α = m·β + z′` for `m ∈ ℤ`, `z ∈ k`.
Asked by RdeBoundDegreePrim (p.198) with `β = Dt`. -/
def IntLimIntSolvable (α β : k) : Prop := ∃ (m : ℤ) (z : k), α = (m : k) * β + z′

/-- **S28, oracle question.** `α = z′/z` for `z ∈ k*` (an element, not a radical: P8 review 2,
M-4; p.198, p.212). -/
def IsLogDerivElt (α : k) : Prop := ∃ z : k, z ≠ 0 ∧ α = z′ / z

/-! ## S29: parametric stage forms -/

/-- **S29, exact parametric stage.** The current problem's solutions are exactly the images, under
the computed map `T`, of the next problem's solutions. -/
def PSound {X X' : Type*} (Sol : X → Prop) (Sol' : X' → Prop) (T : X' → X) : Prop :=
  ∀ x, Sol x ↔ ∃ x', Sol' x' ∧ T x' = x

/-- **S29, bounded parametric stage** (as `Outcome.SoundBounded`). Every bounded solution is the
image of a bounded next solution, and every unbounded next solution maps to an unbounded current
one. -/
def PSoundBounded {X X' : Type*} (S Sinf : X → Prop) (S' S'inf : X' → Prop) (T : X' → X) : Prop :=
  (∀ x, S x → ∃ x', S' x' ∧ T x' = x) ∧ ∀ x', S'inf x' → Sinf (T x')

/-- `T` may **extend the parameters** (review M-1): the next problem's solution type can carry
new constants `d`, with `T (c, d) = (c, Σ dⱼ·hⱼ)` (ParamPolyRischDENoCancel1–2, the Liouvillian
case). `PSound` and `PSoundBounded` are stated for arbitrary `X, X'`, so nothing changes in their
shape. -/
theorem PSound.trans {X X' X'' : Type*} {Sol : X → Prop} {Sol' : X' → Prop} {Sol'' : X'' → Prop}
    {T : X' → X} {T' : X'' → X'} (h : PSound Sol Sol' T) (h' : PSound Sol' Sol'' T') :
    PSound Sol Sol'' (T ∘ T') := fun x => by
  rw [h x]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨x'', hx'', rfl⟩ := (h' x').mp hx'
    exact ⟨x'', hx'', rfl⟩
  · rintro ⟨x'', hx'', rfl⟩
    exact ⟨T' x'', (h' _).mpr ⟨x'', hx'', rfl⟩, rfl⟩

theorem PSoundBounded.trans {X X' X'' : Type*} {S Sinf : X → Prop} {S' S'inf : X' → Prop}
    {S'' S''inf : X'' → Prop} {T : X' → X} {T' : X'' → X'}
    (h : PSoundBounded S Sinf S' S'inf T) (h' : PSoundBounded S' S'inf S'' S''inf T') :
    PSoundBounded S Sinf S'' S''inf (T ∘ T') := by
  refine ⟨fun x hx => ?_, fun x'' hx'' => h.2 _ (h'.2 _ hx'')⟩
  obtain ⟨x', hx', rfl⟩ := h.1 x hx
  obtain ⟨x'', hx'', rfl⟩ := h'.1 x' hx'
  exact ⟨x'', hx'', rfl⟩

/-- **Constraint stability (review L-1)**: conjoining a predicate `Q` on the parameters is
preserved, when `T` keeps the parameters (`(T x').1 = π x'`). This is how LinearConstraints' and
the divide-by-`g` stage's constraints `Σ cᵢ rᵢ = 0` travel with the problem. -/
theorem PSound.constrain {C : Type*} {X X' : Type*} {Sol : X → Prop} {Sol' : X' → Prop}
    {T : X' → X} (h : PSound Sol Sol' T) (par : X → C) (par' : X' → C)
    (hT : ∀ x', par (T x') = par' x') (Q : C → Prop) :
    PSound (fun x => Sol x ∧ Q (par x)) (fun x' => Sol' x' ∧ Q (par' x')) T := fun x => by
  constructor
  · rintro ⟨hx, hq⟩
    obtain ⟨x', hx', rfl⟩ := (h x).mp hx
    exact ⟨x', ⟨hx', by rwa [← hT]⟩, rfl⟩
  · rintro ⟨x', ⟨hx', hq⟩, rfl⟩
    exact ⟨(h _).mpr ⟨x', hx', rfl⟩, by rwa [hT]⟩

theorem PSoundBounded.constrain {C : Type*} {X X' : Type*} {S Sinf : X → Prop}
    {S' S'inf : X' → Prop} {T : X' → X} (h : PSoundBounded S Sinf S' S'inf T) (par : X → C)
    (par' : X' → C) (hT : ∀ x', par (T x') = par' x') (Q : C → Prop) :
    PSoundBounded (fun x => S x ∧ Q (par x)) (fun x => Sinf x ∧ Q (par x))
      (fun x' => S' x' ∧ Q (par' x')) (fun x' => S'inf x' ∧ Q (par' x')) T := by
  refine ⟨fun x ⟨hx, hq⟩ => ?_, fun x' ⟨hx', hq⟩ => ⟨h.2 x' hx', by rwa [hT]⟩⟩
  obtain ⟨x', hx', rfl⟩ := h.1 x hx
  exact ⟨x', ⟨hx', by rwa [← hT]⟩, rfl⟩

/-! ## S30: the oracle interface -/

/-- **S30.** An oracle answer to `IntLimIntSolvable α β`: a checked witness, or "no". -/
inductive IntLimAns (k : Type*) where
  | yes (m : ℤ) (z : k)
  | no

/-- **S30.** What a correct answer means. "yes" is checked by substitution; "no" is the
hypothesis that the level-below pipeline (P10, by induction on the tower) discharges. -/
def IntLimAns.Correct (α β : k) : IntLimAns k → Prop
  | .yes m z => α = (m : k) * β + z′
  | .no => ¬ IntLimIntSolvable α β

/-- **S30.** An answer to `IsLogDerivElt α`. -/
inductive LogDerivAns (k : Type*) where
  | yes (z : k)
  | no

def LogDerivAns.Correct (α : k) : LogDerivAns k → Prop
  | .yes z => z ≠ 0 ∧ α = z′ / z
  | .no => ¬ IsLogDerivElt α

/-! ## Stage signatures (sketch; proofs in P9) -/

/-- **Parametric normal denominator (Thm 7.1.1, p.218; Cor. 7.1.1, p.219).** The witnesses are
P8's `SplitEv`/`GcdEv`, with `e` **any common multiple** of the denominators of the `gᵢ`
(quotients checked; minimality is not needed for soundness, since a larger `e` only enlarges `h`),
and **`e ≠ 0`** (review H-1: `e = 0` with zero quotients would pass and force `h = 1`; forgery F1).
`h = gcd(e_n, De_n)/gcd(c, Dc)` as in P8. An exact stage, mapping `q ↦ y = q/h`. -/
structure ParamNormalDenomEv (k : Type*) [Field k] (m : ℕ) where
  sd : SplitEv k
  e : k[X]
  qe : Fin m → k[X]
  se : SplitEv k
  c₀ : GcdEv k
  c₁ : GcdEv k
  c₂ : GcdEv k
  h : k[X]

def ParamNormalDenomEv.Check (η : k[X]) (f : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k)
    (ev : ParamNormalDenomEv k m) : Prop :=
  ev.e ≠ 0 ∧ ev.sd.Check η f.denom ∧ (∀ i, ev.e = (g i).denom * ev.qe i) ∧ ev.se.Check η ev.e ∧
    ev.c₀.Check ev.sd.dn ev.se.dn ∧ ev.c₁.Check ev.se.dn ((𝒟 η) ev.se.dn) ∧
    ev.c₂.Check ev.c₀.g ((𝒟 η) ev.c₀.g) ∧ ev.c₁.g = ev.h * ev.c₂.g

/-- **On the limited-integration path** (option 1) the check also requires a **monic** `h`, which
the invariant `b_final = 0` needs. -/
def ParamNormalDenomEv.CheckLI (η : k[X]) {m : ℕ} (g : Fin m → RatFunc k)
    (ev : ParamNormalDenomEv k m) : Prop :=
  ev.Check η 0 g ∧ ev.h.Monic

theorem paramNormalDenom_sound (η : k[X]) (f : RatFunc k) (hwn : IsWeaklyNormalized η f)
    {m : ℕ} (g : Fin m → RatFunc k) (ev : ParamNormalDenomEv k m) (hev : ev.Check η f g) :
    PSound (fun x : (Fin m → k) × RatFunc k => ParamRdeSol η f g x.1 x.2)
      (fun x : (Fin m → k) × RatFunc k => ParamRdeSolSpecial η (ev.sd.dn * ev.h)
        (φ (ev.sd.dn * ev.h) * f - φ (ev.sd.dn * (𝒟 η) ev.h))
        (fun i => φ (ev.sd.dn * ev.h ^ 2) * g i) x.1 x.2)
      (fun x => (x.1, x.2 / φ ev.h)) := sorry

/-- **S28.** A polynomial unknown with **rational** right sides: `a·Dp + b·p = Σ cᵢ·gᵢ` with
`p ∈ k[t]` and `gᵢ ∈ k(t)`. This is the problem between the special part and LinearConstraints
(review 2, H-1). -/
def PolyParamRdeSolR (η a b : k[X]) {m : ℕ} (g : Fin m → RatFunc k) (c : Fin m → k)
    (p : k[X]) : Prop :=
  IsConstVec c ∧ φ a * (Δ η) (φ p) + φ b * φ p = ∑ i, algebraMap k (RatFunc k) (c i) * g i

/-- **The parametric special part, primitive case (p.220), with rational `gᵢ`** (review 2, H-1): with
only constant special polynomials, `q ∈ k⟨t⟩` means `q ∈ k[t]`. The `gᵢ` are unchanged; only `b` must
be polynomial (on the limited-integration path `b = −Dh`). Exact, with `T (c, p) = (c, φ p)`. -/
theorem paramSpecial_prim (η a : k[X]) (b : k[X]) {m : ℕ} (g : Fin m → RatFunc k)
    (hsp : ∀ p : k[X], IsSpecialPoly η p → p ≠ 0 → p.natDegree = 0) :
    PSound (fun x : (Fin m → k) × RatFunc k => ParamRdeSolSpecial η a (φ b) g x.1 x.2)
      (fun x : (Fin m → k) × k[X] => PolyParamRdeSolR η a b g x.1 x.2)
      (fun x => (x.1, φ x.2)) := sorry

/-- **Linear constraints (Lemma 7.1.1, p.223).** For a polynomial left side and rational `gᵢ`,
with a common denominator `d` (witnessed, quotients checked) and the computed division
`d·gᵢ = d·qᵢ + rᵢ`, a solution forces `Σ cᵢ·rᵢ = 0`, and the problem becomes polynomial. The
constraint rows are the computed coefficients of the `rᵢ`. Exact, with `T = id`. -/
theorem linearConstraints_sound (η a b : k[X]) {m : ℕ} (g : Fin m → RatFunc k) (d : k[X])
    (hd : d ≠ 0) (qd : Fin m → k[X]) (hqd : ∀ i, d = (g i).denom * qd i)
    (q r : Fin m → k[X]) (hdiv : ∀ i, (g i).num * qd i = d * q i + r i)
    (hr : ∀ i, r i = 0 ∨ (r i).natDegree < d.natDegree) (c : Fin m → k) (p : k[X]) :
    (IsConstVec c ∧ φ a * (Δ η) (φ p) + φ b * φ p = ∑ i, algebraMap k (RatFunc k) (c i) * g i ↔
      IsConstVec c ∧ ∑ i, C (c i) * r i = 0 ∧ a * (𝒟 η) p + b * p = ∑ i, C (c i) * q i) := sorry

/-! **The primitive degree bound (RdeBoundDegreePrim, p.198; Lemmas 6.3.2–6.3.3)**, with
`Dt = η₀ ∈ k` not a derivative in `k`, which is regularity of the step (Thm 5.1.1). The
cancellation questions are **computed** from `(a, b)`:
* `α = −lc b/lc a` when `deg b = deg a − 1`;
* or, when `deg b = deg a`, first `α = −lc b/lc a` as a logarithmic derivative, then
  `β = −lc(a·Dz + b·z)/(z·lc a)`.

Their answers are the inputs `ans1`, `ans2`, with `Correct` hypotheses. -/
open Classical in
/-- RdeBoundDegreePrim (p.198), generalized to a right side of degree `≤ dc` (so that
ParamRdeBoundDegreePrim, p.228, is `dc = max deg qᵢ`). **`deg 0 = −∞` for `b`** (checklist
item 2, as for `boundBase`): the cancellation branches need `b ≠ 0`. A "yes" answer raises the
bound to its `m`; a "no" leaves it. -/
noncomputable def boundPrim (a b : k[X]) (dc : ℕ) (ans1 : IntLimAns k) (ansL : LogDerivAns k)
    (ans2 : IntLimAns k) : ℤ :=
  let da : ℤ := a.natDegree
  let db : ℤ := b.natDegree
  let n : ℤ := if b ≠ 0 ∧ db > da then max 0 (dc - db) else max 0 (dc - da + 1)
  if b ≠ 0 ∧ db = da - 1 then
    match ans1 with
    | .yes m _ => max n m
    | .no => n
  else if b ≠ 0 ∧ db = da then
    match ansL, ans2 with
    | .yes _, .yes m _ => max n m
    | _, _ => n
  else n

/-- **Lemma 6.3.3 with the bound (p.197)**: every solution of `a·Dq + b·q = c` with `deg c ≤ dc`
has `deg q ≤ boundPrim`, given correct answers to the computed questions. **Each answer
hypothesis is conditional on its branch** (review M-2(c)): `h1` only when `deg b = deg a − 1`, and
`hL`, `h2` only when `deg b = deg a`. -/
-- REVISED (P11a status 5, standing authorization): proved with `[CharZero k]` added to the
-- section; false in characteristic 2 (`Test/BoundPrimCex.lean`: `ZMod 2`, `q = t²`).
theorem boundPrim_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (a b c : k[X]) (ha : a ≠ 0)
    (dc : ℕ) (hc : c.natDegree ≤ dc)
    (ans1 : IntLimAns k)
    (h1 : b ≠ 0 → (b.natDegree : ℤ) = a.natDegree - 1 →
      ans1.Correct (-b.leadingCoeff / a.leadingCoeff) η₀)
    (ansL : LogDerivAns k)
    (hL : b ≠ 0 → b.natDegree = a.natDegree → ansL.Correct (-b.leadingCoeff / a.leadingCoeff))
    (ans2 : IntLimAns k) (h2 : b ≠ 0 → b.natDegree = a.natDegree → ∀ z, ansL = .yes z →
      ans2.Correct (-(a * (𝒟 (C η₀)) (C z) + b * C z).leadingCoeff / (z * a.leadingCoeff)) η₀)
    (q : k[X]) (hq : a * (𝒟 (C η₀)) q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ boundPrim a b dc ans1 ansL ans2 := sorry

/-- **ParamRdeBoundDegreePrim (p.228)**: the same bound for every parametric solution, with
`dc = max deg qᵢ`. -/
theorem boundPrim_param_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (a b : k[X]) (ha : a ≠ 0)
    {m : ℕ} (q : Fin m → k[X]) (dc : ℕ) (hdc : ∀ i, (q i).natDegree ≤ dc)
    (ans1 : IntLimAns k)
    (h1 : b ≠ 0 → (b.natDegree : ℤ) = a.natDegree - 1 →
      ans1.Correct (-b.leadingCoeff / a.leadingCoeff) η₀)
    (ansL : LogDerivAns k)
    (hL : b ≠ 0 → b.natDegree = a.natDegree → ansL.Correct (-b.leadingCoeff / a.leadingCoeff))
    (ans2 : IntLimAns k) (h2 : b ≠ 0 → b.natDegree = a.natDegree → ∀ z, ansL = .yes z →
      ans2.Correct (-(a * (𝒟 (C η₀)) (C z) + b * C z).leadingCoeff / (z * a.leadingCoeff)) η₀)
    (n : ℤ) (c : Fin m → k) (p : k[X]) (hp : PolyParamRdeSol (C η₀) a b q n c p) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ boundPrim a b dc ans1 ansL ans2 := sorry

/-- **Parametric SPDE step (Thm 7.1.2, p.230; ParSPDE, p.231)**, bounded, with
`T (c, p) = (c, a·p + Σ cᵢ·rᵢ)`. The witnesses are `(rᵢ, zᵢ)` with `qᵢ = a·zᵢ + b·rᵢ` and
`deg rᵢ < deg a`; `gcd(a, b) = 1` by a Bézout witness. -/
theorem parSpde_sound (η a b : k[X]) (ha : 0 < a.natDegree) (s t : k[X])
    (hst : s * a + t * b = 1) {m : ℕ} (q r z : Fin m → k[X])
    (hqr : ∀ i, q i = a * z i + b * r i) (hr : ∀ i, r i = 0 ∨ (r i).natDegree < a.natDegree)
    (n : ℤ) :
    PSoundBounded (fun x : (Fin m → k) × k[X] => PolyParamRdeSol η a b q n x.1 x.2)
      (fun x => ∃ n', PolyParamRdeSol η a b q n' x.1 x.2)
      (fun x : (Fin m → k) × k[X] =>
        PolyParamRdeSol η a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i)) (n - a.natDegree) x.1 x.2)
      (fun x => ∃ n', PolyParamRdeSol η a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i)) n' x.1 x.2)
      (fun x => (x.1, a * x.2 + ∑ i, C (x.1 i) * r i)) := sorry

/-- **Limited integration as a parametric RDE (Cor. 7.2.1, p.247)**: `f = Dv + Σ cᵢ·wᵢ` iff
`(c₀, −c) = (1, −c)` solves `Dv = c₀·f − Σ cᵢ·wᵢ`. -/
theorem limInt_iff_param (η : k[X]) (f : RatFunc k) {m : ℕ} (w : Fin m → RatFunc k)
    (c : Fin m → k) (v : RatFunc k) :
    LimIntSol η f w c v ↔ ParamRdeSol η 0 (Fin.cons f fun i => -w i) (Fin.cons 1 c) v := sorry

/-- The output of a terminal stage: a solution, "no", or a witness that failed its check. -/
inductive SolOut (A : Type*) where
  | sol (q : A)
  | no
  | reject

/-- A level-below RDE oracle (review M-2(a)): `rde γ = some s` claims `Ds + b·s = γ`, which **the
stage checks by substitution** (rejecting otherwise). Only `none` is assumed: -/
def RdeNoneCorrect (b : k) (rde : k → Option k) : Prop :=
  ∀ γ, rde γ = none → ¬ ∃ s : k, s′ + b * s = γ

/-- **Primitive cancellation (PolyRischDECancelPrim, p.212)** as one stage. `b ∈ k`, `Dt = η₀ ∈ k`.
Its inputs are:
* `ansb`, the answer to the computed question "`b = Dz/z`, `z ∈ k*`" (review M-2(b)). "yes" is
  checked, and the stage rejects otherwise.
* `intAns`, the answer to the integration question of the "yes" branch, "`z·c = Dp`,
  `p ∈ k[t]`, `deg p ≤ n`" (hypothesis 6, M-2(d)). `some p` is checked.
* `rde`, the level-below RDE oracle of the "no" branch. Each round's `some s` is checked.

The body (p.212's loop) is written in P9. -/
noncomputable def cancelPrimStage (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ) : SolOut k[X] := sorry

/-- **CancelPrim is correct** for every input whose "no" answers are correct. The three
"no"-type hypotheses are each **conditional on their branch**:
* (4) `hb`: `ansb = no ⇒ ¬ IsLogDerivElt b`;
* (5) `hrde`: in the "no" branch, every `none` is correct;
* (6) `hint`: in the "yes `z`" branch, `intAns = none` means there is no `p` with `D p = z·c`
  and `deg p ≤ n`. -/
theorem cancelPrimStage_spec (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ)
    (hb : ansb = .no → ¬ IsLogDerivElt b)
    (hrde : ansb = .no → RdeNoneCorrect b rde)
    (hint : ∀ z, ansb = .yes z → intAns = none →
      ¬ ∃ p : k[X], (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c) :
    match cancelPrimStage η₀ b ansb intAns rde c n with
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) q + C b * q = c
    | .no => ¬ PolyRdeSolvable (C η₀) 1 (C b) c n
    | .reject => True := sorry

/-! ## The level-below parametric RDE oracle (review M-1) -/

/-- **S30, the answer of a level-below parametric RDE** `Dy + b·y = Σ cᵢ·gᵢ` over `k`
(Bronstein's ParamRischDE output): a basis `f₁ … f_r ∈ k` and constraint rows `A` (constant
entries) on `(c, d) ∈ k^{m+r}`. The solutions are `y = Σ dⱼ fⱼ` with `A·(c, d) = 0`. The
witness `W` certifies the **sound** direction by a linear identity: the coefficient vector
`(−gᵢ ; Dfⱼ + b·fⱼ)` is `Wᵀ·A`. -/
structure ParamRdeAns (k : Type*) [Field k] (m : ℕ) where
  r : ℕ
  f : Fin r → k
  s : ℕ
  A : Fin s → Fin (m + r) → k
  W : Fin s → k

/-- The checked part: constant entries, and the coefficient identity. -/
def ParamRdeAns.Check (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m) : Prop :=
  (∀ l j, (ans.A l j)′ = 0) ∧
    ∀ j : Fin (m + ans.r), ∑ l, ans.W l * ans.A l j =
      Fin.addCases (fun i => -g i) (fun j' => (ans.f j')′ + b * ans.f j') j

/-- **The spanning contract** (the "no"-type hypothesis of this oracle, discharged by P10's
recursion): every solution lies in the span of the `fⱼ` under `A`. -/
def ParamRdeAns.Spans (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m) : Prop :=
  ∀ (c : Fin m → k) (y : k), IsConstVec c → y′ + b * y = ∑ i, c i * g i →
    ∃ d : Fin ans.r → k, IsConstVec d ∧ (∀ l, ∑ j, ans.A l j * Fin.append c d j = 0) ∧
      y = ∑ j, d j * ans.f j

/-- The sound direction holds for **any** passing answer. -/
theorem ParamRdeAns.sound (b : k) {m : ℕ} (g : Fin m → k) (ans : ParamRdeAns k m)
    (h : ans.Check b g) (c : Fin m → k) (d : Fin ans.r → k) (hc : IsConstVec c)
    (hd : IsConstVec d) (hA : ∀ l, ∑ j, ans.A l j * Fin.append c d j = 0) :
    (∑ j, d j * ans.f j)′ + b * ∑ j, d j * ans.f j = ∑ i, c i * g i := sorry

/-! ## Post-SPDE stages (review M-1; Bronstein pp.234–242) -/

/-- The output of the post-SPDE stages: polynomials `h₁ … h_r` and constant constraint rows on
`(c, d)`. The solutions are `q = Σ dⱼ hⱼ` with the rows vanishing (`T (c, d) = (c, Σ dⱼ hⱼ)`,
parameter-extending). -/
structure ParamPolyOut (k : Type*) [Field k] (m : ℕ) where
  r : ℕ
  h : Fin r → k[X]
  s : ℕ
  A : Fin s → Fin (m + r) → k

def ParamPolyOut.Sol {m : ℕ} (o : ParamPolyOut k m) (c : Fin m → k) (q : k[X]) : Prop :=
  ∃ d : Fin o.r → k, IsConstVec d ∧ (∀ l, ∑ j, o.A l j * Fin.append c d j = 0) ∧
    q = ∑ j, C (d j) * o.h j

/-- **ParamPolyRischDENoCancel1 (p.234)**: `b ≠ 0` and (`D = d/dt` or `deg b > max(0, δ − 1)`). All
computed, using ConstantSystem (P6) for the last step. -/
noncomputable def paramNoCancel1 (η b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ) :
    ParamPolyOut k m := sorry

theorem paramNoCancel1_spec (η b : k[X]) (hb : b ≠ 0)
    (hdom : IsDdt η ∨ (b.natDegree : ℤ) > max 0 (delta η - 1)) {m : ℕ} (q : Fin m → k[X])
    (n : ℤ) (c : Fin m → k) (p : k[X]) :
    PolyParamRdeSol η 1 b q n c p ↔ IsConstVec c ∧ (paramNoCancel1 η b q n).Sol c p := sorry

/-- **ParamPolyRischDENoCancel2 (p.238)**: `deg b < δ − 1` (`deg 0 = −∞`) and (`D = d/dt` or
`δ ≥ 2`). In its `b ∈ k` branch it calls the level-below parametric RDE (`oracle`). The
oracle's answer is checked (`ParamRdeAns.Check`); its spanning contract is a hypothesis. -/
noncomputable def paramNoCancel2 (η b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ)
    (oracle : k → (Fin m → k) → ParamRdeAns k m) : SolOut (ParamPolyOut k m) := sorry

theorem paramNoCancel2_spec (η b : k[X])
    (hdom : (b = 0 ∨ (b.natDegree : ℤ) < delta η - 1) ∧ (IsDdt η ∨ 2 ≤ delta η))
    {m : ℕ} (q : Fin m → k[X]) (n : ℤ) (oracle : k → (Fin m → k) → ParamRdeAns k m)
    (hspan : b.coeff 0 = 0 → ∀ g, (oracle 0 g).Spans 0 g) :
    match paramNoCancel2 η b q n oracle with
    | .sol o => ∀ c p, PolyParamRdeSol η 1 b q n c p ↔ IsConstVec c ∧ o.Sol c p
    | .no => False
    | .reject => True := sorry

/-- **The Liouvillian cancellation case (pp.241–242), on the limited-integration path**: `b = 0`
(the invariant above) and `t` primitive (`Dt = η₀ ∈ k`; review 2, L-1, `hη` restricted). Each
round equates the coefficients of `tⁿ`, giving the level-below problem `Dyₙ = Σ cᵢ·coeff(gᵢ, tⁿ)`
((7.22) with `b = 0`). Its parameter list grows each round. The answers are checked; the spanning
contract is a hypothesis **only for the queries the stage actually makes**
(`paramLiouvillianQueries`), and only for `b′ = 0`. -/
noncomputable def paramLiouvillian (η₀ : k) {m : ℕ} (q : Fin m → k[X]) (n : ℕ)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) : SolOut (ParamPolyOut k m) := sorry

/-- The level-below queries `paramLiouvillian` makes (computed). -/
noncomputable def paramLiouvillianQueries (η₀ : k) {m : ℕ} (q : Fin m → k[X]) (n : ℕ)
    (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M) : List (Σ M : ℕ, Fin M → k) := sorry

theorem paramLiouvillian_spec (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) {m : ℕ} (q : Fin m → k[X])
    (n : ℕ) (oracle : (M : ℕ) → (Fin M → k) → ParamRdeAns k M)
    (hspan : ∀ x ∈ paramLiouvillianQueries η₀ q n oracle, (oracle x.1 x.2).Spans 0 x.2) :
    match paramLiouvillian η₀ q n oracle with
    | .sol o => ∀ c p, PolyParamRdeSol (C η₀) 1 0 q n c p ↔ IsConstVec c ∧ o.Sol c p
    | .no => False
    | .reject => True := sorry

/-! ## Divide by `gcd(a, b)` (review L-1; p.231) -/

/-- **The divide-by-`g` stage**: with `g = gcd(a, b)` witnessed (`a ≠ 0`), and the computed division
`qᵢ = g·sᵢ + tᵢ` (`deg tᵢ < deg g`), the solutions are those of `(a/g)·Dp + (b/g)·p = Σ cᵢ sᵢ`
with the constraint `Σ cᵢ tᵢ = 0`. Exact, with `T = id`. -/
theorem divGcd_sound (η a b : k[X]) (ha : a ≠ 0) (G : GcdEv k) (hG : G.Check a b) {m : ℕ}
    (q sq tq : Fin m → k[X]) (hq : ∀ i, q i = G.g * sq i + tq i)
    (ht : ∀ i, tq i = 0 ∨ (tq i).natDegree < G.g.natDegree) (n : ℤ) (c : Fin m → k) (p : k[X]) :
    PolyParamRdeSol η a b q n c p ↔
      ∑ i, C (c i) * tq i = 0 ∧ PolyParamRdeSol η G.qa G.qb sq n c p := sorry

/-! ## The limited-integration path (review 2, M-1, option 1; Bronstein §7.2, pp.246–248)

On IntegratePrimitive's path every parametric problem has `f = 0` (limited integration). With
**monic** gcd and `h` witnesses, the post-SPDE `b` is `0` (the invariant below), so the recursion
stays in limited-integration form (`b′ = 0`) and needs no element log-derivative answer.
P9b moves to before P11. -/

omit [CharZero k] in
/-- `f = 0` is weakly normalized: the parametric normal denominator applies with no oracle. For
`f = 0` its `h` is `gcd(e_n, De_n)`, which is Thm 7.2.1's `h_n = gcd(c, dc/dt)` (with `D`; P8.6
L-1). -/
theorem isWeaklyNormalized_zero (η : k[X]) : IsWeaklyNormalized η 0 := by
  intro p hp _ _ hpd
  rw [RatFunc.denom_zero] at hpd
  exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit

/-- **The limited-integration bound (Cor. 7.2.1(ii), p.247; LimitedIntegrateReduce, p.248)**,
primitive case (`δ = 0`, no special polynomials, so `h_s = 1`). Every polynomial solution `p` of
`h·Dp − Dh·p = Σ cᵢ·(h²·gᵢ)` has `deg p ≤ deg h + max(0, 1 − μ)`, where `μ` is **any** lower bound
for `ν∞` of the nonzero `gᵢ` (computed as their minimum; a smaller `μ` only weakens the bound).
No oracle. -/
theorem limIntBound_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (h : k[X]) (hh : h ≠ 0)
    {m : ℕ} (g : Fin m → RatFunc k) (μ : ℤ)
    (hμ : ∀ i, g i ≠ 0 → μ ≤ ((g i).denom.natDegree : ℤ) - (g i).num.natDegree)
    (c : Fin m → k) (p : k[X])
    (hp : PolyParamRdeSolR (C η₀) h (-(𝒟 (C η₀)) h) (fun i => φ (h ^ 2) * g i) c p) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ h.natDegree + max 0 (1 - μ) := sorry

/-! ### The invariant `b_final = 0` (proved; the acceptance condition of option 1)

Track the **homogeneous solution** `p_hom` through the chain:
* it starts as `h` (normal denominator with `f = 0`: `a = h`, `b = −Dh`, and `h·Dh − Dh·h = 0`);
* divide-by-`g` keeps it (`invariant_divGcd`);
* an SPDE step divides it by `a` (`invariant_spde`; `c = 0` gives `r = 0`).

With monic witnesses it stays **monic**. At the end (`deg a = 0`, `a` monic, so `a = 1`),
`invariant_final` gives `b = 0`. -/

omit [CharZero k] in
/-- The homogeneous problem's solution at the start: `h·Dh + (−Dh)·h = 0`. -/
theorem invariant_init (η h : k[X]) : h * (𝒟 η) h + (-(𝒟 η) h) * h = 0 := by ring

omit [CharZero k] in
/-- **Divide by `g`** keeps the homogeneous solution, and keeps `a` monic when `a, g` are. -/
theorem invariant_divGcd (η a b : k[X]) (G : GcdEv k) (hG : G.Check a b) (ha : a ≠ 0)
    (p : k[X]) (hp : a * (𝒟 η) p + b * p = 0) :
    G.qa * (𝒟 η) p + G.qb * p = 0 ∧ (a.Monic → G.g.Monic → G.qa.Monic) := by
  obtain ⟨h1, h2, -⟩ := hG
  have hg0 : G.g ≠ 0 := by rintro h0; rw [h1, h0, zero_mul] at ha; exact ha rfl
  refine ⟨mul_left_cancel₀ hg0 ?_, fun ham hgm => ?_⟩
  · rw [mul_zero, ← hp, h1, h2]; ring
  · rw [h1] at ham
    exact hgm.of_mul_monic_left ham

omit [CharZero k] in
/-- **An SPDE step** divides the homogeneous solution by `a` (`gcd(a, b) = 1`), and keeps it
monic when `a` is. -/
theorem invariant_spde (η a b : k[X]) (ha0 : a ≠ 0) (s t : k[X]) (hst : s * a + t * b = 1)
    (p : k[X])
    (hp : a * (𝒟 η) p + b * p = 0) :
    ∃ p', p = a * p' ∧ a * (𝒟 η) p' + (b + (𝒟 η) a) * p' = 0 ∧
      (a.Monic → p.Monic → p'.Monic) := by
  -- `a ∣ b·p`, and `a, b` coprime
  have hdiv : a ∣ p := by
    have hcop : IsCoprime a b := ⟨s, t, hst⟩
    exact hcop.dvd_of_dvd_mul_left ⟨-(𝒟 η) p, by linear_combination hp⟩
  obtain ⟨p', rfl⟩ := hdiv
  refine ⟨p', rfl, ?_, fun ham hpm => ham.of_mul_monic_left hpm⟩
  apply mul_left_cancel₀ ha0
  rw [mul_zero, ← hp, implicitDeriv_mul]; ring

omit [CharZero k] in
/-- **The end of the chain** (primitive `t`, `Dt = η₀ ∈ k`): if `p` is monic and `Dp + b·p = 0`,
then `b = 0`. The top coefficient of `Dp` is `(lc p)′ = 0`, so `deg Dp < deg p ≤ deg(b·p)` unless
`b = 0`. -/
theorem invariant_final (η₀ : k) (b p : k[X]) (hp : p.Monic)
    (h : (𝒟 (C η₀)) p + b * p = 0) : b = 0 := by
  by_contra hb
  have hp0 : p ≠ 0 := hp.ne_zero
  set d := p.natDegree
  -- the coefficient of `t^d` in `Dp` is `(lc p)′ = 1′ = 0`
  have htop : ((𝒟 (C η₀)) p).coeff d = 0 := by
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self d), zero_mul,
      mul_zero, add_zero, show p.coeff d = 1 from hp, Derivation.map_one_eq_zero]
  have hle : ((𝒟 (C η₀)) p).natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_implicitDeriv_C, coeff_eq_zero_of_natDegree_lt hi,
      coeff_eq_zero_of_natDegree_lt (by omega : d < i + 1), map_zero, zero_mul, mul_zero, add_zero]
  have hbp : (b * p).natDegree = b.natDegree + d := natDegree_mul hb hp0
  have heq : (b * p) = -(𝒟 (C η₀)) p := by linear_combination h
  by_cases hD : (𝒟 (C η₀)) p = 0
  · rw [hD, neg_zero] at heq
    exact mul_ne_zero hb hp0 heq
  · have hlt : ((𝒟 (C η₀)) p).natDegree < d := by
      rcases Nat.lt_or_ge ((𝒟 (C η₀)) p).natDegree d with h1 | h1
      · exact h1
      · exfalso; apply hD
        have h2 : ((𝒟 (C η₀)) p).natDegree = d := le_antisymm hle h1
        rw [← leadingCoeff_eq_zero, leadingCoeff, h2, htop]
    have := congrArg natDegree heq
    rw [natDegree_neg, hbp] at this
    omega

/-- A step of the limited-integration chain on `(a, b)`: divide by a witnessed gcd, or one SPDE
step (Bézout witness for `gcd(a, b) = 1`). -/
inductive LIStep (k : Type*) [Field k] where
  | div (G : GcdEv k)
  | spde (s t : k[X])

/-- The step's effect on `(a, b)` (the right sides do not matter for the invariant). -/
noncomputable def LIStep.apply (η : k[X]) : LIStep k → k[X] × k[X] → k[X] × k[X]
  | .div G, _ => (G.qa, G.qb)
  | .spde _ _, (a, b) => (a, b + (𝒟 η) a)

/-- A step is valid with **monic** witnesses. -/
def LIStep.Valid : LIStep k → k[X] × k[X] → Prop
  | .div G, (a, b) => G.Check a b ∧ G.g.Monic
  | .spde s t, (a, b) => s * a + t * b = 1

/-- Run a list of steps. -/
noncomputable def runLI (η : k[X]) : List (LIStep k) → k[X] × k[X] → k[X] × k[X]
  | [], ab => ab
  | st :: rest, ab => runLI η rest (st.apply η ab)

/-- Every step of the list is valid at the point where it is applied. -/
def AllValid (η : k[X]) : List (LIStep k) → k[X] × k[X] → Prop
  | [], _ => True
  | st :: rest, ab => st.Valid ab ∧ AllValid η rest (st.apply η ab)

omit [CharZero k] in
/-- The invariant along a run: `a` monic, and a monic homogeneous solution exists. -/
theorem invariant_run (η : k[X]) :
    ∀ (L : List (LIStep k)) (ab : k[X] × k[X]), AllValid η L ab → ab.1.Monic →
      (∃ p : k[X], p.Monic ∧ ab.1 * (𝒟 η) p + ab.2 * p = 0) →
      (runLI η L ab).1.Monic ∧
        ∃ p : k[X], p.Monic ∧ (runLI η L ab).1 * (𝒟 η) p + (runLI η L ab).2 * p = 0
  | [], ab, _, ham, hp => ⟨ham, hp⟩
  | .div G :: rest, (a, b), ⟨⟨hG, hgm⟩, hrest⟩, ham, ⟨p, hpm, hp⟩ => by
    obtain ⟨hp', hm⟩ := invariant_divGcd η a b G hG ham.ne_zero p hp
    exact invariant_run η rest (G.qa, G.qb) hrest (hm ham hgm) ⟨p, hpm, hp'⟩
  | .spde s t :: rest, (a, b), ⟨hst, hrest⟩, ham, ⟨p, hpm, hp⟩ => by
    obtain ⟨p', rfl, hp', hm⟩ := invariant_spde η a b ham.ne_zero s t hst p hp
    exact invariant_run η rest (a, b + (𝒟 η) a) hrest ham ⟨p', hm ham hpm, hp'⟩

omit [CharZero k] in
/-- **The invariant `b_final = 0`** (option 1's acceptance condition). On the limited-integration
path over a primitive `t`, start from `(h, −Dh)` with `h` monic and apply any list of valid steps
with monic gcd witnesses. If `a` ends at `1`, then `b` ends at `0`. -/
theorem invariant_chain (η₀ : k) (h : k[X]) (hh : h.Monic) (L : List (LIStep k))
    (hL : AllValid (C η₀) L (h, -(𝒟 (C η₀)) h)) (hend : (runLI (C η₀) L (h, -(𝒟 (C η₀)) h)).1 = 1) :
    (runLI (C η₀) L (h, -(𝒟 (C η₀)) h)).2 = 0 := by
  obtain ⟨-, p, hpm, hp⟩ := invariant_run (C η₀) L (h, -(𝒟 (C η₀)) h) hL hh
    ⟨h, hh, invariant_init (C η₀) h⟩
  rw [hend, one_mul] at hp
  exact invariant_final η₀ _ p hpm hp

/-! ### The `n < 0` glue (review 2, L-1) -/

omit [CharZero k] in
/-- A negative bound leaves only `p = 0`, so the problem is the constraint `Σ cᵢ qᵢ = 0`. -/
theorem polyParam_neg (η a b : k[X]) {m : ℕ} (q : Fin m → k[X]) (n : ℤ) (hn : n < 0)
    (c : Fin m → k) (p : k[X]) :
    PolyParamRdeSol η a b q n c p ↔ IsConstVec c ∧ p = 0 ∧ ∑ i, C (c i) * q i = 0 := by
  constructor
  · rintro ⟨hc, hpn, hpe⟩
    have hp0 : p = 0 := by
      rcases hpn with h | h
      · exact h
      · omega
    subst hp0
    exact ⟨hc, rfl, by rw [← hpe]; simp⟩
  · rintro ⟨hc, rfl, hs⟩
    exact ⟨hc, Or.inl rfl, by rw [hs]; simp⟩

/-! ## Re-encoding the pipeline's output as a checked `ParamRdeAns` (review 2, M-2)

For the recursion, the level-below pipeline's result must be a `ParamRdeAns`. The composite map is
`y = (Σ cᵢ Rᵢ + Σ dⱼ Hⱼ)/h`. Its `c`-dependent part (ParSPDE's `Σ cᵢ rᵢ`) is re-encoded with new
parameters `d′ᵢ = cᵢ`, the block (7.18) of p.234, so that `f = (R/h; H/h)`. `W` is computed by
P6's `solve` on `Aᵀ·W = vec`. -/

/-- **Computing `W`**: `solve` either returns `W` with `Aᵀ·W = vec` (and the answer passes `Check`),
or a vector in `ker A` with `vec·y ≠ 0`. Since `A` is constant, that vector yields a constant one,
so the answer is genuinely unsound. -/
theorem findW_spec [DecidableEq k] {s n : ℕ} (A : Matrix (Fin s) (Fin n) k) (vec : Fin n → k) :
    match Risch.Linear.solve n s A.transpose vec with
    | .inl W => ∀ j, ∑ l, W l * A l j = vec j
    | .inr y => Matrix.mulVec A y = 0 ∧ dotProduct y vec ≠ 0 := sorry

/-- **The re-encoding stage**: from a pipeline whose solution set is `PSound` over
`T (c, d) = (c, (Σ cᵢ Rᵢ + Σ dⱼ Hⱼ)/h)` with constraint rows `A` (constant entries), the answer
with `f = (R/h; H/h)`, the rows `A` plus the block (7.18), and the computed `W` satisfies `Spans`.
It also satisfies `Check` whenever `findW` returns `.inl`. -/
theorem reencode_spans (b : k) {m r s : ℕ} (g : Fin m → k) (R : Fin m → k) (H : Fin r → k)
    (h : k) (hh : h ≠ 0) (A : Fin s → Fin (m + r) → k) (hA : ∀ l j, (A l j)′ = 0)
    (hsound : PSound (fun x : (Fin m → k) × k => IsConstVec x.1 ∧ x.2′ + b * x.2 = ∑ i, x.1 i * g i)
      (fun x : (Fin m → k) × (Fin r → k) => IsConstVec x.1 ∧ IsConstVec x.2 ∧
        ∀ l, ∑ j, A l j * Fin.append x.1 x.2 j = 0)
      (fun x => (x.1, (∑ i, x.1 i * R i + ∑ j, x.2 j * H j) / h))) :
    ∀ (c : Fin m → k) (y : k), IsConstVec c → y′ + b * y = ∑ i, c i * g i →
      ∃ (d' : Fin m → k) (d : Fin r → k), IsConstVec d' ∧ IsConstVec d ∧ d' = c ∧
        (∀ l, ∑ j, A l j * Fin.append c d j = 0) ∧
        y = ∑ i, d' i * (R i / h) + ∑ j, d j * (H j / h) := sorry

/-! ## Stages found by checklist item 5 (the IntegratePrimitive path trace, ADR P9.6) -/

/-- **The parametric base-case bound** (ParamRdeBoundDegreeBase, p.227): `D = d/dt` over `ℚ`,
`dc = max deg qᵢ`, all computed (P8's `boundBase` with `dc`). -/
theorem boundBase_param_sound (a b : ℚ[X]) (ha : a ≠ 0) {m : ℕ} (q : Fin m → ℚ[X]) (dc : ℕ)
    (hdc : ∀ i, (q i).natDegree ≤ dc) (c : Fin m → ℚ) (p : ℚ[X])
    (hp : a * derivative p + b * p = ∑ i, C (c i) * q i) :
    p = 0 ∨ (p.natDegree : ℤ) ≤ boundBase a b (X ^ dc) := sorry

/-- **The parametric RDE over the constant field** (the bottom of the recursion): with the zero
derivation, `Dy + b·y = Σ cᵢ gᵢ` is the linear equation `b·y = Σ cᵢ gᵢ`, solved by linear
algebra (P6). Its answer is computed and both directions are proved, so there is no hypothesis. -/
theorem paramRde_constField (b : ℚ) {m : ℕ} (g : Fin m → ℚ) :
    ∃ ans : ParamRdeAns ℚ m, (letI : Differential ℚ := ⟨0⟩; ans.Check b g ∧ ans.Spans b g) := sorry

/-- **From limited integration to the integer question** (the glue for `IntLimAns`). If
`α = c·β + z′` with a constant `c` (from LimitedIntegrate w.r.t. `β`), the `c` is unique when `β`
is not a derivative. Then `IntLimIntSolvable α β ⇔ c ∈ ℤ`. -/
theorem intLim_of_limInt (α β : k) (hβ : ∀ v : k, v′ ≠ β) (c z : k) (hc : c′ = 0)
    (h : α = c * β + z′) : IntLimIntSolvable α β ↔ ∃ m : ℤ, c = m := sorry

/-! ## Pre-sign-off checklist, item 2: degenerate settings, machine-checked -/

section Degenerate

/-- The trivial solution `c = 0`, `y = 0` always exists, so there is no parametric "no". -/
example (η : k[X]) (f : RatFunc k) {m : ℕ} (g : Fin m → RatFunc k) :
    ParamRdeSol η f g 0 0 :=
  ⟨fun _ => by simp, by simp⟩

/-- With no parameters (`m = 0`), the problem is the homogeneous RDE. -/
example (η : k[X]) (f y : RatFunc k) (c : Fin 0 → k) :
    ParamRdeSol η f Fin.elim0 c y ↔ (Δ η) y + f * y = 0 := by
  simp [ParamRdeSol, IsConstVec]

/-- Limited integration with no parameters is integration in `k(t)`. -/
example (η : k[X]) (f v : RatFunc k) (c : Fin 0 → k) :
    LimIntSol η f Fin.elim0 c v ↔ f = (Δ η) v := by
  simp [LimIntSol, IsConstVec]

/-- `0` is the logarithmic derivative of an element (`z = 1`): CancelPrim with `b = 0` takes the
integration branch. -/
example : IsLogDerivElt (0 : k) := ⟨1, one_ne_zero, by simp⟩

/-- `β = 0`: the bound question becomes "is `α` a derivative". -/
example (α : k) : IntLimIntSolvable α 0 ↔ ∃ z : k, α = z′ := by
  simp [IntLimIntSolvable]

/-- `b = 0` in the primitive bound: the `deg 0 = −∞` convention gives `max(0, dc − deg a + 1)`. -/
example (a : k[X]) (dc : ℕ) (ans1 : IntLimAns k) (ansL : LogDerivAns k) (ans2 : IntLimAns k) :
    boundPrim a 0 dc ans1 ansL ans2 = max 0 ((dc : ℤ) - a.natDegree + 1) := by
  simp [boundPrim]

end Degenerate

section DegenerateQ
open scoped Risch

/-- Non-constant parameters are excluded: over `ℚ(x)`, `c = x` is not a constant vector. -/
example : ¬ IsConstVec (k := RatFunc ℚ) (fun _ : Fin 1 => RatFunc.X) := fun h => by
  have := h 0
  rw [deriv_X] at this
  exact one_ne_zero this

/-- The regularity hypothesis `hη₀` of the primitive bound is not vacuous: over `ℚ(x)`, `Dt = 1`
is a derivative (`x′ = 1`), so `t` with `Dt = 1` is irregular (`t − x` is constant) and is
excluded. -/
example : ¬ ∀ v : RatFunc ℚ, v′ ≠ 1 := fun h => h RatFunc.X deriv_X

end DegenerateQ

/-! ## Review forgeries, permanent

**F1** (H-1): the zero common multiple is rejected. The v1 statement was false on it: `y = 1/x`
solves, and no preimage exists. **F2** (M-2): a false "no" gives a wrong bound; the "yes" control
gives `2`. **`yes_unique`**: a passing "yes" witness pins `m` (Lemma 6.3.2). -/

section F1
open scoped Risch

local notation "ψ" => algebraMap ℚ[X] (RatFunc ℚ)

lemma F1_D (p : ℚ[X]) : Differential.implicitDeriv (1 : ℚ[X]) p = derivative p := by
  ext i
  simp [Differential.implicitDeriv]
  rfl

noncomputable def F1g : Fin 1 → RatFunc ℚ := fun _ => -(ψ (X ^ 2))⁻¹

noncomputable def F1ev : ParamNormalDenomEv ℚ 1 :=
  ⟨⟨1, 1, 1, 1, 1, 1, 1, 0, 0⟩, 0, fun _ => 0, ⟨0, 1, 1, 1, 1, 1, 1, 0, 0⟩,
    ⟨1, 1, 1, 1, 0⟩, ⟨1, 1, 0, 1, 0⟩, ⟨1, 1, 0, 1, 0⟩, 1⟩

/-- **F1 is now rejected**: `e = 0` fails `e ≠ 0`, and the `d_s = 0` split fails `SplitEv.Check`
(P8 hardening). -/
theorem F1_rejected : ¬ F1ev.Check (1 : ℚ[X]) 0 F1g := fun h => h.1 rfl

theorem F1_split_rejected : ¬ F1ev.se.Check (1 : ℚ[X]) 0 := fun h => h.2.2.2.2.2 rfl

theorem F1_hwn : IsWeaklyNormalized (k := ℚ) 1 0 := by
  intro p hp _ _ hpd
  rw [RatFunc.denom_zero] at hpd
  exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit

lemma F1_hX : (ψ (X : ℚ[X])) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact X_ne_zero

theorem F1_sol : ParamRdeSol (k := ℚ) 1 0 F1g (fun _ => 1) (ψ X)⁻¹ := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [Derivation.leibniz_inv, monomialDerivation_algebraMap_eq_implicitDeriv,
    Differential.implicitDeriv_X]
  simp only [map_one, smul_eq_mul, mul_one, zero_mul, add_zero, Fin.sum_univ_one, F1g, map_pow]
  have := F1_hX
  field_simp

lemma F1_denom : ((ψ X)⁻¹ : RatFunc ℚ).denom = X := by
  have h := RatFunc.associated_denom_inv F1_hX
  rw [RatFunc.num_algebraMap] at h
  exact Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) monic_X h

/-- The next problem has no preimage of `(1, 1/x)`: its `q` would be `1/x`, not in `k⟨t⟩`. -/
theorem F1_no_preimage :
    ¬ ∃ x' : (Fin 1 → ℚ) × RatFunc ℚ,
      ParamRdeSolSpecial (1 : ℚ[X]) (F1ev.sd.dn * F1ev.h)
        (ψ (F1ev.sd.dn * F1ev.h) * 0 - ψ (F1ev.sd.dn * Differential.implicitDeriv 1 F1ev.h))
        (fun i => ψ (F1ev.sd.dn * F1ev.h ^ 2) * F1g i) x'.1 x'.2 ∧
      (x'.1, x'.2 / ψ F1ev.h) = ((fun _ => 1 : Fin 1 → ℚ), (ψ X)⁻¹) := by
  rintro ⟨⟨c, q⟩, ⟨-, hsp, -⟩, hT⟩
  simp only [F1ev, map_one, div_one, Prod.mk.injEq] at hT
  obtain ⟨-, rfl⟩ := hT
  unfold HasSpecialDenom IsSpecialPoly at hsp
  rw [F1_denom, F1_D, derivative_X] at hsp
  exact absurd (isUnit_of_dvd_one hsp) not_isUnit_X


end F1

section F2
open scoped Risch

local notation "η₀" => (RatFunc.X : RatFunc ℚ)⁻¹

noncomputable def F2b : (RatFunc ℚ)[X] := C (-2 * η₀)

theorem F2_question_yes : IntLimIntSolvable (-F2b.leadingCoeff / (X : (RatFunc ℚ)[X]).leadingCoeff) η₀ :=
  ⟨2, 0, by simp [F2b]⟩

theorem F2_sol : (X : (RatFunc ℚ)[X]) * (Differential.implicitDeriv (C η₀)) (X ^ 2) + F2b * X ^ 2 = 0 := by
  rw [Derivation.leibniz_pow, Differential.implicitDeriv_X, F2b]
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, map_mul, map_neg,
    map_ofNat]
  ring

lemma F2_hb : (C (-2 * η₀) : (RatFunc ℚ)[X]) ≠ 0 := by simp [RatFunc.X_ne_zero]

lemma F2_deg : (C (-2 * η₀) : (RatFunc ℚ)[X]).natDegree = 0 := natDegree_C _

theorem F2_bound_no : boundPrim (X : (RatFunc ℚ)[X]) F2b 0 .no .no .no = 0 := by
  simp only [boundPrim, F2b, F2_deg, natDegree_X, ne_eq, F2_hb, not_false_eq_true, true_and]
  norm_num

/-- The conclusion of `boundPrim_sound` fails for the false "no". -/
theorem F2_wrong : ¬ ((X ^ 2 : (RatFunc ℚ)[X]) = 0 ∨
    ((X ^ 2 : (RatFunc ℚ)[X]).natDegree : ℤ) ≤ boundPrim (X : (RatFunc ℚ)[X]) F2b 0 .no .no .no) := by
  rw [F2_bound_no]; simp

/-- With the correct "yes" answer the bound is `2`, and `q = t²` is within it (control). -/
theorem F2_bound_yes : boundPrim (X : (RatFunc ℚ)[X]) F2b 0 (.yes 2 0) .no .no = 2 := by
  simp only [boundPrim, F2b, F2_deg, natDegree_X, ne_eq, F2_hb, not_false_eq_true, true_and]
  norm_num

end F2

/-- A passing "yes" witness pins `m` (Lemma 6.3.2). -/
theorem yes_unique (α β : k) (hβ : ∀ v : k, v′ ≠ β) (m m' : ℤ) (z z' : k)
    (h : α = (m : k) * β + z′) (h' : α = (m' : k) * β + z'′) : m = m' := by
  by_contra hne
  have hk : ((m : k) - m') ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hne (Int.cast_injective h)
  apply hβ (((m : k) - m')⁻¹ * (z' - z))
  have hc : ((m : k) - m')′ = 0 := by simp
  have hcinv : (((m : k) - m')⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, hc, smul_zero]
  have key : z'′ - z′ = ((m : k) - m') * β := by linear_combination h - h'
  rw [Derivation.leibniz, hcinv, smul_zero, add_zero, smul_eq_mul, map_sub, key,
    inv_mul_cancel_left₀ hk]

/-! ## Checklist item 2: degenerate witnesses, machine-checked -/

section DegenerateWitness

/-- `LogDerivAns.yes 0` is never correct: the witness must be nonzero. -/
example (α : k) : ¬ (LogDerivAns.yes (0 : k)).Correct α := fun h => h.1 rfl

/-- An empty parametric answer (`r = 0`, no rows) passes the check only when every `gᵢ` is `0`. -/
example {m : ℕ} (b : k) (g : Fin m → k)
    (h : (⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩ : ParamRdeAns k m).Check b g) : ∀ i, g i = 0 := by
  intro i
  have := h.2 (Fin.castAdd 0 i)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.addCases_left] at this
  exact neg_eq_zero.mp this.symm

/-- The divide-by-`g` stage needs `a ≠ 0`. For `a = b = 0`, `GcdEv` forces `g = 0` (Bézout) while
its quotients are free (as in P8's S1). -/
example (G : GcdEv k) (h : G.Check 0 0) : G.g = 0 := by
  obtain ⟨-, -, hst⟩ := h; simpa using hst.symm

end DegenerateWitness

end Risch.P9
```

### `E2E.lean`

```lean
import Risch

/-!
# P9 end-to-end path test (checklist item 5): the limited integration of `∫ log(log x)`

IntegratePrimitivePolynomial on `t₂ = log t₁`, `t₁ = log x`, calls
`LimitedIntegrate(1, Dt₂ = 1/(x·t₁))` over `K = ℚ(x)(t₁)`: find `v ∈ K` and a constant `c` with
`1 = Dv + c·(1/(x t₁))`. The honest answer is `v = x`, `c = 0`. In parametric form (`f = 0`):
`Dv = c₀·1 + c₁·(−1/(x t₁))` with `c₀ = 1`.

The run, stage by stage (each stage's check and computed next problem are executed):
1. **parametric normal denominator** (`f = 0`, monic `h`): `e = t₁`, `h = gcd(t₁, Dt₁) = 1`, giving
   `a = 1`, `b = 0`;
2. **special part, primitive** (rational `gᵢ`; `b` polynomial);
3. **LinearConstraints**: `d = t₁`, `q = (1, 0)`, `r = (0, −1/x)`, so the row `c₁·(−1/x) = 0`;
4. **limited-integration bound** (Cor. 7.2.1): `μ = 0`, `N = 1`;
5. **divide-by-g / SPDE**: `a = 1` already, so no step; **the invariant** `b = 0` holds;
6. **Liouvillian rounds** (`b = 0`, primitive), with level-below queries over `ℚ(x)`:
   - `n = 1`: query `Dy₁ = c·(0, 0)`, answer `f = (1)`;
   - `n = 0`: query `Dy₀ = c·(1, 0, −1/x)`, whose answer is **computed by running the level-0
     pipeline** (normal denominator, LinearConstraints, bound, ParamNoCancel2 with `D = d/dt`,
     the constant-field hand-back, re-encoding with block (7.18), and `W` by P6's `solve`), and
     checked by `ParamRdeAns.Check`;
7. **ConstantSystem** (P6) on all the rows: `c₁ = 0`, `d₁ = 0`, `e₁ = c₀`. With `c₀ = 1`,
   `v = x + e₂`, and `Dv = 1`.
-/

namespace Risch.P9E2E

open Risch CompPoly CPolynomial Risch.Poly Risch.Linear
open scoped Differential

section Generic
variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

def gcdCheck (a b g qa qb s t : Poly K) : Bool :=
  a == g * qa && b == g * qb && s * a + t * b == g

def splitCheck (η d ds dn s qs : Poly K) (N : ℕ) (qn u v w : Poly K) : Bool :=
  d == ds * dn && dn == s * qs && s ^ N == dn * qn && u * s + v * polyDM η s == 1 &&
    polyDM η ds == ds * w && ds != 0

/-- `ν∞(x) = deg den − deg num` for `x ≠ 0`. -/
def nuInf (x : RatFn K) : ℤ := (x.den.natDegree : ℤ) - x.num.natDegree

/-- LinearConstraints (Lemma 7.1.1): divide `num gᵢ · qdᵢ` by `d`; the rows are the coefficients
of the remainders. -/
def linCons (d : Poly K) (g : List (RatFn K)) (qd : List (Poly K)) :
    List (Poly K) × List (Poly K) :=
  let pairs := (g.zip qd).map fun (gi, qi) => ((gi.num * qi) / d, (gi.num * qi) % d)
  (pairs.map Prod.fst, pairs.map Prod.snd)

def rowsOf {n : ℕ} (r : Fin n → Poly K) (deg : ℕ) : List (Eqn K n) :=
  (List.range (deg + 1)).map fun j => (fun i => (r i).coeff j, 0)

/-- The `ParamRdeAns.Check` identity for `b`, `g`, a basis `f`, rows `A`, and `W`. -/
def ansCheck {m r s : ℕ} (b : K) (g : Fin m → K) (f : Fin r → K) (A : Fin s → Fin (m + r) → K)
    (W : Fin s → K) : Bool :=
  (List.finRange s).all (fun l => (List.finRange (m + r)).all fun j => (A l j)′ == 0) &&
  (List.finRange (m + r)).all fun j =>
    (List.finRange s).foldl (fun acc l => acc + W l * A l j) 0 ==
      Fin.addCases (fun i => -g i) (fun j' => (f j')′ + b * f j') j

end Generic

/-! ## Level 1: `K = ℚ(x)(t₁)`, coefficients in `k = ℚ(x)`, `Dt₁ = 1/x` -/

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

abbrev k := Frac ℚ

def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body

def x : k := Frac.X
def Q (l : List k) : Poly k := CPolynomial.ofArray l.toArray
def mkk (a b : Poly k) : RatFn k := if h : b = 0 then 0 else ⟨a, b, h⟩
def ηlog : Poly k := Q [1 / x]

/-- The right sides `g = (1, −1/(x t₁))`. -/
def g1 : List (RatFn k) := [mkk (Q [1]) (Q [1]), mkk (Q [-1 / x]) (Q [0, 1])]

/-! ### Stage 1: parametric normal denominator, `f = 0`, monic witnesses -/
-- `e = t₁` is a common multiple: `den g₁ = 1`, `den g₂ = t₁` (quotients `t₁`, `1`); `e ≠ 0`
#guard withDx (Q [0, 1] == (g1.getD 0 0).den * Q [0, 1] && Q [0, 1] == (g1.getD 1 0).den * Q [1] && Q [0, 1] != 0)
-- split `e = 1·t₁`, `t₁` normal (`0·t₁ + x·(1/x) = 1`)
#guard withDx (splitCheck ηlog (Q [0, 1]) 1 (Q [0, 1]) (Q [0, 1]) 1 1 1 0 (Q [x]) 0)
-- `h = gcd(t₁, Dt₁) = 1`, monic; `c₀ = gcd(1, t₁) = 1`, `c₂ = 1`
#guard withDx (gcdCheck (Q [0, 1]) (polyDM ηlog (Q [0, 1])) 1 (Q [0, 1]) (Q [1 / x]) 0 (Q [x]) &&
  (1 : Poly k).leadingCoeff == 1)
-- next problem: `a = h = 1`, `b = −Dh = 0`, right sides `h²·g = g`
#guard withDx (polyDM ηlog 1 == 0)

/-! ### Stage 2: special part (primitive): `b = 0` is polynomial; `gᵢ` stay rational -/

/-! ### Stage 3: LinearConstraints, `d = t₁` -/
#guard withDx (let (q, r) := linCons (Q [0, 1]) g1 [Q [0, 1], Q [1]]
  q == [Q [1], 0] && r == [0, Q [-1 / x]])
-- the row `c₁·(−1/x) = 0` (coefficient of `t₁⁰`)
def topRows : List (Eqn k 5) := withDx [(![0, -1 / x, 0, 0, 0], 0)]

/-! ### Stage 4: the limited-integration bound (Cor. 7.2.1): `μ = min(0, 1) = 0`, `N = 0 + 1 = 1` -/
#guard withDx (min (nuInf (g1.getD 0 0)) (nuInf (g1.getD 1 0)) == 0 &&
  ((1 : Poly k).natDegree : ℤ) + max (0 : ℤ) (1 - min (nuInf (g1.getD 0 0)) (nuInf (g1.getD 1 0))) == 1)

/-! ### Stage 5: divide-by-g / SPDE: `a = 1`, so no step; the invariant `b = 0` holds -/
#guard withDx ((1 : Poly k) == 1 && (0 : Poly k) == 0)

/-! ### Stage 6: Liouvillian rounds (`b = 0`, `Dt₁ = 1/x`), polynomial right sides `q = (1, 0)` -/
-- round `n = 1`: coefficients of `t₁¹` are `(0, 0)`; level-below answer `f = (1)`, no rows
#guard withDx ((Q [1]).coeff 1 == 0 && (0 : Poly k).coeff 1 == 0 &&
  ansCheck (K := k) (m := 2) (r := 1) (s := 0) 0 ![0, 0] ![1] Fin.elim0 Fin.elim0)
-- substituting `q = d₁·t₁ + h′` extends the right sides by `−D(1·t₁) = −1/x` (parameters `c₀, c₁, d₁`)
#guard withDx (polyDM ηlog (Q [0, 1]) == Q [1 / x])
-- round `n = 0`: coefficients of `t₁⁰` are `(1, 0, −1/x)`: the level-below query over `ℚ(x)`

/-! ### The level-below query over `ℚ(x)`, by the level-0 pipeline (`t = x` over `ℚ`, `η = 1`)

Query: `y′ = c₀·1 + c₁·0 + d₁·(−1/x)`. -/

section Level0
local instance : Differential ℚ := ⟨zeroDer⟩
def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩
def η0 : Poly ℚ := P [1]
def g0 : List (RatFn ℚ) := [mk (P [1]) 1, 0, mk (P [-1]) (P [0, 1])]

-- normal denominator: `e = x`, split `1·x` (`0·x + 1·1 = 1`), `h = gcd(x, 1) = 1` monic
#guard splitCheck η0 (P [0, 1]) 1 (P [0, 1]) (P [0, 1]) 1 1 1 0 1 0
#guard gcdCheck (P [0, 1]) (polyDM η0 (P [0, 1])) 1 (P [0, 1]) 1 0 1
-- LinearConstraints with `d = x`: `q = (1, 0, 0)`, `r = (0, 0, −1)`, so the row `d₁ = 0`
#guard (let (q, r) := linCons (P [0, 1]) g0 [P [0, 1], P [0, 1], P [1]]
  q == [P [1], 0, 0] && r == [0, 0, P [-1]])
-- bound: `μ = 0`, `N = 1`
#guard min (nuInf (g0.getD 0 0)) (nuInf (g0.getD 2 0)) == 0
-- ParamPolyRischDENoCancel2, `D = d/dt`, `b = 0`, `n = 1`: `sᵢ = coeff(qᵢ, 0)/(1·1)`, `hᵢ = sᵢ·x`
#guard (let h := [P [1], 0, 0].map fun qi => CPolynomial.C (qi.coeff 0) * P [0, 1]
  h == [P [0, 1], 0, 0] &&
    ((([P [1], 0, 0].zip h).map fun (qi, hi) => qi - polyDM η0 hi).all fun r => r == 0))
-- the `b ∈ k` hand-back (`b = 0`) over the constants: `paramRde_constField`, basis `(1)`
-- re-encoding (block (7.18)): basis `f = (x, 0, 0, 1)` on parameters `(c₀, c₁, d₁ ; e₀, e₁, e₂, e₃)`,
-- rows `eᵢ − cᵢ = 0` (i = 0, 1, 2) and the LinearConstraints row `−d₁ = 0`
end Level0

/-- **The re-encoding (block (7.18), p.234), computed.** With `m` original parameters and the
basis `(h₁ … h_m, 1)`, the rows are `eᵢ − cᵢ = 0` (the block) followed by the LinearConstraints
rows, padded with zeros on the new parameters. -/
def reencodeRows (lcRows : List (Fin 3 → k)) : List (Fin (3 + 4) → k) :=
  ((List.finRange 3).map fun i =>
    Fin.addCases (motive := fun _ => k) (fun i' => if i' = i then -1 else 0)
      (fun j => if (j : ℕ) = i then 1 else 0)) ++
  lcRows.map fun row => Fin.addCases (motive := fun _ => k) row (fun _ => 0)

-- the level-0 answer, transported to `k = ℚ(x)`: `W` is computed by `solve` on `Aᵀ·W = vec`
def ansA : Fin 4 → Fin (3 + 4) → k :=
  ![![-1, 0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 1, 0, 0], ![0, 0, -1, 0, 0, 1, 0], ![0, 0, -1, 0, 0, 0, 0]]
def ansF : Fin 4 → k := withDx ![x, 0, 0, 1]
def gq : Fin 3 → k := withDx ![1, 0, -1 / x]
def vecQ : Fin 7 → k := withDx (Fin.addCases (motive := fun _ => k) (fun i => -gq i) (fun j => (ansF j)′))
def ansW : Option (Fin 4 → k) := withDx
  (match solve 7 4 (Matrix.transpose ansA) vecQ with
  | .inl W => some W
  | .inr _ => none)
-- the re-encoding computes exactly these rows (the LinearConstraints row is `−d₁ = 0`)
#guard withDx (reencodeRows [![0, 0, -1]] == (List.finRange 4).map ansA)
#guard withDx (match ansW with
  | some W => ansCheck (m := 3) (r := 4) (s := 4) 0 gq ansF ansA W
  | none => false)

/-! ### Stage 7: ConstantSystem on all the rows

Unknowns `(c₀, c₁, d₁, e₀, e₁)` (`e₂, e₃` free and omitted): the top row `c₁·(−1/x) = 0` and the
level-0 rows `e₀ − c₀ = 0`, `e₁ − c₁ = 0`, `−d₁ = 0`. ConstantSystem makes them constant. Its
kernel is `c₁ = 0`, `d₁ = 0`, `e₀ = c₀`, `e₁ = 0`, one-dimensional. With `c₀ = 1`: `v = e₀·x + …`,
so `v = x` (up to a constant), `c = c₁ = 0`. -/
def allRows : List (Eqn k 5) := withDx
  (topRows ++ [(![-1, 0, 0, 1, 0], 0), (![0, -1, 0, 0, 1], 0), (![0, 0, -1, 0, 0], 0)])
def toMat {n : ℕ} (E : List (Eqn k n)) : Matrix (Fin E.length) (Fin n) k := fun i => (E.get i).1
#guard withDx ((constantSystem allRows).all fun e => (List.finRange 5).all fun j => (e.1 j)′ == 0)
#guard withDx (let K := kernel _ 5 (toMat (constantSystem allRows))
  K.length == 1 && K.all fun v => v 1 == 0 && v 2 == 0 && v 4 == 0 && v 3 == v 0 && v 0 != 0)
-- and the recovered `v = x` solves the limited integration: `Dx = 1 = 1 − 0·(1/(x t₁))`
#guard withDx (polyDM ηlog (Q [x]) == Q [1])

end Risch.P9E2E
```

## Appendix H: the P10 draft, v5 (`~/scratch/p10/Draft.lean`) and the P10b checklist files

v1 (reviewed), v2, v3 and v4 (reviewed) are kept as `~/scratch/p10/Draft-v1.lean` … `Draft-v4.lean`.

*v0.4 review L-2 (2026-11-03):* `gcdEv_check_map` below is **withdrawn**, superseded by
`GcdEvX.check_map`.

### `~/scratch/p10/Draft.lean` (v5)

```lean
import Risch

/-!
# ADR 0005, P10 draft (for sign-off): IntegratePrimitive on log towers and the top-level run

**v5 (2026-11-03): revised after the P10b review (`notes/reviews/2026-11-03-p10b.md`): H-1 failure
channel, M-1 per-root-sum lemma, M-2 queries/`oracleL`/chain, M-3 rescaling and residue
normalization, L-1, L-2, L-3, L-4.**

**v4 (2026-11-03): every per-stage agreement lemma stated (section `StageAgreement`, A0–A25).**

**v3 (2026-11-03): `LStateX.next` has a body and `next_agree` is proved (P10b checklist).**

**v2, revised after the P10 design review** (`notes/reviews/2026-11-03-p10.md`): row 7 restated on
`Lvl` for the executable answer, with round agreement (H-1); `W` existence (M-1); the resultant
agreement (M-2); `hasElemAny_sub_logDeriv` (M-3 (b)); S14′ computable, squarefree via a Bézout
witness, `R(0) ≠ 0`, `deg R ≥ 1`, meaning over distinct roots (L-3, L-4); `checkTowerIntegral_up`
(M-3 (c)); array-based elimination (lead's P10a.1). `paramAnsModel` (v1) is withdrawn.

Statements elaborated against the library; proofs `sorry`. Model-level stage lemmas are over a
generic `k` with `RatFunc k` (as in P8–P9); the run is on `Lvl n` and is tied to the model by
witness transfer through `emb`.
-/

namespace Risch.P10

open Polynomial Risch.Poly
open scoped Differential

universe u

section Stages

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "𝒟" η => Differential.implicitDeriv η

/-- **Thm 5.8.1, the "no" exit (p.158).** `t` primitive (`Dt = η₀`, not a derivative), constants
algebraically closed, no new constants. If `deg p = m > 0` and LimitedIntegrate(`lc p`, `Dt`)
has no solution (`lc p = Db + c·Dt`, `b ∈ k`, `c` constant), then `p` has no elementary integral
over `k(t)`. -/
theorem ipp_no (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (hC : ConstantsAlgClosed k)
    (hnc : ModelNoNewConstants (C η₀)) (p : k[X]) (hm : 0 < p.natDegree)
    (hli : ¬ ∃ b c : k, c′ = 0 ∧ p.leadingCoeff = b′ + c * η₀) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt k (C η₀)) (φ p : RatFunc k) := sorry

/-- **Thm 5.8.1, the reduction step** (IntegratePrimitivePolynomial, p.158): with
`lc p = Db + c·Dt` (`c` constant), `q₀ = c/(m+1)·t^{m+1} + b·t^m` lowers the degree. -/
theorem ipp_next (η₀ : k) (p : k[X]) (hm : 0 < p.natDegree) (b c : k) (hc : c′ = 0)
    (h : p.leadingCoeff = b′ + c * η₀) :
    (p - (𝒟 (C η₀)) (C (c / (p.natDegree + 1)) * X ^ (p.natDegree + 1) +
      C b * X ^ p.natDegree)).degree < p.natDegree := sorry

/-- The trivial direction used at every reduction: subtracting a derivative does not change
elementary integrability. -/
theorem hasElemAny_sub_deriv {F : Type u} [Field F] [CharZero F] [Differential F] (f g : F) :
    HasElementaryIntegralAnyConstants F (f - g′) ↔ HasElementaryIntegralAnyConstants F f := sorry

/-- **M-3 (b).** Subtracting a constant multiple of a logarithmic derivative (a root-sum term
`α·DS(α)/S(α)` in the model, `α ∈ C`) does not change elementary integrability. -/
theorem hasElemAny_sub_logDeriv {F : Type u} [Field F] [CharZero F] [Differential F] (f c u : F)
    (hc : c′ = 0) (hu : u ≠ 0) :
    HasElementaryIntegralAnyConstants F (f - c * Differential.logDeriv u) ↔
      HasElementaryIntegralAnyConstants F f := sorry

/- Thm 5.8.2's exit "if `h − Dg₂ + r ∉ k[t]`, not elementary" (p.159) is not needed in the model:
with algebraically closed constants, `rothsteinTrager_monomial` (P5) gives `h − Dg₂ ∈ k[t]` whenever
the monic part is constant, and `residue_criterion` (P5) covers the other case. (A first draft stated
"simple with a non-trivial denominator ⇒ not elementary", which is false: `Du/u`, `u` normal.) -/

end Stages

/-! ## Recursion one level down (P7.5, L-1) -/

/-- **`down_iff` (p.136), model form**, as carried over from P7.5. -/
theorem down_iff {m : ℕ} {T : Tower m} {s : Step m} (hreg : IsRegularTower (T.snoc s))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : MO C m) :
    (letI : Differential (MO C (m + 1)) := ⟨MD C (T.snoc s)⟩;
      HasElementaryIntegralAnyConstants (MO C (m + 1)) (RatFunc.C f : RatFunc (MO C m))) ↔
    (letI : Differential (MO C m) := ⟨MD C T⟩; HasElementaryIntegralAnyConstants (MO C m) f) :=
  sorry

/-! ## Witness transfer: a check that passes on `Lvl` passes in the model -/

/-- Representative transfer lemma (one per check): a gcd witness checked over `Lvl n` maps to one
over `MO C n` under the coefficient map of `emb`. -/
theorem gcdEv_check_map {n : ℕ} (C : Type u) [Field C] [CharZero C]
    (a b : (Lvl n)[X]) (e : Rde.GcdEv (Lvl n)) (h : e.Check a b) :
    (⟨e.g.map (emb C n), e.qa.map (emb C n), e.qb.map (emb C n), e.s.map (emb C n),
      e.t.map (emb C n)⟩ : Rde.GcdEv (MO C n)).Check (a.map (emb C n)) (b.map (emb C n)) := sorry

/-! ## Row 7 on `Lvl` (review H-1): the executable answers, mapped, pass `Check` and span -/

/-- An answer mapped along a ring hom (entrywise). -/
def ParamRdeAns.map {k K : Type*} [Field k] [Field K] (φ : k →+* K) {m : ℕ}
    (a : Rde.ParamRdeAns k m) : Rde.ParamRdeAns K m :=
  ⟨a.r, fun j => φ (a.f j), a.s, fun l j => φ (a.A l j), fun l => φ (a.W l)⟩

/-- **The executable level-below answer** (P10b; computable). The P9 pipeline on `Lvl n` data
(normal denominator, special part, LinearConstraints, bound, SPDE, divide-by-`g`, Liouvillian
rounds, re-encoding, `W`), with `paramAns` of the prefix as its oracle and `constFieldAns` on
`(ℚ, 0)` at `n = 0`. Body: P10b.

**v5 (P10b review H-1, option (a)): a failure channel.** `none` when any internal witness check
fails (a split, gcd, division, SPDE, oracle answer or `W` check). No fallback answer is ever
returned: the natural one (`r = 0`, rows `c = 0`) is the under-claiming answer of
`Test/LevelBelowControl.lean` and would turn into a false "no". -/
def paramAns {n : ℕ} (T : Tower n) {M : ℕ} (g : Fin M → Lvl n) :
    Option (Rde.ParamRdeAns (Lvl n) M) :=
  sorry

/-- **Row 7, restated (H-1).** On a regular log tower the executable answer, mapped to any model
by `emb`, passes `Check` and spans the model's solutions. By induction on `n`, using the round
agreement lemmas below (the executable round, mapped, is the model round) and `exists_W` for the
`Check` half. This is a soundness lemma (the IPP "no" exit), so it is P10b.

**v5 (H-1): conditional on success.** It speaks only about an answer the run returned. -/
theorem paramAns_spec {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] {M : ℕ} (g : Fin M → Lvl n)
    (ans : Rde.ParamRdeAns (Lvl n) M) (hans : paramAns T g = some ans) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) ans).Check 0 (fun i => emb C n (g i)) ∧
      (ParamRdeAns.map (emb C n) ans).Spans 0 (fun i => emb C n (g i)) := sorry

/-- **P10c (totality), stated for the record:** on a regular log tower the run never fails. -/
theorem paramAns_isSome {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    {M : ℕ} (g : Fin M → Lvl n) : (paramAns T g).isSome := sorry

/-- The answer of LimitedIntegrate(`f`, `w`) on `Lvl n` (H-1): a solution, "no", or an internal
failure (`paramAns` returned `none`). -/
inductive LIAnswer (k : Type*) where
  | sol (b c : k)
  | no
  | fail

/-- LimitedIntegrate on `Lvl n` through `paramAns T ![f, −w]` (Cor. 7.2.1): `fail` exactly when
`paramAns` fails; otherwise the kernel (array-based) decides `c₀ = 1`. Body: P10b. -/
def limitedIntegrateX {n : ℕ} (T : Tower n) (f w : Lvl n) : LIAnswer (Lvl n) := sorry

theorem limitedIntegrateX_fail {n : ℕ} (T : Tower n) (f w : Lvl n) :
    limitedIntegrateX T f w = .fail ↔ paramAns T ![f, -w] = none := sorry

/-- **The "no" exit is sound** (from `paramAns_spec`, `limInt_iff_param` and the kernel): no
`(b, c)` exists in any model. -/
theorem limitedIntegrateX_no {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w : Lvl n) (h : limitedIntegrateX T f w = .no) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w := sorry

/-- What one IPP step does with LimitedIntegrate's answer (and with the remainder's entry test,
review M-3): reduce, answer `notElementary`, or answer `unknown .internalError`. -/
inductive IPPStep (k : Type*) where
  | reduce (b c : k)
  | notElementary
  | internalError

def ippFromLI {k : Type*} : LIAnswer k → IPPStep k
  | .sol b c => .reduce b c
  | .no => .notElementary
  | .fail => .internalError

/-- **H-1: a failure is never a "no".** (Definitional; the run turns `internalError` into
`unknown .internalError`, which P10c's totality excludes on log towers.) -/
theorem ippFromLI_fail {k : Type*} : ippFromLI (k := k) .fail = .internalError := rfl
theorem ippFromLI_notElementary {k : Type*} (a : LIAnswer k) :
    ippFromLI a = .notElementary ↔ a = .no := by cases a <;> simp [ippFromLI]

section Agreement

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

/-- The executable state of the Liouvillian rounds (CompPoly polynomials). -/
structure LStateX (K : Type*) [Field K] (m : ℕ) where
  M : ℕ
  emb : Fin m → Fin M
  P : Fin M → Poly K
  Q : Fin M → Poly K
  rows : List (Fin M → K)

/-- Its image in the model under a ring hom `φ` (with `toPoly`). -/
noncomputable def LStateX.toModel (φ : K →+* L) {m : ℕ} (S : LStateX K m) : Rde.LState L m :=
  ⟨S.M, S.emb, fun l => (CompPoly.CPolynomial.toPoly (S.P l)).map φ,
    fun l => (CompPoly.CPolynomial.toPoly (S.Q l)).map φ, S.rows.map fun v j => φ (v j)⟩

/-- The executable round (computable), following `LState.next` (v3: body given). -/
def LStateX.next (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ) (ans : Rde.ParamRdeAns K S.M) :
    LStateX K m where
  M := S.M + ans.r
  emb := fun i => Fin.castAdd ans.r (S.emb i)
  P := Fin.append S.P fun x => CompPoly.CPolynomial.C (ans.f x) * CompPoly.CPolynomial.X ^ j
  Q := Fin.append (fun l => S.Q l - CompPoly.CPolynomial.C ((S.Q l).coeff j) *
      CompPoly.CPolynomial.X ^ j)
    fun x => -(CompPoly.CPolynomial.C (η₀ * j * ans.f x) * CompPoly.CPolynomial.X ^ (j - 1))
  rows := S.rows.map (fun v => Fin.append v 0) ++ List.ofFn ans.A

/-- **Round agreement** (representative; one such lemma per executable stage). The executable
round, mapped, is the model round on the mapped state and answer. **v3: proved** for every input
(including the degenerate `r = 0`, `M = 0`, `j = 0`, `η₀ = 0`; `~/scratch/p10b/Agree.lean`). -/
theorem LStateX.next_agree (φ : K →+* L) (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ)
    (ans : Rde.ParamRdeAns K S.M) :
    (S.next η₀ j ans).toModel φ = (S.toModel φ).next (φ η₀) j (ParamRdeAns.map φ ans) := by
  simp only [LStateX.next, LStateX.toModel, Rde.LState.next, ParamRdeAns.map]
  congr 1
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp
    · simp [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Fin.append_left, CompPoly.CPolynomial.toPoly_sub,
        CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_map]
    · simp [CompPoly.CPolynomial.toPoly_neg, CompPoly.CPolynomial.toPoly_mul,
        CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
        CompPoly.CPolynomial.X_toPoly]
  · simp only [List.map_append, List.map_map, Function.comp_def, List.map_ofFn]
    congr 1
    · refine List.map_congr_left fun v _ => ?_
      funext l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.castAdd ans.r i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.castAdd ans.r i)
        rw [Fin.append_left, Fin.append_left]
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.natAdd S.M i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.natAdd S.M i)
        rw [Fin.append_right, Fin.append_right]
        simp

end Agreement

/-! ## Every per-stage agreement lemma, stated (lead, 2026-11-03; v4)

Notation: `φ : K →+* L` a ring hom of differential fields commuting with `D` (`hD`); in the run
`K = Lvl n`, `L = MO C n`, `φ = emb C n` (`emb_D`). `pm φ` maps a CompPoly polynomial, `rm φ` a
`RatFn`. Each lemma is one of five shapes; the shape is named on each:

* **(C) computation agreement**: `(stageX inputs).toModel = stage (inputs.toModel)`, the uniform
  pattern;
* **(T) check transfer**: an executable Boolean check that passes implies the model's `Prop` check
  on the mapped data (stages whose model lemma holds for any passing witness, rule 9c);
* **(V) value agreement**: a number (a degree bound) computed on `K` equals the model's formula on
  the mapped data, plus the model lemma's side hypothesis;
* **(O) oracle-conditioned**: agreement of a run that calls an oracle, under the hypothesis that the
  oracles agree on mapped queries;
* **(M) map commutation**: a P6 algorithm commutes with `φ` (decisions `x ≠ 0` and `x′ ≠ 0` are
  preserved by an injective differential `φ`).

Not fitting the uniform pattern (C): everything marked (T), (V), (O), (M). v5 (review M-3):
A3 and A5 no longer need normalized executable fractions (the witness quotients are rescaled);
normalization is needed only at the residue exit (`rm_num_denom_of_isReduced`,
`residueInputsX_spec`). The special part (primitive case) has **no executable stage** (it is a logical step,
`paramSpecial_prim`), and `down` has none beyond `emb_up`. -/

section StageAgreement

variable {K : Type*} [Field K] [DecidableEq K] [Differential K] {L : Type*} [Field L]
  [Differential L]

/-- A CompPoly polynomial, mapped. -/
noncomputable def pm (φ : K →+* L) (p : Poly K) : L[X] := (CompPoly.CPolynomial.toPoly p).map φ

/-- A `RatFn`, mapped (as a fraction, no normalization). -/
noncomputable def rm (φ : K →+* L) (f : RatFn K) : RatFunc L :=
  algebraMap L[X] (RatFunc L) (pm φ f.num) / algebraMap L[X] (RatFunc L) (pm φ f.den)

/-- **(C) A0.** The executable `D` on `K[t]` (P4's `polyDM`) agrees with `𝒟η`. -/
theorem pm_polyDM (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η p : Poly K) :
    pm φ (Poly.polyDM η p) = Differential.implicitDeriv (pm φ η) (pm φ p) := sorry

/-! ### Witness checks (T) -/

/-- A gcd witness over `K` (CompPoly). -/
structure GcdEvX (K : Type*) [Field K] where
  g : Poly K
  qa : Poly K
  qb : Poly K
  s : Poly K
  t : Poly K

def GcdEvX.check (a b : Poly K) (e : GcdEvX K) : Bool :=
  a == e.g * e.qa && b == e.g * e.qb && e.s * a + e.t * b == e.g

noncomputable def GcdEvX.toModel (φ : K →+* L) (e : GcdEvX K) : Rde.GcdEv L :=
  ⟨pm φ e.g, pm φ e.qa, pm φ e.qb, pm φ e.s, pm φ e.t⟩

/-- **(T) A1.** A gcd witness checked on `K` is one on `L`; monicity transfers. -/
theorem GcdEvX.check_map (φ : K →+* L) (a b : Poly K) (e : GcdEvX K) (h : e.check a b = true) :
    (e.toModel φ).Check (pm φ a) (pm φ b) ∧
      (e.g.leadingCoeff = 1 → (pm φ e.g).Monic) := sorry

/-- A splitting witness over `K`. -/
structure SplitEvX (K : Type*) [Field K] where
  ds : Poly K
  dn : Poly K
  s : Poly K
  qs : Poly K
  N : ℕ
  qn : Poly K
  u : Poly K
  v : Poly K
  w : Poly K

def SplitEvX.check (η d : Poly K) (e : SplitEvX K) : Bool :=
  d == e.ds * e.dn && e.dn == e.s * e.qs && e.s ^ e.N == e.dn * e.qn &&
    e.u * e.s + e.v * Poly.polyDM η e.s == 1 && Poly.polyDM η e.ds == e.ds * e.w && e.ds != 0

noncomputable def SplitEvX.toModel (φ : K →+* L) (e : SplitEvX K) : Rde.SplitEv L :=
  ⟨pm φ e.ds, pm φ e.dn, pm φ e.s, pm φ e.qs, e.N, pm φ e.qn, pm φ e.u, pm φ e.v, pm φ e.w⟩

/-- **(T) A2.** A splitting checked on `K` is one on `L` (needs `hD` for `𝒟η`, and `φ`
injective for `d_s ≠ 0`). -/
theorem SplitEvX.check_map (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η d : Poly K)
    (e : SplitEvX K) (h : e.check η d = true) :
    (e.toModel φ).Check (pm φ η) (pm φ d) := sorry

/-- The normal-denominator witness over `K` (P9's `ParamNormalDenomEv`). -/
structure ParamNormalDenomEvX (K : Type*) [Field K] (m : ℕ) where
  sd : SplitEvX K
  e : Poly K
  qe : Fin m → Poly K
  se : SplitEvX K
  c₀ : GcdEvX K
  c₁ : GcdEvX K
  c₂ : GcdEvX K
  h : Poly K

/-- The limited-integration check (`f = 0`, monic `h`). -/
def ParamNormalDenomEvX.checkLI (η : Poly K) {m : ℕ} (g : Fin m → RatFn K)
    (ev : ParamNormalDenomEvX K m) : Bool :=
  ev.e != 0 && ev.sd.check η 1 && (List.finRange m).all (fun i => ev.e == (g i).den * ev.qe i) &&
    ev.se.check η ev.e && ev.c₀.check ev.sd.dn ev.se.dn &&
    ev.c₁.check ev.se.dn (Poly.polyDM η ev.se.dn) &&
    ev.c₂.check ev.c₀.g (Poly.polyDM η ev.c₀.g) && ev.c₁.g == ev.h * ev.c₂.g &&
    ev.h.leadingCoeff == 1

noncomputable def ParamNormalDenomEvX.toModel (φ : K →+* L) {m : ℕ}
    (ev : ParamNormalDenomEvX K m) : Rde.ParamNormalDenomEv L m :=
  ⟨ev.sd.toModel φ, pm φ ev.e, fun i => pm φ (ev.qe i), ev.se.toModel φ, ev.c₀.toModel φ,
    ev.c₁.toModel φ, ev.c₂.toModel φ, pm φ ev.h⟩

/-- **(T) A3, v5 (review M-3): no `hnorm`.** For any representation, `den gᵢ = denom gᵢ·cᵢ`, so
`e = den gᵢ·qeᵢ = denom gᵢ·(cᵢ·qeᵢ)`: the model check holds for the witness with **rescaled**
quotients `qe'`, and the other fields (`sd`, `se`, the gcds, `h`) unchanged. -/
theorem ParamNormalDenomEvX.checkLI_map (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K)
    {m : ℕ} (g : Fin m → RatFn K) (ev : ParamNormalDenomEvX K m) (h : ev.checkLI η g = true) :
    ∃ qe' : Fin m → L[X],
      ({ ev.toModel φ with qe := qe' } : Rde.ParamNormalDenomEv L m).CheckLI (pm φ η)
        (fun i => rm φ (g i)) := sorry

/-- **(C) A4.** The next problem after the normal denominator (`a = d_n·h`, `b = −d_n·Dh`,
`gᵢ ↦ d_n·h²·gᵢ`), computed on `K`, mapped. -/
def ndNextX (η : Poly K) {m : ℕ} (ev : ParamNormalDenomEvX K m) (g : Fin m → RatFn K) :
    Poly K × Poly K × (Fin m → RatFn K) := sorry

theorem ndNextX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) {m : ℕ}
    (ev : ParamNormalDenomEvX K m) (g : Fin m → RatFn K) :
    pm φ (ndNextX η ev g).1 = pm φ ev.sd.dn * pm φ ev.h ∧
      pm φ (ndNextX η ev g).2.1 = -(pm φ ev.sd.dn * Differential.implicitDeriv (pm φ η) (pm φ ev.h)) ∧
      ∀ i, rm φ ((ndNextX η ev g).2.2 i) =
        algebraMap L[X] (RatFunc L) (pm φ ev.sd.dn * pm φ ev.h ^ 2) * rm φ (g i) := sorry

/-! ### LinearConstraints (T) and its rows (C) -/

/-- The division data: `num gᵢ·qdᵢ = d·qᵢ + rᵢ`, `deg rᵢ < deg d`, `d = den gᵢ·qdᵢ`, `d ≠ 0`. -/
def linConsCheckX {m : ℕ} (d : Poly K) (g : Fin m → RatFn K) (qd q r : Fin m → Poly K) : Bool :=
  d != 0 && (List.finRange m).all fun i =>
    d == (g i).den * qd i && (g i).num * qd i == d * q i + r i &&
      (r i == 0 || (r i).natDegree < d.natDegree)

/-- **(T) A5, v5 (review M-3): no `hnorm`.** With `num gᵢ = numer gᵢ·cᵢ`, `den gᵢ = denom gᵢ·cᵢ`,
the rescaled quotient `qd'ᵢ = cᵢ·qdᵢ` satisfies `linearConstraints_sound`'s hypotheses with the
**same** `q`, `r` (the data the stage uses). -/
theorem linConsCheckX_map (φ : K →+* L) {m : ℕ} (d : Poly K) (g : Fin m → RatFn K)
    (qd q r : Fin m → Poly K) (h : linConsCheckX d g qd q r = true) :
    ∃ qd' : Fin m → L[X], pm φ d ≠ 0 ∧ (∀ i, pm φ d = (rm φ (g i)).denom * qd' i) ∧
      (∀ i, (rm φ (g i)).num * qd' i = pm φ d * pm φ (q i) + pm φ (r i)) ∧
      ∀ i, pm φ (r i) = 0 ∨ (pm φ (r i)).natDegree < (pm φ d).natDegree := sorry

/-- The constraint rows: the coefficients `j < N` of the `rᵢ`. -/
def linRowsX {m : ℕ} (r : Fin m → Poly K) (N : ℕ) : List (Fin m → K) :=
  (List.range N).map fun j i => (r i).coeff j

/-- **(C) A6.** The rows say `Σ cᵢ·rᵢ = 0` on the model. v5 (review L-1): `hN` allows `rᵢ = 0`,
so `d` constant (`N = 0`, all `rᵢ = 0`, no rows) is covered. -/
theorem linRowsX_agree (φ : K →+* L) {m : ℕ} (r : Fin m → Poly K) (N : ℕ)
    (hN : ∀ i, r i = 0 ∨ (r i).natDegree < N) (c : Fin m → L) :
    (∀ v ∈ linRowsX r N, ∑ i, φ (v i) * c i = 0) ↔ ∑ i, C (c i) * pm φ (r i) = 0 := sorry

/-! ### The bound (V) -/

/-- `μ = min ν∞(gᵢ)` over the nonzero `gᵢ`, and the bound `deg h + max 0 (1 − μ)`. -/
def muX {m : ℕ} (g : Fin m → RatFn K) : ℤ := sorry
def limIntBoundX {m : ℕ} (h : Poly K) (g : Fin m → RatFn K) : ℤ :=
  (h.natDegree : ℤ) + max 0 (1 - muX g)

/-- **(V) A7.** `μ` satisfies `limIntBound_sound`'s hypothesis on the mapped data (the degree
difference is invariant under the fraction's representation), and the bound is the model's. -/
theorem limIntBoundX_agree (φ : K →+* L) {m : ℕ} (h : Poly K) (g : Fin m → RatFn K) :
    (∀ i, rm φ (g i) ≠ 0 →
      muX g ≤ ((rm φ (g i)).denom.natDegree : ℤ) - (rm φ (g i)).num.natDegree) ∧
    limIntBoundX h g = ((pm φ h).natDegree : ℤ) + max 0 (1 - muX g) := sorry

/-! ### divide-by-`g` and SPDE steps (T for validity and division data, C for the effect) -/

inductive LIStepX (K : Type*) [Field K] where
  | div (G : GcdEvX K)
  | spde (s t : Poly K)

noncomputable def LIStepX.toModel (φ : K →+* L) : LIStepX K → Rde.LIStep L
  | .div G => .div (G.toModel φ)
  | .spde s t => .spde (pm φ s) (pm φ t)

/-- v5 (review L-2): also `a ≠ 0` (divide-by-`g`, `divGcd_sound`) and `0 < deg a` (SPDE,
`parSpde_sound`); a constant `a` would pass `s·a + t·b = 1` with `s = 1/a`. -/
def LIStepX.validX : LIStepX K → Poly K × Poly K → Bool
  | .div G, (a, b) => G.check a b && G.g.leadingCoeff == 1 && a != 0
  | .spde s t, (a, b) => s * a + t * b == 1 && 0 < a.natDegree

def LIStepX.applyX (η : Poly K) : LIStepX K → Poly K × Poly K → Poly K × Poly K
  | .div G, _ => (G.qa, G.qb)
  | .spde _ _, (a, b) => (a, b + Poly.polyDM η a)

/-- **(T) A8.** Validity transfers, with the side conditions of the model lemmas (v5, L-2):
`a ≠ 0` for divide-by-`g`, `0 < deg a` for SPDE (`φ` injective keeps degrees). -/
theorem LIStepX.valid_map (φ : K →+* L) (st : LIStepX K) (ab : Poly K × Poly K)
    (h : st.validX ab = true) :
    (st.toModel φ).Valid (pm φ ab.1, pm φ ab.2) ∧
      (match st with
        | .div _ => pm φ ab.1 ≠ 0
        | .spde _ _ => 0 < (pm φ ab.1).natDegree) := sorry

/-- **(C) A9.** The effect on `(a, b)`. -/
theorem LIStepX.apply_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K)
    (st : LIStepX K) (ab : Poly K × Poly K) :
    (pm φ (st.applyX η ab).1, pm φ (st.applyX η ab).2) =
      (st.toModel φ).apply (pm φ η) (pm φ ab.1, pm φ ab.2) := sorry

/-- The right sides under divide-by-`g`: `qᵢ = g·sqᵢ + tqᵢ`, `deg tqᵢ < deg g`. -/
def divQCheckX {m : ℕ} (a : Poly K) (G : GcdEvX K) (q sq tq : Fin m → Poly K) : Bool :=
  a != 0 && (List.finRange m).all fun i =>
    q i == G.g * sq i + tq i && (tq i == 0 || (tq i).natDegree < G.g.natDegree)

/-- **(T) A10.** The hypotheses `ha`, `hq`, `ht` of `divGcd_sound` on the mapped data (v5, L-2:
with `a ≠ 0`). -/
theorem divQCheckX_map (φ : K →+* L) {m : ℕ} (a : Poly K) (G : GcdEvX K)
    (q sq tq : Fin m → Poly K) (h : divQCheckX a G q sq tq = true) :
    pm φ a ≠ 0 ∧ (∀ i, pm φ (q i) = pm φ G.g * pm φ (sq i) + pm φ (tq i)) ∧
      ∀ i, pm φ (tq i) = 0 ∨ (pm φ (tq i)).natDegree < (pm φ G.g).natDegree := sorry

/-- The right sides under SPDE: `qᵢ = a·zᵢ + b·rᵢ`, `deg rᵢ < deg a`; new right sides
`zᵢ − D rᵢ`. -/
def spdeQCheckX {m : ℕ} (a b : Poly K) (q r z : Fin m → Poly K) : Bool :=
  0 < a.natDegree && (List.finRange m).all fun i =>
    q i == a * z i + b * r i && (r i == 0 || (r i).natDegree < a.natDegree)

/-- **(T) A11.** The hypotheses `ha`, `hqr`, `hr` of `parSpde_sound` on the mapped data (v5, L-2:
with `0 < deg a`). -/
theorem spdeQCheckX_map (φ : K →+* L) {m : ℕ} (a b : Poly K) (q r z : Fin m → Poly K)
    (h : spdeQCheckX a b q r z = true) :
    0 < (pm φ a).natDegree ∧
    (∀ i, pm φ (q i) = pm φ a * pm φ (z i) + pm φ b * pm φ (r i)) ∧
      ∀ i, pm φ (r i) = 0 ∨ (pm φ (r i)).natDegree < (pm φ a).natDegree := sorry

/-- **(C) A12.** The new right sides `zᵢ − D rᵢ`. -/
theorem spdeNextQ_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η : Poly K) {m : ℕ}
    (r z : Fin m → Poly K) (i : Fin m) :
    pm φ (z i - Poly.polyDM η (r i)) =
      pm φ (z i) - Differential.implicitDeriv (pm φ η) (pm φ (r i)) := sorry

/-! ### P6's algorithms under `φ` (M) -/

/-- **(M) A13.** `kernel` commutes with `φ` (field homs are injective, so `findFin`'s decisions
`A i 0 ≠ 0` are preserved). -/
theorem kernel_map (φ : K →+* L) [DecidableEq L] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    (Risch.Linear.kernel m n A).map (fun v j => φ (v j)) =
      Risch.Linear.kernel m n (fun i j => φ (A i j)) := sorry

/-- **(M) A14.** `solve` commutes with `φ`. -/
theorem solve_map (φ : K →+* L) [DecidableEq L] (m n : ℕ) (A : Matrix (Fin m) (Fin n) K)
    (u : Fin m → K) :
    (Risch.Linear.solve m n A u).map (fun x j => φ (x j)) (fun y i => φ (y i)) =
      Risch.Linear.solve m n (fun i j => φ (A i j)) (fun i => φ (u i)) := sorry

/-- **(M) A15.** `constantSystem` commutes with a **differential** `φ` (its decisions are
`x′ ≠ 0`). -/
theorem constantSystem_map (φ : K →+* L) [DecidableEq L] (hD : ∀ x, φ x′ = (φ x)′) {n : ℕ}
    (E : List (Risch.Linear.Eqn K n)) :
    (Risch.Linear.constantSystem E).map (fun e => (fun j => φ (e.1 j), φ e.2)) =
      Risch.Linear.constantSystem (E.map fun e => (fun j => φ (e.1 j), φ e.2)) := sorry

/-! ### The Liouvillian stage (C, O) and the answer (T, C) -/

/-- The executable initial state (`liouInit`: truncation at `n`, ConstantSystem on the rows
above `n`, array-based). -/
def liouInitX {m : ℕ} (q : Fin m → Poly K) (n : ℕ) : LStateX K m := sorry

/-- **(C) A16.** It is the model's initial state on the mapped right sides (via A15). -/
theorem liouInitX_agree (φ : K →+* L) [DecidableEq L] (hD : ∀ x, φ x′ = (φ x)′) {m : ℕ}
    (q : Fin m → Poly K) (n : ℕ) :
    (liouInitX q n).toModel φ = Rde.liouInit (fun i => pm φ (q i)) n := sorry

/-- The executable answer check (decides `ParamRdeAns.Check`). -/
def ansCheckX (b : K) {m : ℕ} (g : Fin m → K) (ans : Rde.ParamRdeAns K m) : Bool := sorry

theorem ansCheckX_iff (b : K) {m : ℕ} (g : Fin m → K) (ans : Rde.ParamRdeAns K m) :
    ansCheckX b g ans = true ↔ ans.Check b g := sorry

/-- **(T) A17, both directions.** `Check` is invariant under an injective differential `φ`
(constancy `x′ = 0` and the coefficient identity are preserved and reflected). -/
theorem ParamRdeAns.check_map_iff (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (b : K) {m : ℕ}
    (g : Fin m → K) (ans : Rde.ParamRdeAns K m) :
    (ParamRdeAns.map φ ans).Check (φ b) (fun i => φ (g i)) ↔ ans.Check b g := sorry

/-- The executable rounds (`liouRun`), with the Boolean check. v5 (H-1): the oracle may fail
(`paramAns` of the prefix), and a failure stops the run. -/
def liouRunX (η₀ : K) (oracle : (M : ℕ) → (Fin M → K) → Option (Rde.ParamRdeAns K M)) {m : ℕ} :
    ℕ → LStateX K m → Option (LStateX K m)
  | 0, S => some S
  | j + 1, S =>
    match oracle S.M (fun l => (S.Q l).coeff j) with
    | none => none
    | some a =>
      if ansCheckX 0 (fun l => (S.Q l).coeff j) a then liouRunX η₀ oracle j (S.next η₀ j a)
      else none

/-- The queries the executable rounds make, up to a failure. -/
def liouQueriesX (η₀ : K) (oracle : (M : ℕ) → (Fin M → K) → Option (Rde.ParamRdeAns K M))
    {m : ℕ} : ℕ → LStateX K m → List (Σ M : ℕ, Fin M → K)
  | 0, _ => []
  | j + 1, S =>
    ⟨S.M, fun l => (S.Q l).coeff j⟩ ::
      match oracle S.M (fun l => (S.Q l).coeff j) with
      | none => []
      | some a =>
        if ansCheckX 0 (fun l => (S.Q l).coeff j) a then
          liouQueriesX η₀ oracle j (S.next η₀ j a)
        else []

/-- The empty answer (used by `oracleL` off the image of `φ`; it passes `Check` only for
`g = 0`). -/
def junkAns (L : Type*) [Field L] (M : ℕ) : Rde.ParamRdeAns L M :=
  ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩

/-- The filler passes `Check` only for `g = 0` (checklist: degenerate witness), so off the image
of `φ` the model rounds reject rather than accept an under-claiming answer. -/
theorem junkAns_check_iff (b : L) {M : ℕ} (g : Fin M → L) :
    (junkAns L M).Check b g ↔ ∀ i, g i = 0 := by
  constructor
  · rintro ⟨-, h⟩ i
    have := h (Fin.castAdd 0 i)
    erw [Fin.addCases_left, Fin.sum_univ_zero] at this
    exact neg_eq_zero.mp this.symm
  · intro hg
    refine ⟨fun l => l.elim0, fun j => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun i => i.elim0) j
    erw [Fin.addCases_left, Fin.sum_univ_zero]
    rw [hg i, neg_zero]

open Classical in
/-- **The model oracle** (review M-2): on a mapped query `φ ∘ x` it is the mapped executable
answer (well defined since `φ` is injective); elsewhere, and when the executable oracle fails,
the empty answer. -/
noncomputable def oracleL (φ : K →+* L)
    (oracle : (M : ℕ) → (Fin M → K) → Option (Rde.ParamRdeAns K M)) (M : ℕ) (y : Fin M → L) :
    Rde.ParamRdeAns L M :=
  if h : ∃ x : Fin M → K, (fun l => φ (x l)) = y then
    match oracle M h.choose with
    | some a => ParamRdeAns.map φ a
    | none => junkAns L M
  else junkAns L M

/-- `oracleL` on a mapped query. -/
theorem oracleL_spec (φ : K →+* L)
    (oracle : (M : ℕ) → (Fin M → K) → Option (Rde.ParamRdeAns K M)) {M : ℕ} (x : Fin M → K)
    (a : Rde.ParamRdeAns K M) (ha : oracle M x = some a) :
    oracleL φ oracle M (fun l => φ (x l)) = ParamRdeAns.map φ a := sorry

/-- **(O) A18, not uniform: an oracle hypothesis (v5: on success).** When the executable rounds
succeed, the model rounds with `oracleL` succeed with the mapped state. -/
theorem liouRunX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (Rde.ParamRdeAns K M))
    {m : ℕ} (n : ℕ) (S S' : LStateX K m) (h : liouRunX η₀ oracle n S = some S') :
    Rde.liouRun (φ η₀) (oracleL φ oracle) n (S.toModel φ) = some (S'.toModel φ) := sorry

/-- **(O) A18′, query agreement (review M-2).** On success, the model's queries
(`paramLiouvillian_spec`'s `hspan` ranges over them) are exactly the mapped executable queries,
and each was answered (`some`) and passed `ansCheckX`. This is what lets `paramAns_spec`'s
induction hypothesis supply `hspan`. -/
theorem liouQueriesX_agree (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K)
    (oracle : (M : ℕ) → (Fin M → K) → Option (Rde.ParamRdeAns K M))
    {m : ℕ} (n : ℕ) (S S' : LStateX K m) (h : liouRunX η₀ oracle n S = some S') :
    Rde.liouQueries (φ η₀) (oracleL φ oracle) n (S.toModel φ) =
        (liouQueriesX η₀ oracle n S).map (fun x => ⟨x.1, fun l => φ (x.2 l)⟩) ∧
      ∀ x ∈ liouQueriesX η₀ oracle n S, ∃ a, oracle x.1 x.2 = some a ∧ ansCheckX 0 x.2 a = true :=
  sorry

/-- The executable output (`LState.toOut`). -/
structure ParamPolyOutX (K : Type*) [Field K] (m : ℕ) where
  r : ℕ
  h : Fin r → Poly K
  s : ℕ
  A : Fin s → Fin (m + r) → K

noncomputable def ParamPolyOutX.toModel (φ : K →+* L) {m : ℕ} (o : ParamPolyOutX K m) :
    Rde.ParamPolyOut L m :=
  ⟨o.r, fun j => pm φ (o.h j), o.s, fun l j => φ (o.A l j)⟩

def LStateX.toOutX {m : ℕ} (S : LStateX K m) : ParamPolyOutX K m := sorry

/-- **(C) A19.** -/
theorem LStateX.toOut_agree (φ : K →+* L) {m : ℕ} (S : LStateX K m) :
    S.toOutX.toModel φ = (S.toModel φ).toOut := sorry

/-- **(C) A20, trivially uniform.** The re-encoding (block (7.18)): the basis `Rᵢ/h`, `Hⱼ/h` as
fractions, the rows entrywise. The model side has no function (it is `reencode_spans`'s
statement), so the agreement is the entrywise formula. -/
def reencodeX {m r s : ℕ} (R : Fin m → Poly K) (H : Fin r → Poly K) (h : Poly K) (hh : h ≠ 0)
    (A : Fin s → Fin (m + r) → K) : (Fin (m + r) → RatFn K) × (Fin s → Fin (m + r) → K) :=
  (Fin.append (fun i => ⟨R i, h, hh⟩) (fun j => ⟨H j, h, hh⟩), A)

theorem reencodeX_agree (φ : K →+* L) {m r s : ℕ} (R : Fin m → Poly K) (H : Fin r → Poly K)
    (h : Poly K) (hh : h ≠ 0) (A : Fin s → Fin (m + r) → K) :
    (∀ i, rm φ ((reencodeX R H h hh A).1 (Fin.castAdd r i)) =
      algebraMap L[X] (RatFunc L) (pm φ (R i)) / algebraMap L[X] (RatFunc L) (pm φ h)) ∧
    (∀ j, rm φ ((reencodeX R H h hh A).1 (Fin.natAdd m j)) =
      algebraMap L[X] (RatFunc L) (pm φ (H j)) / algebraMap L[X] (RatFunc L) (pm φ h)) := sorry

/-- **(C, M) A21.** `W` by the array-based `solve` (P10a `solveArr_eq`) commutes with `φ`
(A14). -/
theorem findW_agree (φ : K →+* L) [DecidableEq L] {s N : ℕ} (A : Matrix (Fin s) (Fin N) K)
    (vec : Fin N → K) :
    (Risch.Linear.solve N s A.transpose vec).map (fun x j => φ (x j)) (fun y i => φ (y i)) =
      Risch.Linear.solve N s (fun i j => φ (A.transpose i j)) (fun i => φ (vec i)) :=
  solve_map φ N s A.transpose vec

/-- **(C) A22.** The bottom answer. -/
theorem constFieldAns_map (φ : K →+* L) (b : K) {m : ℕ} (g : Fin m → K) :
    ParamRdeAns.map φ (Rde.constFieldAns b g) = Rde.constFieldAns (φ b) (fun i => φ (g i)) :=
  sorry

/-! ### Stages of the run (`risch`) -/

/-- **(T) A23.** Hermite reduction (P4's computable `RatFn.hermiteReduceM`): its proved
properties transfer to the mapped data. -/
theorem hermiteReduceM_map [CharZero K] [CharZero L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′)
    (η : Poly K) (f : RatFn K) :
    let ghr := RatFn.hermiteReduceM η f
    rm φ f = monomialDerivation (algebraMap L[X] (RatFunc L) (pm φ η)) (rm φ ghr.1) +
        rm φ ghr.2.1 + rm φ ghr.2.2 ∧
      IsSimpleElt (pm φ η) (rm φ ghr.2.1) ∧ IsReducedElt (pm φ η) (rm φ ghr.2.2) := sorry

/-- The IPP check and step on `K` (`ipp_next`'s `q₀`). -/
def ippCheckX (η₀ : K) (p : Poly K) (b c : K) : Bool :=
  p.leadingCoeff == b′ + c * η₀ && c′ == 0
def ippNextX (η₀ : K) (p : Poly K) (b c : K) : Poly K :=
  p - Poly.polyDM (CompPoly.CPolynomial.C η₀)
    (CompPoly.CPolynomial.C (c / (p.natDegree + 1)) * CompPoly.CPolynomial.X ^ (p.natDegree + 1) +
      CompPoly.CPolynomial.C b * CompPoly.CPolynomial.X ^ p.natDegree)

/-- **(T) A24.** The IPP witness check transfers (`ipp_next`'s hypotheses on the mapped data). -/
theorem ippCheckX_map [CharZero K] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′) (η₀ : K) (p : Poly K)
    (b c : K) (h : ippCheckX η₀ p b c = true) :
    (pm φ p).leadingCoeff = (φ b)′ + φ c * φ η₀ ∧ (φ c)′ = 0 := sorry

/-- **(C) A25.** The IPP step `p − Dq₀`. -/
theorem ippNextX_agree [CharZero K] [CharZero L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′)
    (η₀ : K) (p : Poly K) (b c : K) :
    pm φ (ippNextX η₀ p b c) = pm φ p - Differential.implicitDeriv (C (φ η₀))
      (C (φ c / ((pm φ p).natDegree + 1)) * X ^ ((pm φ p).natDegree + 1) +
        C (φ b) * X ^ (pm φ p).natDegree) := sorry

/- The residue exit: `toPoly_rtResultantM` (stated above) and `monoRTResultant_map`,
`monicConstCoeffs_map_iff` (P10a, proved). `down`: no executable stage beyond `emb_up`
(`emb C (n+1) (Lvl.up a) = RatFunc.C (emb C n a)`, proved in P3). The positive certificate:
`checkTowerIntegral` is decided directly on `Lvl n`, so it needs no agreement lemma. -/

/-! ### Degenerate checks (P10b review L-1, L-2), machine-checked -/

/-- L-1: with `d` constant all `rᵢ = 0` and `N = 0`; `hN` is now satisfiable. -/
example (φ : K →+* L) (c : Fin 1 → L) :
    (∀ v ∈ linRowsX (fun _ : Fin 1 => (0 : Poly K)) 0, ∑ i, φ (v i) * c i = 0) ↔
      ∑ i, C (c i) * pm φ ((fun _ : Fin 1 => (0 : Poly K)) i) = 0 :=
  linRowsX_agree φ _ 0 (fun _ => Or.inl rfl) c

-- L-2: SPDE with a constant `a` is rejected (`s = 1/a` would pass `s·a + t·b = 1`); a step with
-- `deg a = 1` is accepted; divide-by-`g` with `a = 0` is rejected
#guard !(LIStepX.validX (K := ℚ) (.spde (CompPoly.CPolynomial.C (1 / 2)) 0) (CompPoly.CPolynomial.C 2, 0))
#guard LIStepX.validX (K := ℚ) (.spde 0 1) (CompPoly.CPolynomial.X, 1)
#guard !(LIStepX.validX (K := ℚ) (.div ⟨1, 0, 1, 0, 1⟩) (0, 1))

/-! ### Normalization at the residue exit (review M-3) -/

/-- **`hnorm` for reduced fractions.** A reduced `RatFn` (coprime, monic `den`, the `Frac`
invariant) maps to its `RatFunc` numerator and denominator. -/
theorem rm_num_denom_of_isReduced (φ : K →+* L) (f : RatFn K) (hf : f.IsReduced) :
    (rm φ f).num = pm φ f.num ∧ (rm φ f).denom = pm φ f.den := sorry

/-- The residue stage's inputs from Hermite's simple part `h` (executable: split off the
polynomial part, `h = q + a/d`, `deg a < deg d`). Body P10b. -/
def residueInputsX (h : RatFn K) : Poly K × Poly K × Poly K := sorry

/-- **(T) The residue exit's inputs on the model (review M-3).** For Hermite's `h`
(`hermiteReduceM` normalizes it), the split `q + a/d` maps to `rm h`, with exactly the hypotheses
`residue_criterion` and `toPoly_rtResultantM` take: `IsNormalPoly η d`, `IsCoprime a d`,
`deg a < deg d`. -/
theorem residueInputsX_spec [CharZero K] [CharZero L] (φ : K →+* L) (hD : ∀ x, φ x′ = (φ x)′)
    (η : Poly K) (f : RatFn K) :
    let h := (RatFn.hermiteReduceM η f).2.1
    let qad := residueInputsX h
    rm φ h = algebraMap L[X] (RatFunc L) (pm φ qad.1) +
        algebraMap L[X] (RatFunc L) (pm φ qad.2.1) / algebraMap L[X] (RatFunc L) (pm φ qad.2.2) ∧
      IsNormalPoly (pm φ η) (pm φ qad.2.2) ∧ IsCoprime (pm φ qad.2.1) (pm φ qad.2.2) ∧
      (pm φ qad.2.1).degree < (pm φ qad.2.2).degree := sorry

/-- **The IPP entry (review M-3).** The remainder `h − Dg₂ + r` must lie in `k[t]`; the executable
test returns the polynomial, or `none`. -/
def ippEntryX (rem : RatFn K) : Option (Poly K) := sorry

theorem ippEntryX_some (φ : K →+* L) (rem : RatFn K) (p : Poly K) (h : ippEntryX rem = some p) :
    rm φ rem = algebraMap L[X] (RatFunc L) (pm φ p) := sorry

/-- **A non-polynomial remainder answers `unknown .internalError`, never a negative** (soundness;
P10c's M-3 (a) shows the branch is dead on regular log towers). -/
def ippFromEntry {k : Type*} (e : Option (Poly K)) (next : Poly K → IPPStep k) : IPPStep k :=
  match e with
  | some p => next p
  | none => .internalError

theorem ippFromEntry_none {k : Type*} (next : Poly K → IPPStep k) :
    ippFromEntry (k := k) none next = .internalError := rfl

end StageAgreement

/-! ## Per-level instantiation (review L-3): the model hypotheses at level `n + 1` -/

/-- **`t` is not a derivative in the model** (needed by `limIntBound_sound` inside
`paramAns_spec`, and by `ipp_no`): for **every** `v ∈ MO C n`, not only those in `emb`'s image. From
`MO_constants` at level `n + 1` (otherwise `t − v` is a new constant). -/
theorem MO_log_not_deriv {n : ℕ} {T : Tower n} {u : Lvl n} {hu : u ≠ 0}
    (hreg : IsRegularTower (T.snoc (.log u hu))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ∀ v : MO C n, v′ ≠ emb C n (T.D u / u) := sorry

/-- **No new constants in the model step, log case** (`ModelNoNewConstants (C η₀)`, P5's and
P9's hypothesis); from `MO_constants` (as inside `down_iff`'s proof, P10a). -/
theorem MO_log_noNewConstants {n : ℕ} {T : Tower n} {u : Lvl n} {hu : u ≠ 0}
    (hreg : IsRegularTower (T.snoc (.log u hu))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ModelNoNewConstants (Polynomial.C (emb C n (T.D u / u))) := sorry

/-- The exp case (for `down` on exp steps and for P11). -/
theorem MO_exp_noNewConstants {n : ℕ} {T : Tower n} {b : Lvl n}
    (hreg : IsRegularTower (T.snoc (.exp b))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ModelNoNewConstants (Polynomial.C (emb C n (T.D b)) * X) := sorry

/-- Algebraically closed constants at every level (P7.5's `constantsAlgClosed_MO`, restated for
the record). -/
theorem MO_constantsAlgClosed {n : ℕ} {T : Tower n} (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ConstantsAlgClosed (MO C n) := constantsAlgClosed_MO hreg C

/-! ## The composite chain (review M-2): the P9 stages composed into `reencode_spans`'s `hsound`
and `findW_inl`'s `hvec` (model level, generic `k`)

The witnesses of one LimitedIntegrate/parametric-RDE run with `b = 0` on `k(t)`, `Dt = η₀`:
the normal denominator `nd`, the LinearConstraints division `(d, qd, q, r)`, the divide-by-`g`
and SPDE steps with their right-side data, the bound data `μ`, `nB`, and the Liouvillian output
`o`. Everything else (the next problems, the rows, the back-transform, the basis) is computed
from them by the definitions below. -/

section Chain

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φk" => algebraMap k[X] (RatFunc k)
local notation "𝒟" η => Differential.implicitDeriv η

/-- One divide-by-`g` or SPDE step with its right-side data. -/
inductive ChainStep (k : Type*) [Field k] (m : ℕ) where
  | div (G : Rde.GcdEv k) (sq tq : Fin m → k[X])
  | spde (s t : k[X]) (r z : Fin m → k[X])

/-- The steps' checks along the way, from `(a, b, q)`: P9's `LIStep.Valid` with the side
conditions of `divGcd_sound` (`a ≠ 0`) and `parSpde_sound` (`0 < deg a`), and the right-side
division data. -/
def StepsOk (η : k[X]) {m : ℕ} : List (ChainStep k m) → k[X] → k[X] → (Fin m → k[X]) → Prop
  | [], _, _, _ => True
  | .div G sq tq :: rest, a, b, q =>
    G.Check a b ∧ G.g.Monic ∧ a ≠ 0 ∧ (∀ i, q i = G.g * sq i + tq i) ∧
      (∀ i, tq i = 0 ∨ (tq i).natDegree < G.g.natDegree) ∧ StepsOk η rest G.qa G.qb sq
  | .spde s t r z :: rest, a, b, q =>
    s * a + t * b = 1 ∧ 0 < a.natDegree ∧ (∀ i, q i = a * z i + b * r i) ∧
      (∀ i, r i = 0 ∨ (r i).natDegree < a.natDegree) ∧
      StepsOk η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))

/-- The problem `(a, b, q)` after the steps. -/
noncomputable def stepsEnd (η : k[X]) {m : ℕ} :
    List (ChainStep k m) → k[X] → k[X] → (Fin m → k[X]) → k[X] × k[X] × (Fin m → k[X])
  | [], a, b, q => (a, b, q)
  | .div G sq _ :: rest, _, _, _ => stepsEnd η rest G.qa G.qb sq
  | .spde _ _ r z :: rest, a, b, _ => stepsEnd η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))

/-- The total degree drop of the SPDE steps (the bound goes from `N` to `N − drop`). -/
def stepsDrop {m : ℕ} : List (ChainStep k m) → k[X] → ℕ
  | [], _ => 0
  | .div G _ _ :: rest, _ => stepsDrop rest G.qa
  | .spde _ _ _ _ :: rest, a => a.natDegree + stepsDrop rest a

/-- The back-transform `p = M·p_fin + Σ cᵢ ρᵢ` (SPDE: `p = a·p′ + Σ cᵢ rᵢ`; divide: `p = p′`),
as `(ρ, M)`. -/
noncomputable def stepsBack (η : k[X]) {m : ℕ} :
    List (ChainStep k m) → k[X] → k[X] → (Fin m → k[X]) → (Fin m → k[X]) × k[X]
  | [], _, _, _ => (0, 1)
  | .div G sq _ :: rest, _, _, _ => stepsBack η rest G.qa G.qb sq
  | .spde _ _ r z :: rest, a, b, _ =>
    let back := stepsBack η rest a (b + (𝒟 η) a) (fun i => z i - (𝒟 η) (r i))
    (fun i => a * back.1 i + r i, a * back.2)

/-- The constraint vectors of the divide-by-`g` steps (`Σ cᵢ·tqᵢ = 0` for each). -/
def stepsCons {m : ℕ} : List (ChainStep k m) → List (Fin m → k[X])
  | [] => []
  | .div _ _ tq :: rest => tq :: stepsCons rest
  | .spde _ _ _ _ :: rest => stepsCons rest

/-- The rows of `Σ cᵢ·vᵢ = 0` (coefficients up to the top degree). -/
noncomputable def polyRows {m : ℕ} (v : Fin m → k[X]) : List (Fin m → k) :=
  (List.range ((Finset.univ.sup fun i => (v i).natDegree) + 1)).map fun j i => (v i).coeff j

/-- The witnesses of one run. -/
structure ChainEv (k : Type*) [Field k] (m : ℕ) where
  nd : Rde.ParamNormalDenomEv k m
  d : k[X]
  qd : Fin m → k[X]
  q : Fin m → k[X]
  r : Fin m → k[X]
  steps : List (ChainStep k m)
  μ : ℤ
  nB : ℕ
  o : Rde.ParamPolyOut k m

variable {m : ℕ}

/-- The problem after the normal denominator: `a₀ = d_n·h`, `b₀ = −d_n·Dh`, `g₁ = d_n·h²·g`. -/
noncomputable def ChainEv.g₁ (ev : ChainEv k m) (g : Fin m → RatFunc k) : Fin m → RatFunc k :=
  fun i => φk (ev.nd.sd.dn * ev.nd.h ^ 2) * g i

/-- **The checks of the run.** Every stage's checked hypotheses, on the problem data each stage
computes from `g` and the earlier witnesses. -/
def ChainEv.Check (η₀ : k) (g : Fin m → RatFunc k)
    (oracle : (M : ℕ) → (Fin M → k) → Rde.ParamRdeAns k M) (ev : ChainEv k m) : Prop :=
  ev.nd.CheckLI (C η₀) g ∧
  -- LinearConstraints on `g₁` with `d`
  ev.d ≠ 0 ∧ (∀ i, ev.d = (ev.g₁ g i).denom * ev.qd i) ∧
  (∀ i, (ev.g₁ g i).num * ev.qd i = ev.d * ev.q i + ev.r i) ∧
  (∀ i, ev.r i = 0 ∨ (ev.r i).natDegree < ev.d.natDegree) ∧
  -- the bound: `μ` below every `ν∞(g₁ᵢ)`, and `nB = N − drop`
  (∀ i, ev.g₁ g i ≠ 0 → ev.μ ≤ ((ev.g₁ g i).denom.natDegree : ℤ) - (ev.g₁ g i).num.natDegree) ∧
  ((ev.nB : ℤ) = ev.nd.h.natDegree + max 0 (1 - ev.μ) -
      stepsDrop ev.steps (ev.nd.sd.dn * ev.nd.h)) ∧
  -- divide-by-`g` and SPDE
  StepsOk (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q ∧
  -- the invariant at the end (option 1): `a = 1`, `b = 0`
  (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h))
      ev.q).1 = 1 ∧
  (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h))
      ev.q).2.1 = 0 ∧
  -- the Liouvillian stage succeeded with output `o`, and its queries' answers span
  Rde.paramLiouvillian η₀ (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h)
      (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q).2.2 ev.nB oracle = .sol ev.o ∧
  ∀ x ∈ Rde.paramLiouvillianQueries η₀ (stepsEnd (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h)
      (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q).2.2 ev.nB oracle,
    (oracle x.1 x.2).Spans 0 x.2

/-- The back-transform data `(ρ, M)` of the run. -/
noncomputable def ChainEv.back (η₀ : k) (ev : ChainEv k m) : (Fin m → k[X]) × k[X] :=
  stepsBack (C η₀) ev.steps (ev.nd.sd.dn * ev.nd.h) (-(ev.nd.sd.dn * (𝒟 (C η₀)) ev.nd.h)) ev.q

/-- The target solution set: constant `(c, d)` satisfying the output rows, the LinearConstraints
condition, and every divide-by-`g` condition. -/
def ChainEv.Sol' (ev : ChainEv k m) (c : Fin m → k) (d : Fin ev.o.r → k) : Prop :=
  Rde.IsConstVec c ∧ Rde.IsConstVec d ∧ (∀ l, ∑ j, ev.o.A l j * Fin.append c d j = 0) ∧
    ∑ i, C (c i) * ev.r i = 0 ∧ ∀ v ∈ stepsCons ev.steps, ∑ i, C (c i) * v i = 0

/-- The transform `T (c, d) = (Σ cᵢ ρᵢ + M·Σ dⱼ hⱼ)/h`. -/
noncomputable def ChainEv.T (η₀ : k) (ev : ChainEv k m) (c : Fin m → k) (d : Fin ev.o.r → k) :
    RatFunc k :=
  φk (∑ i, C (c i) * (ev.back η₀).1 i + (ev.back η₀).2 * ∑ j, C (d j) * ev.o.h j) / φk ev.nd.h

/-- **The composite chain (M-2).** On a passing run, the solutions of `Dy = Σ cᵢ gᵢ` are exactly the
images under `T` of `Sol'` (composition of `limIntNormalDenom_sound`, `paramSpecial_prim`,
`linearConstraints_sound`, `limIntBound_sound`, `divGcd_sound`/`parSpde_sound` along the steps,
the invariant, and `paramLiouvillian_spec`). -/
theorem chain_sound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (g : Fin m → RatFunc k)
    (oracle : (M : ℕ) → (Fin M → k) → Rde.ParamRdeAns k M) (ev : ChainEv k m)
    (hev : ev.Check η₀ g oracle) :
    Rde.PSound (fun x : (Fin m → k) × RatFunc k => Rde.ParamRdeSol (C η₀) 0 g x.1 x.2)
      (fun x : (Fin m → k) × (Fin ev.o.r → k) => ev.Sol' x.1 x.2)
      (fun x => (x.1, ev.T η₀ x.1 x.2)) := sorry

/-- The re-encoded answer's basis (block (7.18)): `ρᵢ/h` for `i < m`, `M·hⱼ/h`. -/
noncomputable def ChainEv.basis (η₀ : k) (ev : ChainEv k m) : Fin (m + ev.o.r) → RatFunc k :=
  Fin.append (fun i => φk ((ev.back η₀).1 i) / φk ev.nd.h)
    (fun j => φk ((ev.back η₀).2 * ev.o.h j) / φk ev.nd.h)

/-- Its rows on `(c ; d)`: the output rows, the LinearConstraints rows and the divide-by-`g` rows
(the latter two on `c` only). -/
noncomputable def ChainEv.rows (ev : ChainEv k m) : List (Fin (m + ev.o.r) → k) :=
  List.ofFn ev.o.A ++ ((polyRows ev.r) ++ (stepsCons ev.steps).flatMap polyRows).map
    fun v => Fin.append v 0

/-- The answer's rows on `(c ; d′ ; d)` (the re-encoding, `d′ = c`): the link rows `d′ᵢ − cᵢ = 0`,
and `rows` on `(c ; d)` with the `d′` columns zero. -/
noncomputable def ChainEv.ansRows (ev : ChainEv k m) : List (Fin (m + (m + ev.o.r)) → k) :=
  (List.finRange m).map (fun i => Fin.append (-(Pi.single i 1)) (Fin.append (Pi.single i 1) 0)) ++
    ev.rows.map fun v => Fin.append (fun i => v (Fin.castAdd ev.o.r i))
      (Fin.append (0 : Fin m → k) (fun j => v (Fin.natAdd m j)))

/-- **`hvec` for `findW_inl` (M-2).** The coefficient vector `(−g ; D(basis))` of the re-encoded
answer vanishes on every constant vector of its rows' kernel (the sound direction of
`chain_sound`, read through the re-encoding). With `findW_inl` this gives `W`, hence `Check`. -/
theorem chain_hvec (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (g : Fin m → RatFunc k)
    (oracle : (M : ℕ) → (Fin M → k) → Rde.ParamRdeAns k M) (ev : ChainEv k m)
    (hev : ev.Check η₀ g oracle) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (C η₀))⟩
    ∀ x : Fin (m + (m + ev.o.r)) → RatFunc k, Rde.IsConstVec x →
      (∀ v ∈ ev.ansRows, ∑ j, algebraMap k (RatFunc k) (v j) * x j = 0) →
      ∑ j, Fin.addCases (motive := fun _ => RatFunc k) (fun i => -g i)
        (fun j' => (ev.basis η₀ j')′) j * x j = 0 := sorry

/-- **`hsound` for `reencode_spans` (M-2)**, over `F = k(t)`: constants of `F` are constants of
`k` (`hnc`), so `chain_sound` becomes the `PSound` that `reencode_spans` takes, with `R = ρ·`,
`H = M·hⱼ`, `h`, and the rows. -/
theorem chain_hsound (η₀ : k) (hη₀ : ∀ v : k, v′ ≠ η₀) (hnc : ModelNoNewConstants (C η₀))
    (g : Fin m → RatFunc k) (oracle : (M : ℕ) → (Fin M → k) → Rde.ParamRdeAns k M)
    (ev : ChainEv k m) (hev : ev.Check η₀ g oracle) :
    letI : Differential (RatFunc k) := ⟨monomialDerivation (φk (C η₀))⟩
    Rde.PSound
      (fun x : (Fin m → RatFunc k) × RatFunc k => Rde.IsConstVec x.1 ∧
        x.2′ + 0 * x.2 = ∑ i, x.1 i * g i)
      (fun x : (Fin m → RatFunc k) × (Fin ev.o.r → RatFunc k) => Rde.IsConstVec x.1 ∧
        Rde.IsConstVec x.2 ∧
        ∀ v ∈ ev.rows, ∑ j, algebraMap k (RatFunc k) (v j) * Fin.append x.1 x.2 j = 0)
      (fun x => (x.1, (∑ i, x.1 i * φk ((ev.back η₀).1 i) +
        ∑ j, x.2 j * φk ((ev.back η₀).2 * ev.o.h j)) / φk ev.nd.h)) := sorry

end Chain

/-! ## `W` exists on honest data (review M-1) -/

/-- **The kernel of a constant matrix is spanned by constant vectors**, so a vector that vanishes
on every constant kernel vector lies in the row space: `W` exists. -/
theorem exists_W {k : Type*} [Field k] [Differential k] {s N : ℕ} (A : Fin s → Fin N → k)
    (hA : ∀ l j, (A l j)′ = 0) (vec : Fin N → k)
    (hvec : ∀ x : Fin N → k, Rde.IsConstVec x → (∀ l, ∑ j, A l j * x j = 0) →
      ∑ j, vec j * x j = 0) :
    ∃ W : Fin s → k, ∀ j, ∑ l, W l * A l j = vec j := sorry

/-- Hence `findW` (P6's `solve`) returns `W` on honest data, never an inconsistency vector. -/
theorem findW_inl {k : Type*} [Field k] [DecidableEq k] [Differential k] {s N : ℕ}
    (A : Matrix (Fin s) (Fin N) k) (hA : ∀ l j, (A l j)′ = 0) (vec : Fin N → k)
    (hvec : ∀ x : Fin N → k, Rde.IsConstVec x → (∀ l, ∑ j, A l j * x j = 0) →
      ∑ j, vec j * x j = 0) :
    ∃ W, Risch.Linear.solve N s A.transpose vec = .inl W := sorry

/-! ## The resultant agreement (review M-2; P7.5's list) -/

section Resultant

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "𝒟" η => Differential.implicitDeriv η

/-- The executable Rothstein–Trager resultant in a monomial extension (P10b; computable):
`res_t(d, a − z·B)` with `B` the executable `𝒟η d`, by evaluation at `z = 0, …, N` and Lagrange
interpolation (as Phase 1's `Poly.rtResultant`). -/
def rtResultantM [DecidableEq k] (a B d : Poly k) : Poly k := sorry

/-- **Agreement**: it is `monoRTResultant` when `B` is `𝒟η d` and `deg a < deg d`. -/
theorem toPoly_rtResultantM [DecidableEq k] (η : k[X]) (a B d : Poly k)
    (hB : CompPoly.CPolynomial.toPoly B = (𝒟 η) (CompPoly.CPolynomial.toPoly d))
    (hdeg : (CompPoly.CPolynomial.toPoly a).natDegree < (CompPoly.CPolynomial.toPoly d).natDegree) :
    CompPoly.CPolynomial.toPoly (rtResultantM a B d) =
      Risch.monoRTResultant η (CompPoly.CPolynomial.toPoly a) (CompPoly.CPolynomial.toPoly d) :=
  sorry

/-- **Base change**: `monoRTResultant` commutes with an injective differential ring hom. -/
theorem monoRTResultant_map {K : Type*} [Field K] [CharZero K] [Differential K] (φ : k →+* K)
    (hφ : Function.Injective φ) (hD : ∀ x, φ x′ = (φ x)′) (η a d : k[X]) :
    (Risch.monoRTResultant η a d).map φ = Risch.monoRTResultant (η.map φ) (a.map φ) (d.map φ) :=
  sorry

/-- The residue exit's test transfers: "the monic part has constant coefficients" is invariant
under an injective differential ring hom. -/
theorem monicConstCoeffs_map_iff {K : Type*} [Field K] [Differential K] (φ : k →+* K)
    (hφ : Function.Injective φ) (hD : ∀ x, φ x′ = (φ x)′) (r : k[X]) :
    Risch.MonicConstCoeffs (r.map φ) ↔ Risch.MonicConstCoeffs r := sorry

end Resultant

/-! ## Array-based elimination (lead's P10a.1) -/

section Arrays

variable {K : Type*} [Field K] [DecidableEq K]

/-- A matrix as rows of an array (missing entries read as `0`). -/
def Arr.toMatrix (m n : ℕ) (A : Array (Array K)) : Matrix (Fin m) (Fin n) K :=
  fun i j => (A.getD i #[]).getD j 0

/-- A vector from an array. -/
def Arr.toVec (n : ℕ) (v : Array K) : Fin n → K := fun j => v.getD j 0

/-- Array-based `kernel` (P10a.1; computable, no nested closures). -/
def kernelArr (m n : ℕ) (A : Array (Array K)) : List (Array K) := sorry

/-- **Agreement with P6's `kernel`**, which carries `kernel_spec` over. -/
theorem kernelArr_eq (m n : ℕ) (A : Array (Array K)) :
    (kernelArr m n A).map (Arr.toVec n) = Risch.Linear.kernel m n (Arr.toMatrix m n A) := sorry

/-- An equation of `ConstantSystem` in array form. -/
abbrev EqnArr (K : Type*) := Array K × K

/-- Array-based `constantSystem` (P10a.1; computable). -/
def constantSystemArr [Differential K] (n : ℕ) (E : List (EqnArr K)) : List (EqnArr K) := sorry

/-- **Agreement with P6's `constantSystem`**, which carries `constantSystem_spec` over. -/
theorem constantSystemArr_eq [Differential K] (n : ℕ) (E : List (EqnArr K)) :
    (constantSystemArr n E).map (fun e => (Arr.toVec n e.1, e.2)) =
      Risch.Linear.constantSystem (E.map fun e => (Arr.toVec n e.1, e.2)) := sorry

end Arrays

/-! ## S14′, revised (L-3, L-4): computable, on `Lvl n` -/

/-- **A root sum on level `n`** (`Σ_{α : R(α)=0} α·log S(α)`, a sum over the **distinct** roots),
with D5's evidence on `Lvl` data. `R ∈ ℚ[z]`, `S ∈ Lvl n[z]`; CompPoly throughout (L-4).
- squarefree: `u·R + v·R′ = 1` (L-3);
- `S` invertible at every root: `S·A − B = R·Q`, `B ≠ 0`;
- the reduction `e·z·(DS)·A = g + R·H`, `deg g < deg R`, `e ≠ 0`. -/
structure RootSumX (n : ℕ) where
  R : Poly ℚ
  S : Poly (Lvl n)
  u : Poly ℚ
  v : Poly ℚ
  A : Poly (Lvl n)
  B : Lvl n
  Q : Poly (Lvl n)
  e : ℚ
  g : Poly (Lvl n)
  H : Poly (Lvl n)

/-- **S14′.** `v`, rational logs `(cᵢ, uᵢ)`, and root sums. -/
structure TowerIntegralCert {n : ℕ} (T : Tower n) (f : Lvl n) where
  v : Lvl n
  logs : List (ℚ × Lvl n)
  roots : List (RootSumX n)

/-- **S14′, the check** (computable; body P10b). Every displayed term is nonzero (`cᵢ ≠ 0`,
`uᵢ ≠ 0`); for every root sum: `lc R ≠ 0`, **`deg R ≥ 1`**, **`R(0) ≠ 0`** (L-3; no vacuous
root sums), `u·R + v·R′ = 1`, `B ≠ 0`, `e ≠ 0`, `deg g < deg R`, `S·A − B = R·Q`,
`e·z·(DS)·A = g + R·H` with `DS` computed coefficientwise by `T.D`; and
`f = Dv + Σ cᵢ·Duᵢ/uᵢ + Σ (Σⱼ pⱼ(R)·gⱼ)/(e·B)` (`pⱼ` the power sums of `R`). No gcd.

**v5 (review L-4, lead's decision): no further check.** A passing certificate may contain
**vacuous terms**: a root sum with `S` constant at every root (`α·log S(α)` with `S(α)` a
constant, contributing `0`), and **cancelling pairs** (`log x − log x`). These are sound
(`checkTowerIntegral_sound` holds). The display policy excludes only the `0` values (`cᵢ = 0`,
`uᵢ = 0`, `R(0) = 0`, `deg R = 0`). The producer's own output contains no vacuous terms; that is
tested (`producerShape`, `~/scratch/p10b/S14.lean`). -/
def checkTowerIntegral {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) : Bool :=
  sorry

/-- **S14′ soundness, model form**: in every model over an algebraically closed `C`, `f` is
`Dv + Σ cᵢ·Duᵢ/uᵢ + Σ_{R(α)=0} α·DS(α)/S(α)`, the last sum over the distinct roots `α ∈ C`.
No regularity needed (D5). -/
theorem checkTowerIntegral_sound {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (h : checkTowerIntegral T f c = true) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    [DecidableEq C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    emb C n f = (emb C n c.v)′ +
      (c.logs.map fun cu => (cu.1 : MO C n) * Differential.logDeriv (emb C n cu.2)).sum +
      (c.roots.map fun rs =>
        ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
          algebraMap C (MO C n) α * Differential.logDeriv
            (((CompPoly.CPolynomial.toPoly rs.S).map (emb C n)).eval
              (algebraMap C (MO C n) α))).sum := sorry

/-- **The per-root-sum check** (the root-sum part of `checkTowerIntegral`, used on its own on the
negative path, review M-1): all of D5's conditions for one root sum, with `deg R ≥ 1` and
`R(0) ≠ 0`. Body P10b. -/
def rootSumOk {n : ℕ} (T : Tower n) (rs : RootSumX n) : Bool := sorry

/-- Its contribution `Tr_R(z·DS/S) = (Σⱼ pⱼ(R)·gⱼ)/(e·B)`, computed on `Lvl n`. Body P10b. -/
def contrib {n : ℕ} (T : Tower n) (rs : RootSumX n) : Lvl n := sorry

/-- **The per-root-sum lemma (review M-1).** A root sum that passes `rootSumOk` contributes, in
every model, the sum over the **distinct** roots `α ∈ C` of `α·logDeriv S(α)`. Needed without a
whole passing certificate: on the negative path the run subtracts the log part and continues to
IPP, and `hasElemAny_sub_logDeriv` (P10a) carries the conclusion back. No regularity needed. -/
theorem contrib_sound {n : ℕ} (T : Tower n) (rs : RootSumX n) (h : rootSumOk T rs = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] [DecidableEq C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    emb C n (contrib T rs) =
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C (MO C n) α * Differential.logDeriv
          (((CompPoly.CPolynomial.toPoly rs.S).map (emb C n)).eval (algebraMap C (MO C n) α)) :=
  sorry

/-- The rational-log analogue (trivial, by `emb_D`). -/
theorem emb_logTerm {n : ℕ} (T : Tower n) (c : ℚ) (u : Lvl n) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    emb C n ((c : Lvl n) * (T.D u / u)) =
      algebraMap C (MO C n) (c : C) * Differential.logDeriv (emb C n u) := sorry

/-- The certificate lifted one level (`Lvl.up` on every entry; M-3 (c)). Body P10b. -/
def TowerIntegralCert.up {n : ℕ} {T : Tower n} {f : Lvl n} (s : Step n)
    (c : TowerIntegralCert T f) : TowerIntegralCert (T.snoc s) (Lvl.up f) := sorry

/-- **M-3 (c)**: lifting preserves the check (`down`'s `integral` case). -/
theorem checkTowerIntegral_up {n : ℕ} {T : Tower n} {f : Lvl n} (s : Step n)
    (c : TowerIntegralCert T f) (h : checkTowerIntegral T f c = true) :
    checkTowerIntegral (T.snoc s) (Lvl.up f) (c.up s) = true := sorry

/-! ## The result type, as amended (P7.5 §9; Q2) -/

/-- **S17, as amended**: `notYetImplemented` (exp steps until P11; Q2). -/
inductive UnknownReasonP10 where
  | parametricLogDeriv
  | internalError
  | notYetImplemented

/-- **S17, as amended**: `notElementary` carries no certificate. -/
inductive RischResult {n : ℕ} (T : Tower n) (f : Lvl n) where
  | integral (c : TowerIntegralCert T f) (h : checkTowerIntegral T f c = true)
  | notElementary
  | unknown (reason : UnknownReasonP10)
  | invalidTower (w : TowerRelation T)

end Risch.P10
```

### `~/scratch/p10b/Path.lean`: the end-to-end path test `∫ log x/(x+1)`

```lean
import Risch

/-!
# P10b path test (draft for the pre-sign-off checklist): `∫ log x/(x + 1)` through IPP's "no"

Level 1 is `ℚ(x)(t)`, `t = log x`, with `p = t/(x+1)`. Hermite reduction and the residue stage
are trivial, since `p ∈ k[t]`. IntegratePrimitivePolynomial queries
LimitedIntegrate(`lc p`, `Dt`) = LimitedIntegrate(`1/(x+1)`, `1/x`) over `k = ℚ(x)`. As a
parametric RDE (Cor. 7.2.1) that is `Dy = c₀·g₁ + c₁·g₂` with `g = (1/(x+1), −1/x)`, `b = 0`.

That is the level-0 executable answer, `paramAns base g` (`paramAns_spec`, `n = 0`). It is the P9
pipeline over `ℚ(x)` with `t = x`, `η₀ = 1`, and `constFieldAns` on `(ℚ, 0)` below. Every stage
runs:
1. normal denominator: `e = x(x+1)`, all normal, `h = 1`;
2. special part: none (primitive);
3. LinearConstraints, `d = x² + x`: rows `−c₁ = 0`, `c₀ − c₁ = 0`;
4. bound: `μ = 1`, `N = 0`;
5. SPDE: `a = 1`, no step;
6. Liouvillian round `j = 0`, executed with the proved `constFieldAns`;
7. the answer `(f, A)`, with `W` computed by `solve`: **`ParamRdeAns.Check` passes**;
8. ConstantSystem and the kernel, by the **array-based** `constantSystemArr` and `kernelArr`
   (P10a.1): every kernel vector has `c₀ = 0`.

So `c₀ = 1` is impossible, and LimitedIntegrate answers **no**. With `Spans` (`paramAns_spec`,
P10b) and `limInt_iff_param`, this is `ipp_no`'s hypothesis `hli`, and `ipp_no` (P10a) gives
**notElementary**.

**Honest-input control**: `∫ log x`, i.e. LimitedIntegrate(`1`, `1/x`) at level 0, runs the same
stages and its kernel contains a vector with `c₀ = 1` (`v = x`).
-/

namespace Risch.P10bPath

open Risch CompPoly CPolynomial Risch.Poly Risch.Linear
open scoped Differential
section Generic
variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

def gcdCheck (a b g qa qb s t : Poly K) : Bool :=
  a == g * qa && b == g * qb && s * a + t * b == g

def splitCheck (η d ds dn s qs : Poly K) (N : ℕ) (qn u v w : Poly K) : Bool :=
  d == ds * dn && dn == s * qs && s ^ N == dn * qn && u * s + v * polyDM η s == 1 &&
    polyDM η ds == ds * w && ds != 0

/-- `x ≡ y` as fractions (cross-multiplication). -/
def feq (x y : RatFn K) : Bool := x.num * y.den == y.num * x.den

/-- `ν∞(x) = deg den − deg num` for `x ≠ 0`. -/
def nuInf (x : RatFn K) : ℤ := (x.den.natDegree : ℤ) - x.num.natDegree

/-- LinearConstraints (Lemma 7.1.1): divide `num gᵢ · qdᵢ` by `d`; the rows are the coefficients
of the remainders. -/
def linCons (d : Poly K) (g : List (RatFn K)) (qd : List (Poly K)) :
    List (Poly K) × List (Poly K) :=
  let pairs := (g.zip qd).map fun (gi, qi) => ((gi.num * qi) / d, (gi.num * qi) % d)
  (pairs.map Prod.fst, pairs.map Prod.snd)

def rowsOf {n : ℕ} (r : Fin n → Poly K) (deg : ℕ) : List (Eqn K n) :=
  (List.range (deg + 1)).map fun j => (fun i => (r i).coeff j, 0)

/-- The `ParamRdeAns.Check` identity for `b`, `g`, a basis `f`, rows `A`, and `W`. -/
def ansCheck {m r s : ℕ} (b : K) (g : Fin m → K) (f : Fin r → K) (A : Fin s → Fin (m + r) → K)
    (W : Fin s → K) : Bool :=
  (List.finRange s).all (fun l => (List.finRange (m + r)).all fun j => (A l j)′ == 0) &&
  (List.finRange (m + r)).all fun j =>
    (List.finRange s).foldl (fun acc l => acc + W l * A l j) 0 ==
      Fin.addCases (fun i => -g i) (fun j' => (f j')′ + b * f j') j


/-- An answer in list form: the basis `f` and the rows on `(query parameters ; d)`. -/
abbrev LAns (K : Type*) := List K × List (List K)

/-- **The constant-field oracle, executed**: the proved `Risch.Rde.constFieldAns`
(`constFieldAns_spec`), checked by `ansCheck`, in list form. -/
def cfOracle (b : K) (g : List K) : Option (LAns K) :=
  let gv : Fin g.length → K := fun i => g.get i
  let ans := Risch.Rde.constFieldAns b gv
  let f : Fin 1 → K := ans.f
  let A : Fin 1 → Fin (g.length + 1) → K := ans.A
  let W : Fin 1 → K := ans.W
  if ansCheck b gv f A W then some ([f 0], [List.ofFn (A 0)]) else none

/-- `a·tʲ`. -/
def mono (a : K) (j : ℕ) : Poly K := CPolynomial.C a * CPolynomial.X ^ j

/-- The state of the Liouvillian rounds, in list form (`LState`, with `emb` the first `m`). -/
structure LSx (K : Type*) [Zero K] where
  P : List (Poly K)
  Q : List (Poly K)
  rows : List (List K)

/-- **One Liouvillian round, executed** (`LState.next`): query the coefficients of `tʲ`, extend
the parameters by the answer's basis. -/
def roundX (η₀ : K) (oracle : List K → Option (LAns K)) (j : ℕ) (S : LSx K) : Option (LSx K) :=
  match oracle (S.Q.map fun q => q.coeff j) with
  | none => none
  | some (f, A) => some
    { P := S.P ++ f.map (mono · j)
      Q := S.Q.map (fun q => q - mono (q.coeff j) j) ++ f.map fun fi => -mono (η₀ * j * fi) (j - 1)
      rows := S.rows.map (· ++ List.replicate f.length 0) ++ A }

/-- The rounds `j − 1, …, 0` (`liouRun`). -/
def runX (η₀ : K) (oracle : List K → Option (LAns K)) : ℕ → LSx K → Option (LSx K)
  | 0, S => some S
  | j + 1, S => (roundX η₀ oracle j S).bind (runX η₀ oracle j)

/-- The initial state (`liouInit`, when no coefficient lies above `n`). -/
def initX (q : List (Poly K)) : LSx K := ⟨q.map fun _ => 0, q, []⟩

/-- The output rows on `(c ; e)` (`LState.toOut`): the link rows `e_i − c_i = 0`, then the state's
rows padded on `c`. -/
def outRows (m : ℕ) (S : LSx K) : List (List K) :=
  ((List.range m).map fun i =>
    (List.range m).map (fun i' => if i' = i then (-1 : K) else 0) ++
      (List.range S.P.length).map fun l => if l = i then (1 : K) else 0) ++
  S.rows.map (List.replicate m 0 ++ ·)

/-- Lists to `Fin` vectors and matrices. -/
def vec (n : ℕ) (l : List K) : Fin n → K := fun j => l.getD j 0
def mat (s n : ℕ) (rows : List (List K)) : Fin s → Fin n → K := fun i => vec n (rows.getD i [])
def eqns (n : ℕ) (rows : List (List K)) : List (Eqn K n) := rows.map fun r => (vec n r, 0)

/-- `W` by P6's `solve` on `Aᵀ·W = vec`, then `ansCheck` (as `findW_spec`). -/
def solveCheck (m r s : ℕ) (b : K) (g : Fin m → K) (f : Fin r → K) (A : Fin s → Fin (m + r) → K) :
    Bool :=
  match solve (m + r) s (Matrix.transpose A)
      (Fin.addCases (motive := fun _ => K) (fun i => -g i) (fun j => (f j)′ + b * f j)) with
  | .inl W => ansCheck b g f A W
  | .inr _ => false

end Generic

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

local instance : Differential ℚ := ⟨zeroDer⟩
def P (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def mk (a b : Poly ℚ) : RatFn ℚ := if h : b = 0 then 0 else ⟨a, b, h⟩
def η0 : Poly ℚ := P [1]

/-! ## `∫ log x/(x+1)`: LimitedIntegrate(`1/(x+1)`, `1/x`) at level 0, `g = (1/(x+1), −1/x)` -/
def g : List (RatFn ℚ) := [mk (P [1]) (P [1, 1]), mk (P [-1]) (P [0, 1])]

-- 1. normal denominator: `e = x² + x` with quotients `x`, `x + 1`; split `1·e`, `e` normal
--    (`−4·e + (2x+1)·De = 1`); `h = gcd(e, De) = 1` monic
#guard P [0, 1, 1] == (g.getD 0 0).den * P [0, 1] && P [0, 1, 1] == (g.getD 1 0).den * P [1, 1]
#guard splitCheck η0 (P [0, 1, 1]) 1 (P [0, 1, 1]) (P [0, 1, 1]) 1 1 1 (P [-4]) (P [1, 2]) 0
#guard gcdCheck (P [0, 1, 1]) (polyDM η0 (P [0, 1, 1])) 1 (P [0, 1, 1]) (P [1, 2]) (P [-4]) (P [1, 2])
-- negative control: a non-squarefree "split" witness fails (`s = x²`)
#guard !splitCheck η0 (P [0, 1, 1]) 1 (P [0, 1, 1]) (P [0, 0, 1]) 1 1 1 (P [-4]) (P [1, 2]) 0
-- 2. special part: none (primitive). 3. LinearConstraints, `d = x² + x`
#guard (let (q, r) := linCons (P [0, 1, 1]) g [P [0, 1], P [1, 1]]
  q == [0, 0] && r == [P [0, 1], P [-1, -1]])
-- rows (coefficients of `t⁰`, `t¹` of `Σ cᵢ rᵢ`): `−c₁ = 0`, `c₀ − c₁ = 0`
def lcRows : List (List ℚ) := [[0, -1], [1, -1]]
-- 4. bound: `μ = min(1, 1) = 1`, `N = deg h + max 0 (1 − μ) = 0`
#guard min (nuInf (g.getD 0 0)) (nuInf (g.getD 1 0)) == 1
-- 5. SPDE: `a = 1`, no step. 6. the Liouvillian round `j = 0` on `q = (0, 0)`, **executed**
def run : Option (LSx ℚ) := runX (1 : ℚ) (cfOracle 0) 1 (initX [0, 0])
#guard match run with
  | some S => S.P == [0, 0, P [1]] && S.Q.all (· == 0) && S.rows == [[0, 0, 0]]
  | none => false
def runS : LSx ℚ := run.getD ⟨[], [], []⟩
-- 7. the answer on `(c₀, c₁ ; e₀, e₁, e₂)`: link rows, state rows, LinearConstraints rows
def ansf : List ℚ := runS.P.map fun p => p.eval 0
def ansA : List (List ℚ) := outRows 2 runS ++ lcRows.map (· ++ [0, 0, 0])
#guard ansf == [0, 0, 1] && ansA.length == 5

/-! ### Over `k = ℚ(x)`: `Check` with `W` from `solve`, then the kernel (array-based) -/

abbrev k := Frac ℚ
def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body
def x : k := Frac.X
def liftQ (a : ℚ) : k := Frac.cst a
def liftP (p : Poly ℚ) : k := Frac.mk (RatFn.ofPoly p)

def fk : List k := runS.P.map liftP
def Ak : List (List k) := ansA.map fun (r : List ℚ) => r.map liftQ
def gk : Fin 2 → k := ![1 / (x + 1), -1 / x]
-- `W` is computed by `solve`, and the answer passes `ParamRdeAns.Check`
#guard withDx (solveCheck 2 3 5 0 gk (vec 3 fk) (mat 5 5 Ak))
-- negative control: dropping the LinearConstraints rows makes the answer unsound (no `W`)
#guard withDx (!solveCheck 2 3 3 0 gk (vec 3 fk) (mat 3 5 (Ak.take 3)))

-- 8. ConstantSystem (array-based; the rows are constant) and the kernel (array-based)
def cs : List (EqnArr k) := withDx (constantSystemArr 5 (Ak.map fun r => (r.toArray, 0)))
def ker : List (Array k) := kernelArr cs.length 5 (cs.map (·.1)).toArray
#guard ker.length == 1
-- every kernel vector has `c₀ = 0`: `c₀ = 1` is impossible, LimitedIntegrate answers **no**
#guard ker.all fun v => v.getD 0 0 == 0
#guard ker.map (·.toList) == [[0, 0, 0, 0, 1]]

/-! ## Honest-input control: `∫ log x`, LimitedIntegrate(`1`, `1/x`), `g = (1, −1/x)` -/
def gc : List (RatFn ℚ) := [mk (P [1]) 1, mk (P [-1]) (P [0, 1])]
-- normal denominator `e = x`, `h = 1`; LinearConstraints `d = x`: `q = (1, 0)`, `r = (0, −1)`
#guard splitCheck η0 (P [0, 1]) 1 (P [0, 1]) (P [0, 1]) 1 1 1 0 1 0
#guard (let (q, r) := linCons (P [0, 1]) gc [P [0, 1], P [1]]
  q == [P [1], 0] && r == [0, P [-1]])
-- bound: `μ = 0`, `N = 1`; rounds `j = 1, 0` on `q = (1, 0)`, executed
#guard min (nuInf (gc.getD 0 0)) (nuInf (gc.getD 1 0)) == 0
def runc : Option (LSx ℚ) := runX (1 : ℚ) (cfOracle 0) 2 (initX [P [1], 0])
def runcS : LSx ℚ := runc.getD ⟨[], [], []⟩
#guard runc.isSome
def fck : List k := runcS.P.map liftP
def Ack : List (List k) :=
  (outRows 2 runcS ++ [[0, -1] ++ List.replicate runcS.P.length 0]).map fun (r : List ℚ) => r.map liftQ
def gck : Fin 2 → k := ![1, -1 / x]
#guard withDx (solveCheck 2 runcS.P.length Ack.length 0 gck (vec runcS.P.length fck)
  (mat Ack.length (2 + runcS.P.length) Ack))
def csc : List (EqnArr k) :=
  withDx (constantSystemArr (2 + runcS.P.length) (Ack.map fun r => (r.toArray, 0)))
def kerc : List (Array k) := kernelArr csc.length (2 + runcS.P.length) (csc.map (·.1)).toArray
-- a kernel vector with `c₀ ≠ 0` exists: LimitedIntegrate has a solution (`∫ log x` integrable)
#guard kerc.any fun v => v.getD 0 0 != 0
-- and it recovers `v = Σ dⱼ fⱼ = x` with `c₀ = 1`, `c₁ = 0`
#guard kerc.any fun v => v.getD 0 0 == 1 && v.getD 1 0 == 0 &&
  ((List.range runcS.P.length).map fun j => v.getD (2 + j) 0 * fck.getD j 0).sum == x

/-! ## Degenerate setting `M = 0` (no parameters): the answer must span the constants

`Dy = 0`: normal denominator and LinearConstraints are empty, the bound is `N = 0`, and round
`j = 0` queries `()`; `constFieldAns` answers `f = (1)`. So the basis is `(1)`, which spans the
constants: `Spans` holds (`y′ = 0 ⇒ y ∈ ℚ`, P3's `MO_constants` in the model). -/
def run0 : Option (LSx ℚ) := runX (1 : ℚ) (cfOracle 0) 1 (initX [])
#guard match run0 with
  | some S => S.P == [P [1]] && S.rows == [[0]]
  | none => false
-- `g = (0)` (one zero right side): the basis is `(0, 1)`, still spanning the constants
def runZ : Option (LSx ℚ) := runX (1 : ℚ) (cfOracle 0) 1 (initX [0])
#guard match runZ with
  | some S => S.P == [0, P [1]]
  | none => false

end Risch.P10bPath

/-! ## H-1: a forced internal failure answers `unknown`, never "no" (review H-1, option (a))

`liX` mirrors `limitedIntegrateX` on the twins: `fail` when the rounds fail (an oracle answer
fails its check) or when no `W` exists; otherwise the kernel decides. `ippX` mirrors `ippFromLI`. -/
namespace Risch.P10bPath

open Risch.Linear

local instance : Differential ℚ := ⟨zeroDer⟩

inductive LIA where
  | sol
  | no
  | fail
deriving DecidableEq

inductive IPPS where
  | reduce
  | notElementary
  | internalError
deriving DecidableEq

def ippX : LIA → IPPS
  | .sol => .reduce
  | .no => .notElementary
  | .fail => .internalError

/-- LimitedIntegrate on the twins: the rounds with `oracle`, the answer's `Check` (with `W`), then
the kernel. -/
def liX (oracle : List ℚ → Option (LAns ℚ)) (nRounds : ℕ) (q : List (Poly ℚ))
    (lcR : List (List ℚ)) (gv : Fin 2 → k) : LIA :=
  match runX (1 : ℚ) oracle nRounds (initX q) with
  | none => .fail
  | some S =>
    let fk := S.P.map liftP
    let Ak := (outRows 2 S ++ lcR.map (· ++ List.replicate S.P.length 0)).map
      fun (r : List ℚ) => r.map liftQ
    if !withDx (solveCheck 2 S.P.length Ak.length 0 gv (vec S.P.length fk)
        (mat Ak.length (2 + S.P.length) Ak)) then .fail
    else
      let cs := withDx (constantSystemArr (2 + S.P.length) (Ak.map fun r => (r.toArray, 0)))
      let ker := kernelArr cs.length (2 + S.P.length) (cs.map (·.1)).toArray
      if ker.any (fun v => v.getD 0 0 != 0) then .sol else .no

-- honest: `∫ log x/(x+1)` is "no", `∫ log x` is a solution
#guard liX (cfOracle 0) 1 [0, 0] lcRows gk == .no
#guard ippX (liX (cfOracle 0) 1 [0, 0] lcRows gk) == .notElementary
#guard liX (cfOracle 0) 2 [P [1], 0] [[0, -1]] gck == .sol

/-- A forced internal failure: an oracle that answers for the wrong `b` (its answer fails
`ansCheck`), so the rounds fail. -/
def brokenOracle (g : List ℚ) : Option (LAns ℚ) :=
  let gv : Fin g.length → ℚ := fun i => g.get i
  let ans := Risch.Rde.constFieldAns (1 : ℚ) gv
  let f : Fin 1 → ℚ := ans.f
  let A : Fin 1 → Fin (g.length + 1) → ℚ := ans.A
  let W : Fin 1 → ℚ := ans.W
  if ansCheck 0 gv f A W then some ([f 0], [List.ofFn (A 0)]) else none
-- the forced failure gives `fail`, hence `internalError`, on both inputs: **never "no"**
#guard liX brokenOracle 1 [0, 0] lcRows gk == .fail
#guard ippX (liX brokenOracle 1 [0, 0] lcRows gk) == .internalError
#guard liX brokenOracle 2 [P [1], 0] [[0, -1]] gck == .fail
-- a second forced failure: the LinearConstraints rows dropped, so no `W` exists (unsound answer)
#guard liX (cfOracle 0) 1 [0, 0] [] gk == .fail
#guard ippX (liX (cfOracle 0) 1 [0, 0] [] gk) != .notElementary

end Risch.P10bPath
```

### `~/scratch/p10b/S14.lean`: S14′ v2 draft body and the L-3 forgeries

```lean
import Risch

/-!
# S14′ v2, draft body (for the pre-sign-off checklist; P10b review L-3)

A computable draft of the root-sum check and of `checkTowerIntegral`'s identity, generic over a
differential field `K` (the run's `Lvl n`). It is tested at level 0 (`K = ℚ(x)`):
* honest: `∫ 1/(x² − 2)` as a root sum over `R = z² − 1/8`, and `∫ 1/x` as a rational log;
* the L-3 forgeries `R = z`, constant `R`, `R = (z − 1)²`, each rejected by exactly the new
  condition. Each is accepted by the check **without** that condition (the control shows the
  condition is load-bearing). For `(z − 1)²` it is proved that **no** squarefree witness exists;
* the S14 degenerate log terms `(0, u)`, `(c, 0)`, and a wrong `v`.
-/

namespace Risch.S14Draft

open Risch CompPoly CPolynomial Risch.Poly
open scoped Differential

section Generic

variable {K : Type*} [Field K] [DecidableEq K] [Differential K]

/-- A root sum with D5's evidence on `K` data (Appendix H v2's `RootSumX`). -/
structure RootSumX (K : Type*) [Field K] where
  R : Poly ℚ
  S : Poly K
  u : Poly ℚ
  v : Poly ℚ
  A : Poly K
  B : K
  Q : Poly K
  e : ℚ
  g : Poly K
  H : Poly K

def toK (p : Poly ℚ) : Poly K :=
  CPolynomial.ofArray ((List.range (p.natDegree + 1)).map fun i => ((p.coeff i : ℚ) : K)).toArray
/-- `D` coefficientwise (`z` is a constant). -/
def dz (p : Poly K) : Poly K := CPolynomial.ofArray (p.val.map (·′))

/-- Power sums `p₀, …, p_{N-1}` of the roots of `R` (Newton's identities), with multiplicity. -/
def powerSums (R : Poly ℚ) (N : ℕ) : List ℚ :=
  let n := R.natDegree
  let c : ℕ → ℚ := fun i => R.coeff i / R.leadingCoeff
  (List.range N).foldl (fun ps k =>
    if k = 0 then ps ++ [(n : ℚ)]
    else
      let s := ((List.range (k - 1)).map fun i =>
        (if n ≥ i + 1 then c (n - (i + 1)) else 0) * ps.getD (k - (i + 1)) 0).sum
      let t := if k ≤ n then (k : ℚ) * c (n - k) else
        ((List.range (n)).map fun i => c i * ps.getD (k - n + i) 0).sum - 0
      ps ++ [-(s + (if k ≤ n then t else 0))]) []

/-- The conditions of one root sum. Flags switch off the three new conditions (controls). -/
def rootOk (useR0 useDeg useSq : Bool) (rs : RootSumX K) : Bool :=
  rs.R != 0 &&
  (!useDeg || 1 ≤ rs.R.natDegree) &&
  (!useR0 || rs.R.eval 0 != 0) &&
  (!useSq || rs.u * rs.R + rs.v * derivative rs.R == 1) &&
  rs.B != 0 && rs.e != 0 &&
  (rs.g == 0 || rs.g.natDegree < rs.R.natDegree) &&
  rs.S * rs.A - CPolynomial.C rs.B == toK rs.R * rs.Q &&
  CPolynomial.C (rs.e : K) * CPolynomial.X * dz rs.S * rs.A == rs.g + toK rs.R * rs.H

/-- Its contribution `Tr_R(z·DS/S) = (Σⱼ pⱼ·gⱼ)/(e·B)`. -/
def contrib (rs : RootSumX K) : K :=
  let ps := powerSums rs.R rs.R.natDegree
  ((List.range rs.R.natDegree).map fun j => (ps.getD j 0 : K) * rs.g.coeff j).sum /
    ((rs.e : K) * rs.B)

/-- **S14′ v2, draft**: nonzero log terms, every root sum passes, and the identity. -/
def check (useR0 useDeg useSq : Bool) (f v : K) (logs : List (ℚ × K))
    (roots : List (RootSumX K)) : Bool :=
  logs.all (fun cu => cu.1 != 0 && cu.2 != 0) &&
  roots.all (rootOk useR0 useDeg useSq) &&
  f == v′ + (logs.map fun cu => (cu.1 : K) * cu.2′ / cu.2).sum + (roots.map contrib).sum

def checkV2 (f v : K) (logs : List (ℚ × K)) (roots : List (RootSumX K)) : Bool :=
  check true true true f v logs roots

end Generic

def zeroDer : Derivation ℤ ℚ ℚ where
  toFun := fun _ => 0
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp
  map_one_eq_zero' := rfl
  leibniz' := fun _ _ => by simp

abbrev k := Frac ℚ
def withDx {α : Type} (body : [Differential k] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  body
def x : k := Frac.X
def PQ (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray
def PK (l : List k) : Poly k := CPolynomial.ofArray l.toArray

#guard powerSums (PQ [-1/8, 0, 1]) 2 == [2, 0]
#guard powerSums (PQ [1, -2, 1]) 2 == [2, 2]
#guard powerSums (PQ [6, -5, 1]) 3 == [2, 5, 13]

/-! ## Honest certificates -/

/-- `∫ 1/(x² − 2) = Σ_{8α² = 1} α·log(x − 4α)`: `R = z² − 1/8`, `S = x − 4z`; `u·R + v·R′ = 1`
with `u = −8`, `v = 4z`; `S·(x + 4z) − (x² − 2) = R·(−16)`; `z·DS·A = xz + 1/2 + R·4`. -/
def rsHonest : RootSumX k :=
  ⟨PQ [-1/8, 0, 1], PK [x, -4], PQ [-8], PQ [0, 4], PK [x, 4], x ^ 2 - 2, PK [-16], 1,
    PK [1/2, x], PK [4]⟩
#guard withDx (checkV2 (1 / (x ^ 2 - 2)) 0 [] [rsHonest])
#guard withDx (checkV2 (1 / x) 0 [(1, x)] [])
#guard withDx (checkV2 (0 : k) 0 [] [])
-- negative controls: a wrong `v`, a wrong integrand
#guard withDx (!checkV2 (1 / (x ^ 2 - 2)) x [] [rsHonest])
#guard withDx (!checkV2 (2 / (x ^ 2 - 2)) 0 [] [rsHonest])

/-! ## Degenerate log terms (S14 policy) -/
#guard withDx (!checkV2 0 0 [(0, x)] [])
#guard withDx (!checkV2 (0 : k) 0 [(1, 0)] [])

/-! ## L-3 forgeries -/

/-- `R = z`: the root sum is `0·log S(0)`, vacuous. `u = 0`, `v = 1`; `S·1 − x = 0`;
`z·DS·1 = 0 + z·1`. -/
def fz : RootSumX k := ⟨PQ [0, 1], PK [x], 0, PQ [1], PK [1], x, 0, 1, 0, PK [1]⟩
#guard withDx (!checkV2 0 0 [] [fz])
#guard withDx (check false true true 0 0 [] [fz])   -- control: accepted without `R(0) ≠ 0`

/-- `R = 1` (degree 0): no roots, vacuous. `u = 1`, `v = 0`; `S·1 − x = 0`; `z·DS·1 = 0 + 1·z`. -/
def fc : RootSumX k := ⟨PQ [1], PK [x], PQ [1], 0, PK [1], x, 0, 1, 0, PK [0, 1]⟩
#guard withDx (!checkV2 0 0 [] [fc])
#guard withDx (check true false true 0 0 [] [fc])   -- control: accepted without `deg R ≥ 1`

/-- `R = (z − 1)²`, `S = x`: the trace counts the root `1` twice, so it certifies `2/x` while
the display reads `1·log x`. -/
def fsq (u v : Poly ℚ) : RootSumX k :=
  ⟨PQ [1, -2, 1], PK [x], u, v, PK [1], x, 0, 1, PK [0, 1], 0⟩
#guard withDx (check true true false (2 / x) 0 [] [fsq 0 0])   -- control: accepted without the witness
#guard withDx (!checkV2 (2 / x) 0 [] [fsq 0 0])
#guard withDx (!checkV2 (2 / x) 0 [] [fsq (PQ [1]) (PQ [-1/2])])

/-- **No** squarefree witness exists for `(z − 1)²`: evaluate `u·R + v·R′` at `z = 1`. -/
theorem no_sqfree_witness (u v : Polynomial ℚ) :
    u * (Polynomial.X - 1) ^ 2 + v * Polynomial.derivative ((Polynomial.X - 1) ^ 2) ≠ 1 := by
  intro h
  have := congrArg (Polynomial.eval 1) h
  simp [Polynomial.derivative_pow] at this

end Risch.S14Draft

/-! ## L-4: the producer's output has no vacuous terms

`producerShape`: no root sum has `S` constant at every root (`DS ≢ 0 mod R`), and no two root sums
share `S` (no cancelling pair). The certificates the run's producer emits (the honest ones below,
built from Rothstein–Trager at the actual residues) pass it. The review's vacuous forms V1 and V2
fail it, while still passing the S14′ check (the lead's decision: no new check). -/
namespace Risch.S14Draft

open Risch CompPoly CPolynomial Risch.Poly

def producerShape {K : Type*} [Field K] [DecidableEq K] [Differential K]
    (roots : List (RootSumX K)) : Bool :=
  roots.all (fun rs => dz rs.S % toK rs.R != 0) &&
  (roots.zip (List.range roots.length)).all fun (rs, i) =>
    (roots.zip (List.range roots.length)).all fun (rs', j) => i == j || rs.S != rs'.S

#guard withDx (producerShape [rsHonest])
/-- V1: `S = 1` at the root of `R = z − 1` (contributes `0`). -/
def v1 : RootSumX k := ⟨PQ [-1, 1], PK [1], 0, PQ [1], PK [1], 1, 0, 1, 0, 0⟩
#guard withDx (checkV2 0 0 [] [v1])          -- accepted by S14′ (sound, vacuous)
#guard withDx (!producerShape [v1])          -- not producer-shaped
/-- V2: the cancelling pair `log x − log x` (`R = z − 1` and `R = z + 1`, both `S = x`). -/
def v2a : RootSumX k := ⟨PQ [-1, 1], PK [x], 0, PQ [1], PK [1], x, 0, 1, PK [1], PK [1]⟩
def v2b : RootSumX k := ⟨PQ [1, 1], PK [x], 0, PQ [1], PK [1], x, 0, 1, PK [-1], PK [1]⟩
#guard withDx (checkV2 0 0 [] [v2a, v2b])    -- accepted by S14′ (sound, vacuous)
#guard withDx (!producerShape [v2a, v2b])    -- not producer-shaped
-- `contrib` with `deg R = 1` (one root `α = 1`): `1·Dx/x = 1/x` (the per-root-sum lemma's degenerate row)
#guard withDx (rootOk true true true v2a && contrib v2a == 1 / x)

/-! ## M-1 path: `∫ (1/(x((log x)² − 2)) + log x/(x + 1))` at level 1

`K₁ = ℚ(x)(t)`, `t = log x`. Hermite: `h = 1/(x(t² − 2))` (simple), `p = t/(x+1)`.
ResidueReduce: `d = t² − 2`, `a = 1/x`, `Dd = 2t/x`; `R(z) = (1 − 8z²)/x²`, monic part `z² − 1/8`
(constant coefficients), computed at `deg d + 1 = 3` points by the **fixed-size** resultant (F1).
The root sum `Σ_{8α²=1} α·log(t − 4α)` passes `rootOk` (the per-root-sum check, M-1), and
`contrib` equals `h`. So the remainder `f − contrib = t/(x+1)` lies in `k[t]`, and IPP queries
LimitedIntegrate(`1/(x+1)`, `1/x`), which answers **no** (`Path.lean`). So `notElementary`, by
`ipp_no`, `contrib_sound` and `hasElemAny_sub_logDeriv`. **Honest control:** for
`f′ = 1/(x((log x)² − 2))` alone the remainder is `0`, and the whole certificate passes S14′. -/

abbrev k₁ := Frac k
def withDx1 {α : Type} (body : [Differential k₁] → α) : α :=
  letI : Differential ℚ := ⟨zeroDer⟩
  letI : Differential k := ⟨Frac.derivation (CPolynomial.C 1)⟩
  letI : Differential k₁ := ⟨Frac.derivation (CPolynomial.C (1 / x))⟩
  body
def t : k₁ := Frac.X
def up (a : k) : k₁ := Frac.cst a
def P1 (l : List k₁) : Poly k₁ := CPolynomial.ofArray l.toArray
def Pk (l : List k) : Poly k := CPolynomial.ofArray l.toArray

-- the resultant at `z = 0, 1, 2` (fixed sizes `(2, 1)`): `(1 − 8z²)/x²`
#guard withDx ((List.range 3).all fun i =>
  resultantMN (Pk [-2, 0, 1]) (Pk [1 / x] - CPolynomial.C (i : k) * Pk [0, 2 / x]) 2 1 ==
    (1 - 8 * (i : k) ^ 2) / x ^ 2)

def rs1 : RootSumX k₁ :=
  ⟨PQ [-1/8, 0, 1], P1 [t, -4], PQ [-8], PQ [0, 4], P1 [t, 4], t ^ 2 - 2, P1 [-16], 1,
    P1 [up (1 / (2 * x)), t / up x], P1 [up (4 / x)]⟩
#guard withDx1 (rootOk true true true rs1)
#guard withDx1 (contrib rs1 == 1 / (up x * (t ^ 2 - 2)))
-- the remainder is the polynomial `t/(x+1)`: IPP's input (then LimitedIntegrate says no)
def f1 : k₁ := 1 / (up x * (t ^ 2 - 2)) + t / up (x + 1)
#guard withDx1 (f1 - contrib rs1 == t / up (x + 1))
-- honest control: `f′` alone has remainder `0` and its certificate passes S14′
#guard withDx1 (checkV2 (1 / (up x * (t ^ 2 - 2))) 0 [] [rs1])
-- negative control: the certificate does not certify `f1` (the `t/(x+1)` part is not integrable)
#guard withDx1 (!checkV2 f1 0 [] [rs1])
#guard withDx1 (producerShape [rs1])

end Risch.S14Draft
```

### `~/scratch/p10b/Agree.lean`: `LStateX.next_agree` and its degenerate witnesses

```lean
import Risch

/-!
# P10b draft: `LStateX.next` with a body, and `LStateX.next_agree` proved (checklist item 2)

Appendix H v2 states `LStateX.next_agree` for a `sorry` body. Here the body follows `LState.next`
(P9), and the agreement is proved for **every** input. That includes the degenerate witnesses:
- an answer with `r = 0` (empty basis);
- a state with `M = 0`;
- `j = 0`, where `X^(j−1) = X^0` but the coefficient `η₀·0·f` is `0` on both sides;
- `η₀ = 0`;
- an answer with no rows (`s = 0`).

Each is a corollary below.
-/

namespace Risch.P10bAgree

open Polynomial
open scoped Differential

variable {K : Type*} [Field K] [DecidableEq K] {L : Type*} [Field L]

structure LStateX (K : Type*) [Field K] (m : ℕ) where
  M : ℕ
  emb : Fin m → Fin M
  P : Fin M → Risch.Poly K
  Q : Fin M → Risch.Poly K
  rows : List (Fin M → K)

noncomputable def LStateX.toModel (φ : K →+* L) {m : ℕ} (S : LStateX K m) : Rde.LState L m :=
  ⟨S.M, S.emb, fun l => (CompPoly.CPolynomial.toPoly (S.P l)).map φ,
    fun l => (CompPoly.CPolynomial.toPoly (S.Q l)).map φ, S.rows.map fun v j => φ (v j)⟩

def ansMap (φ : K →+* L) {m : ℕ} (a : Rde.ParamRdeAns K m) : Rde.ParamRdeAns L m :=
  ⟨a.r, fun j => φ (a.f j), a.s, fun l j => φ (a.A l j), fun l => φ (a.W l)⟩

open CompPoly CPolynomial in
/-- The executable round (computable), following `LState.next`. -/
def LStateX.next (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ) (ans : Rde.ParamRdeAns K S.M) :
    LStateX K m where
  M := S.M + ans.r
  emb := fun i => Fin.castAdd ans.r (S.emb i)
  P := Fin.append S.P fun x => CPolynomial.C (ans.f x) * CPolynomial.X ^ j
  Q := Fin.append (fun l => S.Q l - CPolynomial.C ((S.Q l).coeff j) * CPolynomial.X ^ j)
    fun x => -(CPolynomial.C (η₀ * j * ans.f x) * CPolynomial.X ^ (j - 1))
  rows := S.rows.map (fun v => Fin.append v 0) ++ List.ofFn ans.A

theorem LStateX.next_agree (φ : K →+* L) (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ)
    (ans : Rde.ParamRdeAns K S.M) :
    (S.next η₀ j ans).toModel φ = (S.toModel φ).next (φ η₀) j (ansMap φ ans) := by
  simp only [LStateX.next, LStateX.toModel, Rde.LState.next, ansMap]
  congr 1
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp
    · simp [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly]
  · funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Fin.append_left, CompPoly.CPolynomial.toPoly_sub,
        CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.C_toPoly,
        CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.X_toPoly, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        ← CompPoly.CPolynomial.coeff_toPoly, Polynomial.coeff_map]
    · simp [CompPoly.CPolynomial.toPoly_neg, CompPoly.CPolynomial.toPoly_mul,
        CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
        CompPoly.CPolynomial.X_toPoly]
  · simp only [List.map_append, List.map_map, Function.comp_def, List.map_ofFn]
    congr 1
    · refine List.map_congr_left fun v _ => ?_
      funext l
      refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.castAdd ans.r i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.castAdd ans.r i)
        rw [Fin.append_left, Fin.append_left]
      · show φ (Fin.append v (0 : Fin ans.r → K) (Fin.natAdd S.M i)) =
          Fin.append (fun j => φ (v j)) (0 : Fin ans.r → L) (Fin.natAdd S.M i)
        rw [Fin.append_right, Fin.append_right]
        simp

/-! ## The degenerate witnesses, as corollaries -/

/-- `r = 0`: the empty answer. -/
example (φ : K →+* L) (η₀ : K) {m : ℕ} (S : LStateX K m) (j : ℕ) :
    (S.next η₀ j ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩).toModel φ =
      (S.toModel φ).next (φ η₀) j (ansMap φ ⟨0, Fin.elim0, 0, Fin.elim0, Fin.elim0⟩) :=
  LStateX.next_agree φ η₀ S j _

/-- `M = 0`, `j = 0`, `η₀ = 0`. -/
example (φ : K →+* L) (ans : Rde.ParamRdeAns K 0) :
    ((⟨0, Fin.elim0, Fin.elim0, Fin.elim0, []⟩ : LStateX K 0).next 0 0 ans).toModel φ =
      ((⟨0, Fin.elim0, Fin.elim0, Fin.elim0, []⟩ : LStateX K 0).toModel φ).next (φ 0) 0
        (ansMap φ ans) :=
  LStateX.next_agree φ 0 (⟨0, Fin.elim0, Fin.elim0, Fin.elim0, []⟩ : LStateX K 0) 0 ans

end Risch.P10bAgree
```

### `~/scratch/p10b/Res.lean`: the fixed-size resultant (finding F1)

```lean
import Risch

/-!
# P10b draft check: `rtResultantM` must use the generic sizes (degenerate evaluation points)

`toPoly_rtResultantM` (Appendix H v2) computes `res_t(d, a − z·B)` by evaluation at `z = 0, …, N`
and interpolation. At an evaluation point where the `t`-degree of `a − z·B` drops, the resultant
**at the natural sizes** differs from the value of the generic resultant. Only the **fixed-size**
resultant (`resultantMN`, Phase 1, with sizes `deg d` and `deg_t(a − z·B)` generically) agrees.

Example: `d = 2t² + 1`, `a = 2t + 1`, `B = 2t`. Generically `a − zB = (2 − 2z)t + 1`, and
`R(z) = Res_{2,1} = 2·1² + 1·(2 − 2z)² = 2 + (2 − 2z)²`, so `R(1) = 2`. At `z = 1`, `a − B = 1`:
- `resultantMN d 1 2 1 = 2` (correct);
- `resultant d 1 = 1` at the natural sizes `(2, 0)` (wrong).

So the implementation must use `resultantMN` with the generic sizes, and the evaluation points
must number at least `deg_z R + 1 ≤ deg d + 1`.
-/

open Risch CompPoly CPolynomial Risch.Poly

def PQ (l : List ℚ) : Poly ℚ := CPolynomial.ofArray l.toArray

#guard resultantMN (PQ [1, 0, 2]) (PQ [1]) 2 1 == 2
#guard resultant (PQ [1, 0, 2]) (PQ [1]) == 1
#guard (2 + (2 - 2 * 1) ^ 2 : ℚ) == 2
-- at a point where the degree does not drop (`z = 0`), the two agree with `R(0) = 6`
#guard resultantMN (PQ [1, 0, 2]) (PQ [1, 2]) 2 1 == 6
#guard resultant (PQ [1, 0, 2]) (PQ [1, 2]) == 6
```

## Appendix I: the P10c part 2 draft, v2 (`~/scratch/p10c2/Part2.lean`)

Revised after the P10c part-2 review (P10c status 7). Elaborates with 0 errors, 39 `sorry` warnings
(scratch only) and 24 passing `#guard`s. v1 (status 6) is in git at `0f2a38f` and in
`~/scratch/p10c2/Part2v1.lean`.

```lean
import Risch

/-!
# P10c part 2, draft v2: statements for sign-off (scratch; `sorry` only here)

Revised after the P10c part-2 review (`notes/reviews/2026-11-03-p10c2.md`). v1 is in git at
`0f2a38f` (ADR 0005 Appendix I) and in `~/scratch/p10c2/Part2v1.lean`.

**Naming convention.** `logStageB` below is `logStage`'s body with `logPartB` in place of
`logPartX` and the factor source `Rs` as a parameter. At implementation it **replaces** `logStage`'s
body, so `stepRunG`, `runX` and `risch` then run it. `runX_total`, `runX_int_check` and the
headlines below are about the run **after** that switch. (v1 stated `logStage_ne_err` about the
current `logStage`, which is false today: the three fuzz targets reach `err`.)

Signed-off statements restated unchanged at the end: `paramAns_isSome` (Appendix H v5),
`risch_ne_unknown_of_logTower` and `risch_correct_logTower` (P0). The proof of the headline is
`exists_realization` + `risch_sound` + `risch_ne_unknown_of_logTower` (review L-4).
-/

namespace Risch.Run.P10c2

open Polynomial Risch Risch.Run Risch.Rde Risch.Linear CompPoly
open scoped Differential

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 1. The rational reader -/

/-- **Complete on rationals** (row 5; no regularity). -/
theorem lvlToRat_ratCast (n : ℕ) (q : ℚ) : lvlToRat n (q : Lvl n) = some q := sorry

/-- **Sound** (new, M-4 and L-4): a read rational is the element. With it, `runX_int_check` needs
no regularity. -/
theorem lvlToRat_sound (n : ℕ) (a : Lvl n) (q : ℚ) (h : lvlToRat n a = some q) :
    a = (q : Lvl n) := sorry

/-! ## 2. Core 2: a monic divisor of a rational polynomial is rational (no regularity) -/

theorem monic_dvd_toK_rat (n : ℕ) (R : Poly ℚ) (hR : R ≠ 0) (G : Poly (Lvl n))
    (hG : G.leadingCoeff = 1) (hdvd : G ∣ toK (Lvl n) R) :
    ∃ Gq : Poly ℚ, G = toK (Lvl n) Gq := sorry

/-! ## 3. The (b′) producer: definitions -/

section Producer

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

/-- `R` made monic (`0` stays `0`). -/
def monicQ (R : Poly ℚ) : Poly ℚ := CPolynomial.C R.leadingCoeff⁻¹ * R

/-- **Factor witness check** (L-2, as P10.9 L-2 says): every factor is nonconstant, and the
product of the factors **made monic** is `rest` (the part left after the rational roots; it is
monic). A non-monic factorizer is therefore accepted. A failed check discards the witness. -/
def factorWitnessOk (rest : Poly ℚ) (Rs : List (Poly ℚ)) : Bool :=
  decide (Rs ≠ []) && Rs.all (fun Ri => decide (1 ≤ Ri.natDegree)) &&
    decide ((Rs.map monicQ).prod = rest)

/-- The factors used: the checked witness made monic, else `[rest]` (never `unknown`). -/
def factorsOf (rest : Poly ℚ) (Rs : List (Poly ℚ)) : List (Poly ℚ) :=
  if factorWitnessOk rest Rs then Rs.map monicQ else [rest]

/-- The product of the linear factors of the rational roots. -/
def linQ (rts : List ℚ) : Poly ℚ :=
  rts.foldr (fun c acc => acc * (CPolynomial.X - CPolynomial.C c)) 1

/-- What is left of `Rq` after its rational roots (as in `logPartX`). -/
def restQ (Rq : Poly ℚ) : Poly ℚ := CPolynomial.divR Rq (linQ (Poly.fastRationalRoots Rq))

/-- The monic part of `R`, read in `ℚ[z]` (as in `logPartX`; `none` if a coefficient is not
read). -/
def readMonic (R : Poly K) : Option (Poly ℚ) :=
  let cs := (List.range (R.natDegree + 1)).map fun i => ToRat.toRat? (R.coeff i / R.leadingCoeff)
  if cs.any Option.isNone then none else
    some (CPolynomial.ofArray (cs.map fun c => c.getD 0).toArray)

/-- The unit test of dynamic evaluation (`c` reduced modulo `R`): an extended gcd of `c` and `R`
in `K[z]`.
* gcd constant: `unit inv`, **checked** `c·inv ≡ 1 (mod R)`;
* gcd `g` non-constant: `g` made monic and read in `ℚ[z]` (`ToRat`; core 2 makes it rational on
  every tower), `H := R / G`, then **checked** (L-3): `G` monic, `0 < deg G < deg R`, `G·H = R`.
  This is `split G H`;
* anything else (a failed read or check): `fail`. -/
inductive UnitTest (K : Type) [Field K] [DecidableEq K] where
  | unit (inv : Poly K)
  | split (G H : Poly ℚ)
  | fail

def unitTest (R : Poly ℚ) (c : Poly K) : UnitTest K := sorry

/-- Euclid in `(K[z]/(R))[t]` (lists of coefficients in `t`, as `tGcd`). Coefficients are reduced
modulo `R` and zero leading coefficients stripped (L-2.1). Each leading coefficient is
unit-tested. The result is the gcd `S`, made monic (its leading coefficient is `1` modulo `R`),
or the first split met. `fuel` bounds the Euclid steps (`deg d + 2` at the call, as `tGcd`). -/
inductive DynGcd (K : Type) [Field K] [DecidableEq K] where
  | gcd (S : List (Poly K))
  | split (G H : Poly ℚ)
  | fail

def dynGcd (R : Poly ℚ) (fuel : ℕ) (p q : List (Poly K)) : DynGcd K := sorry

variable [Differential K]

/-- **The (b′) root sums.** `fuel = 0`: `none`. `fuel + 1`: `dynGcd R (deg d + 2) (tConst d)
(tRT (toK K R) a B)`.
* `gcd S`: D5's evidence exactly as `rootSumX` (one root sum, `[rs]`);
* `split G H`: `rootSumsB … fuel G ++ rootSumsB … fuel H`;
* `fail`: `none`.

**Fuel (L-1):** a split recursion of depth `fuel`. `deg R ≤ fuel` suffices: a proper split
lowers `deg` in both branches, and a degree-1 modulus never splits. The split recursion is on
`deg R` alone; `deg_t` is the measure inside one `dynGcd` (L-4). -/
def rootSumsB (η₀ : K) (a B d : Poly K) (fuel : ℕ) (R : Poly ℚ) :
    Option (List (RootSumG (Frac K))) := sorry

/-- **The (b′) log part**: rational residues as in `logPartX`, then `rootSumsB` (fuel `deg Rᵢ`)
on each of `factorsOf rest (Rs rest)`. -/
def logPartB (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K) :
    Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) :=
  match readMonic R with
  | none => none
  | some Rm =>
    let Rq := sqfreeQ Rm
    let rts := Poly.fastRationalRoots Rq
    let logs : List (ℚ × Frac K) := rts.map fun (c : ℚ) =>
      (c, Frac.mk (RatFn.ofPoly (CPolynomial.gcdU d (a - CPolynomial.C (c : K) * B))))
    let rest := restQ Rq
    if rest.natDegree = 0 then some (logs, []) else
    ((factorsOf rest (Rs rest)).mapM fun Ri => rootSumsB η₀ a B d Ri.natDegree Ri).map
      fun rss => (logs, rss.flatten)

/-- The stage's data `(a, B, d, R)` (as computed in `logStage`). -/
def logInputs (η₀ : K) (f : Frac K) : Poly K × Poly K × Poly K × Poly K :=
  let η : Poly K := CPolynomial.C η₀
  let ghr := RatFn.hermiteReduceM η f.1
  let qad := residueInputsX ghr.2.1
  let B := Poly.polyDM η qad.2.2
  (qad.2.1, B, qad.2.2, rtResultantM qad.2.1 B qad.2.2)

/-- The remainder after Hermite and the log part (as in `logStage`). -/
def logRem (η₀ : K) (f : Frac K) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K))) :
    Frac K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let v₀ := Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1
  f - v₀′ - (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum - (roots.map contribG).sum

/-- **`logStage` with the (b′) producer** (replaces `logStage`'s body at implementation). -/
def logStageB (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (f : Frac K) : LogRes K :=
  letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
  let I := logInputs η₀ f
  if 0 < I.2.2.1.natDegree ∧ monicConstB I.2.2.2 = false then .no else
  match logPartB η₀ Rs I.1 I.2.1 I.2.2.1 I.2.2.2 with
  | none => .err
  | some (logs, roots) =>
    if roots.all rootOkG = false then .err else
    match ippEntryX (logRem η₀ f logs roots).1 with
    | none => .err
    | some p => .ok (Frac.mk (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).1) logs roots p

/-- Evaluation at `z = α` of a polynomial in `t` over `K[z]` (a list, as in `dynGcd`), after `φ`. -/
noncomputable def evalAt {k : Type*} [Field k] (φ : K →+* k) (S : List (Poly K)) (α : k) : k[X] :=
  ∑ j ∈ Finset.range S.length, Polynomial.C ((pm φ (S.getD j 0)).eval α) * Polynomial.X ^ j

end Producer

/-! ## 4. The producer's lemmas (H-1) -/

section ProducerLemmas

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]

/-- **`unitTest` is checked** (generic, any reader): a `unit` is an inverse modulo `R`, a `split`
is a proper monic rational divisor with its cofactor (L-3). -/
theorem unitTest_spec (R : Poly ℚ) (c : Poly K) :
    (∀ inv, unitTest R c = .unit inv → eRed (toK K R) (c * inv) = 1) ∧
    (∀ G H, unitTest R c = .split G H →
      G.leadingCoeff = 1 ∧ 0 < G.natDegree ∧ G.natDegree < R.natDegree ∧ G * H = R) := sorry

/-- **`unitTest` never fails on `Lvl n`** (core 2 with `lvlToRat_ratCast`; no regularity). -/
theorem unitTest_ne_fail (n : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (c : Poly (Lvl n)) (hc : eRed (toK (Lvl n) R) c ≠ 0) : unitTest R c ≠ .fail := sorry

/-- **Core 3, Euclid half** (generic, model form): at every root `α` of `R` in any field `k`
under any `φ`, the gcd `S` evaluates to the monic gcd of the evaluated inputs. -/
theorem dynGcd_spec (R : Poly ℚ) (fuel : ℕ) (p q S : List (Poly K))
    (h : dynGcd R fuel p q = .gcd S) {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly R).map (Rat.castHom k)).IsRoot α) :
    (evalAt φ S α).Monic ∧ evalAt φ S α ∣ evalAt φ p α ∧ evalAt φ S α ∣ evalAt φ q α ∧
      ∀ w : k[X], w ∣ evalAt φ p α → w ∣ evalAt φ q α → w ∣ evalAt φ S α := sorry

/-- **`dynGcd` never fails on `Lvl n`** at the call's shape (`unitTest_ne_fail`; stripping makes
every tested coefficient nonzero modulo `R`). -/
theorem dynGcd_ne_fail (n : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1) (h1 : 1 ≤ R.natDegree)
    (a B d : Poly (Lvl n)) (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (fuel : ℕ)
    (hfuel : d.natDegree + 2 ≤ fuel) :
    dynGcd R fuel (tConst d) (tRT (toK (Lvl n) R) a B) ≠ .fail := sorry

variable [Differential K]

/-- **Invariant of the split recursion** (L-2): the leaves are monic and multiply to `R`. -/
theorem rootSumsB_prod (η₀ : K) (a B d : Poly K) (fuel : ℕ) (R : Poly ℚ)
    (hR : R.leadingCoeff = 1) (rs : List (RootSumG (Frac K)))
    (h : rootSumsB η₀ a B d fuel R = some rs) :
    (rs.map (·.R)).prod = R ∧ ∀ r ∈ rs, r.R.leadingCoeff = 1 := sorry

/-- **The output passes `rootOkG`** (core 4; generic: a failed read gives `none`, never a bad
leaf). The hypotheses on `R` are discharged at the call by `restQ_spec`, `factorsOf_spec`. -/
theorem rootSumsB_rootOk (η₀ : K) (a B d : Poly K) (hd : d.leadingCoeff = 1)
    (hd1 : 1 ≤ d.natDegree) (fuel : ℕ) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (h0 : R.eval 0 ≠ 0) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R))
    (rs : List (RootSumG (Frac K))) (h : rootSumsB η₀ a B d fuel R = some rs) :
    letI : Differential (Frac K) := ⟨Frac.derivation (CPolynomial.C η₀)⟩
    ∀ r ∈ rs, rootOkG r = true := sorry

/-- **Core 3, leaf form** (generic, model form, M-3): at every root `α` of a leaf's `R`, its `S`
evaluates to the monic gcd `gcd(d, a − α·B)` (with `B = Dd`, the RT gcd). -/
theorem rootSumsB_root_gcd {k : Type*} [Field k] [CharZero k] (φ : K →+* k) (η₀ : K)
    (a B d : Poly K) (fuel : ℕ) (R : Poly ℚ) (rs : List (RootSumG (Frac K)))
    (h : rootSumsB η₀ a B d fuel R = some rs) (r : RootSumG (Frac K)) (hr : r ∈ rs) (α : k)
    (hα : ((CompPoly.CPolynomial.toPoly r.R).map (Rat.castHom k)).IsRoot α) :
    ∃ G : k[X], G.Monic ∧ G ∣ pm φ d ∧ G ∣ pm φ a - Polynomial.C α * pm φ B ∧
      (∀ w : k[X], w ∣ pm φ d → w ∣ pm φ a - Polynomial.C α * pm φ B → w ∣ G) ∧
      ((CompPoly.CPolynomial.toPoly r.S).map (psiF φ)).eval (algebraMap k (RatFunc k) α) =
        algebraMap k[X] (RatFunc k) G := sorry

end ProducerLemmas

/-- **Totality of the root sums on `Lvl n`** (H-1): for **every** monic squarefree nonconstant
`R`, so any accepted factor witness is harmless. No regularity: splits are read by core 2. -/
theorem rootSumsB_isSome {n : ℕ} (T : Tower n) (η₀ : Lvl n) (a B d : Poly (Lvl n))
    (hd : d.leadingCoeff = 1) (hd1 : 1 ≤ d.natDegree) (R : Poly ℚ) (hR : R.leadingCoeff = 1)
    (h1 : 1 ≤ R.natDegree) (hsq : Squarefree (CompPoly.CPolynomial.toPoly R)) (fuel : ℕ)
    (hfuel : R.natDegree ≤ fuel) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (rootSumsB η₀ a B d fuel R).isSome := sorry

/-! ## 5. Side conditions at the call (M-2, M-4) -/

section Side

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K] [Differential K]

/-- Hermite's denominator is monic (it is reduced). -/
theorem logInputs_den_monic (η₀ : K) (f : Frac K) :
    (logInputs η₀ f).2.2.1.leadingCoeff = 1 := sorry

/-- **`R(0) ≠ 0`** (M-4): `R(0) = ±res_t(d, a)`, nonzero since `a`, `d` are coprime. -/
theorem logInputs_eval_zero (η₀ : K) (f : Frac K) (h1 : 1 ≤ (logInputs η₀ f).2.2.1.natDegree) :
    (logInputs η₀ f).2.2.2.eval 0 ≠ 0 := sorry

/-- **The `deg d = 0` branch** (M-2): the residue test is skipped, and `R` is a nonzero constant
(so `monicConstB R` holds and its monic part is `1`). -/
theorem rtResultantM_deg_zero (η₀ : K) (f : Frac K) (h0 : (logInputs η₀ f).2.2.1.natDegree = 0) :
    (logInputs η₀ f).2.2.2 ≠ 0 ∧ (logInputs η₀ f).2.2.2.natDegree = 0 := sorry

/-- A nonzero constant passes the residue test. -/
theorem monicConstB_of_natDegree_eq_zero (R : Poly K) (hR : R ≠ 0) (h0 : R.natDegree = 0) :
    monicConstB R = true := sorry

/-- The squarefree part over `ℚ` (M-4): squarefree, monic and `≠ 0` at `0` when `R` is, a divisor
of `R` with the same roots. -/
theorem sqfreeQ_spec (R : Poly ℚ) (hR : R ≠ 0) :
    Squarefree (CompPoly.CPolynomial.toPoly (sqfreeQ R)) ∧
      (R.leadingCoeff = 1 → (sqfreeQ R).leadingCoeff = 1) ∧
      (R.eval 0 ≠ 0 → (sqfreeQ R).eval 0 ≠ 0) ∧ sqfreeQ R ∣ R ∧
      CompPoly.CPolynomial.toPoly R ∣ (CompPoly.CPolynomial.toPoly (sqfreeQ R)) ^ R.natDegree :=
  sorry

/-- **`rest` is monic** (M-4, the `hR` of `rootSumsB_prod` at the call), squarefree, `≠ 0` at
`0`, and `lin · rest = Rq` (`nodup_fastRationalRoots`, `mem_fastRationalRoots`, `divR_eq`). -/
theorem restQ_spec (Rq : Poly ℚ) (hm : Rq.leadingCoeff = 1)
    (hsq : Squarefree (CompPoly.CPolynomial.toPoly Rq)) :
    (restQ Rq).leadingCoeff = 1 ∧ Squarefree (CompPoly.CPolynomial.toPoly (restQ Rq)) ∧
      (Rq.eval 0 ≠ 0 → (restQ Rq).eval 0 ≠ 0) ∧
      linQ (Poly.fastRationalRoots Rq) * restQ Rq = Rq := sorry

/-- **The factors used** (M-4): monic, nonconstant, with product `rest`. Each divides `rest`, so
inherits squarefreeness and `R(0) ≠ 0`. -/
theorem factorsOf_spec (rest : Poly ℚ) (hm : rest.leadingCoeff = 1) (h1 : 1 ≤ rest.natDegree)
    (Rs : List (Poly ℚ)) :
    (∀ Ri ∈ factorsOf rest Rs, Ri.leadingCoeff = 1 ∧ 1 ≤ Ri.natDegree) ∧
      (factorsOf rest Rs).prod = rest := sorry

/-- **The rational logs have `c ≠ 0`, `u ≠ 0`** (M-4, S14′'s first conjunct), for a sound reader:
`c` is a root of `Rq` and `Rq(0) ≠ 0`; `u = gcdU d _ ≠ 0` as `d ≠ 0`. -/
theorem logPartB_logs_ne_zero (hread : ∀ (x : K) (q : ℚ), ToRat.toRat? x = some q → x = (q : K))
    (η₀ : K) (f : Frac K) (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K)))
    (h : logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
      (logInputs η₀ f).2.2.2 = some (logs, roots)) :
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := sorry

end Side

/-- **The monic part is read** (M-2, row 5): `monicConstB` makes each `coeff i / lc` a `T.D`
constant, `IsRegularTower T` makes it rational, `lvlToRat_ratCast` reads it. -/
theorem readMonic_isSome {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (R : Poly (Lvl n))
    (hR : R ≠ 0) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    monicConstB R = true → (readMonic R).isSome := sorry

/-- At level 0 the reader is `some`. -/
theorem readMonic_base (R : Poly ℚ) : (readMonic R).isSome := sorry

/-- **H-2, replacing `logPartB_isSome_iff`**: on `Lvl n` the log part succeeds for **every**
factor source, once the residue test passed. -/
theorem logPartB_isSome {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (η₀ : Lvl n)
    (f : Lvl (n + 1)) (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (0 < (logInputs η₀ f).2.2.1.natDegree → monicConstB (logInputs η₀ f).2.2.2 = true) →
      (logPartB η₀ Rs (logInputs η₀ f).1 (logInputs η₀ f).2.1 (logInputs η₀ f).2.2.1
        (logInputs η₀ f).2.2.2).isSome := sorry

/-! ## 6. The IPP entry (M-3 (a), in the model `MO C n` at every level) -/

/-- The converse of `ippEntryX_some`: a remainder whose image is a polynomial is entered. -/
theorem ippEntryX_isSome {K L : Type*} [Field K] [DecidableEq K] [Field L] (φ : K →+* L)
    (rem : RatFn K) (h : rm φ rem ∈ (algebraMap L[X] (RatFunc L)).range) :
    (ippEntryX rem).isSome := sorry

/-- **M-3 (a)**: after the log part, the remainder is a polynomial in the model. Proof plan:
`constantsAlgClosed_MO hreg C`, `rothsteinTrager_monomial` over `k = MO C n`, the inputs carried by
`emb C n` (`residueInputsX_spec`, `hermiteReduceM_map`), the root sums by `contribG_sound` and
`rootSumsB_root_gcd`, and the roots partitioned by `restQ_spec`, `factorsOf_spec`,
`rootSumsB_prod`. -/
theorem logPartB_rem_poly {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (u : Lvl n)
    (hu : u ≠ 0) (f : Lvl (n + 1)) (Rs : Poly ℚ → List (Poly ℚ)) (logs : List (ℚ × Lvl (n + 1)))
    (roots : List (RootSumX (n + 1))) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (0 < (logInputs (T.D u / u) f).2.2.1.natDegree →
        monicConstB (logInputs (T.D u / u) f).2.2.2 = true) →
      logPartB (T.D u / u) Rs (logInputs (T.D u / u) f).1 (logInputs (T.D u / u) f).2.1
        (logInputs (T.D u / u) f).2.2.1 (logInputs (T.D u / u) f).2.2.2 = some (logs, roots) →
      psiF (emb C n) (logRem (T.D u / u) f logs roots) ∈
        (algebraMap (MO C n)[X] (RatFunc (MO C n))).range := sorry

/-! ## 7. LimitedIntegrate: the solve output is constant (M-1) -/

/-- `solveArrQ`'s solution lies in any subfield containing the right-hand side (it is built from
`u` by `ℚ`-linear operations). -/
theorem solveArrQ_inl_mem {K : Type*} [Field K] [DecidableEq K] (S : Subfield K) (ι : ℚ →+* K)
    (m n : ℕ) (B : Array (Array ℚ)) (u : Array K) (hu : ∀ i, Arr.toVec m u i ∈ S)
    (x : Array K) (h : solveArrQ ι m n B u = .inl x) : ∀ j, Arr.toVec n x j ∈ S := sorry

/-- **The LI solve output is constant** (M-1): the entries of `liMat`, `liRhs` are constants
(`paramAns_spec`'s `Check`, pulled back along the injective `emb`), hence rational
(`IsRegularTower T`), hence read (`lvlToRat_ratCast`); so `ratWitnessOk` passes, `solveSel` takes
the `solveArrQ` branch, and `solveArrQ_inl_mem` with `S = Constants (Lvl n)` applies. -/
theorem liSolve_const {n : ℕ} (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w : Lvl n) (ans : ParamRdeAns (Lvl n) 2) (hans : paramAns T ![f, -w] = some ans)
    (x : Array (Lvl n))
    (hx : solveSel (Rat.castHom (Lvl n)) ToRat.toRat? ans.s (1 + ans.r) (Arr.ofMatrix (liMat ans))
      (Array.ofFn (liRhs ans)) = .inl x) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ∀ j, Arr.toVec (1 + ans.r) x j ∈ Constants (Lvl n) := sorry

/-! ## 8. Totality of the stages on regular log towers -/

variable {n : ℕ}

/-- **The level-below answer always exists** (Appendix H v5, unchanged). -/
theorem paramAns_isSome (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    {M : ℕ} (g : Fin M → Lvl n) : (paramAns T g).isSome := sorry

/-- LimitedIntegrate never fails (from `paramAns_isSome`, `limitedIntegrateX_fail`). -/
theorem limitedIntegrateX_ne_fail (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w : Lvl n) : limitedIntegrateX T f w ≠ .fail := sorry

/-- LimitedIntegrate's `sol` is a solution, so `ippCheckX` passes: `ParamRdeAns.sound` with
`IsConstVec` from `liSolve_const` (M-1). -/
theorem limitedIntegrateX_sol (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (f w b c : Lvl n) (h : limitedIntegrateX T f w = .sol b c) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    c′ = 0 ∧ f = b′ + c * w := sorry

/-- **The stages before IPP never fail**, for every factor source (rows 5–8). -/
theorem logStage_ne_err (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (u : Lvl n) (hu : u ≠ 0) (hreg' : IsRegularTower (T.snoc (.log u hu))) (f : Lvl (n + 1))
    (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    logStageB (T.D u / u) Rs f ≠ .err := sorry

/-- **Level 0 (M-3 (e))**: neither `no` (`Dℚ = 0`) nor `err` (the producer, proved in the model
`C(x)`). -/
theorem logStage_base_ok (f : Lvl 0) (Rs : Poly ℚ → List (Poly ℚ)) :
    letI : Differential ℚ := ⟨0⟩
    logStageB (1 : ℚ) Rs f ≠ .err ∧ logStageB (1 : ℚ) Rs f ≠ .no := sorry

/-- **The IPP loop never fails**: LimitedIntegrate never fails, `sol` passes `ippCheckX`, and the
degree drops (`ipp_next`), so the fuel `deg p + 1` suffices. -/
theorem ippLoop_ne_err (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T) (u : Lvl n)
    (p : Poly (Lvl n)) (acc : Frac (Lvl n)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    ippLoop (T.D u / u) (fun lc => limitedIntegrateX T lc (T.D u / u)) (p.natDegree + 1) p acc
      ≠ .err := sorry

/-- **An exp step is not yet implemented** (row 11). -/
theorem runX_exp (T : Tower n) (b : Lvl n) (f : Lvl (n + 1)) :
    runX (T.snoc (.exp b)) f = .notYetImplemented := rfl

/-- **The run never answers unknown on regular log towers** (after the switch to `logStageB`). -/
theorem runX_total (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T) (f : Lvl n) :
    runX T f ≠ .internalError ∧ runX T f ≠ .notYetImplemented := sorry

/-- **Certificate completeness**: the run's own `int` answer passes S14′. No `hT`, `hreg` (L-4):
the `int` path is exact; the nonzero conditions come from coprimality and `lvlToRat_sound`. -/
theorem runX_int_check (T : Tower n) (f : Lvl n) (v : Lvl n) (logs : List (ℚ × Lvl n))
    (roots : List (RootSumX n)) (h : runX T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

/-! ## 9. The signed-off headlines (P0), unchanged -/

theorem risch_ne_unknown_of_logTower (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (r : UnknownReason T) :
    risch T f ≠ .unknown r := sorry

theorem risch_correct_logTower (T : Tower n) (hT : T.IsLogTower)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    (∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (Realization T C L)) ∧
    (∀ (L : Type u) [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L),
      (risch T f).Holds ρ) ∧
    ∀ r, risch T f ≠ .unknown r := sorry

/-! ## 10. Machine-checked degenerate rows (checklist item 2): the factor witness (rule 9b) -/

section Tests

/-- `z² − 1/8` and `z² − 1/12`: the review's F1 split (`rest = z⁴ − 5/24·z² + 1/96`). -/
def zQ : Poly ℚ := CPolynomial.X
def p₁ : Poly ℚ := zQ ^ 2 - CPolynomial.C (1 / 8)
def p₂ : Poly ℚ := zQ ^ 2 - CPolynomial.C (1 / 12)
def rest₁ : Poly ℚ := p₁ * p₂

-- honest witnesses are accepted
#guard factorWitnessOk rest₁ [p₁, p₂]
#guard factorWitnessOk rest₁ [p₂, p₁]
#guard factorWitnessOk rest₁ [rest₁]
-- L-2: a non-monic factorization is accepted (it was rejected in v1)
#guard factorWitnessOk rest₁ [CPolynomial.C 2 * p₁, CPolynomial.C (1 / 2) * p₂]
#guard factorsOf rest₁ [CPolynomial.C 2 * p₁, CPolynomial.C (1 / 2) * p₂] = [p₁, p₂]
-- forgeries are rejected and fall back to `[rest]`
#guard !factorWitnessOk rest₁ []
#guard !factorWitnessOk rest₁ [0]
#guard !factorWitnessOk rest₁ [0, p₁, p₂]
#guard !factorWitnessOk rest₁ [1, p₁, p₂]
#guard !factorWitnessOk rest₁ [CPolynomial.C 3, p₁, p₂]
#guard !factorWitnessOk rest₁ [p₁]
#guard !factorWitnessOk rest₁ [p₁, p₁]
#guard !factorWitnessOk rest₁ [p₁, p₂, p₂]
#guard !factorWitnessOk rest₁ [p₁ * p₂ * p₂, CPolynomial.C 1 * zQ]
#guard factorsOf rest₁ [] = [rest₁]
#guard factorsOf rest₁ [0] = [rest₁]
#guard factorsOf rest₁ [p₁] = [rest₁]
-- `monicQ` of zero stays zero (so `[0]` cannot pass as a unit factor)
#guard monicQ 0 = 0
#guard monicQ (CPolynomial.C 2 * p₁) = p₁
-- `restQ`: rational roots removed (`1/x + 2/(x−1) + 2/(x−2)`: `Rq = (z−1)(z−2)`, `rest = 1`)
#guard restQ ((zQ - CPolynomial.C 1) * (zQ - CPolynomial.C 2)) = 1
#guard restQ (rest₁ * (zQ - CPolynomial.C 3)) = rest₁
#guard restQ rest₁ = rest₁
-- `readMonic` at level 0 reads the monic part
#guard readMonic (K := ℚ) (CPolynomial.C 2 * rest₁) = some rest₁
#guard readMonic (K := ℚ) (CPolynomial.C 5) = some 1

end Tests

end Risch.Run.P10c2
```

## Appendix J: the P11 draft, v4 (`~/scratch/p11/Draft.lean`; earlier versions `Draft_v1`–`Draft_v3.lean`)

Elaborates against `main` at `da1952a` (`lake env lean`, 0 errors; `sorry` only in statements and
unwritten bodies). v4 resolves review 2 (P11.12). v2 and v3 are in this file's history.

```lean
import Risch

/-!
# P11a draft v2: the exponential case on towers with every log step below every exp step
(scratch; `sorry` only here; for sign-off)

**v3** (2026-11-04): bodies for `cancelExpStage` (with `cancelExpLoop`), `intExpX`,
`cancelExpZero` and `Ans3.all`; new `cancelExpStage_ne_reject`, `cancelExpZero_ne_reject`
(failure-site rows 5, 13). Checklist tests: `StageTests.lean`, `ControlTests.lean`, `PathE1.lean`,
`PathE2.lean`, `PathE5.lean` (this directory). v2 is `Draft_v2.lean`.

**v2** (2026-11-04) is revised after the independent review `~/scratch/review-p11/REPORT.md`.
v1 is `~/scratch/p11/Draft_v1.lean`. Changes:
* H-1: `specialDenomExp`'s `c̄` is `c·t^(N−n)` (p.190). v1 had `c·t^(N+n)`, which is false
  (the reviewer's machine-checked counterexample).
* H-2: CancelExp on `undecided` runs p.213's "no" branch.
* H-3: every oracle answer is three-valued (`Ans3`).
* H-4: U1 (a). `unknown` cites a **list** of questions (`PLDQ`, `UnknownReason'`, an S17
  change for sign-off).
* M-5: the stages **check** a `yes (m, z)` answer, and a failing one is a `reject`.
* M-1: the `j = 0` procedure is corrected.
* M-2: the missing lemmas are added: the undecided specs, the exp `logStage_no`/`_ok`, the
  P11a run lemmas, and the CancelExp integration producer. `Tower.prefix`/`stepAt` get bodies.
* L-1: a question records its site and an integer bound.

Sources (printed pages, Bronstein *Symbolic Integration I*, 2nd ed., checked against the page
images):
* IntegrateHyperexponential and Thms 5.9.1–5.9.2 (pp.160–163);
* RdeSpecialDenomExp (p.190; Lemmas 6.2.2–6.2.3, p.189);
* RdeBoundDegreeExp (p.200; Lemma 6.3.4);
* SPDE (p.203) and NoCancel1 (p.208), both P8;
* PolyRischDECancelExp (p.213);
* Lemma 7.3.1 (p.251) and the heuristic (p.253);
* in-field integration (§5.12, pp.175–178).
-/

namespace Risch.P11

open Polynomial Risch Risch.Rde Risch.Run
open scoped Differential

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 0. Three-valued answers (H-3) -/

/-- An oracle answer: a checked value, a "no" that must be correct, or **undecided** with the
element-form questions that a "no" depends on. -/
inductive Ans3 (A Q : Type*) where
  | some (a : A)
  | none
  | undecided (qs : List Q)

/-- Its spec, relative to `Holds : Q → Prop` ("the question has a yes answer"), the claim `P a`
of a value, and the existence claim. **An `undecided qs` is a correct "no" when every question in
`qs` is unsolvable.** -/
def Ans3.Spec {A Q : Type*} (Holds : Q → Prop) (P : A → Prop) (Exists : Prop) : Ans3 A Q → Prop
  | .some a => P a
  | .none => ¬ Exists
  | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ Exists)

section Model

open Classical

variable {k : Type*} [Field k] [CharZero k] [Differential k]

local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-! ## 1. The element-form question (S31) -/

/-- **S31.** `α = m·η + Dz/z` for some `m ∈ ℤ`, `z ∈ k*` (the `n = 1` form of (7.37), p.250; the
question of pp.190, 200, 213). This is `BoundQ` of `Test/UnknownIffControl.lean`, whose
`bound_question_unsolvable` is the negative sanity test (`α = −1/2`, `η = 1`); the positive one is
`isExpLogDerivElt_neg_one` below. -/
def IsExpLogDerivElt (η α : k) : Prop := ∃ (m : ℤ) (z : k), z ≠ 0 ∧ α = (m : k) * η + z′ / z

/-- Sanity (positive): `−1 = (−1)·η + 1′/1` with `η = 1` (Example 6.2.1, p.190). -/
theorem isExpLogDerivElt_neg_one : IsExpLogDerivElt (1 : k) (-1) :=
  ⟨-1, 1, one_ne_zero, by simp⟩

/-- **S31.** An answer from the element-form oracle. -/
inductive ExpLogDerivAns (k : Type*) where
  | yes (m : ℤ) (z : k)
  | no
  | undecided

/-- **M-5: the stage's own check of a `yes`.** -/
noncomputable def ExpLogDerivAns.yesOk (η α : k) : ExpLogDerivAns k → Bool
  | .yes m z => decide (z ≠ 0 ∧ α = (m : k) * η + z′ / z)
  | _ => true

/-- **Lemma 6.2.2 (p.189)**: `m` is unique when `η` is not the log-derivative of a radical. -/
theorem expLogDeriv_m_unique (η : k) (hη : ¬ IsLogDerivRadical η) {α : k} {m m' : ℤ}
    {z z' : k} (hz : z ≠ 0) (hz' : z' ≠ 0) (h : α = (m : k) * η + z′ / z)
    (h' : α = (m' : k) * η + z'′ / z') : m = m' := sorry

/-- The `t`-adic order of an element of `k(t)` (`ν_t`; `0` for `0`, handled by the callers). -/
noncomputable def ordT (f : RatFunc k) : ℤ :=
  (f.num.rootMultiplicity 0 : ℤ) - (f.denom.rootMultiplicity 0 : ℤ)

/-- What an answer may be assumed to mean, in the two regimes of the `unknown` corollary: a
decided correct answer, or `undecided` with the question in fact unsolvable. -/
def AnsOk (η α : k) : ExpLogDerivAns k → Prop
  | .yes m z => z ≠ 0 ∧ α = (m : k) * η + z′ / z
  | .no => ¬ IsExpLogDerivElt η α
  | .undecided => ¬ IsExpLogDerivElt η α

/-! ## 2. RdeSpecialDenomExp (p.190) -/

/-- `Remainder(−b/a, t)`, the value at `t = 0` of `−b/a`. -/
noncomputable def alphaSD (a : k[X]) (b : RatFunc k) : k :=
  -(b.num.eval 0 / b.denom.eval 0) / a.eval 0

/-- **RdeSpecialDenomExp (p.190)**: `n ≤ 0` (lowered by a checked "yes `m`"), `N ≥ 0`, output
`(a·tᴺ, (b + n·a·η₀)·tᴺ, c·t^(N−n), n)` with `h = t^(−n)`. `ν_t(0) = +∞` for `c`. A `yes` failing
its check gives `none` (a producer bug). **H-1:** `c·t^(N−n)`, `N − n = N + |n| ≥ 0`. -/
noncomputable def specialDenomExp (η₀ : k) (a : k[X]) (b c : RatFunc k) (ans : ExpLogDerivAns k) :
    Option (k[X] × RatFunc k × RatFunc k × ℤ) :=
  let nb := ordT b
  let n₀ : ℤ := if c = 0 then 0 else min 0 (ordT c - min 0 nb)
  let ask := b ≠ 0 ∧ nb = 0
  if ask ∧ ans.yesOk η₀ (alphaSD a b) = false then none else
  let n : ℤ := if ask then (match ans with | .yes m _ => min n₀ m | _ => n₀) else n₀
  let N : ℕ := if c = 0 then (max 0 (-nb)).toNat else (max (max 0 (-nb)) (n - ordT c)).toNat
  some (a * X ^ N, (b + (n : RatFunc k) * φ a * algebraMap k (RatFunc k) η₀) * φ (X ^ N),
    c * φ (X ^ (N + (-n).toNat)), n)

/-- **The special denominator, exp case** (Lemma 6.2.3, p.189; Thm 5.1.2 for `S^irr = {t}`).
`Dt = η₀·t`, `η₀` not the log-derivative of a radical, `t ∤ a`. In both regimes of `AnsOk`,
`a·Dq + b·q = c` has a solution in `k⟨t⟩` iff the output equation has one in `k[t]`. The
recovery direction holds for **any** answer. -/
theorem specialDenomExp_sound (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a : k[X]) (ha : a ≠ 0)
    (hat : a.eval 0 ≠ 0) (b c : RatFunc k) (hb : HasSpecialDenom (C η₀ * X) b)
    (hc : HasSpecialDenom (C η₀ * X) c) (ans : ExpLogDerivAns k)
    (o : k[X] × RatFunc k × RatFunc k × ℤ) (ho : specialDenomExp η₀ a b c ans = some o) :
    ((b ≠ 0 → ordT b = 0 → AnsOk η₀ (alphaSD a b) ans) →
      RdeSolvableSpecial (C η₀ * X) a b c →
        ∃ r : k[X], φ o.1 * (Δ (C η₀ * X)) (φ r) + o.2.1 * φ r = o.2.2.1) ∧
    (∀ r : k[X], φ o.1 * (Δ (C η₀ * X)) (φ r) + o.2.1 * φ r = o.2.2.1 →
      φ a * (Δ (C η₀ * X)) (φ r / φ (X ^ (-o.2.2.2).toNat)) +
        b * (φ r / φ (X ^ (-o.2.2.2).toNat)) = c) := sorry

/-- The outputs are polynomials (so P8's polynomial stages apply). **v4 (review 2 H-1):** `hη` added;
without it special denominators need not be powers of `t` (`η₀ = 0`, `b = 1/(t − 1)`:
`CE1.lean`). -/
theorem specialDenomExp_poly (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a : k[X]) (b c : RatFunc k)
    (hb : HasSpecialDenom (C η₀ * X) b) (hc : HasSpecialDenom (C η₀ * X) c)
    (ans : ExpLogDerivAns k) (o : k[X] × RatFunc k × RatFunc k × ℤ)
    (ho : specialDenomExp η₀ a b c ans = some o) :
    o.2.1.denom = 1 ∧ o.2.2.1.denom = 1 := sorry

/-- An honest `yes` is never rejected. -/
theorem specialDenomExp_isSome (η₀ : k) (a : k[X]) (b c : RatFunc k) (ans : ExpLogDerivAns k)
    (h : b ≠ 0 → ordT b = 0 → ans.yesOk η₀ (alphaSD a b) = true) :
    (specialDenomExp η₀ a b c ans).isSome := sorry

/-! ## 3. RdeBoundDegreeExp (p.200) -/

/-- **RdeBoundDegreeExp (p.200)**: `n = max(0, deg c − max(deg a, deg b))`, raised to `m` by a
checked "yes `m`" when `deg a = deg b`; `deg 0 = −∞` for `b` and `c`. A failing `yes` gives
`none`. -/
noncomputable def boundExp (η₀ : k) (a b c : k[X]) (ans : ExpLogDerivAns k) : Option ℤ :=
  let n : ℤ := if c = 0 then 0 else
    max 0 ((c.natDegree : ℤ) - max (a.natDegree : ℤ) (if b = 0 then 0 else (b.natDegree : ℤ)))
  if b ≠ 0 ∧ a.natDegree = b.natDegree then
    if ans.yesOk η₀ (-b.leadingCoeff / a.leadingCoeff) = false then none else
    match ans with | .yes m _ => some (max n m) | _ => some n
  else some n

/-- **Lemma 6.3.4 with the bound**, in both regimes of `AnsOk`. -/
theorem boundExp_sound (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (a b c : k[X]) (ha : a ≠ 0)
    (ans : ExpLogDerivAns k)
    (hans : b ≠ 0 → a.natDegree = b.natDegree → AnsOk η₀ (-b.leadingCoeff / a.leadingCoeff) ans)
    (B : ℤ) (hB : boundExp η₀ a b c ans = some B)
    (q : k[X]) (hq : a * (𝒟 (C η₀ * X)) q + b * q = c) :
    q = 0 ∨ (q.natDegree : ℤ) ≤ B := sorry

/-- **An honest `yes` is never rejected** (v4, review 2 M-1(a); failure-site row 14). -/
theorem boundExp_isSome (η₀ : k) (a b c : k[X]) (ans : ExpLogDerivAns k)
    (h : b ≠ 0 → a.natDegree = b.natDegree →
      ans.yesOk η₀ (-b.leadingCoeff / a.leadingCoeff) = true) :
    (boundExp η₀ a b c ans).isSome := sorry

/-! ## 4. PolyRischDECancelExp (p.213) -/

/-- A terminal stage's output: a solution, "no", undecided (with the questions), or `reject`. -/
inductive SolOutU (A Q : Type*) where
  | sol (q : A)
  | no
  | undecided (qs : List Q)
  | reject

/-- Combine a list of oracle answers: a `none` wins, then `undecided` (questions concatenated),
else all values. -/
def Ans3.all {A Q : Type*} : List (Ans3 A Q) → Ans3 (List A) Q
  | [] => .some []
  | a :: l =>
    match a, Ans3.all l with
    | .none, _ => .none
    | _, .none => .none
    | .undecided q₁, .undecided q₂ => .undecided (q₁ ++ q₂)
    | .undecided q₁, .some _ => .undecided q₁
    | .some _, .undecided q₂ => .undecided q₂
    | .some x, .some xs => .some (x :: xs)

/-- **p.213's "no" branch** (v3 body): `Dq + b·q = c`, `deg q ≤ n`, from the top coefficient.
Each step solves `Ds + (b + m·η₀)s = lc c` one level down (`rde`; a `some s` is **checked**),
adds `s·tᵐ`, and lowers `deg c`. `fuel` bounds the steps (`deg c + 2` suffices). -/
noncomputable def cancelExpLoop {Q : Type*} (η₀ b : k) (rde : k → k → Ans3 k Q) :
    ℕ → k[X] → ℤ → k[X] → SolOutU k[X] Q
  | 0, _, _, _ => .reject
  | fuel + 1, c, n, acc =>
    if c = 0 then .sol acc else
    if n < (c.natDegree : ℤ) then .no else
    match rde (b + (c.natDegree : k) * η₀) c.leadingCoeff with
    | .some s =>
      if s′ + (b + (c.natDegree : k) * η₀) * s = c.leadingCoeff then
        cancelExpLoop η₀ b rde fuel
          (c - C b * (C s * X ^ c.natDegree) - (𝒟 (C η₀ * X)) (C s * X ^ c.natDegree))
          ((c.natDegree : ℤ) - 1) (acc + C s * X ^ c.natDegree)
      else .reject
    | .none => .no
    | .undecided qs => .undecided qs

/-- **PolyRischDECancelExp (p.213)**, `b ∈ k*`, as one stage (`Q` the question type, `ask b` this
stage's question). Inputs:
* `ansb` ("`b = Dz/z + m·η₀`?"): a `yes` is checked (M-5). On **`undecided` the stage runs the
  "no" branch (H-2)**, and a resulting "no" becomes `undecided (ask b :: …)`.
* `intAns`, the "yes" branch's integration answer from `intExpX`: a `some q` is checked by
  substitution, and `undecided` is passed on.
* `rde β γ`, the loop's level-below RDE: a `some s` is checked, and `undecided` is accumulated.

Body: p.213 (v3: written out; `cancelExpLoop` is the "no" branch). -/
noncomputable def cancelExpStage {Q : Type*} (ask : k → Q) (η₀ b : k) (ansb : ExpLogDerivAns k)
    (intAns : Ans3 k[X] Q) (rde : k → k → Ans3 k Q) (c : k[X]) (n : ℤ) : SolOutU k[X] Q :=
  match ansb with
  | .yes m z =>
    if (ExpLogDerivAns.yes m z).yesOk η₀ b = false then .reject else
    match intAns with
    | .some q =>
      if (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c then .sol q
      else .reject
    | .none => .no
    | .undecided qs => .undecided qs
  | .no => cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0
  | .undecided =>
    match cancelExpLoop η₀ b rde (c.natDegree + 2) c n 0 with
    | .no => .undecided [ask b]
    | .undecided qs => .undecided (ask b :: qs)
    | o => o

/-- **CancelExp is correct.** `Holds (ask b) ↔ IsExpLogDerivElt η₀ b`; the oracles satisfy their
`Ans3.Spec`. In the "no" branch the inner RDE's solution is unique (Lemma 5.9.1, p.160), because
`¬ IsExpLogDerivElt η₀ b` is in hand there: either a decided no, or the corollary's hypothesis. -/
theorem cancelExpStage_spec {Q : Type*} (Holds : Q → Prop) (ask : k → Q) (η₀ : k)
    (hask : ∀ b, Holds (ask b) ↔ IsExpLogDerivElt η₀ b) (hη : ¬ IsLogDerivRadical η₀)
    (b : k) (hb0 : b ≠ 0) (ansb : ExpLogDerivAns k)
    (hans : ansb = .no → ¬ IsExpLogDerivElt η₀ b)
    (intAns : Ans3 k[X] Q) (rde : k → k → Ans3 k Q) (c : k[X]) (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hint : ∀ m z, ansb = .yes m z → intAns.Spec Holds
      (fun q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)
      (∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)) :
    match cancelExpStage ask η₀ b ansb intAns rde c n with
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c
    | .no => ¬ PolyRdeSolvable (C η₀ * X) 1 (C b) c n
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ PolyRdeSolvable (C η₀ * X) 1 (C b) c n)
    | .reject => True := sorry

/-- **No `reject` on honest inputs** (v3; failure-site row 5): with oracles meeting their `Spec`, a
correct `yes`, and an integration answer meeting its `Spec`, every check passes, and `deg c + 2`
steps suffice for the loop (each lowers `deg c`). -/
theorem cancelExpStage_ne_reject {Q : Type*} (Holds : Q → Prop) (ask : k → Q) (η₀ : k)
    (b : k) (ansb : ExpLogDerivAns k)
    (hyes : ∀ m z, ansb = .yes m z → z ≠ 0 ∧ b = (m : k) * η₀ + z′ / z)
    (intAns : Ans3 k[X] Q) (rde : k → k → Ans3 k Q) (c : k[X]) (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hint : ∀ m z, ansb = .yes m z → intAns.Spec Holds
      (fun q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)
      (∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)) :
    cancelExpStage ask η₀ b ansb intAns rde c n ≠ .reject := sorry

/-- **The producer of CancelExp's first-branch answer** (M-2; U4). For `(m, z)` with
`b = Dz/z + m·η₀`, `D(z·tᵐ·q) = z·tᵐ·c`. Integrate `z·tᵐ·c ∈ k[t, t⁻¹]` coefficientwise: `rde`
for `i ≠ 0`, `deriv` for `i = 0`. The free constant is fixed so that `q` has no `t⁻ᵐ` term when
`m > 0`. Then check `q ∈ k[t]` and `deg q ≤ n`. -/
/- v4 (review 2 I-4): p.213 says `p ∈ k(t)` (text: `k⟨t⟩`); the coefficientwise integration in
`k[t, t⁻¹]` is the same, since `D` raises the order of a normal pole. -/
noncomputable def intExpX {Q : Type*} (η₀ b : k) (m : ℤ) (z : k) (rde : k → k → Ans3 k Q)
    (deriv : k → Ans3 k Q) (c : k[X]) (n : ℤ) : Ans3 k[X] Q :=
  let coef (i : ℕ) : Ans3 k Q :=
    if c.coeff i = 0 then .some 0 else
    if (i : ℤ) + m = 0 then deriv (z * c.coeff i)
    else rde ((((i : ℤ) + m : ℤ) : k) * η₀) (z * c.coeff i)
  match Ans3.all ((List.range (c.natDegree + 1)).map coef) with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0 / z) * X ^ i
    if q = 0 ∨ (q.natDegree : ℤ) ≤ n then .some q else .none
  | .none => .none
  | .undecided qs => .undecided qs

theorem intExpX_spec {Q : Type*} (Holds : Q → Prop) (η₀ : k) (hη : ¬ IsLogDerivRadical η₀)
    (b : k) (m : ℤ) (z : k) (hz : z ≠ 0) (hb : b = z′ / z + (m : k) * η₀)
    (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) (c : k[X]) (n : ℤ) :
    (intExpX η₀ b m z rde deriv c n).Spec Holds
      (fun q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c)
      (∃ q : k[X], (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q + C b * q = c) := sorry

/-- **`b = 0`: `Dq = c` in `k[t]`** (§5.12, p.175): `Dqᵢ + i·η₀·qᵢ = cᵢ` for `i ≥ 1` (`rde`) and
`Dq₀ = c₀` (`deriv`). -/
noncomputable def cancelExpZero {Q : Type*} (η₀ : k) (rde : k → k → Ans3 k Q)
    (deriv : k → Ans3 k Q) (c : k[X]) (n : ℤ) : SolOutU k[X] Q :=
  if c = 0 then .sol 0 else
  if n < (c.natDegree : ℤ) then .no else
  let coef (i : ℕ) : Ans3 k Q :=
    if c.coeff i = 0 then .some 0 else
    if i = 0 then deriv (c.coeff 0) else rde ((i : k) * η₀) (c.coeff i)
  match Ans3.all ((List.range (c.natDegree + 1)).map coef) with
  | .some vs =>
    let q := ∑ i ∈ Finset.range (c.natDegree + 1), C (vs.getD i 0) * X ^ i
    if (𝒟 (C η₀ * X)) q = c then .sol q else .reject
  | .none => .no
  | .undecided qs => .undecided qs

theorem cancelExpZero_spec {Q : Type*} (Holds : Q → Prop) (η₀ : k)
    (hη : ¬ IsLogDerivRadical η₀) (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q) (c : k[X])
    (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) :
    match cancelExpZero η₀ rde deriv c n with
    | .sol q => (q = 0 ∨ (q.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀ * X)) q = c
    | .no => ¬ PolyRdeSolvable (C η₀ * X) 1 0 c n
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ Holds q) → ¬ PolyRdeSolvable (C η₀ * X) 1 0 c n)
    | .reject => True := sorry

/-- **No `reject` on honest inputs** (v3; failure-site row 5). -/
theorem cancelExpZero_ne_reject {Q : Type*} (Holds : Q → Prop) (η₀ : k)
    (rde : k → k → Ans3 k Q) (deriv : k → Ans3 k Q) (c : k[X]) (n : ℤ)
    (hrde : ∀ β γ, (rde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ))
    (hder : ∀ γ, (deriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ)) :
    cancelExpZero η₀ rde deriv c n ≠ .reject := sorry

/-! ## 4b. P9's off-path stages, now on P11a's path (v4, review 2 M-1(b))

The RDE at a log level below an exp step (E6, `∫ log x · eˣ`) uses P9's primitive bound
`boundPrim` (body in Appendix G) and cancellation `cancelPrimStage` (copied here from Appendix G,
statement unchanged). Their oracles are two-valued (`LogDerivAns`, `Option`): below a log level
of a P11a tower there are only log levels, so no `undecided` arises. -/

/-- P9's terminal stage output (Appendix G). -/
inductive SolOut (A : Type*) where
  | sol (q : A)
  | no
  | reject

/-- Appendix G: a level-below RDE oracle whose `none` answers are correct. -/
def RdeNoneCorrect (b : k) (rde : k → Option k) : Prop :=
  ∀ γ, rde γ = none → ¬ ∃ s : k, s′ + b * s = γ

/-- **PolyRischDECancelPrim (p.212)**, Appendix G (body: P11a). -/
noncomputable def cancelPrimStage (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ) : SolOut k[X] := sorry

/-- **No `reject` on honest inputs** (v4; failure-site row 15): a correct `yes z`, an `intAns`
`some p` that solves `D p = z·c`, and level-below `some s` answers that solve their RDEs. -/
theorem cancelPrimStage_ne_reject (η₀ b : k) (ansb : LogDerivAns k) (intAns : Option k[X])
    (rde : k → Option k) (c : k[X]) (n : ℤ)
    (hyes : ∀ z, ansb = .yes z → z ≠ 0 ∧ b = z′ / z)
    (hint : ∀ z p, ansb = .yes z → intAns = some p →
      (p = 0 ∨ (p.natDegree : ℤ) ≤ n) ∧ (𝒟 (C η₀)) p = C z * c)
    (hrde : ∀ β γ s, rde γ = some s → s′ + β * s = γ) :
    cancelPrimStage η₀ b ansb intAns rde c n ≠ .reject := sorry

/-! ## 5. Theorem 5.9.1 (pp.160–162): the Laurent coefficients -/

/-- **(5.16)/(5.17)**: `p − D(Σ vᵢ tⁱ) = a₀` in `k(t)` with `Dt = η₀·t`, where
`p = Σ aᵢ tⁱ` (`i ∈ s ∪ {0}`) and the `vᵢ` solve `Dvᵢ + i·η₀·vᵢ = aᵢ` (`i ∈ s`, `0 ∉ s`). -/
theorem expPoly_eq (η₀ : k) (s : Finset ℤ) (a v : ℤ → k) (h0 : (0 : ℤ) ∉ s)
    (hv : ∀ i ∈ s, (v i)′ + (i : k) * η₀ * v i = a i) :
    letI : Differential (RatFunc k) :=
      ⟨monomialDerivation (algebraMap k[X] (RatFunc k) (C η₀ * X))⟩
    (∑ i ∈ insert 0 s, algebraMap k (RatFunc k) (a i) * RatFunc.X ^ i) -
      (∑ i ∈ s, algebraMap k (RatFunc k) (v i) * RatFunc.X ^ i)′ =
      algebraMap k (RatFunc k) (a 0) := sorry

/-- **The "no" half of Thm 5.9.1** (pp.160–161; Thm 5.7.1 with `S^irr = {t}`). -/
theorem expPoly_no (η₀ : k) (hη : ¬ IsLogDerivRadical η₀) (hCF : ConstantsAlgClosed k)
    (s : Finset ℤ) (a : ℤ → k) (i : ℤ) (hi : i ∈ s) (hi0 : i ≠ 0)
    (hno : ¬ ∃ v : k, v′ + (i : k) * η₀ * v = a i) :
    ¬ HasElementaryIntegralAnyConstants (MonomialExt k (C η₀ * X))
      (∑ i ∈ insert 0 s, algebraMap k (MonomialExt k (C η₀ * X)) (a i) * MonomialExt.t ^ i) :=
  sorry

end Model

/-! ## 6. Towers, questions, and the oracles on `Lvl n` -/

/-- **P11a scope**: no log step above an exp step. -/
def _root_.Risch.Tower.IsLogBelowExp : {n : ℕ} → Tower n → Prop
  | 0, .base => True
  | _, .snoc T (.log _ _) => T.IsLogTower
  | _, .snoc T (.exp _) => T.IsLogBelowExp

/-- The prefix of length `j` (M-2: a body, not `sorry`). -/
def _root_.Risch.Tower.prefix : {n : ℕ} → Tower n → (j : ℕ) → j ≤ n → Tower j
  | 0, .base, j, h => (Nat.le_zero.mp h) ▸ .base
  | n + 1, .snoc T s, j, h =>
    if hj : j = n + 1 then hj ▸ .snoc T s else T.prefix j (by omega)

/-- The top step of a nonempty tower. -/
def _root_.Risch.Tower.lastStep : {n : ℕ} → Tower (n + 1) → Step n
  | _, .snoc _ s => s

/-- Step `j` (over `Lvl j`). -/
def _root_.Risch.Tower.stepAt {n : ℕ} (T : Tower n) (j : ℕ) (hj : j + 1 ≤ n) : Step j :=
  (T.prefix (j + 1) hj).lastStep

/-- Sanity tests of `prefix`/`stepAt` (negative controls at implementation). -/
example : (Tower.base.snoc (.exp (Lvl.x 0))).prefix 0 (by omega) = Tower.base := rfl
example : (Tower.base.snoc (.exp (Lvl.x 0))).stepAt 0 (by omega) = .exp (Lvl.x 0) := rfl

variable {n : ℕ}

/-- Where a question was asked (L-1). -/
inductive Site where
  | specialDenom
  | degreeBound
  | cancel

/-- **An element-form question** of `T` (H-4, L-1): the exp step `j` with its `b`, `α : Lvl j`,
the site, and the bound the run used for its "no" value. `site` and `bound` are
**informational** (v4, review 2 L-2): no lemma constrains them until the §8.4 iff is stated. -/
structure PLDQ (T : Tower n) where
  j : ℕ
  hj : j + 1 ≤ n
  b : Lvl j
  hb : T.stepAt j hj = .exp b
  α : Lvl j
  site : Site
  bound : ℤ

/-- Its "yes" semantics. -/
def PLDQ.Holds {T : Tower n} (q : PLDQ T) : Prop :=
  letI : Differential (Lvl q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsExpLogDerivElt ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α

/-- **S17 change proposed (U1 (a), H-4):** `parametricLogDeriv` cites a nonempty list of
questions (draft-local copy; the implementation replaces `UnknownReason`'s payload). -/
inductive UnknownReason' (T : Tower n) where
  | parametricLogDeriv (qs : List (PLDQ T)) (hne : qs ≠ [])
  | internalError
  | notYetImplemented

/-- The RDE driver's answer on `Lvl n`. -/
inductive RdeOutX (T : Tower n) where
  | sol (y : Lvl n)
  | no
  | undecided (qs : List (PLDQ T))
  | err

/-- **The RDE driver** `Dy + f·y = g` over `Lvl n` (Ch. 6 outline, p.181), by recursion on the
tower (stages as in the ADR's table). Body written in P11a. -/
noncomputable def rdeX : {n : ℕ} → (T : Tower n) → Lvl n → Lvl n → RdeOutX T := sorry

/-- **P9b** (§5.12 p.176, Ex. 4.2 p.126), on log towers: complete. -/
noncomputable def logDerivX : {n : ℕ} → (T : Tower n) → Lvl n → LogDerivAns (Lvl n) := sorry

/-- **In-field derivatives** ("is `γ = Dv`", §5.12 pp.175–176), three-valued (H-3). -/
noncomputable def derivX : {n : ℕ} → (T : Tower n) → Lvl n → Ans3 (Lvl n) (PLDQ T) := sorry

/-- **The element-form oracle** at an exp step over `Lvl j` (`η = Dθ/θ`). **M-1, corrected:**
* `j = 0` (`ℚ(x)`): Hermite-split `α − m·η`, which is linear in `m`. Its polynomial part and
  non-simple part must vanish, since `Dz/z` is simple and proper. That fixes `m` or leaves it
  free, and then every residue must be an integer. This is a finite condition (P9b at level 0;
  over `ℚ̄` when `m` is free). **Decided.**
* `j ≥ 1`: Lemma 7.3.1 (p.251) at the top generator gives "no" or a unique `s ∈ ℚ`. A non-integer
  `s` gives "no" (Lemma 6.2.2). An integer `s = M` reduces to `IsLogDerivElt (α − M·η)`: P9b at
  a log level, this oracle at an exp level. "failed" (p.253) is `undecided`, except for the p.252
  descent at a primitive top generator. -/
noncomputable def expLogDerivX : {j : ℕ} → (T : Tower j) → (η α : Lvl j) → ExpLogDerivAns (Lvl j) :=
  sorry

/-- A checked solution. -/
theorem rdeX_sol (T : Tower n) (f g y : Lvl n) (h : rdeX T f g = .sol y) : T.D y + f * y = g :=
  sorry

/-- **RDE solvability is invariant under the constants' base change** (U3). -/
theorem rde_baseChange (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (f g : Lvl n) :
    (letI : Differential (MO C n) := ⟨MD C T⟩
      ∃ y : MO C n, (y)′ + emb C n f * y = emb C n g) ↔ ∃ y : Lvl n, T.D y + f * y = g := sorry

/-- **A "no" is correct.** -/
theorem rdeX_no (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (f g : Lvl n)
    (h : rdeX T f g = .no) : ¬ ∃ y : Lvl n, T.D y + f * y = g := sorry

/-- **The undecided spec (M-2, the core of the corollary).** -/
theorem rdeX_undecided (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f g : Lvl n) (qs : List (PLDQ T)) (h : rdeX T f g = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ y : Lvl n, T.D y + f * y = g) := sorry

/-- **No internal error.** -/
theorem rdeX_ne_err (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f g : Lvl n) : rdeX T f g ≠ .err := sorry

/-- **P9b is correct and complete** on regular log towers. -/
theorem logDerivX_correct (T : Tower n) (hT : T.IsLogTower) (hreg : IsRegularTower T)
    (α : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (logDerivX T α).Correct α := sorry

theorem derivX_spec (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (γ : Lvl n) :
    (derivX T γ).Spec PLDQ.Holds (fun v => T.D v = γ) (∃ v : Lvl n, T.D v = γ) := sorry

/-- **The element-form oracle is correct** (`yes` and `no`; `undecided` claims nothing). -/
theorem expLogDerivX_correct (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (η α : Lvl n) (hη : letI : Differential (Lvl n) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    match expLogDerivX T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl n) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := sorry

/-- **Decided at the base** (`j = 0`), for regular `η = Db` (an exp step's `Dθ/θ`). `hb` added
under the standing authorization (ADR 0005 "P11a status 4"; counterexample without it:
`Test/BaseDecidedCex.lean`, `η = 1/(x² − 2)`). -/
theorem expLogDerivX_base_decided (η α : Lvl 0)
    (hη : letI : Differential (Lvl 0) := ⟨Tower.base.D⟩; ¬ IsLogDerivRadical η)
    (hb : ∃ b : Lvl 0, η = Tower.base.D b) :
    expLogDerivX Tower.base η α ≠ .undecided := sorry

/-! ## 7. The exp step, the run, and the headlines -/

noncomputable def expLogInputs {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] (η₀ : K) (f : Frac K) : Poly K × Poly K × Poly K × Poly K := sorry

noncomputable def logPartE {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] (η₀ : K) (Rs : Poly ℚ → List (Poly ℚ)) (a B d R : Poly K) :
    Option (List (ℚ × Frac K) × List (RootSumG (Frac K))) := sorry

noncomputable def expLogRem {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] (η₀ : K) (f : Frac K) (logs : List (ℚ × Frac K))
    (roots : List (RootSumG (Frac K))) : Frac K := sorry

/-- The exp step's stage result: the Laurent remainder `Σ_{i ∈ s ∪ {0}} aᵢ θⁱ`. -/
inductive LogResE (K : Type) [Field K] [DecidableEq K] where
  | ok (v₀ : Frac K) (logs : List (ℚ × Frac K)) (roots : List (RootSumG (Frac K)))
      (s : Finset ℤ) (a : ℤ → K)
  | no
  | err

/-- The exp step's stages before the Laurent coefficients (as `logStageB`). -/
noncomputable def expLogStage {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] (η₀ : K) (f : Frac K) : LogResE K := sorry

noncomputable def laurentEntryX {K : Type} [Field K] [DecidableEq K] (f : Frac K) :
    Option (Finset ℤ × (ℤ → K)) := sorry

/-- Row 2: after a passing residue test the remainder is a Laurent polynomial in every model. -/
theorem expLogRem_laurent (T : Tower n) (hreg : IsRegularTower T) (b : Lvl n)
    (hreg' : IsRegularTower (T.snoc (.exp b))) (f : Lvl (n + 1)) (Rs : Poly ℚ → List (Poly ℚ))
    (logs : List (ℚ × Lvl (n + 1))) (roots : List (RootSumX (n + 1)))
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    letI : Differential (Lvl n) := ⟨T.D⟩
    (0 < (expLogInputs (T.D b) f).2.2.1.natDegree →
        monicConstB (expLogInputs (T.D b) f).2.2.2 = true) →
      logPartE (T.D b) Rs (expLogInputs (T.D b) f).1 (expLogInputs (T.D b) f).2.1
        (expLogInputs (T.D b) f).2.2.1 (expLogInputs (T.D b) f).2.2.2 = some (logs, roots) →
      ∃ e : ℕ, psiF (emb C n) (expLogRem (T.D b) f logs roots) * RatFunc.X ^ e ∈
        (algebraMap (MO C n)[X] (RatFunc (MO C n))).range := sorry

theorem laurentEntryX_isSome {K : Type} [Field K] [DecidableEq K] (f : Frac K) (e : ℕ)
    (he : ∃ p : Poly K, f * Frac.X ^ e = Frac.mk (RatFn.ofPoly p)) :
    (laurentEntryX f).isSome := sorry

theorem expLogStage_ne_err (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (b : Lvl n) (hreg' : IsRegularTower (T.snoc (.exp b))) (f : Lvl (n + 1)) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b) f ≠ .err := sorry

/-- **The residue exit's "no", exp case** (M-2; `logStage_no` with `η = η₀·X`). -/
theorem expLogStage_no (T : Tower n) (hreg : IsRegularTower T) (b : Lvl n)
    (hreg' : IsRegularTower (T.snoc (.exp b))) (f : Lvl (n + 1)) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] :
    letI : Differential (Lvl n) := ⟨T.D⟩
    expLogStage (T.D b) f = .no →
      letI : Differential (MO C (n + 1)) := ⟨MD C (T.snoc (.exp b))⟩
      ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f) := sorry

/-- **The decomposition, exp case** (M-2; `logStage_ok_eq` with `η = η₀·X`, Laurent remainder). -/
theorem expLogStage_ok_eq {K : Type} [Field K] [DecidableEq K] [CharZero K] [ToRat K]
    [Differential K] (η₀ : K) (f : Frac K) {v₀ : Frac K} {logs : List (ℚ × Frac K)}
    {roots : List (RootSumG (Frac K))} {s : Finset ℤ} {a : ℤ → K}
    (h : expLogStage η₀ f = .ok v₀ logs roots s a) :
    letI : Differential (Frac K) :=
      ⟨Frac.derivation (CompPoly.CPolynomial.C η₀ * CompPoly.CPolynomial.X)⟩
    f = v₀′ + (logs.map fun cu => (cu.1 : Frac K) * (cu.2′ / cu.2)).sum +
      (roots.map contribG).sum + ∑ i ∈ insert 0 s, Frac.C (a i) * Frac.X ^ i := sorry

/-- The run's answer type gains `undecided` (a change to the signed-off `RunResG`). -/
inductive RunResU (T : Tower n) where
  | int (v : Lvl n) (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
  | no
  | undecided (qs : List (PLDQ T))
  | internalError
  | notYetImplemented

/-- **The run on P11a towers**: log steps as `runX`, exp steps by Hermite, the residue exit, the
log part, the Laurent coefficients by `rdeX`, and `a₀` by recursion. Before reporting
`undecided` it finishes the other coefficients and `a₀`, and a definite `no` wins (P7.5 §8.4). -/
noncomputable def runU : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T := sorry

/-- `risch` on P11a towers: `runU`, certificate checked; `undecided qs` gives
`unknown (parametricLogDeriv qs)`. -/
noncomputable def rischU {n : ℕ} (T : Tower n) (f : Lvl n) :
    RischResult T f ⊕ UnknownReason' T := sorry

theorem runU_total (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (f : Lvl n) :
    runU T f ≠ .internalError ∧ runU T f ≠ .notYetImplemented := sorry

/-- On log towers `runU` never answers `undecided` (so the log-tower headlines are unchanged). -/
theorem runU_logTower (T : Tower n) (hT : T.IsLogTower) (f : Lvl n) (qs : List (PLDQ T)) :
    runU T f ≠ .undecided qs := sorry

theorem runU_no (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (h : runU T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

theorem runU_undecided (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (qs : List (PLDQ T))
    (h : runU T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := sorry

/-- `runX_int_check` on P11a towers: the run's own certificate passes S14′. -/
theorem runU_int_check (T : Tower n) (f v : Lvl n) (logs : List (ℚ × Lvl n))
    (roots : List (RootSumX n)) (h : runU T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

/-! ### Headlines (P11a) -/

/-- **The `unknown` corollary** (P7.5 §9 item 4, stated prominently; U1 (a)): if every cited
element-form question is unsolvable, `∫ f` is not elementary (new constants allowed). -/
theorem risch_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischU T f = .inr (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- **Soundness** (`risch_sound`'s statement, for `rischU`'s `RischResult` answers). -/
theorem rischU_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (r : RischResult T f) (h : rischU T f = .inl r) (ρ : Realization T C L) : r.Holds ρ := sorry

/-- **No internal error and nothing unimplemented** on regular P11a towers. -/
theorem rischU_ne_internalError (T : Tower n) (hT : T.IsLogBelowExp) (hreg : IsRegularTower T)
    (f : Lvl n) :
    rischU T f ≠ .inr .internalError ∧ rischU T f ≠ .inr .notYetImplemented ∧
      (∀ r, rischU T f ≠ .inl (.unknown r)) := sorry

/-- **Complete on `ℚ(x)(θ)`** (L-2: no question is asked; `rdeX` runs at `ℚ(x)`, P8's base
pipeline). -/
theorem rischU_ne_unknown_of_baseExp (b : Lvl 0)
    (hreg : IsRegularTower (Tower.base.snoc (.exp b))) (f : Lvl 1) :
    ∀ qs hne, rischU (Tower.base.snoc (.exp b)) f ≠ .inr (.parametricLogDeriv qs hne) := sorry

/-- **Complete on two exp steps over `ℚ(x)`** (`ℚ(x)(θ₁)(θ₂)`): every question is at `j = 0`, where
`expLogDerivX` decides (P7.5 §10, §12 controls; Rothstein's (7.43), p.254). -/
theorem rischU_ne_unknown_of_twoExp (b₁ : Lvl 0) (b₂ : Lvl 1)
    (hreg : IsRegularTower ((Tower.base.snoc (.exp b₁)).snoc (.exp b₂))) (f : Lvl 2) :
    ∀ qs hne, rischU ((Tower.base.snoc (.exp b₁)).snoc (.exp b₂)) f ≠
      .inr (.parametricLogDeriv qs hne) := sorry

/-! ### v4: what a cited question means (review 2 H-2)

Without these, the `unknown` statements hold for a run that cites trivially solvable questions
(review 2 CE2: `α := 0`). `rischU_cited_undecided` ties every cited question to an oracle that
failed on it (the analogue of "the §7.3 heuristic failed", PLAN Phase 3 exit), and
`expLogDerivX_zero` shows that the oracle decides `α = 0`, so CE2's fake violates it.
Whether P11a also states the §8.4 iff (U1, `openInstance`) is a decision for the lead (P11.11). -/

/-- **Every cited question is one the element-form oracle left undecided.** -/
theorem rischU_cited_undecided (T : Tower n) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : rischU T f = .inr (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

/-- Sanity: the oracle decides `α = 0` (`0 = 0·η + D1/1`). -/
theorem expLogDerivX_zero (T : Tower n) (η : Lvl n) : expLogDerivX T η 0 ≠ .undecided := sorry

/-- **I-3: the exp step stays regular in the model** (needed by `expPoly_no` on `MO C n`). -/
theorem not_isLogDerivRadical_emb (T : Tower n) (b : Lvl n)
    (hreg : IsRegularTower (T.snoc (.exp b))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ IsLogDerivRadical (emb C n (T.D b)) := sorry

/-! ### v4: sanity tests of `Tower.IsLogBelowExp` (review 2 M-4) -/

section LogBelowExpTests
def tx : Lvl 0 := Lvl.x 0
/-- `ℚ(x)(log x)(eˣ)`: yes. -/
example : ((Tower.base.snoc (.log tx (Lvl.x_ne_zero 0))).snoc (.exp (Lvl.up tx))).IsLogBelowExp :=
  trivial
/-- `ℚ(x)(eˣ)(e^{x²})`: yes. -/
example : ((Tower.base.snoc (.exp tx)).snoc (.exp (Lvl.up (tx ^ 2)))).IsLogBelowExp :=
  by simp [Tower.IsLogBelowExp]
/-- `ℚ(x)(eˣ)(log x)`: **no** (a log step above an exp step). -/
example : ¬ ((Tower.base.snoc (.exp tx)).snoc
    (.log (Lvl.up tx) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))).IsLogBelowExp :=
  by simp [Tower.IsLogBelowExp, Tower.IsLogTower]
/-- `ℚ(x)(eˣ)(log x)(eˣ)`: **no** (the violation is below the top). -/
example : ¬ (((Tower.base.snoc (.exp tx)).snoc
    (.log (Lvl.up tx) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))).snoc
      (.exp (Lvl.up (Lvl.up tx)))).IsLogBelowExp :=
  by simp [Tower.IsLogBelowExp, Tower.IsLogTower]
/-- Log towers are P11a towers. -/
theorem isLogBelowExp_of_isLogTower : ∀ {n : ℕ} (T : Tower n), T.IsLogTower → T.IsLogBelowExp
  | 0, .base, _ => trivial
  | _, .snoc T (.log _ _), h => h
  | _, .snoc _ (.exp _), h => h.elim
end LogBelowExpTests

end Risch.P11
```

## Appendix J.2: the P11 checklist tests (v4)

Run with `~/scratch/p11/run.sh FILE` (compiles the draft to an `.olean` and imports it);
`PathE5.lean` imports only `Risch`. `CE1.lean` and `CE2.lean` are review 2's counterexamples,
kept as permanent tests.

```bash
#!/bin/bash
# usage: run.sh Test.lean   (recompiles P11Draft from Draft.lean if newer, then checks the test)
cd $HOME/scratch/p11
if [ Draft.lean -nt olean/P11Draft.olean ]; then
  cp Draft.lean P11Draft.lean
  lake --dir /home/claude/risch env bash -c "cd $HOME/scratch/p11 && lean --root=. P11Draft.lean -o olean/P11Draft.olean" 2>&1 | grep -v "declaration uses .sorry." | grep . && echo "(draft messages above)"
fi
lake --dir /home/claude/risch env bash -c "cd $HOME/scratch/p11 && LEAN_PATH=\$LEAN_PATH:$HOME/scratch/p11/olean lean $1"
```

### `~/scratch/p11/StageTests.lean`

```lean
import P11Draft

/-! P11 draft v3, checklist items 2, 3, 9b: the v3 bodies of `cancelExpStage`, `intExpX`,
`cancelExpZero` and the `specialDenomExp` rows still prose in v2, machine-checked on
`k = ℚ` with `D = 0` and `η₀ = 1` (`Dθ = θ`). There `Ds + βs = γ` is `βs = γ`, so the honest
level-below oracles are explicit (`rdeQ`, `derivQ`). Scratch; imports the compiled draft. -/

namespace Risch.P11.ST
open Polynomial Risch Risch.P11
open scoped Differential

local instance : Differential ℚ := ⟨0⟩

@[simp] lemma dQ (c : ℚ) : c′ = 0 := rfl

/-- The honest level-below RDE over `(ℚ, 0)`: `βs = γ`. -/
noncomputable def rdeQ (β γ : ℚ) : Ans3 ℚ Unit :=
  if β = 0 then (if γ = 0 then .some 0 else .none) else .some (γ / β)
/-- The honest in-field derivative oracle over `(ℚ, 0)`: only `0` is a derivative. -/
noncomputable def derivQ (γ : ℚ) : Ans3 ℚ Unit := if γ = 0 then .some 0 else .none


local notation "𝒟" η => Differential.implicitDeriv η

lemma D_CX (s : ℚ) : (𝒟 (C (1 : ℚ) * X)) (C s * X) = C s * X := by
  simp [Differential.implicitDeriv, Derivation.mapCoeffs]

/-- **Honest-input control, "no" branch** (`b = 1/2`, not `m·1 + 0`): `Dq + q/2 = 3θ`, `deg q ≤ 1`.
The loop finds `q = 2θ` (`D(2θ) + θ = 3θ`). -/
theorem cancel_no_branch_solves :
    cancelExpStage (fun _ => ()) (1 : ℚ) (1 / 2) .no (.none) rdeQ (C 3 * X) 1 = .sol (C 2 * X) := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  have hl : (C 3 * X : ℚ[X]).leadingCoeff = 3 := by simp
  have hne : (C 3 * X : ℚ[X]) ≠ 0 := by simp
  have hc : (C 3 * X - C (1 / 2) * (C 2 * X) - C 2 * X : ℚ[X]) = 0 := by
    ext n; simp only [coeff_sub, coeff_C_mul, coeff_X, coeff_zero]; split_ifs <;> norm_num
  simp only [cancelExpStage]
  rw [cancelExpLoop]
  simp only [hne, ite_false, hd, hl, rdeQ]
  norm_num
  rw [hc, cancelExpLoop]
  simp

/-- **Bound control**: with `n = 0` the same input answers **no** (the unique solution `2θ` has
degree `1`). -/
theorem cancel_no_branch_bound :
    cancelExpStage (fun _ => ()) (1 : ℚ) (1 / 2) .no (.none) rdeQ (C 3 * X) 0 = .no := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  have hne : (C 3 * X : ℚ[X]) ≠ 0 := by simp
  simp only [cancelExpStage]
  rw [cancelExpLoop]
  simp [hne, hd]

/-- **H-2**: on `undecided` the stage runs the "no" branch and uses its solution. -/
theorem cancel_undecided_solves :
    cancelExpStage (fun _ => ()) (1 : ℚ) (1 / 2) .undecided (.none) rdeQ (C 3 * X) 1 =
      .sol (C 2 * X) := by
  have h := cancel_no_branch_solves
  simp only [cancelExpStage] at h ⊢
  rw [h]

/-- **H-2**: a "no" of the branch becomes `undecided [ask b]`. -/
theorem cancel_undecided_no :
    cancelExpStage (fun _ => ()) (1 : ℚ) (1 / 2) .undecided (.none) rdeQ (C 3 * X) 0 =
      .undecided [()] := by
  have h := cancel_no_branch_bound
  simp only [cancelExpStage] at h ⊢
  rw [h]

/-- **Forgery (9b)**: a lying level-below RDE (`s = 5` for everything) is **rejected**. -/
theorem cancel_rde_forged :
    cancelExpStage (fun _ => ()) (1 : ℚ) (1 / 2) .no (.none) (fun _ _ => .some 5) (C 3 * X) 1 =
      .reject := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  have hl : (C 3 * X : ℚ[X]).leadingCoeff = 3 := by simp
  have hne : (C 3 * X : ℚ[X]) ≠ 0 := by simp
  simp only [cancelExpStage]
  rw [cancelExpLoop]
  simp only [hne, ite_false, hd, hl]
  norm_num

/-! ### The "yes" branch and `intExpX` -/

lemma sum2 (f : ℕ → ℚ[X]) : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by
  simp [Finset.sum_range_succ]

/-- **Honest `intExpX`** (`b = 1 = 1·η₀ + D1/1`, so `m = 1`, `z = 1`): `D(θ·q) = θ·3θ`, the `θ²`
coefficient by `rde 2 3 = 3/2`: `q = (3/2)θ`. -/
theorem intExp_honest :
    intExpX (1 : ℚ) 1 1 1 rdeQ derivQ (C 3 * X) 1 = .some (C (3 / 2) * X) := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  simp only [intExpX, hd]
  simp [List.range_succ, Ans3.all, rdeQ, coeff_C_mul, coeff_X, sum2]
  norm_num

/-- **Honest `yes` passes** (control): the stage checks `yes 1 1` and the integration answer by
substitution and returns `q = (3/2)θ` (`D q + q = 3θ`). -/
theorem cancel_yes_honest :
    cancelExpStage (fun _ => ()) (1 : ℚ) 1 (.yes 1 1)
      (intExpX (1 : ℚ) 1 1 1 rdeQ derivQ (C 3 * X) 1) rdeQ (C 3 * X) 1 = .sol (C (3 / 2) * X) := by
  rw [intExp_honest]
  have hq : (𝒟 (C (1 : ℚ) * X)) (C (3 / 2) * X) + C 1 * (C (3 / 2) * X) = C 3 * X := by
    rw [D_CX]; ext n; simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, one_mul]
    split_ifs <;> norm_num
  have hq' : (C (3 / 2) * X + C (3 / 2) * X : ℚ[X]) = C 3 * X := by
    rw [← add_mul, ← C_add]; norm_num
  simp only [cancelExpStage, ExpLogDerivAns.yesOk]
  simp [hq']

/-- **Forgery (9b, M-5)**: a wrong `m` (`1 ≠ 5·1 + 0`) is **rejected**. -/
theorem cancel_yes_forged_m :
    cancelExpStage (fun _ => ()) (1 : ℚ) 1 (.yes 5 1) (.some 0) rdeQ (C 3 * X) 1 = .reject := by
  simp only [cancelExpStage, ExpLogDerivAns.yesOk]; norm_num

/-- **Forgery (9b)**: a zero witness `z = 0` is **rejected**. -/
theorem cancel_yes_zero_z :
    cancelExpStage (fun _ => ()) (1 : ℚ) 1 (.yes 1 0) (.some 0) rdeQ (C 3 * X) 1 = .reject := by
  simp only [cancelExpStage, ExpLogDerivAns.yesOk]; norm_num

/-- **Forgery (9b)**: a wrong integration answer (`q = 7θ`) is **rejected** by substitution. -/
theorem cancel_yes_forged_q :
    cancelExpStage (fun _ => ()) (1 : ℚ) 1 (.yes 1 1) (.some (C 7 * X)) rdeQ (C 3 * X) 1 =
      .reject := by
  have hq : (𝒟 (C (1 : ℚ) * X)) (C 7 * X) + C 1 * (C 7 * X) ≠ C 3 * X := by
    rw [D_CX]; intro h; have := congrArg (fun p => p.coeff 1) h
    simp only [coeff_add, coeff_C_mul, coeff_X_one, one_mul] at this; norm_num at this
  have hq' : (C 7 * X + C 7 * X : ℚ[X]) ≠ C 3 * X := by
    rw [← add_mul, ← C_add]; intro h; have := congrArg (fun p => p.coeff 1) h; simp at this
    norm_num at this
  simp only [cancelExpStage, ExpLogDerivAns.yesOk]
  simp [hq']

/-- **`m ≤ 0` through `deriv`** (`b = −1 = (−1)·η₀`, `z = 1`): `D(θ⁻¹q) = θ⁻¹·3θ = 3` needs
`3 = Dv` in `(ℚ, 0)`: `derivQ` answers **no**, correctly (`Dq − q = 3θ` has no polynomial
solution: `q = a + bθ` gives `−a`). -/
theorem intExp_deriv_no :
    intExpX (1 : ℚ) (-1) (-1) 1 rdeQ derivQ (C 3 * X) 1 = .none := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  simp only [intExpX, hd]
  simp [List.range_succ, Ans3.all, derivQ, coeff_C_mul, coeff_X]

/-- Control for the same `b`: `c = 3` is solvable (`q = −3`: `D(−3) − (−3) = 3`), through the
exponent `0 + (−1) = −1` (`rde (−1) 3 = −3`). -/
theorem intExp_neg_m_solves :
    intExpX (1 : ℚ) (-1) (-1) 1 rdeQ derivQ (C 3) 0 = .some (C (-3)) := by
  simp only [intExpX, natDegree_C]
  simp [Ans3.all, rdeQ]
  norm_num

/-! ### `cancelExpZero` (`b = 0`) -/

/-- Control: `Dq = 3θ` gives `q = 3θ`. -/
theorem zero_solves : cancelExpZero (1 : ℚ) rdeQ derivQ (C 3 * X) 1 = .sol (C 3 * X) := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  have hne : (C 3 * X : ℚ[X]) ≠ 0 := by simp
  simp only [cancelExpZero, hne, hd]
  simp [List.range_succ, Ans3.all, rdeQ, coeff_C_mul, coeff_X, sum2, D_CX]

/-- `Dq = 3θ + 2`: the constant term needs `2 = Dv` in `(ℚ, 0)`: **no** (correct: `D` kills
constants). -/
theorem zero_no : cancelExpZero (1 : ℚ) rdeQ derivQ (C 3 * X + C 2) 1 = .no := by
  have hd : (C 3 * X + C 2 : ℚ[X]).natDegree = 1 := by
    rw [natDegree_add_C]; exact natDegree_C_mul_X 3 (by norm_num)
  have hne : (C 3 * X + C 2 : ℚ[X]) ≠ 0 := fun h => by
    have := congrArg (fun p => p.coeff 1) h; simp at this
  simp only [cancelExpZero, hne, hd]
  simp [List.range_succ, Ans3.all, rdeQ, derivQ, coeff_C_mul, coeff_X, coeff_C]

/-- `n = 0` for `Dq = 3θ`: **no**. -/
theorem zero_bound : cancelExpZero (1 : ℚ) rdeQ derivQ (C 3 * X) 0 = .no := by
  have hd : (C 3 * X : ℚ[X]).natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
  have hne : (C 3 * X : ℚ[X]) ≠ 0 := by simp
  simp [cancelExpZero, hne, hd]

/-- **Forgery (9b)**: a lying `deriv` (`5`) is **rejected** by the final substitution. -/
theorem zero_forged_deriv :
    cancelExpZero (1 : ℚ) rdeQ (fun _ => .some 5) (C 3 * X + C 2) 1 = .reject := by
  have hd : (C 3 * X + C 2 : ℚ[X]).natDegree = 1 := by
    rw [natDegree_add_C]; exact natDegree_C_mul_X 3 (by norm_num)
  have hne : (C 3 * X + C 2 : ℚ[X]) ≠ 0 := fun h => by
    have := congrArg (fun p => p.coeff 1) h; simp at this
  simp only [cancelExpZero, hne, hd]
  simp [List.range_succ, Ans3.all, rdeQ, coeff_C_mul, coeff_X, coeff_C, sum2]

/-! ### `specialDenomExp`: the rows still prose in v2 (`k = ℚ`, `D = 0`, `η₀ = 1`) -/

local notation "φ" => algebraMap ℚ[X] (RatFunc ℚ)

lemma ordT_one : ordT (1 : RatFunc ℚ) = 0 := by
  unfold ordT; rw [RatFunc.num_one, RatFunc.denom_one]; simp

lemma ordT_zero : ordT (0 : RatFunc ℚ) = 0 := by
  unfold ordT; rw [RatFunc.num_zero, RatFunc.denom_zero]; simp

lemma ordT_X_inv : ordT ((RatFunc.X : RatFunc ℚ)⁻¹) = -1 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hd : RatFunc.denom ((RatFunc.X : RatFunc ℚ)⁻¹) = X :=
    eq_of_monic_of_associated (RatFunc.monic_denom _) monic_X
      ((RatFunc.associated_denom_inv hX).trans (by rw [RatFunc.num_X]))
  have hu : IsUnit (RatFunc.num ((RatFunc.X : RatFunc ℚ)⁻¹)) :=
    (RatFunc.associated_num_inv hX).isUnit_iff.mpr (by rw [RatFunc.denom_X]; exact isUnit_one)
  have hn : (RatFunc.num ((RatFunc.X : RatFunc ℚ)⁻¹)).rootMultiplicity 0 = 0 := by
    rw [rootMultiplicity_eq_zero_iff]
    intro h
    exfalso
    obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp hu
    rw [← he, IsRoot, eval_C] at h
    exact hc.ne_zero h
  have hm : (X : ℚ[X]).rootMultiplicity 0 = 1 := by
    simpa using rootMultiplicity_X_sub_C_self (x := (0 : ℚ))
  unfold ordT; rw [hd, hn, hm]; norm_num

/-- **`c = 0`** (v2 row, prose): `ν_θ(0) = +∞` is handled. With `b = 1` and the honest `yes (−1) 1`
(`α = −1 = (−1)·1`): `n = −1`, `N = 0`, output `(1, 0, 0, −1)`. The output equation `Dr = 0` has
`r = 1`, and `q = r/θ = θ⁻¹` solves the input (`D(θ⁻¹) + θ⁻¹ = 0`). -/
theorem sd_c_zero :
    specialDenomExp (1 : ℚ) 1 1 0 (.yes (-1) 1) = some (1, 0, 0, -1) := by
  have hα : alphaSD (1 : ℚ[X]) (1 : RatFunc ℚ) = -1 := by simp [alphaSD]
  have h1 := ordT_one
  simp only [specialDenomExp, hα, ExpLogDerivAns.yesOk]
  rw [h1]
  norm_num
  exact hα

/-- **`b = 0`, `c = 1/θ`** (H-1's second input, prose in v2): no question (`b = 0`); `n = −1`,
`N = 0`, output `(1, −1, 1, −1)`. `Dr − r = 1` has `r = −1`, and `q = r/θ = −θ⁻¹` solves the input
`Dq = θ⁻¹` (`D(−θ⁻¹) = θ⁻¹`). -/
theorem sd_b_zero :
    specialDenomExp (1 : ℚ) 1 0 (RatFunc.X⁻¹) .no = some (1, -1, 1, -1) := by
  have hc : (RatFunc.X : RatFunc ℚ)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
  simp only [specialDenomExp, ordT_zero, ordT_X_inv, hc]
  norm_num
  rw [inv_mul_cancel₀ RatFunc.X_ne_zero]

/-! ### `boundExp`: an honest `yes` raises the bound (control) -/

/-- `a = θ`, `b = −3θ`: `α = 3 = 3·η₀`; `yes 3 1` passes and raises `max(0, 3 − 1) = 2` to `3`. -/
theorem bound_yes_raises :
    boundExp (1 : ℚ) X (C (-3) * X) (C 5 * X ^ 3) (.yes 3 1) = some 3 := by
  simp only [boundExp, ExpLogDerivAns.yesOk]
  simp [natDegree_C_mul_X]

/-- The same with a wrong `yes 4 1` is **rejected** (`none`), and with `no` the bound is `2`. -/
theorem bound_yes_forged :
    boundExp (1 : ℚ) X (C (-3) * X) (C 5 * X ^ 3) (.yes 4 1) = none := by
  simp only [boundExp, ExpLogDerivAns.yesOk]
  simp [natDegree_C_mul_X]

theorem bound_no :
    boundExp (1 : ℚ) X (C (-3) * X) (C 5 * X ^ 3) .no = some 2 := by
  simp only [boundExp, ExpLogDerivAns.yesOk]
  simp [natDegree_C_mul_X]

end Risch.P11.ST
```

### `~/scratch/p11/ControlTests.lean`

```lean
import P11Draft

/-! P11 draft v3, checklist item 3 (honest-input controls) and the S31 sanity tests on `ℚ(x)`
(`D = d/dx`, the scoped instance of `Risch/Rational/Derivation.lean`). Scratch; imports the
compiled draft.

* **yes** (an honest input must not be answered "no"): `α = 2/x²` at `η = −1/x²` (`m = −2`,
  M-1's control); Example 6.2.1 (p.190), `α = −1` at `η = 1`; P7.5 §12's `α = 1` at `η = 1`;
  and `∫ eˣ(1 + x)`: `Dv + v = 1 + x` has `v = x`.
* **no** (machine-checked): P7.5 §10's question `α = −1/2` at `η = 1`, and `α = −2x` at `η = 1`
  (path E2): `α − m` is then a nonzero polynomial, never a logarithmic derivative in `ℚ(x)`
  (`logDeriv_ne_algebraMap_polynomial`). -/

namespace Risch.P11.CT
open Polynomial Risch Risch.P11
open scoped Differential Risch

local notation "x" => (RatFunc.X : RatFunc ℚ)

lemma dX : (x)′ = 1 := by
  rw [← RatFunc.algebraMap_X, deriv_algebraMap_polynomial, derivative_X, map_one]

/-- **yes**, M-1's control: `2/x² = (−2)·(−1/x²) + D1/1`. -/
theorem yes_m1 : IsExpLogDerivElt (-1 / x ^ 2) (2 / x ^ 2) :=
  ⟨-2, 1, one_ne_zero, by simp; ring⟩

/-- **yes**, Example 6.2.1 (p.190): `−1 = (−1)·1`. -/
theorem yes_621 : IsExpLogDerivElt (1 : RatFunc ℚ) (-1) := isExpLogDerivElt_neg_one

/-- **yes**, P7.5 §12: `1 = 1·1`. -/
theorem yes_s12 : IsExpLogDerivElt (1 : RatFunc ℚ) 1 := ⟨1, 1, one_ne_zero, by simp⟩

/-- `∫ eˣ(1 + x)`: the coefficient RDE `Dv + 1·v = 1 + x` is solved by `v = x`. -/
theorem rde_exp_one_plus_x : (x)′ + 1 * x = 1 + x := by rw [dX, one_mul]

/-- A polynomial `p ≠ 0` minus nothing: `α = m·1 + Dz/z` with `α − m = p` is impossible. -/
lemma not_elt_of_poly (α : RatFunc ℚ) (h : ∀ m : ℤ, ∃ r : ℚ[X], r ≠ 0 ∧
    α - (m : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) r) :
    ¬ IsExpLogDerivElt (1 : RatFunc ℚ) α := by
  rintro ⟨m, z, hz, he⟩
  obtain ⟨r, hr, hre⟩ := h m
  apply logDeriv_ne_algebraMap_polynomial z hr
  rw [Differential.logDeriv, ← hre, he]
  ring

/-- **no**, P7.5 §10's question: `−1/2 ≠ m + Dz/z` (`−1/2 − m` is a nonzero constant). -/
theorem no_s10 : ¬ IsExpLogDerivElt (1 : RatFunc ℚ) (-1 / 2) := by
  refine not_elt_of_poly _ fun m => ⟨C (-1 / 2 - m), ?_, ?_⟩
  · rw [Ne, C_eq_zero]; intro h
    have : (2 : ℚ) * m = -1 := by linarith
    have h2 : (2 * m : ℤ) = -1 := by exact_mod_cast this
    omega
  · rw [RatFunc.algebraMap_C, map_sub]; simp

/-- **no**, path E2's question: `−2x ≠ m + Dz/z`. -/
theorem no_two_x : ¬ IsExpLogDerivElt (1 : RatFunc ℚ) (-2 * x) := by
  refine not_elt_of_poly _ fun m => ⟨C (-2) * X + C (-(m : ℚ)), ?_, ?_⟩
  · intro h; have := congrArg (fun p => p.coeff 1) h
    simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero] at this; norm_num at this
  · rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp; ring

end Risch.P11.CT
```

### `~/scratch/p11/PathE1.lean`

```lean
import P11Draft

/-!
# P11 draft v3, checklist item 5: path test E1 (P7.5 §10's control `∫ φ`)

Tower `ℚ(x)(θ)(φ)`, `θ = eˣ` (`Dθ = θ`), `Dφ = (1/2 − 1/θ)·φ`. IntegrateHyperexponential at `φ`:
the integrand `φ` is a Laurent polynomial with the single coefficient `a₁ = 1`. Its RDE is
`Dv + (1/2 − 1/θ)·v = 1` over `k(θ)`, `k = ℚ(x)` (model: `RatFunc k`, `θ = X`, `η₀ = 1`).

The RDE runs through the **new** exp-level stages, each as in the draft:
1. weak normalization and the normal denominator (P8): **stand-in S-1** (hand-supplied: `b` and
   `c` have no normal pole, so `h = 1`). Checked here: `b`, `c` have special denominators.
2. `specialDenomExp` (**computed**, `sd_E1`): `ν_θ(b) = −1`, no question; `n = 0`, `N = 1`;
   output `(θ, θ/2 − 1, θ, 0)`.
3. `boundExp` (**computed**, `bd_E1`): `deg a = deg b = 1`, question `α = −1/2` at `j = 0`;
   answer `no` (**machine-checked correct**: `CT.no_s10`'s argument, `no_half`); bound `0`.
4. SPDE and NoCancel1 (P8): **stand-in S-2**, replaced by a direct check (`no_const_sol`): no
   `r` of degree `≤ 0` solves `θ·Dr + (θ/2 − 1)·r = θ`.
5. Composition (`E1_no_special`): `boundExp_sound` and `specialDenomExp_sound` (draft, `sorry`)
   give: **no solution with special denominator**. With S-1 that is "no solution in `k(θ)`",
   which `expPoly_no` turns into "`∫ φ` is not elementary". That last step needs
   `ConstantsAlgClosed`, so on `Lvl` it goes through `rde_baseChange` and `rdeX_no` (draft); the
   same conclusion is **proved independently** in `Test/UnknownIffControl.lean`
   (`phi_not_elementary`), which this path agrees with.

The exp-step stages on `Lvl 2` (`expLogStage`, `laurentEntryX`; draft `sorry`) are **stand-in
S-3**; `hermite_E1` computes the reused part (Hermite with `η = Db·X`): nothing to reduce.
-/

namespace Risch.P11.E1
open Polynomial Risch Risch.P11 Risch.Rde
open scoped Differential Risch

local notation "k" => RatFunc ℚ
local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝒟" η => Differential.implicitDeriv η

/-- `b = 1/2 − 1/θ = (θ/2 − 1)/θ`. -/
noncomputable def pb : k[X] := C (1 / 2) * X - 1
noncomputable def b : RatFunc k := φ pb / φ X

lemma pb_eval : pb.eval 0 = -1 := by simp [pb]

lemma pb_ne : pb ≠ 0 := fun h => by
  have := congrArg (eval 0) h; rw [pb_eval, eval_zero] at this; norm_num at this

lemma pb_coprime : IsCoprime pb X :=
  ((irreducible_X.coprime_iff_not_dvd).mpr (by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, pb_eval]; norm_num)).symm

lemma b_num_denom : b.num = pb ∧ b.denom = X := num_denom_div_of_isCoprime pb_coprime monic_X

lemma rootMult_X : (X : k[X]).rootMultiplicity 0 = 1 := by
  simpa using rootMultiplicity_X_sub_C_self (x := (0 : k))

lemma rootMult_pb : pb.rootMultiplicity 0 = 0 := by
  rw [rootMultiplicity_eq_zero_iff]; intro h; exfalso
  rw [IsRoot, pb_eval] at h; norm_num at h

/-- `ν_θ(b) = −1`. -/
lemma ordT_b : ordT b = -1 := by
  unfold ordT; rw [b_num_denom.1, b_num_denom.2, rootMult_pb, rootMult_X]; norm_num

lemma ordT_one' : ordT (1 : RatFunc k) = 0 := by
  unfold ordT; rw [RatFunc.num_one, RatFunc.denom_one]; simp

lemma b_ne : b ≠ 0 := by
  rw [b]; exact div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr pb_ne)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero)

lemma b_mul_X : b * φ X = φ pb := by
  rw [b, div_mul_cancel₀]; exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr X_ne_zero

/-- **Step 1 (checked part of S-1):** `b` and `c = 1` have special denominators (`θ ∣ Dθ`). -/
theorem b_special : HasSpecialDenom (C 1 * X) b := by
  rw [HasSpecialDenom, b_num_denom.2, IsSpecialPoly]
  exact ⟨1, by simp [Differential.implicitDeriv]⟩

theorem c_special : HasSpecialDenom (C 1 * X) (1 : RatFunc k) := by
  rw [HasSpecialDenom, RatFunc.denom_one, IsSpecialPoly]; exact one_dvd _

/-- **Step 2, computed:** `specialDenomExp` on `(a, b, c) = (1, b, 1)`: `(θ, θ/2 − 1, θ, 0)`
(no question, so the answer is irrelevant; `no` is passed). -/
theorem sd_E1 : specialDenomExp (1 : k) 1 b 1 .no = some (X, φ pb, φ X, 0) := by
  simp only [specialDenomExp, ordT_b, ordT_one', b_ne]
  norm_num
  refine ⟨fun _ h => by norm_num [ordT_b] at h, ?_⟩
  rw [← RatFunc.algebraMap_X, b_mul_X]

/-- **Step 3, computed:** `boundExp` on `(θ, θ/2 − 1, θ)` with the answer `no`: bound `0`. -/
theorem bd_E1 : boundExp (1 : k) X pb X .no = some 0 := by
  have hd : pb.natDegree = 1 := by
    rw [pb, ← C_1, natDegree_sub_C]; exact natDegree_C_mul_X _ (by norm_num)
  simp only [boundExp, hd, natDegree_X, pb_ne, ExpLogDerivAns.yesOk]
  norm_num

/-- **Step 3, the answer is correct** (`α = −lc(b̄)/lc(ā) = −1/2`, `η = 1`): `−1/2 − m` is a
nonzero constant, never a logarithmic derivative in `ℚ(x)`. -/
theorem no_half : ¬ IsExpLogDerivElt (1 : k) (-pb.leadingCoeff / (X : k[X]).leadingCoeff) := by
  have hl : pb.leadingCoeff = 1 / 2 := by
    have hdeg : (C (1 : k)).degree < (C (1 / 2 : k) * X).degree := by
      rw [degree_C one_ne_zero, degree_C_mul_X (by norm_num)]; exact zero_lt_one
    rw [pb, ← C_1, leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_C_mul_X]
  rw [hl, leadingCoeff_X, div_one]
  rintro ⟨m, z, hz, he⟩
  have hne : C (-(1 / 2) - (m : ℚ)) ≠ 0 := by
    rw [Ne, C_eq_zero]; intro h
    have h1 : (2 : ℚ) * m = -1 := by linarith
    have h2 : (2 * m : ℤ) = -1 := by exact_mod_cast h1
    omega
  refine logDeriv_ne_algebraMap_polynomial z hne ?_
  have h3 : z′ / z = -(1 / 2 : k) - (m : k) := by rw [he]; ring
  rw [Differential.logDeriv, h3, RatFunc.algebraMap_C, map_sub]
  simp

/-- `1 = x′` is not the logarithmic derivative of a radical of `ℚ(x)` (`η₀ = 1` is regular). -/
theorem eta_regular : ¬ IsLogDerivRadical (1 : k) := by
  have := not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  rwa [map_one] at this

/-- **Step 4 (stand-in S-2 for SPDE and NoCancel1, checked directly):** no `r` of degree `≤ 0`
solves `θ·Dr + (θ/2 − 1)·r = θ`. -/
theorem no_const_sol (r : k[X]) (hr : r = 0 ∨ (r.natDegree : ℤ) ≤ 0) :
    X * (𝒟 (C (1 : k) * X)) r + pb * r ≠ X := by
  have hc : r = C (r.coeff 0) := by
    rcases hr with h | h
    · rw [h]; simp
    · exact eq_C_of_natDegree_eq_zero (by omega)
  intro h
  rw [hc] at h
  simp [Differential.implicitDeriv, pb] at h
  set s := r.coeff 0
  have e : (C 2⁻¹ * X - 1) * C s = C (2⁻¹ * s) * X - C s := by rw [C_mul]; ring
  rw [e] at h
  have h0 := congrArg (fun p => p.coeff 0) h
  have h1 := congrArg (fun p => p.coeff 1) h
  simp only [coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_zero, coeff_X_zero, coeff_X_one,
    coeff_C, one_ne_zero, if_false] at h0 h1
  norm_num at h0 h1
  rw [h0] at h1
  simp at h1

/-- **Step 5, the composition** (draft lemmas `specialDenomExp_sound`, `boundExp_sound`, with the
computed outputs `sd_E1`, `bd_E1`, the checked answer `no_half`, and step 4): the RDE
`Dq + (1/2 − 1/θ)·q = 1` has **no solution with special denominator**. With stand-in S-1 (P8's
normal denominator, `h = 1`) this is: no solution in `k(θ)`. -/
theorem E1_no_special : ¬ RdeSolvableSpecial (C (1 : k) * X) 1 b 1 := by
  intro hS
  obtain ⟨r, hr⟩ := (specialDenomExp_sound (1 : k) eta_regular 1 one_ne_zero (by simp) b 1
    b_special c_special .no _ sd_E1).1 (fun _ h => by norm_num [ordT_b] at h) hS
  simp only [map_one, one_mul] at hr
  rw [monomialDerivation_algebraMap_eq_implicitDeriv] at hr
  have hp : X * (𝒟 (C (1 : k) * X)) r + pb * r = X := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    simpa [map_add, map_mul] using hr
  exact no_const_sol r (boundExp_sound (1 : k) eta_regular X pb X X_ne_zero .no
    (fun _ _ => no_half) 0 bd_E1 r hp) hp

/-! ### The `undecided` continuation (review 2 M-3) -/

/-- **Computed:** with the answer `undecided`, `boundExp` uses the "no" value: bound `0`. -/
theorem bd_E1_undecided : boundExp (1 : k) X pb X .undecided = some 0 := by
  have hd : pb.natDegree = 1 := by
    rw [pb, ← C_1, natDegree_sub_C]; exact natDegree_C_mul_X _ (by norm_num)
  simp only [boundExp, hd, natDegree_X, pb_ne, ExpLogDerivAns.yesOk]
  norm_num

/-- **The continuation, composed:** if the question is answered `undecided`, the run continues with
bound `0` and reaches the same "no", which is then correct **if the cited question is
unsolvable** (`AnsOk … undecided`): the corollary's regime (P11.2). -/
theorem E1_undecided_no_special
    (hq : ¬ IsExpLogDerivElt (1 : k) (-pb.leadingCoeff / (X : k[X]).leadingCoeff)) :
    ¬ RdeSolvableSpecial (C (1 : k) * X) 1 b 1 := by
  intro hS
  obtain ⟨r, hr⟩ := (specialDenomExp_sound (1 : k) eta_regular 1 one_ne_zero (by simp) b 1
    b_special c_special .no _ sd_E1).1 (fun _ h => by norm_num [ordT_b] at h) hS
  simp only [map_one, one_mul] at hr
  rw [monomialDerivation_algebraMap_eq_implicitDeriv] at hr
  have hp : X * (𝒟 (C (1 : k) * X)) r + pb * r = X := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    simpa [map_add, map_mul] using hr
  exact no_const_sol r (boundExp_sound (1 : k) eta_regular X pb X X_ne_zero .undecided
    (fun _ _ => hq) 0 bd_E1_undecided r hp) hp

end Risch.P11.E1

#print axioms Risch.P11.E1.sd_E1
#print axioms Risch.P11.E1.bd_E1
#print axioms Risch.P11.E1.no_half
#print axioms Risch.P11.E1.no_const_sol
#print axioms Risch.P11.E1.E1_no_special
```

### `~/scratch/p11/PathE2.lean`

```lean
import P11Draft

/-!
# P11 draft v3, checklist item 5: path tests E2–E4 (the cancellation stages)

Exp level `k(θ)` over `k = ℚ(x)` (`D = d/dx`), `θ = eˣ` (model `RatFunc k`, `θ = X`, `η₀ = 1`).
Each RDE `Dy + b·y = c` runs through the draft's **computed** bodies: `specialDenomExp`,
`boundExp`, and then `cancelExpStage`, `cancelExpZero` or `intExpX`. The level-below oracles are
**stand-ins**: `idealRde`/`idealDeriv` (Classical: the true answer, so their `Ans3.Spec` holds
for every query), overridden on the queried instance by a hand-supplied answer that the stage
checks (S-4). The S31 answers are machine-checked (`no_two_x`) or honest witnesses.

* **E2** (`∫ θ·e^{x²}`, the coefficient RDE `Dv + 2x·v = θ`): no question survives
  (`−2x` is decided **no**), bound `1`; `cancelExpStage`'s "no" branch asks the level-0 RDE
  `Ds + (2x + 1)s = 1`, which has no solution (stand-in hypothesis `hS4`): **no**.
* **E3** (`Dy + y = xθ`): `specialDenomExp` asks `α = −1`: **yes** `(−1, 1)`, so `n = −1` and the
  output has `b̄ = 0`; `boundExp` asks nothing (bound `2`); `cancelExpZero` solves `Dr = xθ²` with
  `rde 2 x = x/2 − 1/4` (checked): `r = (x/2 − 1/4)θ²`, `y = r/θ`.
* **E4** (`Dy − y = xθ`): `specialDenomExp` asks `α = 1`: yes `(1, 1)`, `n` stays `0`;
  `boundExp` asks `1`: yes, bound `1`; `cancelExpStage`'s **yes** branch (`b = −1 = (−1)·η₀`)
  with `intExpX`: `D(θ⁻¹q) = x` needs `deriv x = x²/2` (checked): `q = (x²/2)θ`.
-/

namespace Risch.P11.E2
open Polynomial Risch Risch.P11 Risch.Rde
open scoped Differential Risch

open Classical

local notation "k" => RatFunc ℚ
local notation "φ" => algebraMap k[X] (RatFunc k)
local notation "𝒟" η => Differential.implicitDeriv η
local notation "Δ" η => monomialDerivation (algebraMap k[X] (RatFunc k) η)
local notation "𝐱" => (RatFunc.X : RatFunc ℚ)

lemma dX : (𝐱)′ = 1 := by
  rw [← RatFunc.algebraMap_X, deriv_algebraMap_polynomial, derivative_X, map_one]

/-! ## Valuations of the inputs -/

lemma ordT_C (β : k) : ordT (φ (C β)) = 0 := by
  unfold ordT; rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  rw [rootMultiplicity_C, rootMultiplicity_eq_zero_iff.mpr (fun h => by simp at h)]; simp

lemma ordT_X : ordT (φ X) = 1 := by
  unfold ordT; rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  have : (X : k[X]).rootMultiplicity 0 = 1 := by
    simpa using rootMultiplicity_X_sub_C_self (x := (0 : k))
  rw [this]; simp [rootMultiplicity_C]

lemma alphaSD_C (β : k) : alphaSD (1 : k[X]) (φ (C β)) = -β := by
  simp [alphaSD, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

/-! ## The stand-in oracles (S-4) -/

/-- The true answer of `Ds + βs = γ` in `k` (Classical; its `Spec` holds for every query). -/
noncomputable def idealRde (β γ : k) : Ans3 k k :=
  if h : ∃ s : k, s′ + β * s = γ then .some h.choose else .none

noncomputable def idealDeriv (γ : k) : Ans3 k k :=
  if h : ∃ v : k, v′ = γ then .some h.choose else .none

/-- The question type of these tests: `Q = k`, a question `b` meaning "is `b = m·1 + Dz/z`?". -/
def Holds (b : k) : Prop := IsExpLogDerivElt (1 : k) b

lemma idealRde_spec (β γ : k) :
    (idealRde β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ) := by
  unfold idealRde; split_ifs with h
  · exact h.choose_spec
  · exact h

lemma idealDeriv_spec (γ : k) :
    (idealDeriv γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ) := by
  unfold idealDeriv; split_ifs with h
  · exact h.choose_spec
  · exact h

/-- In `ℚ(x)`, `α − m` a nonzero polynomial for every `m` ⇒ `¬ IsExpLogDerivElt 1 α`. -/
lemma not_elt_of_poly (α : k) (h : ∀ m : ℤ, ∃ r : ℚ[X], r ≠ 0 ∧
    α - (m : k) = algebraMap ℚ[X] k r) : ¬ IsExpLogDerivElt (1 : k) α := by
  rintro ⟨m, z, hz, he⟩
  obtain ⟨r, hr, hre⟩ := h m
  apply logDeriv_ne_algebraMap_polynomial z hr
  rw [Differential.logDeriv, ← hre, he]
  ring

lemma eta_regular : ¬ IsLogDerivRadical (1 : k) := by
  have := not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  rwa [map_one] at this

/-! ## E2: `Dv + 2x·v = θ` (from `∫ θ·e^{x²}`) -/

noncomputable def b2 : k := 2 * 𝐱

lemma b2_ne : b2 ≠ 0 := by
  rw [b2]; exact mul_ne_zero two_ne_zero RatFunc.X_ne_zero

lemma not_elt_pm_b2 (s : ℤ) (hs : s = 1 ∨ s = -1) : ¬ IsExpLogDerivElt (1 : k) (s * b2) := by
  refine not_elt_of_poly _ fun m => ⟨C (2 * s : ℚ) * X + C (-(m : ℚ)), ?_, ?_⟩
  · intro h; have := congrArg (fun p => p.coeff 1) h
    simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero] at this
    rcases hs with rfl | rfl <;> norm_num at this
  · rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X, b2]
    simp; ring

/-- The two questions of E2 are decided **no** (machine-checked). -/
theorem no_neg_b2 : ¬ IsExpLogDerivElt (1 : k) (-b2) := by
  simpa using not_elt_pm_b2 (-1) (Or.inr rfl)
theorem no_b2 : ¬ IsExpLogDerivElt (1 : k) b2 := by
  simpa using not_elt_pm_b2 1 (Or.inl rfl)

lemma C_b2_ne : (C b2 : k[X]) ≠ 0 := by rw [Ne, C_eq_zero]; exact b2_ne

lemma phi_C_ne (β : k) (h : β ≠ 0) : φ (C β) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (by rwa [Ne, C_eq_zero])

/-- **Computed:** `specialDenomExp` on `(1, b2, θ)`, question `−2x` answered `no`:
output `(1, b2, θ, 0)`. -/
theorem sd_E2 : specialDenomExp (1 : k) 1 (φ (C b2)) (φ X) .no = some (1, φ (C b2), φ X, 0) := by
  simp only [specialDenomExp, ordT_C, ordT_X, phi_C_ne b2 b2_ne, ExpLogDerivAns.yesOk]
  norm_num

/-- **Computed:** `boundExp` on `(1, 2x, θ)`, question `−2x` answered `no`: bound `1`. -/
theorem bd_E2 : boundExp (1 : k) 1 (C b2) X .no = some 1 := by
  simp only [boundExp, natDegree_one, natDegree_C, natDegree_X, C_b2_ne, ExpLogDerivAns.yesOk]
  norm_num

/-- **Computed:** `cancelExpStage`'s "no" branch (`ansb = no`, correct by `no_b2`) asks the
level-0 RDE `Ds + (2x + 1·1)s = lc θ = 1`. Under stand-in S-4 (`hS4`: it has no solution in
`ℚ(x)`), the stage answers **no**. -/
theorem cancel_E2 (hS4 : ¬ ∃ s : k, s′ + (b2 + 1) * s = 1) :
    cancelExpStage (id : k → k) (1 : k) b2 .no .none idealRde X 1 = .no := by
  simp only [cancelExpStage]
  rw [cancelExpLoop]
  simp only [X_ne_zero, ite_false, natDegree_X, leadingCoeff_X]
  norm_num
  simp only [idealRde, mul_one, Nat.cast_one]
  rw [dite_eq_right_iff.mpr (fun h => absurd h hS4)]

/-- **E2, composed** (draft lemmas `specialDenomExp_sound`, `boundExp_sound`,
`cancelExpStage_spec`; computed `sd_E2`, `bd_E2`, `cancel_E2`; checked answers `no_neg_b2`,
`no_b2`): no solution with special denominator, given S-4. -/
theorem E2_no_special (hS4 : ¬ ∃ s : k, s′ + (b2 + 1) * s = 1) :
    ¬ RdeSolvableSpecial (C (1 : k) * X) 1 (φ (C b2)) (φ X) := by
  intro hS
  have hpre : φ (C b2) ≠ 0 → ordT (φ (C b2)) = 0 →
      AnsOk (1 : k) (alphaSD 1 (φ (C b2))) ExpLogDerivAns.no := fun _ _ => by
    show ¬ _; rw [alphaSD_C]; exact no_neg_b2
  have hsp : ∀ p : k[X], HasSpecialDenom (C (1 : k) * X) (φ p) := fun p => by
    rw [HasSpecialDenom, RatFunc.denom_algebraMap, IsSpecialPoly]; exact one_dvd _
  obtain ⟨r, hr⟩ := (specialDenomExp_sound (1 : k) eta_regular 1 one_ne_zero (by simp)
    (φ (C b2)) (φ X) (hsp _) (hsp _) .no _ sd_E2).1 hpre hS
  · simp only [map_one, one_mul] at hr
    rw [monomialDerivation_algebraMap_eq_implicitDeriv] at hr
    have hp : (1 : k[X]) * (𝒟 (C (1 : k) * X)) r + C b2 * r = X := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      simpa [map_add, map_mul] using hr
    have hdeg := boundExp_sound (1 : k) eta_regular 1 (C b2) X one_ne_zero .no
      (fun _ _ => by show ¬ _; simpa using no_neg_b2) 1 bd_E2 r hp
    have hspec := cancelExpStage_spec Holds id (1 : k) (fun _ => Iff.rfl) eta_regular b2 b2_ne .no
      (fun _ => no_b2) .none idealRde X 1 idealRde_spec (fun _ _ h => nomatch h)
    rw [cancel_E2 hS4] at hspec
    exact hspec ⟨r, hdeg, hp⟩

/-! ## Helpers for E3, E4 -/

local notation "ψ" => algebraMap ℚ[X] (RatFunc ℚ)

lemma ordT_CX (β : k) (hβ : β ≠ 0) (j : ℕ) : ordT (φ (C β * X ^ j)) = j := by
  unfold ordT; rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  have hne : (C β * X ^ j : k[X]) ≠ 0 := mul_ne_zero (by rwa [Ne, C_eq_zero]) (pow_ne_zero _ X_ne_zero)
  rw [rootMultiplicity_mul hne, rootMultiplicity_C]
  have : ((X : k[X]) ^ j).rootMultiplicity 0 = j := by
    simpa using rootMultiplicity_X_sub_C_pow (0 : k) j
  rw [this]; simp [rootMultiplicity_C]

lemma x_ne : (𝐱 : k) ≠ 0 := RatFunc.X_ne_zero

lemma D_CX1 (s : k) : (𝒟 (C (1 : k) * X)) (C s * X) = C (s′ + s) * X := by
  simp [Differential.implicitDeriv]; ring

lemma D_CX2 (s : k) : (𝒟 (C (1 : k) * X)) (C s * X ^ 2) = C (s′ + 2 * s) * X ^ 2 := by
  simp [Differential.implicitDeriv, C_mul]; rw [show (C (2 : k)) = 2 from rfl]; ring

lemma dQ (p : ℚ[X]) : (ψ p)′ = ψ (derivative p) := deriv_algebraMap_polynomial p

/-! ## E3: `Dy + y = xθ` -/

/-- `s₃ = x/2 − 1/4`, the solution of `Ds + 2s = x`. -/
noncomputable def s3 : k := ψ (C (1 / 2) * X - C (1 / 4))

lemma s3_sol : s3′ + 2 * s3 = 𝐱 := by
  rw [s3, dQ, ← RatFunc.algebraMap_X]
  have : derivative (C (1 / 2 : ℚ) * X - C (1 / 4)) = C (1 / 2) := by simp
  rw [this, ← map_ofNat ψ 2, ← map_mul, ← map_add]
  congr 1
  rw [show (OfNat.ofNat 2 : ℚ[X]) = C 2 from rfl, mul_sub, ← mul_assoc, ← C_mul, ← C_mul]
  norm_num

/-- The S31 answer of E3's special-denominator question `α = −b(0)/a(0) = −1`: an honest `yes`. -/
lemma yes_neg_one : (ExpLogDerivAns.yes (-1) (1 : k)).yesOk (1 : k) (-1) = true := by
  simp [ExpLogDerivAns.yesOk]

/-- **Computed:** `specialDenomExp` on `(1, 1, xθ)` with `yes (−1) 1`: `n = −1`, output
`(1, 0, xθ², −1)` (so `y = r/θ` and the new `b̄` is `0`). -/
theorem sd_E3 :
    specialDenomExp (1 : k) 1 (φ (C 1)) (φ (C 𝐱 * X)) (.yes (-1) 1) =
      some (1, 0, φ (C 𝐱 * X ^ 2), -1) := by
  have h1 : ordT (φ (C (1 : k))) = 0 := ordT_C 1
  have hc : ordT (φ (C 𝐱 * X)) = 1 := by simpa using ordT_CX 𝐱 x_ne 1
  have hα : alphaSD (1 : k[X]) (φ (C 1)) = -1 := alphaSD_C 1
  have hne : φ (C (1 : k)) ≠ 0 := phi_C_ne 1 one_ne_zero
  have hcne : φ (C 𝐱 * X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mul_ne_zero (by rw [Ne, C_eq_zero]; exact x_ne) X_ne_zero)
  simp only [specialDenomExp, h1, hc, hα, hne, hcne, yes_neg_one]
  norm_num
  ring

/-- **Computed:** `boundExp` on `(1, 0, xθ²)`: `b = 0`, no question; bound `2`. -/
theorem bd_E3 : boundExp (1 : k) 1 0 (C 𝐱 * X ^ 2) .no = some 2 := by
  have hd : (C 𝐱 * X ^ 2 : k[X]).natDegree = 2 := natDegree_C_mul_X_pow 2 _ x_ne
  have hne : (C 𝐱 * X ^ 2 : k[X]) ≠ 0 := mul_ne_zero (by rw [Ne, C_eq_zero]; exact x_ne)
    (pow_ne_zero _ X_ne_zero)
  simp [boundExp, hd, hne]

/-- The level-0 RDE oracle with **stand-in S-4** for the one query `Ds + 2s = x` (answer `s₃`,
checked by `s3_sol`); every other query gets the true answer. -/
noncomputable def rde3 (β γ : k) : Ans3 k k := if β = 2 ∧ γ = 𝐱 then .some s3 else idealRde β γ

lemma rde3_spec (β γ : k) :
    (rde3 β γ).Spec Holds (fun s => s′ + β * s = γ) (∃ s : k, s′ + β * s = γ) := by
  unfold rde3; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact s3_sol
  · exact idealRde_spec β γ

/-- **Computed:** `cancelExpZero` on `Dr = xθ²`: the `θ²` coefficient by `rde3 2 x = s₃`:
`r = s₃·θ²`. -/
theorem zero_E3 : cancelExpZero (1 : k) rde3 idealDeriv (C 𝐱 * X ^ 2) 2 = .sol (C s3 * X ^ 2) := by
  have hd : (C 𝐱 * X ^ 2 : k[X]).natDegree = 2 := natDegree_C_mul_X_pow 2 _ x_ne
  have hne : (C 𝐱 * X ^ 2 : k[X]) ≠ 0 := mul_ne_zero (by rw [Ne, C_eq_zero]; exact x_ne)
    (pow_ne_zero _ X_ne_zero)
  simp only [cancelExpZero, hne, hd]
  simp [List.range_succ, Ans3.all, rde3, coeff_C_mul, coeff_X_pow, x_ne]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  rw [← s3_sol, C_add, C_mul, show (C (2 : k)) = 2 from rfl]
  ring

/-- **E3, composed** (draft lemmas `cancelExpZero_spec`, then `specialDenomExp_sound`'s recovery
direction; computed `sd_E3`, `bd_E3`, `zero_E3`): `y = r/θ` with `r = s₃θ²` solves
`Dy + y = xθ`. -/
theorem E3_sol :
    φ 1 * (Δ (C (1 : k) * X)) (φ (C s3 * X ^ 2) / φ (X ^ 1)) +
      φ (C 1) * (φ (C s3 * X ^ 2) / φ (X ^ 1)) = φ (C 𝐱 * X) := by
  have hsp : ∀ p : k[X], HasSpecialDenom (C (1 : k) * X) (φ p) := fun p => by
    rw [HasSpecialDenom, RatFunc.denom_algebraMap, IsSpecialPoly]; exact one_dvd _
  have hz := cancelExpZero_spec Holds (1 : k) eta_regular rde3 idealDeriv (C 𝐱 * X ^ 2) 2
    rde3_spec idealDeriv_spec
  rw [zero_E3] at hz
  dsimp only at hz
  have hrec := (specialDenomExp_sound (1 : k) eta_regular 1 one_ne_zero (by simp) (φ (C 1))
    (φ (C 𝐱 * X)) (hsp _) (hsp _) (.yes (-1) 1) _ sd_E3).2 (C s3 * X ^ 2) (by
      dsimp only
      rw [monomialDerivation_algebraMap_eq_implicitDeriv, hz.2]; simp)
  simpa using hrec

/-- **Cross-check, no draft lemma:** `y = s₃θ` solves `Dy + y = xθ` directly. -/
theorem E3_direct : (Δ (C (1 : k) * X)) (φ (C s3 * X)) + φ (C s3 * X) = φ (C 𝐱 * X) := by
  rw [monomialDerivation_algebraMap_eq_implicitDeriv, D_CX1, ← map_add, ← s3_sol]
  congr 1; rw [C_add, C_add, C_mul, show (C (2 : k)) = 2 from rfl]; ring

/-! ## E4: `Dy − y = xθ` -/

/-- `s₄ = x²/2`, with `Ds₄ = x`. -/
noncomputable def s4 : k := ψ (C (1 / 2) * X ^ 2)

lemma s4_deriv : s4′ = 𝐱 := by
  rw [s4, dQ, ← RatFunc.algebraMap_X]; congr 1
  rw [derivative_C_mul_X_pow]; norm_num

lemma yes_one : (ExpLogDerivAns.yes 1 (1 : k)).yesOk (1 : k) 1 = true := by
  simp [ExpLogDerivAns.yesOk]

/-- **Computed:** `specialDenomExp` on `(1, −1, xθ)`: question `α = 1`, honest `yes 1 1`;
`n = min(0, 1) = 0`, output `(1, −1, xθ, 0)` (nothing to clear). -/
theorem sd_E4 :
    specialDenomExp (1 : k) 1 (φ (C (-1))) (φ (C 𝐱 * X)) (.yes 1 1) =
      some (1, φ (C (-1)), φ (C 𝐱 * X), 0) := by
  have h1 : ordT (φ (C (-1 : k))) = 0 := ordT_C _
  have hc : ordT (φ (C 𝐱 * X)) = 1 := by simpa using ordT_CX 𝐱 x_ne 1
  have hα : alphaSD (1 : k[X]) (φ (C (-1))) = 1 := by rw [alphaSD_C]; ring
  have hcne : φ (C 𝐱 * X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mul_ne_zero (by rw [Ne, C_eq_zero]; exact x_ne) X_ne_zero)
  simp only [specialDenomExp, h1, hc, hα, hcne, yes_one, phi_C_ne (-1) (by norm_num)]
  norm_num

/-- **Computed:** `boundExp` on `(1, −1, xθ)`: question `α = 1`, `yes 1 1`: bound `max(1, 1) = 1`. -/
theorem bd_E4 : boundExp (1 : k) 1 (C (-1)) (C 𝐱 * X) (.yes 1 1) = some 1 := by
  have hd : (C 𝐱 * X : k[X]).natDegree = 1 := natDegree_C_mul_X _ x_ne
  have hne : (C (-1 : k)) ≠ 0 := by rw [Ne, C_eq_zero]; norm_num
  simp only [boundExp, hd, natDegree_one, natDegree_C, hne, ExpLogDerivAns.yesOk]
  norm_num [x_ne]

/-- The in-field derivative oracle with **stand-in S-4** for the one query `x = Dv` (`s₄`). -/
noncomputable def deriv4 (γ : k) : Ans3 k k := if γ = 𝐱 then .some s4 else idealDeriv γ

lemma deriv4_spec (γ : k) : (deriv4 γ).Spec Holds (fun v => v′ = γ) (∃ v : k, v′ = γ) := by
  unfold deriv4; split_ifs with h
  · subst h; exact s4_deriv
  · exact idealDeriv_spec γ

/-- **Computed:** `intExpX` for `b = −1 = (−1)·1 + D1/1` (`m = −1`, `z = 1`): `D(θ⁻¹q) = x`, the
`θ⁰` coefficient by `deriv4 x = s₄`: `q = s₄θ`. -/
theorem int_E4 : intExpX (1 : k) (-1) (-1) 1 idealRde deriv4 (C 𝐱 * X) 1 = .some (C s4 * X) := by
  have hd : (C 𝐱 * X : k[X]).natDegree = 1 := natDegree_C_mul_X _ x_ne
  simp only [intExpX, hd]
  simp [List.range_succ, Ans3.all, deriv4, coeff_C_mul, coeff_X, x_ne]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  intro h; rw [natDegree_C_mul_X _ h]

/-- **Computed:** `cancelExpStage`'s **yes** branch: `yes (−1) 1` for `b = −1` passes its check, and
the integration answer `q = s₄θ` passes substitution (`Dq − q = (s₄′ + s₄ − s₄)θ = xθ`). -/
theorem cancel_E4 :
    cancelExpStage (id : k → k) (1 : k) (-1) (.yes (-1) 1)
      (intExpX (1 : k) (-1) (-1) 1 idealRde deriv4 (C 𝐱 * X) 1) idealRde (C 𝐱 * X) 1 =
      .sol (C s4 * X) := by
  rw [int_E4]
  have hs4 : s4 ≠ 0 := fun h => by
    have := s4_deriv; rw [h, Derivation.map_zero] at this; exact x_ne this.symm
  have hq : (𝒟 (C (1 : k) * X)) (C s4 * X) + C (-1) * (C s4 * X) = C 𝐱 * X := by
    rw [D_CX1, s4_deriv, ← mul_assoc, ← C_mul, ← add_mul, ← C_add]; congr 2; ring
  simp only [cancelExpStage, ExpLogDerivAns.yesOk]
  simp only [hq]
  simp [natDegree_C_mul_X _ hs4]

/-- **E4, composed** (`cancelExpStage_spec` with `intExpX_spec`, then `specialDenomExp_sound`'s
recovery with `n = 0`): `y = s₄θ = (x²/2)eˣ` solves `Dy − y = xθ`. -/
theorem E4_sol :
    φ 1 * (Δ (C (1 : k) * X)) (φ (C s4 * X) / φ (X ^ 0)) +
      φ (C (-1)) * (φ (C s4 * X) / φ (X ^ 0)) = φ (C 𝐱 * X) := by
  have hsp : ∀ p : k[X], HasSpecialDenom (C (1 : k) * X) (φ p) := fun p => by
    rw [HasSpecialDenom, RatFunc.denom_algebraMap, IsSpecialPoly]; exact one_dvd _
  have hb : (-1 : k) = (1 : k)′ / 1 + ((-1 : ℤ) : k) * 1 := by simp
  have hint := intExpX_spec Holds (1 : k) eta_regular (-1) (-1) 1 one_ne_zero hb idealRde deriv4
    idealRde_spec deriv4_spec (C 𝐱 * X) 1
  have hc := cancelExpStage_spec Holds id (1 : k) (fun _ => Iff.rfl) eta_regular (-1)
    (by norm_num) (.yes (-1) 1) (fun h => nomatch h) _ idealRde (C 𝐱 * X) 1 idealRde_spec
    (fun m z h => by cases h; exact hint)
  rw [cancel_E4] at hc
  dsimp only at hc
  have hrec := (specialDenomExp_sound (1 : k) eta_regular 1 one_ne_zero (by simp) (φ (C (-1)))
    (φ (C 𝐱 * X)) (hsp _) (hsp _) (.yes 1 1) _ sd_E4).2 (C s4 * X) (by
      dsimp only
      rw [monomialDerivation_algebraMap_eq_implicitDeriv, ← map_mul, ← map_mul, ← map_add]
      simpa using congrArg φ hc.2)
  simpa using hrec

end Risch.P11.E2

#print axioms Risch.P11.E2.sd_E2
#print axioms Risch.P11.E2.bd_E2
#print axioms Risch.P11.E2.cancel_E2
#print axioms Risch.P11.E2.no_b2
#print axioms Risch.P11.E2.E2_no_special
#print axioms Risch.P11.E2.sd_E3
#print axioms Risch.P11.E2.zero_E3
#print axioms Risch.P11.E2.E3_direct
#print axioms Risch.P11.E2.E3_sol
#print axioms Risch.P11.E2.sd_E4
#print axioms Risch.P11.E2.bd_E4
#print axioms Risch.P11.E2.int_E4
#print axioms Risch.P11.E2.cancel_E4
#print axioms Risch.P11.E2.E4_sol
```

### `~/scratch/p11/PathE5.lean`

```lean
import Risch

/-!
# P11 draft v3, checklist item 5: path test E5 (the exp step itself, executable on `Lvl 1`)

`∫ (θ/(θ+1) + θ/(θ+1)² + 1/θ)` on `ℚ(x)(θ)`, `θ = eˣ` (`Tower.base.snoc (.exp x)`). It runs the
exp step's stages with the project's **real executable code** where the draft reuses it, and
**stand-ins** (S-3, S-4) where the draft's stage is still `sorry`:
1. Hermite in `k(θ)` with `η = Db·θ` (reused, `RatFn.hermiteReduceM`): computed;
2. the residue inputs and `R = res_θ(d, a − z·Dd)` (reused: `residueInputsX`, `Poly.polyDM`,
   `rtResultantF`): computed; `R` has the single root `1`;
3. the log part (`logPartE`, draft `sorry`): **stand-in S-3**, `[(1, θ + 1)]`;
4. the Laurent remainder (`expLogRem`, `laurentEntryX`, draft `sorry`): **computed** as
   `f − Dg − D(θ+1)/(θ+1)` and checked to be `θ⁻¹`: `s = {−1}`, `a₋₁ = 1`, `a₀ = 0`;
5. the coefficient RDE `Dv + (−1)·1·v = 1` at level 0 (`rdeX`, draft `sorry`): **stand-in
   S-4**, `v = −1`, checked by substitution;
6. `a₀ = 0`: nothing for `down`;
7. the assembled answer `∫ f = −1/(θ+1) + log(θ+1) − θ⁻¹` passes the **real S14′ checker**
   `checkTowerIntegral`.
-/

namespace Risch.P11.E5
open Risch Risch.Run CompPoly

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def f : Lvl 1 := θ / (θ + 1) + θ / (θ + 1) ^ 2 + 1 / θ

instance : Differential (Lvl 0) := ⟨T0.D⟩

/-- `η = Db·θ` with `b = x`: `Dθ = 1·θ`. -/
def η : Poly (Lvl 0) := CPolynomial.C (T0.D x) * CPolynomial.X

def ghr := RatFn.hermiteReduceM η f.1
def g : Lvl 1 := Frac.mk ghr.1
def h : Lvl 1 := Frac.mk ghr.2.1
def r : Lvl 1 := Frac.mk ghr.2.2

-- 1. Hermite: `f = Dg + h + r`, `g = −1/(θ+1)`
#guard f = T1.D g + h + r
#guard g = -1 / (θ + 1)
#eval (h.1.num.natDegree, h.1.den.natDegree, r.1.num.natDegree, r.1.den.natDegree)

-- 2. residue inputs and the resultant
def qad := residueInputsX ghr.2.1
def B := Poly.polyDM η qad.2.2
def R := rtResultantF qad.2.1 B qad.2.2
#eval (qad.2.2.natDegree, R.natDegree)
#guard R.eval 1 = 0

-- 3. stand-in S-3: the log part `[(1, θ + 1)]`
def logs : List (ℚ × Lvl 1) := [(1, θ + 1)]

-- 4. the Laurent remainder is `θ⁻¹`
def rem : Lvl 1 := f - T1.D g - (logs.map fun cu => (cu.1 : Lvl 1) * (T1.D cu.2 / cu.2)).sum
#guard rem = 1 / θ

-- 5. stand-in S-4: `Dv − v = 1` at level 0, `v = −1`
def vm1 : Lvl 0 := -1
#guard T0.D vm1 + (-1 : Lvl 0) * T0.D x * vm1 = 1

-- 7. the assembled answer passes the real certificate checker
def vTot : Lvl 1 := g + Lvl.up vm1 * θ⁻¹
#guard checkTowerIntegral T1 f (certOf vTot logs []) = true
-- negative control: dropping the Laurent term fails
#guard checkTowerIntegral T1 f (certOf g logs []) = false

end Risch.P11.E5
```

### `~/scratch/p11/CE1.lean`

```lean
import P11Draft

/-! Review 2, CE1: `specialDenomExp_poly` is false as stated (no regularity hypothesis on `η₀`).
`k = ℚ` with the zero derivation, `η₀ = 0` (so `Dt = 0`): every polynomial is special, so
`b = 1/(t − 1)` has a special denominator, but the output `b̄ = b` is not a polynomial. -/

namespace Risch.P11.Review2
open Polynomial Risch Risch.P11 Risch.Rde
open scoped Differential

local instance : Differential ℚ := ⟨0⟩

local notation "φ" => algebraMap ℚ[X] (RatFunc ℚ)

noncomputable def b : RatFunc ℚ := (φ (X - 1))⁻¹

lemma hX1 : (X - 1 : ℚ[X]) ≠ 0 := X_sub_C_ne_zero 1

lemma b_denom : b.denom = X - 1 := by
  have h := RatFunc.associated_denom_inv (K := ℚ) (x := φ (X - 1))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hX1)
  rw [RatFunc.num_algebraMap] at h
  exact eq_of_monic_of_associated (RatFunc.monic_denom _) (monic_X_sub_C 1) h

lemma b_num_unit : IsUnit b.num := by
  have h := RatFunc.associated_num_inv (K := ℚ) (x := φ (X - 1))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hX1)
  rw [RatFunc.denom_algebraMap] at h
  exact h.isUnit_iff.mpr isUnit_one

lemma ordT_b : ordT b = 0 := by
  unfold ordT
  have h1 : b.num.rootMultiplicity 0 = 0 := by
    rw [rootMultiplicity_eq_zero_iff]; intro h; exfalso
    obtain ⟨c, hc, he⟩ := Polynomial.isUnit_iff.mp b_num_unit
    rw [← he, IsRoot, eval_C] at h; exact hc.ne_zero h
  have h2 : b.denom.rootMultiplicity 0 = 0 := by
    rw [b_denom, rootMultiplicity_eq_zero_iff]; intro h; simp at h
  rw [h1, h2]; simp

lemma b_ne : b ≠ 0 := inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hX1)

/-- `b`'s denominator is special for `η = C 0 * X = 0`: `𝒟 0` is zero on `ℚ[X]` here. -/
lemma b_special : HasSpecialDenom (C (0 : ℚ) * X) b := by
  rw [HasSpecialDenom, IsSpecialPoly]
  have : (Differential.implicitDeriv (C (0 : ℚ) * X)) b.denom = 0 := by
    simp [Differential.implicitDeriv]
    ext n; simp; rfl
  rw [this]; exact dvd_zero _

lemma c_special : HasSpecialDenom (C (0 : ℚ) * X) (0 : RatFunc ℚ) := by
  rw [HasSpecialDenom, RatFunc.denom_zero, IsSpecialPoly]; exact one_dvd _

lemma sd_eq : specialDenomExp (0 : ℚ) 1 b 0 .no = some (1, b, 0, 0) := by
  simp [specialDenomExp, ordT_b, b_ne, ExpLogDerivAns.yesOk]

/-- **`specialDenomExp_poly` fails** for `η₀ = 0`, `a = 1`, `b = 1/(t − 1)`, `c = 0`, `ans = no`. -/
theorem specialDenomExp_poly_false :
    ¬ (∀ (η₀ : ℚ) (a : ℚ[X]) (b c : RatFunc ℚ) (_ : HasSpecialDenom (C η₀ * X) b)
        (_ : HasSpecialDenom (C η₀ * X) c) (ans : ExpLogDerivAns ℚ)
        (o : ℚ[X] × RatFunc ℚ × RatFunc ℚ × ℤ), specialDenomExp η₀ a b c ans = some o →
        o.2.1.denom = 1 ∧ o.2.2.1.denom = 1) := by
  intro h
  have := (h 0 1 b 0 b_special c_special .no _ sd_eq).1
  simp only [b_denom] at this
  have h2 := congrArg (fun p => p.eval 1) this
  simp at h2

end Risch.P11.Review2

#print axioms Risch.P11.Review2.specialDenomExp_poly_false
```

### `~/scratch/p11/CE2.lean`

```lean
import P11Draft

/-! Review 2, CE2: the `unknown` headlines constrain nothing about *which* questions are cited.
For every tower and every question `q`, the question with the same step and `α := 0` holds
(`0 = 0·η + D1/1`). So an algorithm that answers `unknown` citing such a question satisfies
`risch_unknown_sound`'s statement vacuously, and also `rischU_sound` and
`rischU_ne_internalError`. -/

namespace Risch.P11.Review2
open Risch Risch.P11

universe u

variable {n : ℕ}

/-- The same step, `α := 0`. -/
def trivQ {T : Tower n} (q : PLDQ T) : PLDQ T :=
  { j := q.j, hj := q.hj, b := q.b, hb := q.hb, α := 0, site := q.site, bound := q.bound }

theorem trivQ_holds {T : Tower n} (q : PLDQ T) : (trivQ q).Holds := by
  unfold PLDQ.Holds IsExpLogDerivElt trivQ
  exact ⟨0, 1, one_ne_zero, by simp⟩

/-- A "run" that cites a trivially solvable question whenever the tower has an exp step. -/
noncomputable def fakeRischU (T : Tower n) (f : Lvl n) : RischResult T f ⊕ UnknownReason' T :=
  open Classical in
  if h : Nonempty (PLDQ T) then .inr (.parametricLogDeriv [trivQ h.some] (by simp))
  else .inr .notYetImplemented

/-- `risch_unknown_sound`'s statement, for `fakeRischU`: proved, vacuously. -/
theorem fake_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : fakeRischU T f = .inr (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  unfold fakeRischU at h
  split_ifs at h with hq
  · simp only [Sum.inr.injEq, UnknownReason'.parametricLogDeriv.injEq] at h
    exact absurd (trivQ_holds hq.some) (hno _ (by rw [← h]; simp))
  · simp at h

/-- `rischU_sound`'s statement, for `fakeRischU` (it never answers `inl`). -/
theorem fake_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (r : RischResult T f) (h : fakeRischU T f = .inl r) (ρ : Realization T C L) : r.Holds ρ := by
  unfold fakeRischU at h; split_ifs at h

/-- `rischU_ne_internalError`'s statement, for `fakeRischU`, on every tower with an exp step. -/
theorem fake_ne_internalError (T : Tower n) (hq : Nonempty (PLDQ T)) (f : Lvl n) :
    fakeRischU T f ≠ .inr .internalError ∧ fakeRischU T f ≠ .inr .notYetImplemented ∧
      (∀ r, fakeRischU T f ≠ .inl (.unknown r)) := by
  unfold fakeRischU; simp [hq]

/-- **v4 (H-2 resolution):** the fake run violates `rischU_cited_undecided`'s conclusion, since the
oracle decides `α = 0` (`expLogDerivX_zero`). So the new statement excludes CE2. -/
theorem fake_excluded (T : Tower n) (f : Lvl n) (h : Nonempty (PLDQ T)) :
    ¬ ∀ q ∈ [trivQ h.some],
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := by
  intro hall
  exact expLogDerivX_zero _ _ (hall _ (List.mem_singleton_self _))

end Risch.P11.Review2

#print axioms Risch.P11.Review2.fake_unknown_sound
#print axioms Risch.P11.Review2.fake_sound
#print axioms Risch.P11.Review2.fake_ne_internalError
#print axioms Risch.P11.Review2.fake_excluded
```

## Appendix K: the P11-iff draft v1 (`~/scratch/p11iff/Draft.lean`)

```lean
import Risch

/-!
# P11-iff, draft v1 (for sign-off; ADR 0005 Appendix K)

**The full `unknown` guarantee** (PLAN: required before the Phase 3 exit), stated about the
instances **the stages compute** (P11.13; rule 9c): `risch` consults an element-form oracle
(`expLogDerivX`, p.251–253) at three sites (p.190, p.200, p.213), each question built by `askAt`
from stage-computed data (P2/P3). P11-iff says that **answering exactly those consultations
truthfully decides `∫ f`**: with the true oracle the same run never answers `undecided`, and its
answer is correct.

New definitions (sign-off needed): `ElemOracleFam`, `OracleCorrect`, `OracleDecisive`,
`trueOracle`, and the run with the oracle as a parameter, `rdeXWith`/`runUWith` (a refactor of
`Risch/Exp/Driver.lean`: `elemOracle T'` becomes `orc T'`; the current run is
`runUWith (expLogDerivX ·)`, by `rfl`). Bodies here are `sorry` placeholders.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

universe u

namespace Risch.P11iff

/-- An element-form oracle at every level: an answer to `α = m·η + Dz/z` (S31). -/
abbrev ElemOracleFam := ∀ {j : ℕ}, Tower j → Lvl j → Lvl j → ExpLogDerivAns (Lvl j)

/-- **Correct**: a `yes` is a solution and a `no` is correct (on regular P11a prefixes, at a regular
`η`, as `expLogDerivX_correct`). -/
def OracleCorrect (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), T.IsLogBelowExp → IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

/-- **Decisive**: never `undecided`. -/
def OracleDecisive (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j) (η α : Lvl j), orc T η α ≠ .undecided

/-- **The true oracle** (classical; used only in statements). -/
noncomputable def trueOracle : ElemOracleFam := fun {j} T η α => by
  classical
  letI : Differential (Lvl j) := ⟨T.D⟩
  exact if h : IsExpLogDerivElt η α then .yes h.choose h.choose_spec.choose else .no

/-- The RDE driver with the element-form oracle as a parameter (`rdeX = rdeXWith (expLogDerivX ·)`;
body: `Risch/Exp/Driver.lean`'s `rdeD` with `elemOracle T'` replaced by `orc T'`). -/
noncomputable def rdeXWith (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n → Lvl n → RdeOutX T :=
  sorry

/-- The run with the element-form oracle as a parameter (`runU = runUWith (expLogDerivX ·)`). -/
noncomputable def runUWith (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T :=
  sorry

/-! ## Statements -/

/-- The refactor changes nothing (`rfl` once implemented). -/
theorem runUWith_expLogDerivX {n : ℕ} (T : Tower n) (f : Lvl n) :
    runUWith (fun T => expLogDerivX T) T f = runU T f := sorry
theorem rdeXWith_expLogDerivX {n : ℕ} (T : Tower n) (f g : Lvl n) :
    rdeXWith (fun T => expLogDerivX T) T f g = rdeX T f g := sorry

theorem trueOracle_correct : OracleCorrect trueOracle := sorry
theorem trueOracle_decisive : OracleDecisive trueOracle := sorry
theorem expLogDerivX_oracleCorrect : OracleCorrect (fun T => expLogDerivX T) := sorry

/-- The run's spec for **any correct oracle** (`runU_total`, `runU_no`, `runU_int_check`, as
proved for `expLogDerivX`; the proofs use only `OracleCorrect`). -/
theorem runUWith_total (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (f : Lvl n) :
    runUWith orc T f ≠ .internalError ∧ runUWith orc T f ≠ .notYetImplemented := sorry

theorem runUWith_no (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (hreg : IsRegularTower T) (f : Lvl n)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (h : runUWith orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

theorem runUWith_int_check (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
    (h : runUWith orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

/-- A decisive oracle leaves nothing undecided (the only `undecided` sources are its answers). -/
theorem runUWith_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUWith orc T f ≠ .undecided qs := sorry

/-- **Every cited question is one the run's oracle left undecided** (H-2; draft v5's
`rischU_cited_undecided`, for the switched `risch`). -/
theorem risch_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

/-- **P11-iff.** On a regular P11a tower, `∫ f` is elementary (new constants allowed, in any
realization) **iff** the run, with the cited consultations answered truthfully, answers `int`.
The `unknown` answer cites exactly the consultations left undecided (`risch_cited_undecided`);
with all of them unsolvable this specializes to `risch_unknown_sound`. -/
theorem risch_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hT : T.IsLogBelowExp)
    (hreg : IsRegularTower T) (f : Lvl n) (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch T f = .unknown (.parametricLogDeriv qs hne)) (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUWith trueOracle T f = .int v logs roots := sorry

/-! ## Checklist tests (item 2: degenerate settings; item 3: honest controls) -/

section Tests

def x : Lvl 0 := Lvl.x 0
def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral" | .notElementary => "notElementary"
  | .unknown (.parametricLogDeriv _ _) => "unknownPLD" | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented" | .invalidTower _ => "invalidTower"

-- degenerate: the base tower and log towers never cite (P11-iff's hypothesis is unsatisfiable)
#guard kind (risch Tower.base 0) = "integral"
#guard kind (risch Tower.base (1 / x)) = "integral"
-- degenerate: `f = 0` and `f` constant on an exp tower
def Texp : Tower 1 := Tower.base.snoc (.exp x)
#guard kind (risch Texp 0) = "integral"
#guard kind (risch Texp 3) = "integral"
-- honest controls on exp towers: elementary → integral, non-elementary → notElementary
#guard kind (risch Texp (Lvl.up x * Lvl.t 0)) = "integral"
#guard kind (risch Texp (Lvl.t 0 / Lvl.up x)) = "notElementary"
-- the oracle's sites: the true oracle answers what `expLogDerivX` decides (controls, decided cases)
#guard (match expLogDerivX Tower.base 1 (-1 / 2) with | .no => true | _ => false)

end Tests

end Risch.P11iff
```

## Appendix L: the P11b draft v1 (`~/scratch/p11b/Draft_v1.lean`)

```lean
import Risch

/-!
# P11b, draft v1 (for sign-off; ADR 0005 "P11b design v1", Appendix L)

**Scope.** Towers with a log step above an exp step (not `IsLogBelowExp`), e.g. `ℚ(x)(eˣ)(log x)`.
After P11b, `risch` never answers `notYetImplemented` on a regular tower.

**What changes** (the run's body; P2/P3-style provenance by definition):
* a log step `t` over a level `k` that has an exp step below runs `stepLogUWith`: P10's Hermite,
  residue and log-part stages (generic in `k`), then IntegratePrimitivePolynomial with **limited
  integration over `k` answered by the parametric driver `paramRdeXWith`** (§7.2, pp.245–250);
* `paramRdeXWith orc T f g`: the parametric RDE `Dy + f·y = Σ cᵢ gᵢ` on `Lvl n` for any `f`, at the
  base (p.228), at log levels (p.228, (7.22)) and at exp levels (p.219, **p.221**, p.223,
  **p.229**, p.231, pp.234/238, (7.23) p.241). The two bold sites consult the element-form oracle
  `orc` (the same question form as P11a). An undecided answer is read as "no" and its question
  is cited: the answer is **conditional** (`ParamAns3.cond`);
* P9b at an exp level (`IsLogDerivElt α`, needed by `rdeLog` over a non-log tower) reduces by
  `stripG` to the element form one level down, so it is 3-valued too (new site `.logDeriv`).

**New definitions (sign-off needed):** `ParamAns3`, `ParamSpec`, `paramRdeXWith`, `stepLogUWith`,
the extended `runUWith'` (it replaces `runUWith`'s log branch), and three new `Site` constructors
(`pSpecialDenom`, `pDegreeBound`, `logDeriv`; listed in the ADR, not in this file, since `Site`
is a repo type). Bodies here are `sorry` placeholders.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

universe u

namespace Risch.P11b

/-! ## The 3-valued parametric answer -/

/-- **A parametric RDE answer with citations** (P9's `ParamRdeAns`, plus a conditional answer). `cond a
qs` is the answer computed with every cited question read as "no"; it is exact if they all fail.
`fail` is the checks' failure channel (as P9's `none`). -/
inductive ParamAns3 {n : ℕ} (T : Tower n) (M : ℕ) where
  | ans (a : ParamRdeAns (Lvl n) M)
  | cond (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
  | fail

/-- **What a correct parametric answer means** (S30's `Check` and `Spans`, at level `n`; for `cond`, the
spanning part needs every cited question to fail). -/
def ParamSpec {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    ParamAns3 T M → Prop :=
  letI : Differential (Lvl n) := ⟨T.D⟩
  fun o => match o with
  | .ans a => a.Check f g ∧ a.Spans f g
  | .cond a qs => a.Check f g ∧ qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) → a.Spans f g)
  | .fail => False

/-! ## The parametric driver and the run (bodies: placeholders) -/

/-- **The parametric RDE driver** with the element-form oracle `orc` (any `f`; all level kinds). -/
noncomputable def paramRdeXWith (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n →
    {M : ℕ} → (Fin M → Lvl n) → ParamAns3 T M := sorry

/-- **A log step over a level with an exp step below** (`T'` not a log tower): P10's stages, IPP with
limited integration from `paramRdeXWith`. -/
noncomputable def stepLogUWith (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n)
    (hu : u ≠ 0) : Lvl (n + 1) → RunResU (T'.snoc (.log u hu)) := sorry

/-- **The run on every tower** (P11b): `runUWith` with the log branch completed (`runX` on log
towers as before; `stepLogUWith` otherwise). The exp branch is P11a's `stepExpUWith`. -/
noncomputable def runUWith' (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T :=
  sorry

/-- `risch` after P11b: `runUWith' expFam`, the certificate checked (as `risch` now). -/
noncomputable def risch' {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runUWith' expFam T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then
      .integral (certOf v logs roots) h
    else .unknown .internalError
  | .no => .notElementary
  | .undecided qs => if h : qs ≠ [] then .unknown (.parametricLogDeriv qs h) else .unknown .internalError
  | .internalError => .unknown .internalError
  | .notYetImplemented => .unknown .notYetImplemented

/-! ## Stage statements -/

/-- **The parametric driver is correct** for any correct oracle, on every regular tower. -/
theorem paramRdeXWith_spec (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    ParamSpec T f g (paramRdeXWith orc T f g) := sorry

/-- **Provenance**: every question a conditional answer cites is one `orc` left undecided. -/
theorem paramRdeXWith_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ}
    (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : paramRdeXWith orc T f g = .cond a qs) : ∀ q ∈ qs, CitedBy orc q := sorry

/-- On log towers nothing is cited (P9's case: no oracle question below a log tower). -/
theorem paramRdeXWith_logTower (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T)) :
    paramRdeXWith orc T f g ≠ .cond a qs := sorry

/-- **No regression**: on P11a towers the new run is P11a's. -/
theorem runUWith'_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (f : Lvl n) : runUWith' orc T f = runUWith orc T f := sorry

/-- **Totality on every regular tower** (Q2's condition, moved here by U2). -/
theorem runUWith'_total (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) :
    runUWith' orc T f ≠ .internalError ∧ runUWith' orc T f ≠ .notYetImplemented := sorry

theorem runUWith'_no (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (h : runUWith' orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

theorem runUWith'_undecided (orc : ElemOracleFam) (hc : OracleCorrect orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (qs : List (PLDQ T)) (h : runUWith' orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := sorry

theorem runUWith'_int_check (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
    (h : runUWith' orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

theorem runUWith'_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUWith' orc T f ≠ .undecided qs := sorry

theorem runUWith'_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (h : runUWith' orc T f = .undecided qs) : ∀ q ∈ qs, CitedBy orc q := sorry

/-! ## Headlines after P11b (statement changes: `hT : T.IsLogBelowExp` dropped) -/

/-- **Soundness** (unchanged statement, for `risch'`). -/
theorem risch'_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch' T f).Holds ρ := sorry

/-- **Totality** (new headline): on a regular tower `risch'` never answers `notYetImplemented` or
`internalError`. -/
theorem risch'_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch' T f ≠ .unknown .notYetImplemented ∧ risch' T f ≠ .unknown .internalError := sorry

/-- **The `unknown` corollary on every tower** (was `hT : T.IsLogBelowExp`). -/
theorem risch'_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

/-- **P11-iff on every tower** (was `hT : T.IsLogBelowExp`). -/
theorem risch'_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUWith' trueOracle T f = .int v logs roots := sorry

/-- **(b) on every tower.** -/
theorem risch'_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

/-! ## Checklist tests (item 2, item 3; the run's bodies are placeholders, so behaviour tests are
stand-ins recorded in the ADR) -/

section Tests

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
def θ : Lvl 2 := Lvl.up (Lvl.t 0)
def L : Lvl 2 := Lvl.t 1
def X : Lvl 2 := Lvl.up (Lvl.up x)

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral" | .notElementary => "notElementary"
  | .unknown (.parametricLogDeriv _ _) => "unknownPLD" | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented" | .invalidTower _ => "invalidTower"

-- today (U2): the target class answers `notYetImplemented`; after P11b these are the path tests:
-- `∫ eˣ·log x + eˣ/x = eˣ·log x` (integral), `∫ eˣ·log x` (not elementary: `Ei`), `∫ log x` (integral)
#guard kind (risch Tel (θ * L + θ / X)) = "notYetImplemented"
#guard kind (risch Tel (θ * L)) = "notYetImplemented"
#guard kind (risch Tel L) = "notYetImplemented"
-- the mathematical controls of the path tests (exact, today): `D(θ·L) = θ·L + θ/X`
#guard Tel.D (θ * L) = θ * L + θ / X
-- control: P11a's class is unaffected
#guard kind (risch Texp (Lvl.up x * Lvl.t 0)) = "integral"
#guard kind (risch Texp (Lvl.t 0 / Lvl.up x)) = "notElementary"

-- degenerate parametric inputs the driver must handle (today's P9 interface on a log tower):
-- `M = 0` (no right sides) and `g = 0`
def TL : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
#guard (paramAns TL (M := 0) ![]).isSome
#guard (paramAns TL ![(0 : Lvl 1)]).isSome
-- and the exp level is where P9 stops today (`paramAns` has no exp branch): the stand-in
#guard (paramAns Texp ![Lvl.t 0]).isNone

end Tests

end Risch.P11b
```

## Appendix L.2: the P11b draft v2 (`~/scratch/p11b/Draft.lean`)

```lean
import Risch

/-!
# P11b, draft v2 (for sign-off; ADR 0005 "P11b draft v2", Appendix L.2)

Revised after the independent review (`notes/reviews/2026-11-05-p11b-design.md`; v1:
`~/scratch/p11b/Draft_v1.lean`). Changes from v1:
* **H-1** the oracle hypothesis is widened to every regular tower (`OracleCorrectAll`), and
  `expLogDerivX_correct_all` (the oracle's answers on every regular tower) is a stated stage;
* **H-2** bodies first (P11.15): the body equations of every new site are stated (`*_eq`
  below); they are `rfl` once the bodies exist, and **signing off the statements waits for the
  bodies**. Until then the provenance statements are not trustworthy (the review's fakes);
* **H-3** the log-level stages over an exp level are stated: P9b 3-valued (`logDeriv3With`),
  limited integration 3-valued (`limInt3With`), the log-level RDE and derivative oracle without
  masking (`rdeLog3`), and the RDE driver's spec on every regular tower (`rdeDWith'_spec`);
* **M-1** the parametric spec is in the model (`ParamSpecM`, as `paramAns_spec`);
* **M-2** limited integration over an exp level uses LimitedIntegrateReduce (p.248; Thm 7.2.1,
  Cor. 7.2.1) and asks **no** question at that level (`limInt3With_exp_noQuestion`);
* **L-1** `trueOracle_agree'`; **L-2** the new sites' `bound`/`inst` fixed (`inst = none`; the bound
  is the "no" value of the stage); **L-5** correctness conditional on success, totality separate.
Bodies are `sorry` placeholders.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

universe u

namespace Risch.P11b

/-! ## H-1: the oracle on every regular tower -/

/-- **Correct on every regular tower** (widens the signed-off `OracleCorrect`, which quantifies
over P11a prefixes only). -/
def OracleCorrectAll (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

theorem OracleCorrectAll.toOracleCorrect {orc : ElemOracleFam} (h : OracleCorrectAll orc) :
    OracleCorrect orc := fun T _ hreg η α hη => h T hreg η α hη

/-- **The oracle's answers on every regular tower** (the `no` exits at a log top over an exp level
are new proof work: `candG`'s `some none`, `logDerivO` through `stripL`). -/
theorem expLogDerivX_correct_all : OracleCorrectAll expFam := sorry

theorem trueOracle_correct_all : OracleCorrectAll trueOracle := sorry

/-! ## The 3-valued answers -/

/-- A parametric RDE answer with citations (v1), unchanged. -/
inductive ParamAns3 {n : ℕ} (T : Tower n) (M : ℕ) where
  | ans (a : ParamRdeAns (Lvl n) M)
  | cond (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
  | fail

/-- **M-1: the parametric spec in the model** `MO C n` (as `paramAns_spec`). **L-5:** `fail` claims
nothing here; totality is `paramRdeXWith_ne_fail`. -/
def ParamSpecM {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) : ParamAns3 T M → Prop :=
  letI : Differential (MO C n) := ⟨MD C T⟩
  fun o => match o with
  | .ans a => (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
      (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i))
  | .cond a qs => (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
      qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i)))
  | .fail => True

/-- A limited-integration answer with citations (`Dy = f − c·w`, `c` constant). -/
inductive LimInt3 {n : ℕ} (T : Tower n) where
  | sol (y c : Lvl n)
  | no
  | cond (y c : Lvl n) (qs : List (PLDQ T))
  | condNo (qs : List (PLDQ T))
  | fail

/-! ## The stages (bodies: placeholders) -/

/-- The parametric RDE driver (any `f`; base, log and exp levels). -/
noncomputable def paramRdeXWith (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n →
    {M : ℕ} → (Fin M → Lvl n) → ParamAns3 T M := sorry

/-- **The exp level's parametric step** (pp.219–241), given the oracle at the level below and the
level below's parametric driver; it builds every question itself (`askAt` with the stage's `α`). -/
noncomputable def paramExp (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : Lvl n → {M : ℕ} → (Fin M → Lvl n) → ParamAns3 T' M) :
    Lvl (n + 1) → {M : ℕ} → (Fin M → Lvl (n + 1)) → ParamAns3 (T'.snoc (.exp b0)) M := sorry

/-- **P9b, 3-valued** (`α = Dz/z`; at an exp level by `stripG` and the element form one level down,
site `.logDeriv`). -/
noncomputable def logDeriv3With (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (α : Lvl n) :
    Ans3 (Lvl n) (PLDQ T) := sorry

/-- **Limited integration, 3-valued**; at an exp level by LimitedIntegrateReduce (p.248), with no
question at that level (M-2). -/
noncomputable def limInt3With (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f w : Lvl n) :
    LimInt3 T := sorry

/-- The log level's RDE over any level (P9's off-path stages with 3-valued oracles; no masking). -/
noncomputable def rdeLog3 (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (rdeBelow : Lvl n → Lvl n → RdeOutX T') (f g : Lvl (n + 1)) :
    RdeOutX (T'.snoc (.log u hu)) := sorry

/-- The RDE driver and derivative oracle on every tower (`rdeDWith` with `rdeLog3`). -/
noncomputable def rdeDWith' (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) →
    (Lvl n → Lvl n → RdeOutX T) × (Lvl n → Ans3 (Lvl n) (PLDQ T)) := sorry

/-- A log step over a level with an exp step below. -/
noncomputable def stepLogUWith (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n)
    (hu : u ≠ 0) : Lvl (n + 1) → RunResU (T'.snoc (.log u hu)) := sorry

/-- The run on every tower. -/
noncomputable def runUWith' (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → Lvl n → RunResU T :=
  sorry

noncomputable def risch' {n : ℕ} (T : Tower n) (f : Lvl n) : RischResult T f :=
  match runUWith' expFam T f with
  | .int v logs roots =>
    if h : checkTowerIntegral T f (certOf v logs roots) = true then
      .integral (certOf v logs roots) h
    else .unknown .internalError
  | .no => .notElementary
  | .undecided qs => if h : qs ≠ [] then .unknown (.parametricLogDeriv qs h) else .unknown .internalError
  | .internalError => .unknown .internalError
  | .notYetImplemented => .unknown .notYetImplemented

/-! ## H-2: the body equations (`rfl` once the bodies exist; sign-off waits for them) -/

/-- The exp branch of the parametric driver is `paramExp` with the oracle at the level below and
the level below's driver (P3, parametric). -/
theorem paramRdeXWith_exp_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1)) :
    paramRdeXWith orc (T'.snoc (.exp b0)) f g =
      paramExp orc T' b0 (fun f' _ g' => paramRdeXWith orc T' f' g') f g := sorry

/-- The run's log branch: `runX` on log towers, `stepLogUWith` otherwise (P2, log). -/
theorem runUWith'_log_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (u : Lvl n) (hu : u ≠ 0)
    (f : Lvl (n + 1)) :
    runUWith' orc (T'.snoc (.log u hu)) f =
      if T'.isLogB then ofRunResG (runX (T'.snoc (.log u hu)) f) else stepLogUWith orc T' u hu f :=
  sorry

/-- The run's exp branch is P11a's `stepExpUWith`, over the new run below (P2, exp). -/
theorem runUWith'_exp_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f : Lvl (n + 1)) :
    runUWith' orc (T'.snoc (.exp b0)) f = stepExpUWith orc T' b0 (runUWith' orc T') f := sorry

/-- **The cited questions' sites and data** (L-2): every question of `paramExp` is `askAt T' b0 α s B`
with `s ∈ {pSpecialDenom, pDegreeBound}` (as `Site` constructors after the change), `α` the stage's
`−b(0)/a(0)` or `−lc b/lc a`, `B` the stage's "no" bound, `inst = none`; or a lift of a question of
the level below. Stated here as the existence of that decomposition; its exact form follows from the
body (`paramExp`'s text), as P11a's P3. -/
theorem paramExp_questions (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : Lvl n → {M : ℕ} → (Fin M → Lvl n) → ParamAns3 T' M) (f : Lvl (n + 1)) {M : ℕ}
    (g : Fin M → Lvl (n + 1)) (a : ParamRdeAns (Lvl (n + 1)) M) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : paramExp orc T' b0 below f g = .cond a qs) :
    ∀ q ∈ qs, (∃ α B s, q = askAt T' b0 α s B ∧ orc T' (T'.D b0) α = .undecided) ∨
      (∃ q₀ : PLDQ T', q = q₀.lift (.exp b0)) := sorry

/-! ## Stage statements -/

theorem paramRdeXWith_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    ParamSpecM T C f g (paramRdeXWith orc T f g) := sorry

/-- **L-5: totality, separately.** -/
theorem paramRdeXWith_ne_fail (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    paramRdeXWith orc T f g ≠ .fail := sorry

theorem paramRdeXWith_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ}
    (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : paramRdeXWith orc T f g = .cond a qs) : ∀ q ∈ qs, CitedBy orc q := sorry

theorem paramRdeXWith_logTower (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T)) :
    paramRdeXWith orc T f g ≠ .cond a qs := sorry

/-- **P9b, 3-valued** (H-3, M-4's row): a `some` is a solution; `none` is correct; `undecided` with
every cited question failing means no solution. -/
theorem logDeriv3With_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n) :
    (logDeriv3With orc T α).Spec PLDQ.Holds (fun z => z ≠ 0 ∧ α = T.D z / z)
      (∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z) := sorry

/-- **Limited integration over an exp level asks no question there** (M-2): every cited question
sits strictly below the top exp step. -/
theorem limInt3With_exp_noQuestion (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) (qs : List (PLDQ (T'.snoc (.exp b0)))) (y c : Lvl (n + 1))
    (h : limInt3With orc (T'.snoc (.exp b0)) f w = .cond y c qs ∨
      limInt3With orc (T'.snoc (.exp b0)) f w = .condNo qs) :
    ∀ q ∈ qs, q.j < n := sorry

/-- **The RDE driver on every regular tower** (H-3; `rdeDWith_spec` without `hT`). -/
theorem rdeDWith'_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) :
    RdeSpec T (rdeDWith' orc T).1 ∧ DerivSpec T (rdeDWith' orc T).2 := sorry

/-- On P11a towers the new driver is P11a's (no regression). -/
theorem rdeDWith'_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) : rdeDWith' orc T = rdeDWith orc T := sorry

theorem runUWith'_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (f : Lvl n) : runUWith' orc T f = runUWith orc T f := sorry

theorem runUWith'_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) :
    runUWith' orc T f ≠ .internalError ∧ runUWith' orc T f ≠ .notYetImplemented := sorry

theorem runUWith'_no (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (h : runUWith' orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

theorem runUWith'_undecided (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (qs : List (PLDQ T)) (h : runUWith' orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := sorry

theorem runUWith'_int_check (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
    (h : runUWith' orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

theorem runUWith'_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUWith' orc T f ≠ .undecided qs := sorry

theorem runUWith'_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (h : runUWith' orc T f = .undecided qs) : ∀ q ∈ qs, CitedBy orc q := sorry

/-! ## Headlines after P11b (`hT` dropped) -/

theorem risch'_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch' T f).Holds ρ := sorry

theorem risch'_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch' T f ≠ .unknown .notYetImplemented ∧ risch' T f ≠ .unknown .internalError := sorry

theorem risch'_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

theorem risch'_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUWith' trueOracle T f = .int v logs roots := sorry

theorem risch'_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

/-- **L-1.** -/
theorem trueOracle_agree' {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    ((∃ v logs roots, runUWith' expFam T f = .int v logs roots) →
      ∃ v logs roots, runUWith' trueOracle T f = .int v logs roots) ∧
    (runUWith' expFam T f = .no → runUWith' trueOracle T f = .no) := sorry

/-! ## Checklist tests -/

section Tests

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def Texp : Tower 1 := T0.snoc (.exp x)
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
def θ : Lvl 2 := Lvl.up (Lvl.t 0)
def L : Lvl 2 := Lvl.t 1
def X : Lvl 2 := Lvl.up (Lvl.up x)
def θ1 : Lvl 1 := Lvl.t 0

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral" | .notElementary => "notElementary"
  | .unknown (.parametricLogDeriv _ _) => "unknownPLD" | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented" | .invalidTower _ => "invalidTower"

-- today (U2): the target class answers `notYetImplemented`
#guard kind (risch Tel (θ * L + θ / X)) = "notYetImplemented"
#guard kind (risch Tel (θ * L)) = "notYetImplemented"
#guard kind (risch Tel L) = "notYetImplemented"
#guard Tel.D (θ * L) = θ * L + θ / X
-- control: P11a's class is unaffected
#guard kind (risch Texp (Lvl.up x * Lvl.t 0)) = "integral"
#guard kind (risch Texp (Lvl.t 0 / Lvl.up x)) = "notElementary"

-- **H-3's evidence, kept as permanent negative controls of today's off-class behaviour** (each is
-- unreachable from `risch` today: `runUWith` answers `notYetImplemented` before `runUcoreWith` on
-- non-P11a towers; the new stages must fix each):
-- P9b's two-valued interface answers a wrong `no` at an exp level (`1 = Dθ/θ`)
#guard Texp.D θ1 / θ1 = 1
#guard (match logDerivX Texp 1 with | .no => true | _ => false)
-- the log-level RDE over an exp level gives `err` on a solvable equation (`y = θ·L`)
#guard (match rdeX Tel 0 (Tel.D (θ * L)) with | .err => true | _ => false)
-- and the derivative oracle returns the wrong antiderivative `0`
#guard (match derivX Tel (Tel.D L) with | .some v => decide (v = 0) | _ => false)
#guard Tel.D L ≠ 0

-- the exp level is where P9's parametric interface stops (`paramAns` has no exp branch)
#guard (paramAns Texp ![Lvl.t 0]).isNone

-- `OracleCorrect`'s narrowness (H-1), machine-checked: an oracle answering `no` off P11a prefixes
def fakeOrc : ElemOracleFam := fun T η α => if T.isLogBelowExpB then expFam T η α else .no
theorem fakeOrc_correct : OracleCorrect fakeOrc := by
  intro j T hT hreg η α hη
  have hB : T.isLogBelowExpB = true := (isLogBelowExpB_iff T).mpr hT
  have := expFam_oracleCorrect T hT hreg η α hη
  simp only [fakeOrc, hB, ite_true]
  exact this
-- … and it answers a true question (`0 = 0·η + D1/1`) `no` at `Tel`
#guard (match fakeOrc Tel (L + 1) 0 with | .no => true | _ => false)

end Tests

end Risch.P11b
```

## Appendix L.3: the P11b statements v3, against the bodies (`~/scratch/p11b/stmts/Statements.lean`)

The checklist ran on this version ("P11b statements v3 checklist"); an independent review follows.

```lean
import Risch

/-!
# P11b statements v3, against the bodies (ADR 0005 "P11b statements v3"; for sign-off, decision 8)

The bodies exist (`Risch/P11b/Exec.lean`), and the body equations hold by `rfl`
(`Risch/P11b/Body.lean`). These are draft v2's statements with the bodies' names:
- the parametric driver is `(drvs orc T).param`, returning `Option (answer × questions)`: `none` is
  draft v2's `fail`, `[]` is `ans`, and nonempty questions are `cond`;
- LimitedIntegrate is `(drvs orc T).li`;
- P9b is `logDeriv3`;
- the run is `runUW`, and `risch'` is the function the headlines are stated for.

Proofs are `sorry`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Risch.P11b
open scoped Differential

universe u

namespace Risch.P11b.Statements

/-! ## The oracle on every regular tower (decision 6, unchanged from v2) -/

def OracleCorrectAll (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

theorem OracleCorrectAll.toOracleCorrect {orc : ElemOracleFam} (h : OracleCorrectAll orc) :
    OracleCorrect orc := fun T _ hreg η α hη => h T hreg η α hη

theorem expFam_correct_all : OracleCorrectAll expFam := sorry
theorem trueOracle_correct_all : OracleCorrectAll trueOracle := sorry

/-! ## The parametric driver (draft `paramRdeXWith_spec`, `_ne_fail`, `_cited`, `_logTower`) -/

/-- **S1: soundness and conditional spanning, in the model** (as draft v2's `ParamSpecM`). An
answer always passes the check. If every cited question fails, it spans. -/
theorem drvs_param_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl n)
    {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
      ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i))) := sorry

/-- **S2: totality** (L-5): the driver never fails on a regular tower. -/
theorem drvs_param_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    (drvs orc T).param f M g ≠ none := sorry

/-- **S3: every cited question was left undecided by the oracle** (rule 9c with the body
equations). -/
theorem drvs_param_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ}
    (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : ∀ q ∈ qs, CitedBy orc q := sorry

/-- **S4: on log towers the driver asks nothing.** -/
theorem drvs_param_logTower (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : qs = [] := sorry

/-- **S5: the questions' sites and data** (draft `paramExp_questions`, L-2). At an exp top every
question is `askAt T' b0 α s B` with `s ∈ {pSpecialDenom, pDegreeBound}`, which the oracle left
undecided, or a lift of a question one level down. -/
theorem paramExpX_questions (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1))
    (a : ParamRdeAns (Frac (Lvl n)) M) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : paramExpX orc T' b0 below f g = some (a, qs)) :
    ∀ q ∈ qs, (∃ α B, (q = askAt T' b0 α .pSpecialDenom B ∨ q = askAt T' b0 α .pDegreeBound B) ∧
      orc T' (T'.D b0) α = .undecided) ∨ (∃ q₀ : PLDQ T', q = q₀.lift (.exp b0)) := sorry

/-! ## Stage statements (checklist item 4: every stage reached on the new class has a lemma) -/

/-- **The contract of a level's parametric driver** (S1's conclusion as a hypothesis for the level
above). -/
def BelowSpec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (P : BelowP T) : Prop :=
  letI : Differential (MO C n) := ⟨MD C T⟩
  ∀ (f : Lvl n) (M : ℕ) (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T)),
    P f M g = some (a, qs) →
      (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
        ((∀ q ∈ qs, ¬ q.Holds) →
          (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i)))

/-- **The base level** (`baseParamW`, p.219, p.228, Thm 6.1.1): the base case of S1. -/
theorem belowBase_spec (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    BelowSpec Tower.base C belowBase := sorry

/-- **An exp level** (`paramExpX`: weak normalization, p.219, p.221, p.229, the core with
NoCancel1 or the rounds (7.23)), given the level below's contract and a correct oracle. -/
theorem paramExpX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (below : BelowP T') (hb : BelowSpec T' C below) :
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g => paramExpX orc T' b0 below f g) := sorry

/-- **LimitedIntegrateReduce at an exp level** (`paramExpLI`, p.248, Cor. 7.2.1): the `f = 0`
driver without questions at that level. -/
theorem paramExpLI_spec {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (below : BelowP T') (hb : BelowSpec T' C below) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g =>
      if f = 0 then (paramExpLI (T'.D b0) below (fun i => ofL (g i))).map fun r =>
        (r.1, r.2.map (PLDQ.lift (.exp b0))) else none) := sorry

/-- **A log level** (`paramPrimX`: weak normalization, p.219, p.227 with LimitedIntegrate and P9b
one level down, the core with NoCancel1 or the rounds (7.22)). -/
theorem paramPrimX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (D' : Drv T') (hb : BelowSpec T' C D'.param)
    (hli : ∀ f w, letI : Differential (Lvl n) := ⟨T'.D⟩; letI : Differential (MO C n) := ⟨MD C T'⟩
      match D'.li f w with
      | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
      | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
          ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
      | _ => True) :
    BelowSpec (T'.snoc (.log u hu)) C (fun f _ g =>
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) D'.li (logDeriv3 orc T') D'.param (ofL f) (fun i => ofL (g i))).map
        fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) := sorry

/-- **LimitedIntegrate from a parametric answer** (Cor. 7.2.1, `liFromParam`). -/
theorem liFromParam_spec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match liFromParam (P 0 2 ![f, -w]) with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := sorry

/-- **The RDE from the parametric driver** (`rdeFromParam`, H-3): P11a's `RdeSpec` on every
regular tower. -/
theorem rdeFromParam_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f g : Lvl n) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    match rdeFromParam P f g with
    | .sol y => T.D y + f * y = g
    | .no => ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g)
    | .err => True := sorry

/-- **A log step over a non-log level** (`stepLogW`; Thm 5.8.1 with the 3-valued IPP). -/
theorem stepLogW_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.log u hu))⟩
    match stepLogW T' u hu (drvs orc T').li (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := sorry

/-- **An exp step over a non-P11a level** (`stepExpR` with `rdeFromParam`; Thm 5.9.1). -/
theorem stepExpR_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    match stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := sorry

/-! ## LimitedIntegrate and P9b (draft `limInt3With_exp_noQuestion`, `logDeriv3With_spec`) -/

/-- **S6: LimitedIntegrate.** A solution is checked. A "no" whose questions all fail is a true
"no" in the model. -/
theorem drvs_li_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match (drvs orc T).li f w with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := sorry

/-- **S7: LimitedIntegrate at an exp level asks no question there** (M-2). -/
theorem drvs_li_exp_noQuestion (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) (r : LIAnswer (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : (drvs orc (T'.snoc (.exp b0))).li f w = some (r, qs)) : ∀ q ∈ qs, q.j < n := sorry

/-- **S8: P9b, 3-valued** (decision 5, H-3). A `yes` is a solution. A `no` whose questions all fail
is a true `no` in `Lvl`. -/
theorem logDeriv3_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (α : Lvl n) :
    match logDeriv3 orc T α with
    | some (.yes z, _) => z ≠ 0 ∧ α = T.D z / z
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z
    | none => True := sorry

/-! ## The run (draft `runUWith'_*`) -/

theorem runUW_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (f : Lvl n) : runUW orc T f = runUWith orc T f := sorry

/-- **S9: totality.** -/
theorem runUW_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) :
    runUW orc T f ≠ .internalError ∧ runUW orc T f ≠ .notYetImplemented := sorry

theorem runUW_no (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (h : runUW orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

theorem runUW_undecided (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := sorry

theorem runUW_int_check (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
    (h : runUW orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

theorem runUW_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUW orc T f ≠ .undecided qs := sorry

theorem runUW_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs) : ∀ q ∈ qs, CitedBy orc q := sorry

/-! ## Headlines (decision 4: `hT` dropped; the totality headline is new) -/

theorem risch'_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch' T f).Holds ρ := sorry

/-- **The totality headline** (decision 4). -/
theorem risch'_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch' T f ≠ .unknown .notYetImplemented ∧ risch' T f ≠ .unknown .internalError := sorry

theorem risch'_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

theorem risch'_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

theorem risch'_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

theorem trueOracle_agree' {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    ((∃ v logs roots, runUW expFam T f = .int v logs roots) →
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots) ∧
    (runUW expFam T f = .no → runUW trueOracle T f = .no) := sorry

end Risch.P11b.Statements
```

## Appendix L.4: the P11b statements v4 (`~/scratch/p11b/stmts/Statements.lean`)

v3 (Appendix L.3) plus the v3 review's resolutions ("P11b statements v4"). For sign-off.

```lean
import Risch

/-!
# P11b statements v4, against the bodies (ADR 0005 "P11b statements v4"; for sign-off, decision 8)

v4 = v3 plus the resolutions of the v3 review (`notes/reviews/2026-11-05-p11b-statements-v3.md`):
S5 pinned (S5a–c, S8c), totality of LimitedIntegrate and P9b (S6b, S8b), `solveSel_const`,
`isExpLogDerivElt_emb_iff`.

The bodies exist (`Risch/P11b/Exec.lean`), and the body equations hold by `rfl`
(`Risch/P11b/Body.lean`). These are draft v2's statements with the bodies' names:
- the parametric driver is `(drvs orc T).param`, returning `Option (answer × questions)`: `none` is
  draft v2's `fail`, `[]` is `ans`, and nonempty questions are `cond`;
- LimitedIntegrate is `(drvs orc T).li`;
- P9b is `logDeriv3`;
- the run is `runUW`, and `risch'` is the function the headlines are stated for.

Proofs are `sorry`.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Risch.P11b
open scoped Differential

universe u

namespace Risch.P11b.Statements

/-! ## The oracle on every regular tower (decision 6, unchanged from v2) -/

def OracleCorrectAll (orc : ElemOracleFam) : Prop :=
  ∀ {j : ℕ} (T : Tower j), IsRegularTower T → ∀ η α : Lvl j,
    (letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
    letI : Differential (Lvl j) := ⟨T.D⟩
    match orc T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : Lvl j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True

theorem OracleCorrectAll.toOracleCorrect {orc : ElemOracleFam} (h : OracleCorrectAll orc) :
    OracleCorrect orc := fun T _ hreg η α hη => h T hreg η α hη

theorem expFam_correct_all : OracleCorrectAll expFam := sorry
theorem trueOracle_correct_all : OracleCorrectAll trueOracle := sorry

/-! ## The parametric driver (draft `paramRdeXWith_spec`, `_ne_fail`, `_cited`, `_logTower`) -/

/-- **S1: soundness and conditional spanning, in the model** (as draft v2's `ParamSpecM`). An
answer always passes the check. If every cited question fails, it spans. -/
theorem drvs_param_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl n)
    {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
      ((∀ q ∈ qs, ¬ q.Holds) →
        (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i))) := sorry

/-- **S2: totality** (L-5): the driver never fails on a regular tower. -/
theorem drvs_param_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) :
    (drvs orc T).param f M g ≠ none := sorry

/-- **S3: every cited question was left undecided by the oracle** (rule 9c with the body
equations). -/
theorem drvs_param_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) {M : ℕ}
    (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : ∀ q ∈ qs, CitedBy orc q := sorry

/-- **S4: on log towers the driver asks nothing.** -/
theorem drvs_param_logTower (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (hT : T.IsLogTower)
    (f : Lvl n) {M : ℕ} (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T))
    (h : (drvs orc T).param f M g = some (a, qs)) : qs = [] := sorry

/-- **S5a: the exp front end's questions are the run's own** (draft `paramExp_questions`, L-2;
review M-2). Every question of `paramExpX0 … f g` is the p.221 question with `α = F.alphaSD` and
bound `F.n0`, or the p.229 question with `α = (expBD F nS).alphaDB` and bound `(expBD F nS).nD0`,
where `F = expND f g` and `nS` is `sdStage`'s bound, each left undecided by the oracle; or a lift
of a question one level down. Every `α` and bound is computed from `f`, `g` (rule 9c). -/
theorem paramExpX0_questions (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1))
    (a : ParamRdeAns (Frac (Lvl n)) M) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : paramExpX0 orc T' b0 below f g = some (a, qs)) :
    ∃ F : ExpND n M, expND T' b0 f g = some F ∧ ∀ q ∈ qs,
      (∃ α, F.alphaSD = some α ∧ orc T' (T'.D b0) α = .undecided ∧
          q = askAt T' b0 α .pSpecialDenom F.n0) ∨
      (∃ nS qs₁ α, sdStage orc T' b0 F = some (nS, qs₁) ∧
          (expBD T' b0 F nS).alphaDB = some α ∧ orc T' (T'.D b0) α = .undecided ∧
          q = askAt T' b0 α .pDegreeBound (expBD T' b0 F nS).nD0) ∨
      (∃ q₀ : PLDQ T', q = q₀.lift (.exp b0)) := sorry

/-- **S5b: weak normalization passes the questions through** (review M-2): they are the inner
driver's questions on `(f, g)` (`q = 1`) or on the normalized `(f − Dq/q, q·g)`, with the
computed `q`. -/
theorem viaWeak_questions {K : Type} [Field K] [DecidableEq K] [Differential K] {Q : Type}
    (tp q : Poly K)
    (solve : Frac K → {m : ℕ} → (Fin m → Frac K) → Option (ParamRdeAns (Frac K) m × List Q))
    (f : Frac K) {m : ℕ} (g : Fin m → Frac K) (a : ParamRdeAns (Frac K) m) (qs : List Q)
    (h : viaWeak tp q solve f g = some (a, qs)) :
    letI : Differential (Frac K) := ⟨Frac.derivation tp⟩
    ∃ a₀, (q = 1 ∧ solve f g = some (a₀, qs)) ∨
      (q ≠ 1 ∧ solve (f - (Run.ofP q)′ / Run.ofP q) (fun i => Run.ofP q * g i) = some (a₀, qs)) :=
  sorry

/-- **S5c: `paramExpX` is `paramExpX0` after `viaWeak`, with `q = weakNormWit`'s** (by definition). -/
theorem paramExpX_eq (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (below : BelowP T') (f : Lvl (n + 1)) {M : ℕ} (g : Fin M → Lvl (n + 1)) :
    paramExpX orc T' b0 below f g =
      (letI : Differential (Lvl n) := ⟨T'.D⟩
      viaWeak (CompPoly.CPolynomial.C (T'.D b0) * CompPoly.CPolynomial.X)
        (weakNormWit (T'.D b0) (ofL f)).1
        (fun f' _ g' => paramExpX0 orc T' b0 below (toL f') (fun i => toL (g' i)))
        (ofL f) (fun i => ofL (g i))) := rfl

/-! ## Stage statements (checklist item 4: every stage reached on the new class has a lemma) -/

/-- **The contract of a level's parametric driver** (S1's conclusion as a hypothesis for the level
above). -/
def BelowSpec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (P : BelowP T) : Prop :=
  letI : Differential (MO C n) := ⟨MD C T⟩
  ∀ (f : Lvl n) (M : ℕ) (g : Fin M → Lvl n) (a : ParamRdeAns (Lvl n) M) (qs : List (PLDQ T)),
    P f M g = some (a, qs) →
      (ParamRdeAns.map (emb C n) a).Check (emb C n f) (fun i => emb C n (g i)) ∧
        ((∀ q ∈ qs, ¬ q.Holds) →
          (ParamRdeAns.map (emb C n) a).Spans (emb C n f) (fun i => emb C n (g i)))

/-- **The base level** (`baseParamW`, p.219, p.228, Thm 6.1.1): the base case of S1. -/
theorem belowBase_spec (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    BelowSpec Tower.base C belowBase := sorry

/-- **An exp level** (`paramExpX`: weak normalization, p.219, p.221, p.229, the core with
NoCancel1 or the rounds (7.23)), given the level below's contract and a correct oracle. -/
theorem paramExpX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (below : BelowP T') (hb : BelowSpec T' C below) :
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g => paramExpX orc T' b0 below f g) := sorry

/-- **LimitedIntegrateReduce at an exp level** (`paramExpLI`, p.248, Cor. 7.2.1): the `f = 0`
driver without questions at that level. -/
theorem paramExpLI_spec {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (below : BelowP T') (hb : BelowSpec T' C below) :
    letI : Differential (Lvl n) := ⟨T'.D⟩
    BelowSpec (T'.snoc (.exp b0)) C (fun f _ g =>
      if f = 0 then (paramExpLI (T'.D b0) below (fun i => ofL (g i))).map fun r =>
        (r.1, r.2.map (PLDQ.lift (.exp b0))) else none) := sorry

/-- **A log level** (`paramPrimX`: weak normalization, p.219, p.227 with LimitedIntegrate and P9b
one level down, the core with NoCancel1 or the rounds (7.22)). -/
theorem paramPrimX_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (D' : Drv T') (hb : BelowSpec T' C D'.param)
    (hli : ∀ f w, letI : Differential (Lvl n) := ⟨T'.D⟩; letI : Differential (MO C n) := ⟨MD C T'⟩
      match D'.li f w with
      | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
      | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
          ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
      | _ => True) :
    BelowSpec (T'.snoc (.log u hu)) C (fun f _ g =>
      letI : Differential (Lvl n) := ⟨T'.D⟩
      (paramPrimX (T'.D u / u) D'.li (logDeriv3 orc T') D'.param (ofL f) (fun i => ofL (g i))).map
        fun r => (r.1, r.2.map (PLDQ.lift (.log u hu)))) := sorry

/-- **LimitedIntegrate from a parametric answer** (Cor. 7.2.1, `liFromParam`). -/
theorem liFromParam_spec {n : ℕ} (T : Tower n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match liFromParam (P 0 2 ![f, -w]) with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := sorry

/-- **The RDE from the parametric driver** (`rdeFromParam`, H-3): P11a's `RdeSpec` on every
regular tower. -/
theorem rdeFromParam_spec {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (P : BelowP T) (hP : BelowSpec T C P) (f g : Lvl n) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    match rdeFromParam P f g with
    | .sol y => T.D y + f * y = g
    | .no => ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ y : MO C n, y′ + emb C n f * y = emb C n g)
    | .err => True := sorry

/-- **A log step over a non-log level** (`stepLogW`; Thm 5.8.1 with the 3-valued IPP). -/
theorem stepLogW_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (u : Lvl n) (hu : u ≠ 0) (hreg : IsRegularTower (T'.snoc (.log u hu))) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.log u hu))⟩
    match stepLogW T' u hu (drvs orc T').li (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := sorry

/-- **An exp step over a non-P11a level** (`stepExpR` with `rdeFromParam`; Thm 5.9.1). -/
theorem stepExpR_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T' : Tower n)
    (b0 : Lvl n) (hreg : IsRegularTower (T'.snoc (.exp b0))) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (f : Lvl (n + 1)) :
    letI : Differential (MO C (n + 1)) := ⟨MD C (T'.snoc (.exp b0))⟩
    match stepExpR T' b0 (rdeFromParam (drvs orc T').param) (runUW orc T') f with
    | .no => ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f)
    | .undecided qs => qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
        ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (emb C (n + 1) f))
    | _ => True := sorry

/-! ## LimitedIntegrate and P9b (draft `limInt3With_exp_noQuestion`, `logDeriv3With_spec`) -/

/-- **S6: LimitedIntegrate.** A solution is checked. A "no" whose questions all fail is a true
"no" in the model. -/
theorem drvs_li_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (f w : Lvl n) :
    letI : Differential (Lvl n) := ⟨T.D⟩
    letI : Differential (MO C n) := ⟨MD C T⟩
    match (drvs orc T).li f w with
    | some (.sol b c, _) => c′ = 0 ∧ f = b′ + c * w
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) →
        ¬ ∃ b c : MO C n, c′ = 0 ∧ emb C n f = b′ + c * emb C n w
    | _ => True := sorry

/-- **S7: LimitedIntegrate at an exp level asks no question there** (M-2). -/
theorem drvs_li_exp_noQuestion (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (f w : Lvl (n + 1)) (r : LIAnswer (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : (drvs orc (T'.snoc (.exp b0))).li f w = some (r, qs)) : ∀ q ∈ qs, q.j < n := sorry

/-- **S8: P9b, 3-valued** (decision 5, H-3). A `yes` is a solution. A `no` whose questions all fail
is a true `no` in `Lvl`. -/
theorem logDeriv3_spec (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (α : Lvl n) :
    match logDeriv3 orc T α with
    | some (.yes z, _) => z ≠ 0 ∧ α = T.D z / z
    | some (.no, qs) => (∀ q ∈ qs, ¬ q.Holds) → ¬ ∃ z : Lvl n, z ≠ 0 ∧ α = T.D z / z
    | none => True := sorry

/-- **S6b: LimitedIntegrate never fails on a regular tower** (review M-1): it returns an answer,
and never `.fail`. At an exp level this is `paramExpLI`'s totality. -/
theorem drvs_li_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f w : Lvl n) :
    ∃ r qs, (drvs orc T).li f w = some (r, qs) ∧ r ≠ .fail := sorry

/-- **S8b: P9b never fails on a regular tower** (review M-1). -/
theorem logDeriv3_ne_none (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (α : Lvl n) : logDeriv3 orc T α ≠ none := sorry

/-- **S8c: P9b's question at an exp level is the run's own** (review M-2): `α₀ = ldAlpha0 α`,
computed from `α`, left undecided by the oracle, at site `.logDeriv` with bound `0`. -/
theorem logDeriv3_exp_questions (orc : ElemOracleFam) {n : ℕ} (T' : Tower n) (b0 : Lvl n)
    (α : Lvl (n + 1)) (r : LogDerivAns (Lvl (n + 1))) (qs : List (PLDQ (T'.snoc (.exp b0))))
    (h : logDeriv3 orc (T'.snoc (.exp b0)) α = some (r, qs)) :
    ∀ q ∈ qs, ∃ α₀, ldAlpha0 T' b0 α = some α₀ ∧ orc T' (T'.D b0) α₀ = .undecided ∧
      q = askAt T' b0 α₀ .logDeriv 0 := sorry

/-! ## Proof obligations named by the review (L-1, L-2) -/

/-- **The selecting solve stays in the constants** (review L-1): a solution of a system whose
matrix and right side are constants is constant. Used for the `.sol` arms of S6,
`liFromParam_spec`, `rdeFromParam_spec` and `runUW_int_check`. -/
theorem solveSel_const {K : Type} [Field K] [DecidableEq K] [Differential K] (ι : ℚ →+* K)
    (toQ : K → Option ℚ) (m k : ℕ) (A : Array (Array K)) (u : Array K)
    (hA : ∀ row ∈ A, ∀ c ∈ row, c′ = 0) (hu : ∀ c ∈ u, c′ = 0) (x : Array K)
    (h : Risch.Linear.solveSel ι toQ m k A u = .inl x) : ∀ c ∈ x, c′ = 0 := sorry

/-- **The element-form question descends from the model** (review L-2): on a regular tower,
`α = m·η + Dz/z` has a solution in `MO C n` iff it has one in `Lvl n` (as `rde_baseChange`). With
`η = 0` it is the log-derivative question of `logDeriv3_spec`. -/
theorem isExpLogDerivElt_emb_iff {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (C : Type u)
    [Field C] [IsAlgClosed C] [CharZero C] (η α : Lvl n) :
    (letI : Differential (MO C n) := ⟨MD C T⟩; IsExpLogDerivElt (emb C n η) (emb C n α)) ↔
      (letI : Differential (Lvl n) := ⟨T.D⟩; IsExpLogDerivElt η α) := sorry

/-! ## The run (draft `runUWith'_*`) -/

theorem runUW_of_logBelowExp (orc : ElemOracleFam) {n : ℕ} (T : Tower n)
    (hT : T.IsLogBelowExp) (f : Lvl n) : runUW orc T f = runUWith orc T f := sorry

/-- **S9: totality.** -/
theorem runUW_total (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) :
    runUW orc T f ≠ .internalError ∧ runUW orc T f ≠ .notYetImplemented := sorry

theorem runUW_no (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ} (T : Tower n)
    (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    (h : runUW orc T f = .no) :
    letI : Differential (MO C n) := ⟨MD C T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f) := sorry

theorem runUW_undecided (orc : ElemOracleFam) (hc : OracleCorrectAll orc) {n : ℕ}
    (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs) :
    qs ≠ [] ∧ ((∀ q ∈ qs, ¬ q.Holds) →
      letI : Differential (MO C n) := ⟨MD C T⟩
      ¬ HasElementaryIntegralAnyConstants (MO C n) (emb C n f)) := sorry

theorem runUW_int_check (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f v : Lvl n)
    (logs : List (ℚ × Lvl n)) (roots : List (RootSumX n))
    (h : runUW orc T f = .int v logs roots) :
    checkTowerIntegral T f (certOf v logs roots) = true := sorry

theorem runUW_decided (orc : ElemOracleFam) (hd : OracleDecisive orc) {n : ℕ} (T : Tower n)
    (f : Lvl n) (qs : List (PLDQ T)) : runUW orc T f ≠ .undecided qs := sorry

theorem runUW_cited (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n)
    (qs : List (PLDQ T)) (h : runUW orc T f = .undecided qs) : ∀ q ∈ qs, CitedBy orc q := sorry

/-! ## Headlines (decision 4: `hT` dropped; the totality headline is new) -/

theorem risch'_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (ρ : Realization T C L) : (risch' T f).Holds ρ := sorry

/-- **The totality headline** (decision 4). -/
theorem risch'_ne_internal {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    risch' T f ≠ .unknown .notYetImplemented ∧ risch' T f ≠ .unknown .internalError := sorry

theorem risch'_unknown_sound {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ [])
    (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) (hno : ∀ q ∈ qs, ¬ q.Holds)
    (ρ : Realization T C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := sorry

theorem risch'_unknown_iff {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n)
    (qs : List (PLDQ T)) (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne))
    (ρ : Realization T C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ f) ↔
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots := sorry

theorem risch'_cited_undecided {n : ℕ} (T : Tower n) (f : Lvl n) (qs : List (PLDQ T))
    (hne : qs ≠ []) (h : risch' T f = .unknown (.parametricLogDeriv qs hne)) :
    ∀ q ∈ qs,
      expLogDerivX (T.prefix q.j (by have := q.hj; omega))
        ((T.prefix q.j (by have := q.hj; omega)).D q.b) q.α = .undecided := sorry

theorem trueOracle_agree' {n : ℕ} (T : Tower n) (hreg : IsRegularTower T) (f : Lvl n) :
    ((∃ v logs roots, runUW expFam T f = .int v logs roots) →
      ∃ v logs roots, runUW trueOracle T f = .int v logs roots) ∧
    (runUW expFam T f = .no → runUW trueOracle T f = .no) := sorry

end Risch.P11b.Statements
```
