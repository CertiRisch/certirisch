# ADR 0005: Phase 3 design: the transcendental Risch algorithm on exp/log towers

**Date:** 2026-10-30
**Status:** proposed, awaiting review. Nothing here is signed off, and no
code has been written for it.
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
| Scope claim | p.136 | **B** | Complete decision procedure "for … a purely transcendental elementary extension of (C(x), d/dx)", because for `t` elementary over `k`, integrability over `k(t)` equals integrability over `k`. Stated in one sentence, without proof (it is immediate from Def. 5.1.4). |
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
`[Algebra C L]` consists of:
- a ring hom `ρ` from `T`'s executable elements into `L`, with:
  - `ρ (D a) = (ρ a)′`;
  - `ρ` mapping `ℚ` into `C`;
  - `C` consisting of constants;
- generation: `IntermediateField.adjoin C {ρ x, ρ t₁, …} = ⊤`.

Headline statements quantify over all realizations, as Phase 2's statements
quantify over abstract `E` (ADR 0004 D3). Non-vacuity is a separate theorem:
every regular descriptor has a realization. It is built by iterating
`MonomialExt` over `RatFunc C` and transported by H1.

This avoids a dependent recursive type with recursively defined
`Differential` instances. Those instances are global and would need
sign-off one by one.

### D3. The executable representation

Level `n` is a computable field `Elem T n`:
- `Elem 0` is reduced fractions over `Risch.Poly ℚ`;
- `Elem (n+1)` is reduced fractions over `Risch.Poly (Elem n)`;
- "reduced" means a monic denominator, coprime to the numerator.

Each level carries:
- computable `Field`, `BEq` and `LawfulBEq` instances. The field axioms come
  from `Function.Injective.field` along the injective map to the
  noncomputable model;
- a computable derivation;
- a ring equivalence to `RatFunc (model of level n)` that commutes with the
  derivation.

Uniqueness of reduced forms makes `=` semantic at every level. This avoids
`RatFn`'s representational equality (CLAUDE.md), so no `Equiv` is needed
above level 0.

**The main engineering risk.** Two things are unmeasured:
- the cost of nested gcd normalization in `#eval`;
- the cost of kernel checks on nested data.

Task P1 is a go/no-go spike.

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

**Fallback (milestone only):** the algorithm takes `IsRegularTower` as a
hypothesis, and `checkTower` comes later. Per ADR 0004 Risk 1, that would
not meet the Phase 3 exit.

### D5. Algebraic residues: root-sum results with carried evidence

Phase 1 returned `needsAlgebraicExtension` for algebraic residues. A tower
integrator cannot stop there: `∫ 1/(x² − 2)` is elementary (over `C`), and
totality would fail on the simplest inputs. Proposal:
- **Output.** The positive result may contain *root sums* `(R, S)` with
  `R ∈ ℚ[z]` and `S ∈ Elem[z][t]`. They mean `Σ_{α ∈ C, R(α) = 0} α·log S(α, t)`.
- **Production.** Producer code may compute them however it likes
  (Lazard–Rioboo–Trager in `#eval`).
- **Evidence.** Each root sum carries polynomial identities modulo `R` that
  show `S(α, ·) = gcd(a − α·Dd, d)` for *every* root `α`:
  - divisibility quotients;
  - a Bézout identity `A·(a − z·Dd) + B·d ≡ S (mod R)`.
- **Proof.** Soundness is proved once, from the Rothstein–Trager theorem in
  `k(t)`. That theorem is Thm 5.6.1 together with the Thm 2.4.1 argument;
  it is Phase 2's optional task 12, now required.

The kernel only multiplies and compares (ADR 0003 §6). No subresultant
theory is needed (G5).

### D6. Results and certificates

```lean
inductive RischResult (T : Tower) (f : T.Elem) where
  | integral (c : TowerIntegralCert T f)        -- checked; Liouville form
  | notElementary (c : NonElemCert T f)          -- checked transcript
  | unknown (r : UnknownReason)
  | invalidTower (w : TowerRelation T)           -- D4

inductive UnknownReason where
  | parametricLogDeriv     -- G1: the §7.3 heuristic returned "failed"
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
  returns `unknown .parametricLogDeriv` exactly when the §7.3 heuristic
  fails. We claim no totality. Closing G1 is research item R1.

This **changes the PLAN.md Phase 3 exit**: "the full exp/log tower class"
becomes class A for totality and class B for soundness. That needs the
lead's decision (Q1 below).

## Definitions needing sign-off

None of these is in `Risch/DifferentialAlgebra/`. But S10–S13 fix what the
headline theorems mean, and S14–S16 are certificate language
(`Risch/Certificate/`). So all need sign-off. **No new `Differential`
instance is proposed** (D2): executable levels have a computable derivation
*function*, and models use the existing `MonomialExt` instances.

| # | Definition | Sanity tests (negative controls in bold) |
|---|---|---|
| S10 | `Tower`: descriptor (list of `log u` / `exp b` steps, each argument an `Elem` of the previous level) | `log x`; `exp(x²)`; `log log x`; **`log 0` rejected by construction** |
| S11 | `Elem T n` (D3), its computable `Field`, `D`, and `toModel` | `x′ = 1`; `(log x)′ = 1/x`; `(exp(x²))′ = 2x·exp(x²)`; `D` is not zero on any level; **`1/2 ≠ 2/4` cannot occur (reduced)**; `toModel` commutes with `D` on random tests |
| S12 | `Realization T C L` (D2) | exists for regular towers (model); two realizations of `log x` are isomorphic; **no realization of `log x` sends `t` to a constant** |
| S13 | `checkTower`, `IsRegularTower T` | `log x`, `log(x+1)` pass; **`log(x²)` beside `log x` fails with `t₂ − 2t₁` constant**; **`exp(log x)` fails, algebraic over the tower**; **`log(exp x)` fails** |
| S14 | `TowerIntegralCert`, `checkTowerIntegral` | `∫ 1/(x log x)`; `∫ exp(x)·(1 + x)`; **wrong `v` rejected**; **`c = 0` hack rejected** |
| S15 | Root sums and their evidence (D5) | `∫ 1/(x² − 2)` with `R = 8z² − 1`; **evidence for the wrong `S` rejected**; **an `R` with a root that is not a residue rejected** |
| S16 | `NonElemCert`, `checkNonElem` | `exp(x²)` (Gaussian, agrees with H6c); `1/log x`; `exp(x)/x`; **the certificate tree for an integrable `f` cannot check** (mutation tests) |
| S17 | `RischResult`, `UnknownReason`, `TowerRelation` | `unknown` is never returned on class-A corpus inputs; **`internalError` unreachable** (proved) |

## Headline statements (sign-off)

**These are sketches.** They have not been elaborated against Lean.
Elaborating them with `sorry` proofs in a scratch file is the first step of
P0, before sign-off, as was done for ADR 0004. Names are proposals.

```lean
/-- Soundness. `C` algebraically closed, char 0; `ρ` any realization. -/
theorem risch_sound (T : Tower) (f : T.top) {C L : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L] (ρ : Realization T C L) :
    match risch T f with
    | .integral _       => HasElementaryIntegral L (ρ f)
    | .notElementary _  => ¬ HasElementaryIntegralAnyConstants L (ρ f)
    | .invalidTower _   => ¬ IsRegularTower T
    | .unknown _        => True

/-- Totality on log towers (class A). -/
theorem risch_ne_unknown_of_logTower (T : Tower) (hT : T.IsLogTower) (f : T.top) :
    ∀ r, risch T f ≠ .unknown r

/-- `internalError` never occurs (as Phase 1's `integrateRational_ne_internalError`). -/
theorem risch_ne_internalError (T : Tower) (f : T.top) : risch T f ≠ .unknown .internalError

/-- Non-vacuity: every regular tower has a realization over every such `C`. -/
theorem exists_realization (T : Tower) (hT : IsRegularTower T) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] : ∃ (L : Type u) (_ : Field L) (_ : Differential L)
    (_ : Algebra C L), Nonempty (Realization T C L)

/-- Checker soundness (once for all inputs). -/
theorem checkTowerIntegral_sound … ; theorem checkNonElem_sound …
```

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

**Milestone `v0.4` (log towers).** P0–P10 and P12–P14 restricted to
class A (P11, exp-case RDE, is not needed):
- `risch_sound` for log towers;
- `risch_ne_unknown_of_logTower`;
- `exists_realization`;
- the class-A corpus passes;
- positive and negative per-example theorems: `∫ 1/(x log x)`, `∫ log x`,
  `¬ ∫ 1/log x` (with `log x` the only step; via `li`);
- no `sorry`; three axioms only.

**Phase 3 exit (proposed).**
- `v0.4`;
- the exponential pipeline P11, sound, with `unknown .parametricLogDeriv`
  only from the §7.3 heuristic;
- per-example theorems through the algorithm: the Gaussian (agreeing with
  H6c), `exp(x)/x`, and `exp(x)(1 + x)` positive. `sin x / x` depends
  on Q4, since it needs `i` in the base;
- the full corpus has no `internalError`, and every `unknown` is logged.

R1 (closing G1) is not an exit requirement.

## Ordered tasks

"Weeks" means focused person-weeks, as in ADRs 0003 and 0004. Each task
ends with:
- `lake build` green;
- the axiom audit and import check passing;
- `Test/` sanity tests with negative controls;
- lemma-map rows.

| # | Task | Depends on | Exit criterion | Size | Weeks |
|---|---|---|---|---|---|
| P0 | Elaborate the statements with `sorry` in scratch; sign-off on S10–S17 and the headlines; Q1–Q5 answered | — | approved | — | — |
| P1 | **Spike:** `Elem` for two levels (`ℚ(x)(log x)`); computable field via `Function.Injective.field`; `#eval` timing of normalization; `decide +kernel` timing of a cross-multiplied derivative check | P0 | measured; go/no-go recorded in this ADR | ~600 | 2–3 |
| P2 | `Tower`, `Elem T n` for all `n`, derivation, `toModel` (S10, S11) | P1 | S11 tests | ~1,200 | 4–6 |
| P3 | `Realization`, `exists_realization` (iterated `MonomialExt`, H1 transport) (S12) | P2 | proved; S12 tests | ~700 | 3–4 |
| P4 | Hermite reduction in `k(t)` (Thm 5.3.1): spec, executable, agreement | P2 | proved; tests on `ℚ(x)(log x)` | ~900 | 3–5 |
| P5 | Rothstein–Trager in `k(t)`, Thm 2.4.1 (task 12), root-sum evidence (D5, S15); residue criterion Thm 5.6.1, Lemmas 5.6.1–5.6.2, Thm 5.7.1 | P4 | proved; S15 tests | ~1,800 | 6–9 |
| P6 | Linear algebra over `ℚ` with certificates (rank/inconsistency vectors); ConstantSystem (Lemma 7.1.2) | P2 | proved; tests | ~700 | 2–4 |
| P7 | Structure-theorem check: Thm 9.3.1 (via 9.2.1 / Kähler, or direct), Cor. 9.3.1, `checkTower` (D4, S13); converses of H2a/H2b (Thms 5.1.1–5.1.2) | P3, P6 | proved; S13 tests | ~2,000 | 8–14 |
| P8 | RDE, shared stages: weak normalization, normal denominator, SPDE, NoCancel1/2, base-case bound (Thms 6.1.1–6.1.2, 6.4.1, Lemma 6.5.1, Cor. 6.3.1) | P4, P6 | proved; tests over `ℚ(x)` | ~1,800 | 6–9 |
| P9 | Parametric RDE, limited integration (Thm/Cor. 7.2.1, LinearConstraints, ParSPDE), primitive cancellation, primitive bounds (Lemmas 6.3.2–6.3.3); CancelPrim (G3) | P8 | proved; tests | ~2,200 | 8–12 |
| P10 | IntegratePrimitive (Thms 5.8.1–5.8.2); top-level recursion with termination; `risch_sound` for log towers; totality on class A | P5, P7, P9 | `v0.4` headlines | ~1,200 | 4–6 |
| P11 | Exponential case: special denominator, bound, CancelExp, the §7.3 heuristic (sound "failed"), IntegrateHyperexponential (Thms 5.9.1–5.9.2) | P10 | sound, as in the exit | ~2,000 | 7–11 |
| P12 | Certificates: `TowerIntegralCert`, `NonElemCert`, checkers, soundness (S14, S16); per-example theorems | P10 (P11 for exp) | proved; mutation tests | ~1,500 | 5–7 |
| P13 | Corpus: exp/log smoke set (SymPy's `risch` tests, Bronstein's examples), with licences recorded | P10 | runs; results logged | ~400 | 1–2 |
| R1 | *Research, not an exit item:* close G1. Options: (a) prove Ex. 7.1's generalized Lemma 7.3.1 and the recursive completion (p.253); (b) prove Bronstein's p.255 claim and use Cor. 9.3.1 | P11 | either totality on class B, or a documented obstruction | ? | 6–20+ |

## Estimates

- **Focused person-weeks** (P1–P13): about 70–105 weeks and 17,000 lines,
  twice Phase 2's estimate. The largest items:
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

1. **Performance of nested exact arithmetic (D3).** `#eval` on a 3–4 level
   tower may be slow, and kernel checks slower. *Mitigation:* the P1 spike
   is a go/no-go. If it fails:
   - certificates over a sparse multivariate representation in
     `ℚ[x, t₁, …, tₙ]` with common denominators;
   - per-example `field_simp` proofs for the gallery only.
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
