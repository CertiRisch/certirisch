# ADR 0054: milestone 1, `CompleteOn` on G5's scope with rational residues, end to end in Lean

- **Status:** draft v1 for the lead's review brief (2026-11-22). Branch `adr54-m1`. Nothing is
  built and nothing is signed off. The Lean draft compiles (Appendix A). Apart from M1-S1, which is
  proved, its build statements are `sorry`.
- **Depends on:** ADR 0052 (signed off, `548dbef1`: `CompleteOn`, R1–R2, decision 5; F1 built on
  `f1-factor`, merging through the gate). Also ADR 0029 (divisors, `checkSupp`, `checkL`,
  `checkPrin`), ADR 0032 (GI: `checkHerm`, `checkLinG`, amendment B's `checkEis`), ADR 0031/G5
  (`inScope5`, `superF`, `goodRed5`, `rischG5_total_enum`) and ADR 0027 (`trager_core`).
- **Milestone:** the first of ADR 0052's milestones: G5's scope with rational residues. The
  integrand-side scope is the smallest one where the run meets every piece of the algebraic case
  (irreducibility, integral bases, places, Hermite reduction, log parts, the torsion decision).

## The lead's direction (2026-11-22), verbatim

> Signed off: Test/Adr52Statements.lean, scripts/test_adr52_statements.py, and their ci.yml and
> fullsuite.sh lines (f2965b17). Run gate_merge.sh f1-factor. Then, by the agreed order, draft
> milestone 1's ADR: CompleteOn on G5's scope with rational residues (a scope stated on the input
> alone, R1; a computable run, R2), end to end in Lean with no producer argument. For each piece the
> run needs on that scope (irreducibility of yⁿ = T via Capelli, integral bases, places, Hermite
> reduction, log parts, the torsion decision), say what exists in Lean, what replaces today's Python
> producer, its interface (decision 5) and its completeness statement. Read the sources each piece
> needs first. Calibrated estimate and stop triggers; full checklist; stop for my review brief.

## Summary

- **Scope `S₁` (M1-D1–M1-D3, rule R1).** An `AlgInput` is in scope when:
  - its curve is `yⁿ = T` with `gcd(n, deg T) = 1` and genus `1 … 4` (G5's `inScope5`), and `T` is
    squarefree over `ℚ` (`sqfreeQ`, a `normXgcd` test);
  - its denominator is nonzero;
  - every residue of `g dx`, at every place and in every realization, is rational
    (`RationalResidues`).

  This is a predicate on the input alone. It names no run, producer or oracle.
- **The run (M1-D20, rule R2)** is one computable `def integrateM1 : (inp : AlgInput) → AlgResult inp`,
  assembled from seven services (decision 5). Each service has a computable producer written in
  Lean, the checker that exists today, soundness (exists today) and completeness on the scope (new).
  None takes a producer argument. Every Python producer the run's checkers consume today
  (`prodP.py`, `maxcert.py`, `rr.py`, `prod5b.py`, `hyp_log_producer.py`) is replaced by a Lean
  `def` with a completeness theorem.
- **Headline (M1-S20):** `CompleteOn S1 integrateM1`.
- **Three decisions need the lead (§Decisions):**
  - **D2:** accept the power basis as the integral basis on this scope through a proved lemma,
    instead of the Round-2 certificate. Round-2's (c4) loop costs `n^n` products here,
    `9^9 ≈ 3.9·10⁸` for `n = 9`. This changes what `checkSupp` and `checkL` are given, which is a
    trust-base change.
  - **D3:** unramified places need factorization over `ℚ(α)`, which is F2. M1 either waits for F2
    or uses Trager's ideal representation of divisors.
  - **D5:** the torsion decision's soundness without a base point (TD-S, M1-S12) is research.
    Two routes are given, with a fallback scope.
- **Estimate:** 15,000–42,000 new Lean lines (median about 26,000) over seven stages M1a–M1g.
  Per-stage figures and stop triggers are in §Stages.

## What exists, what replaces the Python, interface, completeness: the per-piece table

File:line references are on `main` `3cdda071` (2026-11-21). Line counts are from `wc -l`.

| piece | exists in Lean (sound, checked) | today's producer (replaced) | interface (decision 5) | completeness statement (new) |
|---|---|---|---|---|
| **P1 irreducibility of `yⁿ − T`** | `checkEis`/`EisW` `GCInt/Defs:149,161`; `irreducible_of_checkEis` `GCInt/Eis:32` (absolute irreducibility, AB-S1); `isEisensteinAt_X_pow_sub` `G5/IntBasis:82`; Rabin `checkIrr` `GC/Defs:154` (incomplete, ADR 0025) | `prodP.py:815–827` (Eisenstein data); `prodP.py curve_irr :597`, `emit.py irr_cert` | `curveService : Service Curve EisW (superM1 ·) (abs. irreducible)` (M1-D6; produce `eisOf`, check `checkEis`) | **M1-S1 `checkEis_eisOf`: proved in the draft.** M1-S2 (over `ℚ(x)`), M1-S3 (validity decided) |
| **P2 integral bases** | `checkMaxAt`/`checkMax` `GC/Defs:225,272` (Round-2); `span_eq_integralClosure` `Maximal:962`; `inR_of_regular` `G5/IntBasis:186` (power basis integral at finite places, not linked to `checkMax`); `atInf` `GC/Defs:289`; `powB` `GC/Div/Defs:121` | `maxcert.py integral_basis` (stops at `k > 8`); `prod.py local_basis` | finite places: none needed (D2: `powB` by M1-S4); infinity: produce `biOf`/`mciOf`, check `checkMaxAt` | M1-S4 `powB_span`; M1-S4b `checkMaxAt_biOf` |
| **P3 places** | `checkPlace`, `FibreW`, `checkFibre` `GC/Places/Defs:107,134,143`; `WSupp`, `checkSupp` `GC/Div/Defs:85,135`; soundness `Places/Fibre:136,235,255`; existence **noncomputable, unramified only**: `exists_placeW` `WFinal:28`, `exists_fibreW` `WFibre2:95` | `prodP.py places_over :276` (ramified too), `fibreW_lean :647`, `series_root :264` | produce `fibreOf F C π` (finite; `F : FactorDeliverable`, F2) and `fibreInfOf C`; check `checkFibre` | M1-S5 `checkFibre_fibreOf`; M1-S6 `checkFibre_fibreInfOf` |
| **P4 Hermite reduction and the rational part** | `checkDeriv`, `HermW`, `checkHerm` `GCInt/Defs:61,86,101`; `checkL` `GC/Div/Defs:231`; `checkLinG` `GCInt/Defs:279`; `rischGC_sound` `GIS7:123`; `lin_sol_deriv` `:33`; `checkLinG_incons_sound` `Lin:140`; `Risch/Linear` `solve`/`solve_spec` `Solve:55,76`. **No existence for `HermW`, `LCert`, `LinW`**; no diagonal Hermite in Lean | `prodP.py hermite :449` (adjugate mod `V`), `wmatrix :436`; `PHelpers.lean solveLin5 :54`, `mkRW :92`; `rr.py` (L(D)) | produce `derivOf`, `hermOf`, `lcOf`, `linOf`; check `checkDeriv`, `checkHerm`, `checkL`, `checkLinG` | M1-S7 `checkHerm_hermOf`; M1-S14 `checkL_lcOf`; M1-S15 `checkLinG_linOf`; M1-S8 `elementary_iff_of_residueFree` (semantic) |
| **P5 log parts (rational residues)** | residues read from supplied series: `resFinAt`, `resInfAt`, `readRes`, `isRat` `GCInt5/Defs:51,74,120,132`; `LogTerm`, `checkInv` `:155,173`; `checkPrin` `GC/Div/Defs:311`, `checkPrin_complete` `G5/PrinComplete:556` (classical, from `PrincipalRel`); `exists_rep` `RepExt:669`; `Risch.Poly.resultant` `Rational/Resultant:36`. Trager's step **only for `y² = P`**: `trager_core` `Jac/Trager:314`, `trager_step_odd :465`. **No curve resultant `R(Z)`** | `prod5b.py` (Rubi log terms), `hyp_log_producer.py` (`m ≤ 12`, Pell), `rr.py` | produce `resPoly` (then F1's `factorQ`), `prinOf`; check `resRational`, `checkPrin` | M1-S13 `resRational_iff` (the scope is decided); M1-S9 `trager_super` (Trager's step on G5's curves); M1-S11 `prinOf_spec` |
| **P6 the torsion decision** | `checkK5`, `checkTor5`, `rischG5` `G5/Defs:237,256,297`; `checkTor5_complete` `PrinComplete:724`; `rischG5_total_enum` `WFinal:81` (**classical decoder; needs a rational non-Weierstrass base point**); `exists_good_prime5` `GoodPrime:125`; `redDiv_torsion` `RiemTorsRed:151` (pigeonhole); `nontorsion_red` `CompMath:30`; `riemann_core` `G5/RiemCore:60`. **No `Pic⁰(𝔽_p)` arithmetic and no `L(D)` over `𝔽_p`** | `prod5b.py` / `jac_producer.py` (orders, `K`, `Prod5`) | produce `ordRed p C s m fuel` (search), then `prinOf` over `ℚ` for `N·D`; check `checkPrin`/(refutation by TD-S) | M1-S10 `ordRed_complete`; M1-S12 `torsion_iff_red` (TD-S, **research**) |
| **run** | `CompleteOn`, `AlgResult`, `Holds` `Risch/AlgC/Spec.lean` (ADR 0052); F1 `factorQ`, `zcertOf` (`Risch/Fac/`) | the producer arguments of `rischGC`, `rischGC5`, `rischG5` | `integrateM1 : (inp : AlgInput) → AlgResult inp`, computable, no producer argument | M1-S20 `completeOn_M1` |

Notes on the table:

- **"Capelli" (the lead's wording) on this scope is Eisenstein.** Capelli's theorem (Trager p. 38,
  via Lang p. 221) is the general criterion for `yⁿ − T`. On `S₁`, `T` is squarefree of degree at
  least 2, so `yⁿ − T` is Eisenstein at any prime factor of `T`, and also at `π = T` itself, which
  needs no factorization. Stichtenoth Cor. 3.7.4 (p. 123) gives the same conclusion from a place
  with `gcd(v(T), n) = 1`. Full Capelli (with the even-`n` `−4b⁴` case that Mathlib leaves open,
  `KummerPolynomial:99,124`) is not needed until the scope drops squarefreeness. M1-S1 (the
  Eisenstein witness at `π = T` passes on the whole scope) is **proved** in the draft.
- **P2:** Trager's Proposition (p. 30) gives the radical integral basis `yⁱ/dᵢ` with
  `dᵢ = Π pⱼ^⌊i·eⱼ/n⌋`. With `T` squarefree, `dᵢ = 1`, so the power basis is integral at every
  finite place. G5's `inR_of_regular` already proves this, but nothing connects it to `checkMax`.
- **P3:** over `π ∣ T` the fibre is a single totally ramified place (Stichtenoth Prop. 3.7.3 (b),
  p. 122). At infinity there is one rational totally ramified place, since `gcd(n, deg T) = 1`
  (same proposition, at `x = 1/z`). Both are closed forms. Over `π` coprime to `T`, the places are
  the irreducible factors of `Yⁿ − T(α)` over `ℚ(α) = ℚ[x]/(π)`, which needs F2 (D3).
- **P4:** Trager App. A (pp. 73–77). The operators `Tᵢ` split `g = Σ gᵢ yⁱ`, and `g` is integrable
  iff each summand is (p. 74). Each summand `Cᵢ yⁱ/(V^k)` is reduced as follows:
  - Case 1, `V` coprime to `T`: solve `(1 − k)V′fB ≡ C mod V` for `k > 1`, always solvable (p. 76).
  - Case 2, `V = Pⱼ` a factor of `T`: `B(1 − k − eⱼ/n)W′h ≡ C mod W`, always solvable (p. 76).
  - Case 3, at infinity: the coefficient `j + 1 + Σ deg Pᵢ(1 − eᵢ/n) ≠ 0`, which reduces `deg C`
    (p. 77).

  Diagonal reduction keeps ADR 0032's `checkHerm` contract (`g = h′ + r`, `r.d` squarefree), so
  the checker does not change.
- **P5:** Trager pp. 51–58. On a simple radical extension there are no residues at branch places
  (pp. 62–63). The residues are the roots of `R(Z) = res_x(res_y(Z·D′ − G, yⁿ − T), D)`
  (pp. 56–58). With rational residues, the residue divisor is a `ℚ`-rational combination of places.
  Trager's step says an elementary integral exists iff a multiple of the residue divisor is
  principal for each `ℚ`-basis element of the residues. With `ℚ`-rational residues there is one
  basis element (pp. 51–55). Today it is proved only for `y² = P` (`trager_core`).
- **P6:** Trager p. 67. Under good reduction, prime-to-`p` torsion injects. Coleman's Lemma 3.2
  (p. 131) says the kernel of reduction on `J(ℚ_p)` is torsion-free for `p ≠ 2`, so all torsion
  injects. The decision runs in two steps:
  1. Compute `N = ord(D̄)` in `Pic⁰` of the reduced curve. This is finite, found by search, and
     bounded by `#J(𝔽_p) ≤ (√p + 1)^{2g}`.
  2. Test `N·D` for principality over `ℚ`. If it is principal, `D` is torsion of order `N` and the
     log part is `(1/N)·log u`. If not, `D` is not torsion (TD-S), so the answer is
     `notElementary`.

  G5 has step 2's "not torsion" conclusion only through a rational non-Weierstrass base point
  (`nontorsion_red`).

## The run (pipeline; every sub-problem computed from `inp`)

1. `inp.C.Valid` and `den ≠ 0`, decided (`valid_of_superM1`, M1-S3). Otherwise refuse
   `.invalidCurve` or `.zeroDenominator`.
2. `superM1 inp.C`. If it is false, refuse `.outOfScope`. That is true: `¬ S₁ inp`.
3. Hermite (`derivOf`, `hermOf`): `g = h′ + r`, with `r.d` squarefree.
4. `resPoly` of `r`, factored with F1. If some factor is nonlinear, refuse `.outOfScope`, which is
   true by M1-S13.
5. **No nonzero residues:** compute `D∞` (`dInf`, existing), `L(D∞)` (`lcOf`) and the linear
   system (`linOf`). A solution gives `integral` (`v = h + Σ cⱼ wⱼ`). An inconsistency vector gives
   `notElementary` (M1-S8 with `checkLinG_incons_sound`).
6. **Nonzero rational residues `cᵢ`:**
   1. Let `m` be the common denominator, and let the residue divisor be `D = Σ m·cᵢ·Pᵢ`. Its places
      come from P3 over the factors of `r.d` (F1).
   2. Take an odd good prime `p`: the least `p` with `goodRed5`. Its existence is G5's
      `exists_good_prime5`, so the search terminates.
   3. Compute `N = ordRed p …` (M1-S10).
   4. Run `prinOf` on `N·D`:
      - `some pc`: subtract the log part `(1/(mN))·log u` and go back to step 5 for the rest
        (Trager p. 58).
      - `none`: answer `notElementary`, by M1-S9 (an elementary integral makes some multiple of
        `D` principal) and M1-S12 (then `N·D` is already principal).
7. Every answer goes through the existing sound checks (`rischGC_sound`, `checkPrin`'s soundness
   `prin_sound` `G4a:187`). `Holds` follows from them.

The run's answers are `integral` and `notElementary`. On `S₁` it never refuses. Outside `S₁` it
refuses with a true reason. Runtime is unbounded (ADR 0052 decision 3). The statement check
`#guard`s it on small in-scope inputs (R2).

## Decisions proposed

- **D1. The scope `S₁` as stated (M1-D1–M1-D3).** `RationalResidues` is semantic. The run decides
  it (M1-S13), as `.outOfScope`'s meaning `¬ S₁` (ADR 0052 A-D3) requires. Squarefree `T` is added
  to `inScope5`, because without it the power basis is not maximal, and Eisenstein at `π = T` and
  ramification of every factor both fail. Widening the scope to non-squarefree `T` (Trager's `dᵢ`,
  Capelli) is a later milestone.
- **D2. The power basis is accepted on this scope through `powB_span` (M1-S4).** Today `checkSupp`,
  `checkL` and `checkPrin` take `(B, mc)` and check `checkMax`. For `n = 9`, (c4)'s loop over
  `List.range (n^k)` needs `k = n`, which is `3.9·10⁸` products, and `maxcert.py` stops at `k > 8`.
  Proposed: these checkers accept `B = powB C.n` with `mc = default` when `superM1 C` holds,
  justified by M1-S4. This is a change to signed-off checkers (ADR 0029 D-definitions, ADR 0032),
  so it needs **sign-off**. At infinity, `n·deg T` is small and coprime, and the local basis is a
  closed form. If its Round-2 certificate is also too expensive, a second lemma of the same kind
  (Eisenstein at `z` after `x = 1/z`) replaces it, and that comes back to the lead.
- **D3. Places over `π` coprime to `T`.**
  - (a) **Recommended:** wait for F2's `FactorDeliverable` over `ℚ(α)`. `fibreOf` takes it as
    data, which is ADR 0052's interface B-D3. The draft's M1-S5 is stated this way. M1a, M1b, M1d
    and M1f do not need it.
  - (b) Use Trager's ideal representation `(h(x), B(x, y))` of divisors (pp. 59–62) and the
    principal-divisor test on ideals (pp. 64–65). This avoids factoring over `ℚ(α)`, but it is a
    new checker family (sign-off) parallel to ADR 0029's place-based one.
- **D4. Seven services, one per piece**, each a `Service` (M1-D4: `produce`, `check`, `sound`,
  `complete`), with ADR 0052's R2 extended to them. Each instance is a computable `def`,
  `#guard`ed in the statement check. `curveService` is the template (M1-D6, fields filled from
  AB-S1 and M1-S1).
- **D5. The torsion decision's soundness (TD-S, M1-S12) is research.** It says: at an odd good
  prime with `N·D̄` principal, `N·D` principal ⟺ `D` torsion. G5 proves the non-principal
  direction only with a rational non-Weierstrass base point (`rischG5_total_enum`, amendment E),
  which a genus ≥ 2 curve need not have. Routes:
  - (a) Generalize G5's argument with a base point over `ℚ̄_p` (or a finite extension), then
    descend.
  - (b) Use Coleman Lemma 3.2 (p. 131): reduction is injective on all torsion for `p ≠ 2`. So if
    `D` is torsion of order `k`, then `k·D̄ = 0`. Since `N = ord(D̄)` divides `k`, and reduction is
    injective on the torsion subgroup, `N·D` is torsion whose reduction is `0`, so `N·D = 0`.
    This needs the Jacobian over `ℚ_p` and the formal group, or Coleman's elementary argument
    restated for divisors on the curve. ADR 0027 already cites the lemma.

  **Fallback:** if TD-S is not proved within its timebox, `S₁` adds "a rational non-Weierstrass
  point exists". That is not decidable on the input in general, so it would be stated as a
  supplied point on the input (an `AlgInput` field), which keeps R1. G5's existing argument then
  applies.

## Definitions for sign-off (Lean text in Appendix A)

| id | name | what |
|---|---|---|
| M1-D1 | `sqfreeQ`, `superM1` | G5's curves with `T` squarefree (`normXgcd` gcd `= 1`) |
| M1-D2 | `RationalResidues` | every residue of `g dx` at every `DPlace`, in every realization, is in `ℚ` |
| M1-D3 | `S1` | `superM1 ∧ den ≠ 0 ∧ RationalResidues` |
| M1-D4 | `Service` | decision 5's interface: `produce`, `check`, `sound`, `complete` on a scope |
| M1-D5 | `eisOf` | the Eisenstein witness at `π = T` (`a₀ = −T = T·(−1)`, `aᵢ = 0`, Bézout of `T, T′`) |
| M1-D6 | `curveService` | P1 as a `Service` (instance) |
| M1-D7 | `biOf`, `mciOf` | basis at infinity and its Round-2 certificate (stub) |
| M1-D8, D9 | `fibreOf`, `fibreInfOf` | fibre producers (stubs) |
| M1-D10 | `ordRed` | order of `D̄` at `p` (stub) |
| M1-D11, D12 | `derivOf`, `hermOf` | derivative matrix, diagonal Hermite (stubs) |
| M1-D13 | `prinOf` | principality decision over `ℚ` (stub) |
| M1-D14, D15 | `resPoly`, `resRational` | `R(Z)` (stub); the residue clause decided with F1's `factorQ` |
| M1-D16, D17 | `lcOf`, `linOf` | `L(D)` certificate, linear-system witness (stubs) |
| M1-D20 | `integrateM1` | the run (placeholder: refuses everything; refuted as complete in Appendix B) |

Plus `ordFuel` (the search bound), an untrusted helper.

## Statements for sign-off (Appendix A)

| id | name | status in the draft |
|---|---|---|
| M1-S1 | `checkEis_eisOf` | **proved** |
| M1-S2 | `irreducible_of_checkEis'` (over `ℚ(x)`) | `sorry` |
| M1-S3 | `valid_of_superM1` | `sorry` |
| M1-S4, S4b | `powB_span`, `checkMaxAt_biOf` | `sorry` |
| M1-S5, S6 | `checkFibre_fibreOf`, `checkFibre_fibreInfOf` | `sorry` |
| M1-S7 | `checkHerm_hermOf` | `sorry` |
| M1-S8 | `elementary_iff_of_residueFree` | `sorry` |
| M1-S9 | `trager_super` | `sorry` |
| M1-S10 | `ordRed_complete` | `sorry` |
| M1-S11 | `prinOf_spec` | `sorry` |
| M1-S12 | `torsion_iff_red` (TD-S) | `sorry` (research, D5) |
| M1-S13 | `resRational_iff` | `sorry` |
| M1-S14 | `checkL_lcOf` | `sorry` |
| M1-S15 | `checkLinG_linOf` | `sorry` |
| M1-S20 | `completeOn_M1` | `sorry` |

## Sources read for this draft (printed page numbers)

- **Stichtenoth**, *Algebraic Function Fields and Codes*, 2nd ed., Prop. 3.7.3 and Cor. 3.7.4
  (pp. 122–123): Kummer extensions; irreducibility, constant field and genus from one place with
  `gcd(v_P(u), n) = 1`; total ramification at such places.
- **Trager**, thesis (1984):
  - p. 29, §2.3: change of variable at infinity;
  - pp. 30–31: radical integral basis, `Tᵢ` operators;
  - pp. 38–39: binomials, Capelli via Lang p. 221;
  - pp. 51–58: the log part, residues, `R(Z)`;
  - pp. 59–63: divisors as ideals, no residues at branch places for simple radicals;
  - pp. 64–66: principal-divisor test, good reduction;
  - p. 67: torsion injects under good reduction, the two-prime method;
  - pp. 68–70: reduction algorithms;
  - App. A, pp. 73–77: diagonal Hermite reduction for radicals, Cases 1–3.
- **Hess**, "Computing Riemann–Roch spaces in algebraic function fields and related topics",
  Thm 5.1 (p. 431): `L(D)` from a reduced basis of the ideal.
- **Coleman**, "Torsion points on curves and p-adic Abelian integrals" (Annals 1985), Lemma 3.2
  (p. 131): the kernel of reduction is torsion-free for `p ≠ 2`.
- **Not re-read for this draft** (cited through ADRs that checked them): Silverman AEC VII.3.5
  (p. 194), via ADR 0027. Lang's *Algebra* p. 221 (Capelli), via Trager p. 38: **unverified** here.

## Stages, timeboxes, stop triggers

Calibration: F1 came in at 4,070 library lines. The G5 and GC stacks are 23,369 and about 12,000
lines. The scoping report put milestone 1 at 15,000–35,000. The figures below are new Lean lines
in `Risch/`.

| stage | content | statements | lines (low–high) | needs |
|---|---|---|---|---|
| M1a | P1, validity | S1 (done), S2, S3, D6 | 150–400 | — |
| M1b | P2 (`powB`, infinity) | S4, S4b, D2 | 600–1,800 | sign-off D2 |
| M1c | P3 (ramified, ∞, unramified) | S5, S6 | 1,100–2,800 | F2 (D3 (a)) |
| M1d | P4 (Hermite, `L(D)`, linear part, residue-free) | S7, S8, S14, S15 | 2,400–6,500 | — |
| M1e | P5 (`R(Z)`, Trager's step, principality) | S9, S11, S13 | 5,000–14,000 | M1c |
| M1f | P6 (`ordRed` over `𝔽_q`, TD-S) | S10, S12 | 4,800–14,000 | D5 |
| M1g | run, headline, statement check | S20 | 1,000–2,500 | all |
| **total** | | | **15,050–42,000** (median ≈ 26,000) | |

Order: M1a → M1b → M1d → M1f (the TD-S spike first, timeboxed) → M1c (when F2 lands) → M1e → M1g.

**Stop triggers** (stop and report to the lead):

1. TD-S (M1-S12) is not proved by route (a) or (b) within 6,000 lines or its timebox. Then report
   with the fallback scope (D5).
2. Trager's step on G5's curves (M1-S9) overruns 5,000 lines, or needs a hypothesis that is not on
   the input.
3. D2 is rejected. Then re-scope P2: Round-2 with a cheaper (c4), or restrict `n ≤ 7`.
4. F2 is not available when M1c is next (D3).
5. Any stage exceeds 2× its upper bound.
6. A compile or test needs more than the 16 GB per-job cap (T5), or a run of the statement check's
   inputs exceeds the 300 s default.
7. Any change to a signed-off checker or definition beyond D2. This includes `checkHerm`,
   `checkPrin`, `Holds` and `CompleteOn`.
8. A completeness statement turns out false on the scope. That is a scope error: stop, and report
   the counterexample.

## Pre-sign-off checklist

### 1. Rule 9c table

| stage or checker | input | kind |
|---|---|---|
| all | `inp : AlgInput` (`C`, `g` numerators, `den`) | problem data (the only problem data) |
| P1 `checkEis` | `EisW` from `eisOf inp.C` | witness, produced in Lean |
| P2 `checkMaxAt` (∞) | `biOf`, `mciOf` of `inp.C` | witness, produced |
| P3 `checkFibre` | `π` | sub-problem **computed**: factors of `T` and of `r.d` by F1's `factorQ` on run-computed polynomials |
| P3 | `FibreW` from `fibreOf`/`fibreInfOf` | witness, produced |
| P4 `checkHerm`, `checkDeriv` | `DerivW`, `HermW` | witnesses, produced |
| P4 `checkL` | `mD = D∞` | sub-problem **computed** by the existing `dInf` |
| P4 `checkLinG` | `linCols`, `linRhs` | computed by the existing defs; `LinW` is a witness |
| P5 `resRational` | `R(Z)` | computed by `resPoly` from `inp` (after Hermite); factors by F1 |
| P5 `checkPrin` | the divisor `N·D` | **computed**: residues from `R(Z)`'s roots, `N` from `ordRed` |
| P6 `ordRed` | `p` | computed: the least odd prime with `goodRed5` |
| P6 | `fuel` | computed: `ordFuel p n deg T` |

No stage takes a supplied sub-problem. The run has no producer argument.

### 2. Degenerate settings (machine-checked where feasible: Appendix B)

| setting | outcome | check |
|---|---|---|
| zero integrand `g = 0` on `y² = x³ + 1` | in `S₁` (all residues `0`), so the run must answer | `S1 zeroInp` proved (`zeroInp_super`, `zeroInp_den` by `native_decide`, tests only; `zeroInp_res` by `simp`) |
| refuse-everything run | not complete on `S₁` | `example : ¬ CompleteOn S1 integrateM1` |
| genus 0 (`y⁹ = x − 1`) | out of scope | `#guard … = false` |
| repeated factors (`x⁹(x+1)`, `y³ = x²`) | out of scope (`sqfreeQ`) | `#guard … = false` |
| `gcd(n, deg T) ≠ 1` (`y² = x⁴ + 1`) | out of scope | `#guard … = false` |
| genus 5 | out of scope | `#guard … = false` |
| not of the form `yⁿ = T` (`y² + y = x³ + 1`) | out of scope; `eisOf` gives `default` and fails | `#guard`s |
| non-squarefree `T` given to `checkEis` (`x² + 2x + 1`) | rejected | `#guard !checkEis …` |
| `den = 0` | excluded by `S₁` and by `Valid` | `S1`'s `rfl` pin |
| characteristic `p`, zero derivation | not applicable: `ℚ`, and `x′ = 1` in every `AlgReal` | — |
| degenerate witnesses: `EisW` default / `U = 1` / swapped Bézout / nonzero quotients / `v = 1` | rejected | mutants M4–M7 (caught) |
| `R(Z)` constant (no residues) | `resRational = true`, residue-free branch | stated by M1-S13; machine check at M1d |
| `D = 0` in the torsion step | `N = 1`, principal | stated by M1-S10/S11; machine check at M1f |

### 3. Honest-input controls

- In scope and accepted by `superM1`: `y² = x³ + 1`, `y³ = x² + 1`, `y² = x⁵ + 1` (genus 2).
- `eisOf` passes on `y² = x³ + 1`, `y³ = x² + 1` and `y⁷ = x² + x + 1` (genus 3).
- `sqfreeQ (x³ + 1)` holds.
- Every `.outOfScope` exit has a matching in-scope input that is not refused. The statement check
  at M1g `#guard`s the run on an `integral` and on a `notElementary` input in `S₁` (R2).

### 4. No unstated signatures

Every service has a stated producer (`def`), checker (existing, cited) and completeness lemma
(M1-S1–S15). The run and headline are stated (M1-D20, M1-S20). Two later statements are stage-time
items:

- the relation between `hermOf`'s `r` and the residues;
- the log-part subtraction's bookkeeping in step 6.

Both are stated at M1e as lemmas about the existing `charLog`/`remG` (`GCInt5/Defs:187,207`).

### 5. Path coverage

The run's branches against the statements:

| branch | stated by |
|---|---|
| invalid input | M1-S3 + ADR 0052 `refused_of_invalid` |
| out of scope (curve) | `superM1` decided |
| out of scope (residues) | M1-S13 |
| residue-free, solution | `rischGC_sound` (existing) + M1-S14, M1-S15 |
| residue-free, inconsistent | M1-S8 + `checkLinG_incons_sound` |
| residues, principal | M1-S11 + `prin_sound` + recursion to the residue-free branch |
| residues, not principal | M1-S9 + M1-S12 |

**End-to-end path test:** not possible yet, since every stage is a stub. At M1g the statement
check runs the run on:

- `∫ dx/y` on `y² = x³ + 1`: no residues, inconsistent linear system, `notElementary`;
- `∫ (x³+1)′/(2y) dx = y`: `integral`;
- a log-part input with rational residues, `∫ dx/(x·y)` type on a curve where `D` is torsion,
  chosen by the run's own `ordRed`.

This is recorded as a stand-in obligation (item 6).

### 6. Stand-ins

None in the draft's tests. The obligation above (the end-to-end tests at M1g, run on the computed
run, not on hand-supplied stage outputs) is recorded here.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the Eisenstein witness fails on an in-scope curve | the run refuses a valid input | `checkEis_eisOf` |
| irreducibility only over `ℚ̄(x)`, not `ℚ(x)` | `Valid` undecided | `irreducible_of_checkEis'` |
| validity needs a search on the scope | a refusal or a non-computable step | `valid_of_superM1` |
| the power basis is not maximal | `L(D)` and principality wrong (D2) | `powB_span` |
| the basis at infinity fails its check | the run refuses | `checkMaxAt_biOf` |
| a fibre producer fails | the run refuses, places missing | `checkFibre_fibreOf`, `checkFibre_fibreInfOf` |
| Hermite reduction fails | the run refuses | `checkHerm_hermOf` |
| no `L(D∞)` certificate | the run refuses | `checkL_lcOf` |
| no linear-system witness | the run refuses | `checkLinG_linOf` |
| residue-free but a log term needed | a false `notElementary` | `elementary_iff_of_residueFree` |
| the run refuses `.outOfScope` inside `S₁` | incompleteness, a false reason | `resRational_iff` |
| no multiple of `D` principal yet elementary | a false `notElementary` | `trager_super` |
| the principality decision misses a principal divisor | a false `notElementary` | `prinOf_spec` |
| the order search does not terminate | no answer | `ordRed_complete` |
| `N·D` not principal but `D` torsion | a false `notElementary` | `torsion_iff_red` |
| the assembled run refuses in scope | incompleteness | `completeOn_M1` |

`check_failure_sites.py` output: in §Commands run.

### 8. Mutation table (`scripts/mutate_common.py`; spec `notes/decisions/0054-mutants.json`)

Executable mutants (helper `checkEis_eisOf` `sorry`'d; caught only by `#guard` failures) and
proofs-on mutants. The full output is in §Commands run.

| mutant | result |
|---|---|
| M1 `sqfreeQ`: gcd tested against `0` | caught (2 guards) |
| M2 `superM1`: squarefreeness dropped | caught |
| M3 `superM1`: G5's scope dropped | caught |
| M4 `eisOf`: `U = 1` | caught |
| M5 `eisOf`: the Bézout pair swapped | caught |
| M6 `eisOf`: nonzero quotients | caught |
| M7 `eisOf`: `v = 1` | caught |
| P1 `S1`: rational residues dropped | caught (proofs on) |
| P2 `RationalResidues`: residues in `Ck` (vacuous) | caught (proofs on) |
| P3 `curveService`: another producer | caught (proofs on) |
| P4 `resRational`: quadratic factors accepted | caught (proofs on) |

Totals: 7 executable mutants caught, 0 equivalent, 0 unexplained survivors; 4 proofs-on mutants
caught. Exit 0. Stub bodies (`sorry`) have no executable mutants yet. Each stage adds its mutants
when its producer is built.

### 9–14.

- **9 (corpus reach):** no corpus claim. The milestone's reach on the G5 corpus is measured at M1g.
- **10 (non-vacuity):** `S1 zeroInp` (Appendix B). A nonzero-residue in-scope input is exhibited
  at M1e (R1, ADR 0052 L-2).
- **11 (routing):** no routing change. `integrateM1` is a standalone run. Wiring it into
  `routeExpr*` is a later ADR.
- **12 (non-vacuous negative controls):**
  - `y³ = x²` is superelliptic, with `gcd(3, 2) = 1` and genus `(3−1)(2−1)/2 = 1`, so it passes
    `inScope5`. It is rejected only by squarefreeness.
  - `x² + 2x + 1` is rejected by `checkEis` with the very producer that passes on squarefree `T`.
- **13 (`ImplSound`/`ImplDecides`):** not applicable. No level question (ADR 0034).
- **14 (statement check):** `Test/Adr54Statements.lean` with its negative-control script, created at
  M1a and extended per stage. It pins M1-D1–D6 and M1-D15 as Appendix B's `rfl` examples do, and
  under R2 it `#guard`s every service instance and, from M1g, the run, on valid in-scope inputs.
  It is a trust-base addition, so it needs sign-off at M1a.

## Commands run (2026-11-22)

All Lean compiles ran under
`nice -n 19 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0`, in `~/scratch/wt-f1`
(F1's branch, so `factorQ` resolves).

```
cat Draft.lean TestsBody.lean > Compiled.lean && lake env lean ~/scratch/adr54/Compiled.lean
rc=0; 0 lines containing "error"
```

```
python3 scripts/mutate_common.py ~/scratch/adr54/mutants.json --root ~/scratch/wt-f1
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.6 s, peak 5247 MB)
M1 sqfreeQ: gcd tested against 0: 2 #guard failures, 0 other errors -> caught
M2 superM1: squarefreeness dropped: 1 #guard failures, 1 other errors -> caught
M3 superM1: G5's scope dropped: 3 #guard failures, 1 other errors -> caught
M4 eisOf: U = 1: 3 #guard failures, 0 other errors -> caught
M5 eisOf: the Bezout pair swapped: 3 #guard failures, 0 other errors -> caught
M6 eisOf: nonzero quotients: 3 #guard failures, 0 other errors -> caught
M7 eisOf: v = 1: 3 #guard failures, 0 other errors -> caught
summary: 7 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (4.3 s, peak 5254 MB)
P1 S1: rational residues dropped: 0 #guard failures, 3 other errors -> caught (proofs on)
P2 RationalResidues: residues in Ck (vacuous): 0 #guard failures, 3 other errors -> caught (proofs on)
P3 curveService: another producer: 0 #guard failures, 2 other errors -> caught (proofs on)
P4 resRational: quadratic factors accepted (irrational residues): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 4 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit=0
```

```
python3 scripts/check_failure_sites.py notes/decisions/0054-m1-complete-g5.md --section "7. Failure-site table" --draft ~/scratch/adr54/Draft.lean --root ~/scratch/wt-f1
ok   row the Eisenstein witness fails on an in-scope curve: checkEis_eisOf
ok   row irreducibility only over `ℚ̄(x)`, not `ℚ(x)`: irreducible_of_checkEis'
ok   row validity needs a search on the scope: valid_of_superM1
ok   row the power basis is not maximal: powB_span
ok   row the basis at infinity fails its check: checkMaxAt_biOf
ok   row a fibre producer fails: checkFibre_fibreOf, checkFibre_fibreInfOf
ok   row Hermite reduction fails: checkHerm_hermOf
ok   row no `L(D∞)` certificate: checkL_lcOf
ok   row no linear-system witness: checkLinG_linOf
ok   row residue-free but a log term needed: elementary_iff_of_residueFree
ok   row the run refuses `.outOfScope` inside `S₁`: resRational_iff
ok   row no multiple of `D` principal yet elementary: trager_super
ok   row the principality decision misses a principal divisor: prinOf_spec
ok   row the order search does not terminate: ordRed_complete
ok   row `N·D` not principal but `D` torsion: torsion_iff_red
ok   row the assembled run refuses in scope: completeOn_M1
failure-site check passed (16 rows, draft /home/claude/scratch/adr54/Draft.lean)
exit 0
```

## Appendix A: the Lean draft (`~/scratch/adr54/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0054 draft v1: milestone 1, `CompleteOn` on G5's scope with rational residues

**Draft for sign-off; the build stages' statements are `sorry`.**
-/

namespace Risch.AlgC.M1

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain
open scoped Differential

/-! ## The scope (rule R1: a predicate on the input alone) -/

/-- **M1-D1.** `T` squarefree over `ℚ`: `gcd(T, T′) = 1` (CompPoly's normalized gcd). -/
def sqfreeQ (T : PQ) : Bool := (CPolynomial.normXgcd T (CPolynomial.derivative T)).1 == 1

/-- **M1-D1. G5's curves:** `yⁿ = T`, `gcd(n, deg T) = 1`, genus `1 … 4` (`inScope5`), `T`
squarefree. -/
def superM1 (C : Curve) : Bool :=
  inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false

/-- **M1-D2. Rational residues** (semantic, on the input): in every realization, the residue of
`g dx` at every place (GI2's `DPlace`) is rational. -/
def RationalResidues (inp : AlgInput) : Prop :=
  ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
    p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)

/-- **M1-D3. Milestone 1's scope `S₁`.** -/
def S1 (inp : AlgInput) : Prop := superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp

/-! ## Services (decision 5): contract, soundness, completeness, a computable producer -/

/-- **M1-D4. A certified service:** a computable producer of witnesses, a checker, soundness for
every witness, and completeness on the service's scope. -/
structure Service (α W : Type) (Scope Claim : α → Prop) where
  produce : α → W
  check : α → W → Bool
  sound : ∀ a w, check a w = true → Claim a
  complete : ∀ a, Scope a → check a (produce a) = true

/-! ### P1. Irreducibility of `yⁿ − T` (Eisenstein at `π = T`; Stichtenoth Cor. 3.7.4) -/

/-- **M1-D5. The Eisenstein witness at `π = T`** for `yⁿ = T` (ADR 0032 amendment B's `EisW`):
`a₀ = −T = T·(−1)`, `aᵢ = 0`, the Bézout pair of `T, T′` from `normXgcd`, and `0·T + (−1)(−1) = 1`. -/
def eisOf (C : Curve) : EisW :=
  match superF C with
  | some T =>
    let g := CPolynomial.normXgcd T (CPolynomial.derivative T)
    ⟨T, -1, List.replicate C.n 0, g.2.1, g.2.2, 0, -1⟩
  | none => default

/-- **M1-S1 (P1 complete).** On G5's curves the Eisenstein witness passes. -/
theorem checkEis_eisOf (C : Curve) (h : superM1 C = true) : checkEis C (eisOf C) = true := by
  unfold superM1 at h
  cases hT : superF C with
  | none => simp [hT] at h
  | some T =>
    simp only [hT, Bool.and_eq_true] at h
    obtain ⟨hsc, hsq⟩ := h
    unfold inScope5 at hsc
    simp only [hT, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsc
    obtain ⟨⟨_, hg1⟩, _⟩ := hsc
    have hd : 2 ≤ T.natDegree := by
      unfold supGenus at hg1
      by_contra hlt
      have : T.natDegree - 1 ≤ 1 := by omega
      have : (C.n - 1) * (T.natDegree - 1) / 2 ≤ (C.n - 1) * 1 / 2 := by
        apply Nat.div_le_div_right; exact Nat.mul_le_mul_left _ this
      interval_cases h2 : T.natDegree <;> simp_all
    unfold superF at hT
    split_ifs at hT with hV
    obtain ⟨hValid, hdrop⟩ := Bool.and_eq_true_iff.1 hV
    cases hT
    have hb := CPolynomial.normXgcd_bezout (-(C.low.getD 0 0))
      (CPolynomial.derivative (-(C.low.getD 0 0))) 0
    simp only [CPolynomial.Bezout] at hb
    unfold sqfreeQ at hsq
    rw [beq_iff_eq] at hsq
    unfold eisOf
    rw [superF, if_pos hV]
    simp only [checkEis, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true]
    refine ⟨⟨⟨⟨⟨by omega, hValid⟩, ?_⟩, ?_⟩, ?_⟩, by ring⟩
    · show C.low.getD 0 0 = _; ring
    · intro i hi
      by_cases h0 : i = 0
      · exact Or.inl h0
      · right
        have hz : C.low.getD i 0 = 0 := by
          rw [List.all_eq_true] at hdrop
          rcases Nat.lt_or_ge i C.low.length with hl | hl
          · have hm : C.low.getD i 0 ∈ C.low.drop 1 := by
              rw [List.getD_eq_getElem _ _ hl, List.mem_iff_getElem]
              exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
            simpa using hdrop _ hm
          · exact List.getD_eq_default _ _ hl
        show C.low.getD i 0 = _
        rw [hz]; simp [lget]
    · rw [← hb, hsq]

/-- **M1-S2 (P1 sound over `ℚ(x)`).** `checkEis` gives irreducibility over `ℚ(x)` (from AB-S1 over
`AlgebraicClosure ℚ`, since a factorization over `ℚ(x)` stays one over `Ck(x)`). -/
theorem irreducible_of_checkEis' (C : Curve) (w : EisW) (h : checkEis C w = true) :
    Irreducible C.toPolyK := by
  sorry

/-- **M1-D6. P1 as a service** (the instance; its fields are AB-S1, M1-S1). -/
noncomputable def curveService : Service Curve EisW (fun C => superM1 C = true)
    (fun C => ∀ (Ck : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck],
      Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
        (Polynomial.mapRingHom (algebraMap ℚ Ck))))) where
  produce := eisOf
  check := checkEis
  sound C w h Ck _ _ _ := irreducible_of_checkEis C w h Ck
  complete := checkEis_eisOf

/-- **M1-S3 (validity is decided on the scope).** On `superM1` curves every input with `den ≠ 0`
is valid: `Valid` needs no search (W4 is not needed on this scope). -/
theorem valid_of_superM1 (inp : AlgInput) (h : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    inp.Valid := by
  sorry

/-! ### P2. Integral bases (the power basis; Trager pp. 30–31; `inR_of_regular`) -/

/-- **M1-S4 (P2, finite places).** On G5's curves the power basis spans the integral closure of
`ℚ[x]` (Trager's Proposition, p. 30, with squarefree `T`: `dᵢ = 1`; from G5's `inR_of_regular`).
This replaces the Round-2 certificate (`checkMax`), whose (c4) loop needs `n^n` products here. -/
theorem powB_span (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true) :
    (powB C.n).span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  sorry

/-- **M1-D7. The basis at infinity** (closed form for `gcd(n, deg T) = 1`; Trager §2.3, p. 29:
`x = 1/z`, a local integral basis at `z = 0`) and its Round-2 certificate, produced in Lean. -/
def biOf (C : Curve) : OrderBasis := sorry
def mciOf (C : Curve) : MaxCert := sorry

/-- **M1-S4b (P2, infinity).** -/
theorem checkMaxAt_biOf (C : Curve) (h : superM1 C = true) :
    checkMaxAt C.atInf (biOf C) (mciOf C) = true := by
  sorry

/-! ### P3. Places: ramified (over `π ∣ T`), at infinity, unramified (over `π` coprime to `T`) -/

/-- **M1-D8. The fibre over `π`** (a computable producer). Over `π ∣ T` the fibre is one totally
ramified place (`e = n`, residue field `ℚ[x]/(π)`, Stichtenoth Prop. 3.7.3(b)); over `π` coprime
to `T` its places are the irreducible factors of `Yⁿ − T(α)` over `ℚ(α) = ℚ[x]/(π)`, from F2's
factorization over number fields (`F : FactorDeliverable`, ADR 0052 B-D3). -/
def fibreOf (F : FactorDeliverable) (C : Curve) (π : PQ) : FibreW := sorry

/-- **M1-S5 (P3 complete, finite).** For a monic irreducible `π` the produced fibre passes. -/
theorem checkFibre_fibreOf (F : FactorDeliverable) (C : Curve) (h : superM1 C = true) (π : PQ)
    (hπ : π.leadingCoeff = 1) (hirr : Irreducible (CPolynomial.toPoly π)) :
    checkFibre C (powB C.n) (fibreOf F C π) = true := by
  sorry

/-- **M1-D9. The fibre at infinity** (one totally ramified rational place, since
`gcd(n, deg T) = 1`; Stichtenoth Cor. 3.7.4). -/
def fibreInfOf (C : Curve) : FibreW := sorry

/-- **M1-S6 (P3 complete, infinity).** -/
theorem checkFibre_fibreInfOf (C : Curve) (h : superM1 C = true) :
    checkFibre C.atInf (biOf C) (fibreInfOf C) = true := by
  sorry

/-! ### P4. Hermite reduction and the residue-free decision (Trager App. A, pp. 74–77) -/

/-- **M1-D11. The derivative matrix of the power basis** (`yᵢ′ = (i T′/(nT))·yⁱ`: diagonal;
ADR 0032's `DerivW` with `E = nT`), computed. -/
def derivOf (C : Curve) : DerivW := sorry

/-- **M1-D12. Diagonal Hermite reduction** (Trager App. A: the operators `Tᵢ` split `g = Σ gᵢ yⁱ`;
each summand reduced by the congruences of Cases 1–3, mod `V` coprime to `T`, mod the factors of
`T`, and at infinity), computed. -/
def hermOf (C : Curve) (g : BElt) : HermW := sorry

/-- **M1-S7 (P4 complete).** On G5's curves the produced Hermite witness passes ADR 0032's check
(`g = h′ + r`, `r.d` squarefree). -/
theorem checkHerm_hermOf (C : Curve) (h : superM1 C = true) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivOf C) g (hermOf C g) = true := by
  sorry

/-- **M1-S8 (the residue-free decision, semantic).** If every residue of `g dx` vanishes, `g` has an
elementary integral iff it has one in `L` itself (no logarithms): Liouville with the residue
argument (Trager pp. 51–55). -/
theorem elementary_iff_of_residueFree {inp : AlgInput} (hS : superM1 inp.C = true)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  sorry

/-- **M1-D16. The `L(D)` certificate** (ADR 0029's `LCert`: a normal basis of the ideal and its
degree bounds at infinity; Hess Thm 5.1, p. 431; Trager pp. 64–65), computed by linear algebra
over the power basis (`Risch/Linear`'s `solve`). Used for `L(D∞)` (the rational part) and inside
`prinOf`. -/
def lcOf (C : Curve) (s : WSupp) (mD : Mults) : LCert := sorry

/-- **M1-S14 (the `L(D)` certificate is complete; `checkL` has no completeness lemma today).** -/
theorem checkL_lcOf (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (s : WSupp) (hs : checkSupp C (powB C.n) default (biOf C) (mciOf C) s = true)
    (mD : Mults) (hm : checkMults s mD = true) :
    checkL C (powB C.n) default (biOf C) (mciOf C) s mD (lcOf C s mD) = true := by
  sorry

/-- **M1-D17. The rational part's linear system, decided** (ADR 0032's `LinW`: a solution, or an
inconsistency vector), from `Risch/Linear`'s `solve` on the run-computed `linCols`/`linRhs`. -/
def linOf (n : ℕ) (c : GCert) : LinW := sorry

/-- **M1-S15 (the linear-system witness is complete):** for every certificate, the produced
witness passes (`solve_spec`: a solution or an inconsistency vector always exists). -/
theorem checkLinG_linOf (n : ℕ) (c : GCert) : checkLinG n { c with lin := linOf n c } = true := by
  sorry

/-! ### P5. The log part with rational residues (Trager Ch. 5) -/

/-- **M1-D14. The residue polynomial** `R(Z) ∈ ℚ[Z]` of `g dx` (Trager pp. 56–58:
`R(Z) = res_x(res_y(Z·D′ − G, yⁿ − T), D)` for the Hermite remainder `G/D`, `D` squarefree; at
infinity after `x = 1/z`, Trager §2.3), computed. Its roots are the nonzero residues. -/
def resPoly (inp : AlgInput) : PQ := sorry

/-- **M1-D15. The scope's residue clause, decided:** every irreducible factor of `R(Z)` over `ℚ`
(F1's `factorQ`) is linear. -/
def resRational (inp : AlgInput) : Bool := (factorQ (resPoly inp)).all fun fe => fe.1.natDegree == 1

/-- **M1-S13 (the scope is decided).** On G5's curves with `den ≠ 0`, `resRational` decides
`RationalResidues`, so the run can refuse `.outOfScope` exactly outside `S₁` (ADR 0052 A-D3). -/
theorem resRational_iff (inp : AlgInput) (hS : superM1 inp.C = true) (hd : inp.den ≠ 0) :
    resRational inp = true ↔ RationalResidues inp := by
  sorry

/-- **M1-S9 (Trager's step on G5's curves, rational residues; generalizes `trager_core`).** If the
integrand of an input in `S₁` has an elementary integral, some multiple of its residue divisor is
principal: a nonzero `u` whose order at every place is `m` times the residue there (`m ≥ 1`;
the residues are rational by `S₁`). -/
theorem trager_super {inp : AlgInput} (hS : S1 inp) (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : Risch.HasElementaryIntegralAnyConstants L R.gVal) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res R.gVal := by
  sorry

/-- **M1-D13. The principality decision over `ℚ`:** `L(D)` for a degree-`0` divisor on listed
places, by linear algebra on the power basis with the degree bounds of its normal basis at
infinity (Hess Thm 5.1, p. 431; ADR 0029's `checkPrin` checks the answer), returning a
principality certificate or `none`. -/
def prinOf (C : Curve) (s : WSupp) (mD : Mults) : Option PCert := sorry

/-- **M1-S11 (the principality decision is sound and complete).** -/
theorem prinOf_spec (C : Curve) [Fact (Irreducible C.toPolyK)] (h : superM1 C = true)
    (s : WSupp) (hs : checkSupp C (powB C.n) default (biOf C) (mciOf C) s = true)
    (mD : Mults) (hm : checkMults s mD = true) :
    (∀ pc, prinOf C s mD = some pc →
      checkPrin C (powB C.n) default (biOf C) (mciOf C) s mD ⟨[], []⟩ pc = true) ∧
    ((∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s mD ∧ PrincipalRel C E 0 a) →
      (prinOf C s mD).isSome) := by
  sorry

/-! ### P6. The torsion decision (Trager Ch. 6; G5's F-S2 without a base point) -/

/-- The fuel for the order search: `(n·(p^g + 1) + n)^g` (our reading of the elementary count of
effective divisors of degree `g`; the scoping report's T4). -/
def ordFuel (p n d : ℕ) : ℕ := (n * (p ^ supGenus n d + 1) + n) ^ supGenus n d


/-- **M1-S12 (TD-S, the research statement).** For a good odd prime `p` (`goodRed5`), a degree-0
divisor `D` supported on listed places and `N ≥ 1` with `N·D̄` principal on the reduced curve:
`N·D` is principal over `ℚ` iff `D` is torsion. No base point. (G5's `nontorsion_red` proves the
non-principal direction given a rational non-Weierstrass point; Trager p. 67 and Coleman
Lemma 3.2, p. 131, give it through injectivity of reduction on torsion.) -/
theorem torsion_iff_red (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hp5 : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D : Divisor C) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
      (N • redDiv (p := p) C f D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  sorry

/-- **M1-D10. The order of `D̄`** on the reduced curve: the least `N ≤ fuel` with `N·D̄` principal
over `𝔽_p` (decided by an `L(·)` computation over `𝔽_q`, Hess Thm 5.1, p. 431), or `none`. -/
def ordRed (p : ℕ) [Fact p.Prime] (C : Curve) (s : WSupp) (m : Mults) (fuel : ℕ) : Option ℕ :=
  sorry

/-- **M1-S10 (the order search is complete).** At a good prime, with the fuel bound `ordFuel`
(the count of effective divisors of degree `g` on the reduced curve, Riemann's inequality;
amendment E's pigeonhole made quantitative), the search finds the order. -/
theorem ordRed_complete (p : ℕ) [Fact p.Prime] (C : Curve) [Fact (Irreducible C.toPolyK)]
    (f : PQ) (hf : superF C = some f) (gw : GoodW) (hp5 : goodRed5 p C.n f gw = true)
    (s : WSupp) (m : Mults) (fuel : ℕ) (hfuel : ordFuel p C.n f.natDegree ≤ fuel) :
    ∃ N, ordRed p C s m fuel = some N ∧ 1 ≤ N := by
  sorry

/-! ## The run and the headline (rule R2: a computable `def`) -/

/-- **M1-D20. The milestone's run** (assembled at stage M1g from the services' instances; no
producer argument). Placeholder body in the draft. -/
def integrateM1 : (inp : AlgInput) → AlgResult inp := fun _ => .refused .outOfScope

/-- **M1-S20 (the milestone headline).** -/
theorem completeOn_M1 : CompleteOn S1 integrateM1 := by
  sorry

end Risch.AlgC.M1
```

## Appendix B: the tests (`~/scratch/adr54/TestsBody.lean`, verbatim; compiled appended to Appendix A)

```lean

/-! # ADR 0054 draft v1: tests (appended to the draft by the harness) -/

namespace Risch.AlgC.M1.T54
open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 Risch.AlgC.M1

def q (cs : List ℚ) : PQ := ofList cs
/-- `yⁿ = T` as ADR 0029's `Curve`. -/
def sup (n : ℕ) (T : PQ) : Curve := ⟨n, -T :: List.replicate (n - 1) 0⟩

-- the scope's curves (M1-D1): in scope
#guard superM1 (sup 2 (q [1, 0, 0, 1]))                 -- y² = x³ + 1 (genus 1)
#guard superM1 (sup 3 (q [1, 0, 1]))                    -- y³ = x² + 1 (genus 1)
#guard superM1 (sup 2 (q [1, 0, 0, 0, 0, 1]))           -- y² = x⁵ + 1 (genus 2)
#guard superM1 (sup 9 (q [-1, 1]))  = false             -- y⁹ = x − 1: genus 0, out of scope
#guard superM1 (sup 2 (q [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])) = false  -- x⁹(x+1): not squarefree
#guard superM1 (sup 2 (q [1, 0, 0, 0, 1])) = false     -- y² = x⁴ + 1: gcd(2, 4) = 2
#guard superM1 (sup 2 (q [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])) = false  -- genus 5
#guard superM1 (sup 3 (q [0, 0, 1])) = false            -- y³ = x²: not squarefree
#guard superM1 ⟨2, [q [-1, 0, 0, 1], q [1]]⟩ = false   -- y² + y = x³ + 1: not of the form yⁿ = T
#guard sqfreeQ (q [1, 0, 0, 1]) && !sqfreeQ (q [1, 2, 1])

-- P1: the Eisenstein witness passes on the scope (M1-S1) ...
#guard checkEis (sup 2 (q [1, 0, 0, 1])) (eisOf (sup 2 (q [1, 0, 0, 1])))
#guard checkEis (sup 3 (q [1, 0, 1])) (eisOf (sup 3 (q [1, 0, 1])))
#guard checkEis (sup 7 (q [1, 1, 1])) (eisOf (sup 7 (q [1, 1, 1])))   -- y⁷ = x² + x + 1 (genus 3)
-- ... and fails off it (negative controls: not squarefree; not superelliptic)
#guard !checkEis (sup 2 (q [1, 2, 1])) (eisOf (sup 2 (q [1, 2, 1])))
#guard !checkEis ⟨2, [q [-1, 0, 0, 1], q [1]]⟩ (eisOf ⟨2, [q [-1, 0, 0, 1], q [1]]⟩)

-- R1, L-2 of ADR 0052: the scope has valid inputs (the zero integrand on y² = x³ + 1). The literal
-- scope facts are evaluated by `native_decide` (CompPoly's polynomial arithmetic is well-founded
-- recursion, which the kernel does not reduce; tests only, never in `Risch/`)
def zeroInp : AlgInput := ⟨sup 2 (q [1, 0, 0, 1]), [0], 1⟩
theorem zeroInp_super : superM1 zeroInp.C = true := by native_decide
theorem zeroInp_den : zeroInp.den ≠ 0 := by native_decide
theorem zeroInp_res : RationalResidues zeroInp := by
  intro Ck L _ _ _ _ _ _ _ R p
  refine ⟨0, ?_⟩
  have : R.gVal = 0 := by
    simp [AlgReal.gVal, zeroInp, AlgReal.vx, CPolynomial.toPoly_zero]
  rw [this, map_zero]
  simp [DPlace.res, Risch.Hyp.Laurent.res]
example : S1 zeroInp := ⟨zeroInp_super, zeroInp_den, zeroInp_res⟩
-- so the refuse-everything placeholder run is not complete on `S₁` (the milestone's run must
-- answer valid in-scope inputs)
example : ¬ CompleteOn S1 integrateM1 := fun h =>
  h.total zeroInp (valid_of_superM1 zeroInp zeroInp_super zeroInp_den)
    ⟨zeroInp_super, zeroInp_den, zeroInp_res⟩ .outOfScope rfl

-- the scope's definitions, pinned (a change to M1-D1–M1-D3 stops these compiling)
example (inp : AlgInput) :
    S1 inp = (superM1 inp.C = true ∧ inp.den ≠ 0 ∧ RationalResidues inp) := rfl
example (inp : AlgInput) : RationalResidues inp =
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L),
      p.res R.gVal ∈ Set.range (algebraMap ℚ Ck) := rfl
example (C : Curve) : superM1 C = (inScope5 C && match superF C with
    | some T => sqfreeQ T
    | none => false) := rfl
-- the scope's residue clause, as decided (M1-D15)
example (inp : AlgInput) :
    resRational inp = (factorQ (resPoly inp)).all fun fe => fe.1.natDegree == 1 := rfl
-- P1 as a service: its producer and checker
example : curveService.produce = eisOf ∧ curveService.check = checkEis := ⟨rfl, rfl⟩

end Risch.AlgC.M1.T54
```
