# ADR 0065: class C, general (possibly singular) plane curves — scoping (docs only, for sign-off)

**Status:** scoping signed off by the lead (2026-12-12) with decisions 1–5 (§8). C0's paper argument is in §10, with its pre-review evidence in §10.9a–§10.9a.3 (2026-12-13). The independent review (`notes/reviews/2026-12-adr65-c0-review.md`, 2026-12-13) found no error and recommended acceptance with minor revisions. **Draft v2** (2026-12-13) makes the revisions the lead listed (§10.10 maps each finding to its change) and adds evidence E1 and E2 (§10.9a.4–5: 77 and 25 checks, 0 failures). **C0 signed off by the lead (2026-12-13)** after the reviewer's re-check (accept; same review note), with the optional edits R2 and R3 applied and the obligations it carries forward listed in §10.11. **C1's design, draft v2** (§11, 2026-12-13): decisions D-C1-1 to D-C1-4 with exact texts and evidence (§11.6a) and the prototype (§11.10a), for sign-off. **C1 landed on main** (c8ddd83e, 2026-12-13). **C2's design (§12) and the genus-0 scoping (§13), draft v1** (2026-12-13). **C2 signed off by the lead (2026-12-14)**: D-C2-1, D-C2-2, D-C2-3 (§12.4); §12.2 updated to v2 with the prototype's corrections; build started with P2 and stopped on a finding: **amendment A** (§12.7: a local primitive element θ and Kummer–Dedekind, replacing Newton–Puiseux), approved in principle by the lead (2026-12-14), **signed off (2026-12-14)**; the C2 build is on branch `adr65-c2b` (§12.8). **D-C2-G = route R** (§13.3), CG between C5 and C6. **Update (2026-12-14): build status.** C1 merged (`c8ddd83e`); C2 merged (`9d1a9018`, follow-ups `ed14cc2d`); C3 merged (`e0eb5caa`, gate record `83e70e2a`); C4a complete and merged (`a7ca63dc`, gate record `643a8c58`). The body's earlier statements of these stages' states (§5, §9) are kept as history, with dated pointers here. C4b's design signed off (§16.9) (2026-12-14). **Update (2026-12-14):** C4b complete and merged (`cbf34d13`, gate record `1e4af372`; §16.10). C5's design v1 (§17) is on branch `adr65-c5`, for sign-off. **Update (2026-12-15):** C5's design signed off (§17.9); C5a complete and merged (`9577cf96`, gate record `a3b42273`; §17.11). C5b's design v1 (§18) signed off (§18.8, 2026-12-15); C5b-1's build is next. **Update (2026-12-15, later):** amendment B adopted with changes (§18.14); C5b-1 and C5b-2 merged (`d65338b9`, gate record `9735e894`); C5b-3 built on branch `adr65-c5b3` (§18.16): Theorem CK′ (`ckPrime`) proved; T1's pin awaits the lead's sign-off before the gate. **Update (2026-12-15, C5c):** T1's pin signed off (§18.17); C5b-3 merged (`c384e8af`, gate record `63bb41f2`), so C5b is complete. C5c's design v1 (§19) **signed off** (§19.16, 2026-12-15); it settles the lead's questions on separability (§19.3) and on the pinned statements (§19.4). C5c-1's build is next.
**Branch:** `adr65-classC` (`~/scratch/wt-adr65`). Number reserved in `RESERVED.md`.
**Evidence:** three read-only surveys of the repository at `928f8690` (`adr62-h`), kept in
`~/scratch/adr65/survey-{A,B,C}/REPORT.md`: A, Mathlib and the sources on integral bases; B, milestone 4's dependence on
smoothness; C, the algebraic front end. Every claim below that names a file or a declaration was re-checked against
the checkout where marked "(checked)".

## 0. The request (the lead, 2026-12-12), verbatim

```
Then: a scoping ADR for class C (singular plane curves), docs only.
Cover: certified normalization (Round 2 / van Hoeij integral bases):
how to certify an integral basis and what Mathlib has; which of
milestone 4's pieces carry over once places come from the normalization
(Lemma 1 and the DVR facts, PK′, residues, Hermite, the R-B path) and
which assume smoothness; the front end (radicals, RootOf, systems to a
plane model); the theorem shapes; a staged plan with estimates,
surveying before estimating. Stop for sign-off.
```

## 1. Summary

1. **Certifying the normalization is already solved in the repository.** ADR 0025 G1's Round-2 certificate
   (`MaxCert`, `checkMaxAt`, `checkMax`, `Risch/GC/Defs.lean:249,296`) is gcd-free, works for any curve monic in `y`
   over `K[x]` (singular ones included), and is proved sound over a general field `K`:
   `span_eq_integralClosure : checkMax C B c = true → B.span C = integralClosure K[x] (FF C)`
   (`Risch/GC/K/Maximal.lean:989`, checked). `Test/GCChecks.lean` runs it on the cusp `y² = x³`, a cusp at infinity,
   a trigonal and a quartic curve, with forgeries (checked). Milestones 1–4 bypassed it with closed-form bases
   (`mcPow`, `mcPowP`). What class C still needs here is a **Lean producer with a completeness proof** (the run must
   not refuse a valid input), i.e. Round 2 in Lean plus the converse of the Round-2 theorem.
2. **Places from the normalization are also already certifiable.** ADR 0025 G2's place witnesses and
   `fibre_complete` (`Risch/GC/K/Fibre.lean:258`, checked) list every place over `(π)` exactly once for **any**
   maximal basis, by `Σ eᵢfᵢ = n` and Mathlib's `Ideal.sum_ramification_inertia_eq_finrank`. `SuppFacts`
   (`Risch/GC/K/G3a.lean:134`) is basis-generic. What is missing is a **producer** of the witnesses at singular
   points (Newton–Puiseux), with completeness.
3. **Milestone 4's top half is smoothness-specific, its bottom half generic** (§3). Every M4 theorem that
   *produces* bases, places or primes uses smoothness (`SmoothProjP`, `ClassP`, `normal_main`: the power basis is
   integral; one place per point; `e = 1` at infinity; the plane genus `(n−1)(n−2)/2` and the plane adjoints
   `xⁱyʲ, i+j ≤ n−3`). What carries over unchanged is the GC/K layer (`PlaceIs`, `BasisFacts`, `SuppFacts`,
   `wdivFun`, `checkPrinK`), `checkHerm`, `LocalDVR`, `ValDVR`, P4's `res_fin_P`, and the orchestration of the R-B
   path.
4. **The mathematical risk is Theorem K′ for the normalization** (PK′'s analogue). Milestone 4's P0 argument reduces
   a smooth plane model mod p. A singular plane model has no such argument: class C needs a paper argument that the
   normalization has good reduction at almost all p, certified through the integral basis (its Round-2 certificate
   reduced mod p, plus genus preservation). This comes first, as P0 did, for review before any Lean (stage C0).
5. **The front end does not exist** beyond one-radicand recognition. Nothing routes an expression to milestone 3's or
   4's run today (ADR 0060 §9.11; ADR 0045's answer 2). No `RootOf`, systems, elimination, Gröbner bases, function-field
   primitive elements or birational maps exist in Lean (survey C).
6. **Estimate:** 50,000–100,000 new lines for class C through the R-B path with radicals and `RootOf` in the front
   end; systems another 8,000–15,000 (§6). The roadmap's earlier 60,000–150,000 (`notes/scoping/2026-12-02-milestone3-classes.md`)
   predates the finding in item 1.

## 2. Certified normalization

### 2.1 What a certificate is

The integral closure `O` of `ℚ[x]` in `ℚ(x)[y]/(F)` (and of `ℚ[1/x]`, via `C.atInf`) is given by an `OrderBasis`
`bⱼ = (Σᵢ numⱼᵢ yⁱ)/denⱼ` and a `MaxCert` (ADR 0025 G1):

- **(c0)–(c1)** shape, nonzero denominators, `det ≠ 0`, `1` in the span, and the structure constants `m`: the span is
  closed under multiplication, so it is an order containing `ℚ[x][y]` (`BasisFacts`, `Risch/GC/K/Maximal.lean:117`).
- **(c2)–(c5)** Round 2 at a squarefree `p` (`s·p + t·p′ = 1`), the discriminant split `disc = a·w` with
  `a·a₂ = pᵉ` and `al′·w + be′·p = 1`, the trace radical `I` through Smith witnesses (`U T V = diag d`, `Vi V = 1`,
  `gᵢ = alᵢ p + beᵢ dᵢ`, `p = gᵢ hᵢ`), `Iᵏ ⊆ pO`, and `O/pO ↪ End(I/pI)` via `Ψ Φ = 1 + p R`.
  `checkMax` adds "the cofactor `w` is a nonzero constant", which makes the check global.
- At infinity, the same check for `C.atInf` at `p = t` (`Risch/GC/Div/Defs.lean:110`).

The checker multiplies, compares and reduces by `p`; it computes no gcd (the project rule for kernel-side checks).

**Theorem behind it.** An order `Λ` over a Dedekind ring with nonzero discriminant is maximal iff it equals the
multiplier ring of its arithmetic radical: Pohst–Zassenhaus, *Algorithmic Algebraic Number Theory*, Lemma (5.53),
p. 294 (verified on the page image by survey A; ADR 0025 row 171 still marks it unverified and can be upgraded).
Trager's thesis, Ch. 2: Theorem [1] and Lemma [1] p. 18, Corollary [2] (idealizer of the radical of the discriminant)
p. 20, Lemma [6] (p-radical ⊆ p-trace-radical; equality when `char(R/p) > n`) p. 22 (pages 20 and 22 verified on the
image; 18–19 from the text layer, unverified). Only the direction "certificate ⇒ maximal" is proved in the repository
(`Risch/GC/Round2.lean`, 470 lines). That is all soundness needs.

### 2.2 What Mathlib has (pin v4.35.0; names `#check`ed by survey A, probe files in `~/scratch/adr65/survey-A/`)

- **Integral closure, Dedekind domains, DVRs.** `integralClosure`, `IsIntegralClosure`, `IsIntegrallyClosed`,
  `IsIntegrallyClosed.of_localization_maximal`; `IsIntegralClosure.isDedekindDomain` (A Dedekind, finite, separable;
  separability is free in characteristic 0 via `Algebra.IsSeparable.of_integral`); `IsIntegralClosure.module_free`
  (A a PID); `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`;
  `IsDedekindDomain.HeightOneSpectrum.valuation`; `FunctionField.ringOfIntegers`.
- **Discriminants and duals.** `Algebra.discr`, `Algebra.discr_of_matrix_mulVec` (the index formula
  `disc(P·b) = det(P)²·disc(b)`), `Algebra.discr_powerBasis_eq_norm`, `Algebra.discr_mul_isIntegral_mem_adjoin`
  (power bases only), `Algebra.traceForm`, `Submodule.traceDual`, `FractionalIdeal.dual`,
  `IsIntegralClosure.range_le_span_dualBasis` (the general discriminant bound), `differentIdeal`, `conductor`,
  `conductor_mul_differentIdeal`.
- **Kummer–Dedekind** (`KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`) assumes the target is
  Dedekind and the conductor condition, so it cannot *certify* maximality.
- **Absent:** idealizers of ideals as rings (`Ideal.idealizer`: not on this pin; only the Lie-algebra one), Round 2,
  p-maximality, the Dedekind criterion, Puiseux expansions or Newton polygons for bivariate polynomials.

### 2.3 Producers: Round 2 or van Hoeij

The certificate is the same whichever algorithm finds the basis, so the choice is about speed and about the
completeness proof the run needs (`CompleteOn2.total`: no refusal on a valid input).

| | Round 2 (Trager Ch. 2; P–Z §4.6) | van Hoeij 1994 |
|---|---|---|
| idea | enlarge `O` to the idealizer of the p-trace-radical until stable | build the basis degree by degree from Puiseux expansions at the singular fibres |
| exists | Python producer `scripts/gc/maxcert.py` (570 lines, SymPy) | nowhere |
| completeness proof | the converse of (5.53)/Trager Thm [1]: a non-maximal order has a strictly larger idealizer (Trager Lemma [4]); termination by the discriminant's degree | correctness of the Puiseux bounds (§3, pp. 357–359) and Thm 5.1 (p. 361; text layer); needs Puiseux theory first |
| Lean cost | converse ≈ 400–700 lines (survey A's guess, Mathlib's `FractionalIdeal` inverse) plus the algorithm and its loop invariant | Puiseux theory (absent from Mathlib) plus the algorithm |
| speed | slower on high-multiplicity singularities | fast |

**Recommendation:** Round 2 as the Lean reference producer (its correctness argument is mostly already in the
repository and Mathlib), with the existing certificate as the interface. A fast van Hoeij producer can be added later
behind the same check (a `@[csimp]` or an untrusted producer), as for every witness.

## 3. What carries over from milestone 4 (survey B; files under `Risch/AlgC/M4` unless noted)

**G** = generic: stated for any `OrderBasis`/`MaxCert`/`SuppFacts`/`PlaceIs` data, carries over once a maximal
basis and place witnesses are supplied. **S** = uses smoothness or the power basis. **N** = needs new mathematics.

| piece | declarations | class | what replaces the smooth part |
|---|---|---|---|
| **Lemma 1** (`O_C = K[x][y]`) | `normal_main`, `local_isDVR`, `isIntegrallyClosed_B` (`Normality.lean`) | S | not needed: `span_eq_integralClosure` gives `O_C` as the basis span directly |
| **DVR facts** | `isDVR_of_maximalIdeal_eq_span` (`LocalDVR.lean`), `ValDVR` (`InfDeg.lean`) | G | used as is; for singular points the local ring of `O_C` (not of `K[x,y]`) is the DVR, via Mathlib's Dedekind results |
| places | `PlaceIs`, `wdivFun`, `Place.val`, `SuppFacts`, `fibre_complete` (GC/K) | G | — |
| place producers | `supportP`, `fibreQP`, `placeQP`, `unifP`, Hensel branches (`P6/Branch`, `Ram*`, `P4/Branch*`) | S | Newton–Puiseux producer, with completeness (new) |
| `IsPlaceAt`, `ordP` (a place named by its point) | `TopDefs.lean:106`, `P6/Model.lean` | S | places named by witnesses only; several places over one singular point |
| **PK′** (Theorem K′, T1) | `pkPrime`, `pkPrime_of_steps` (`Top.lean`, `PKSteps.lean`), `smooth_aff_red`, `smooth_inf_red` (`C2.lean`), `PKCertK`/`checkPK` (`P2`) | S, **N** | the reduction of the *normalization*: §4 |
| genus, adjoints | `holoIdxP` (`xⁱyʲ`, `i+j ≤ n−3`), `riemann_P`, `sum_ordP_zero` (`P6`) | S | genus from the places (Riemann–Hurwitz: `2g − 2 = −2n + Σ(eᵢ − 1)·fᵢ` over all fibres), holomorphic differentials from the basis (Trager's adjoint-free description); Riemann's inequality as milestone 3's `riemann_core3` |
| prime search | `primeTestsP`, `goodTestP`, `infRowsP` (`e == 1`), `primeP_spec`, `RedHypP` (`P7`) | S | good-reduction tests read from §4's certificate |
| **residues** | `res_fin_P` (`P4/ResFin.lean:151`) | G | — (any `DPlace` with `D` separable; ADR 0062 §2.24.1: "No smoothness is used") |
| | `res_inf`, `resInfP`, `exists_place_inf` (`P4/ResInf.lean`, `BranchInf.lean`) | S | residue at infinity read through `C.atInf`'s maximal basis and witnesses, as at finite places (milestone 3's general-first rule, ADR 0060 §11) |
| | `resDivP`, `resReadFinP`, `resDivPK` (`P7`, `P8`) | S | the reading `a(α_w, y₀_w)` assumes the integrand is regular at the point; at a singular point it must be read from the place's expansion (`ys` beyond the constant term) |
| **Hermite** | `checkHerm` (`Risch/GCInt/Defs.lean:101`) | G | — |
| | `hermP`, `derivP` (`E = rad det F_y`), H1 `exists_matId`, H3 `dvd_of_trager_Q`, `det_coprime`, `checkHerm_hermP` (`P3`) | S | Trager's Hermite on the integral basis: the derivation matrix of the basis and its denominator `E` (Trager's thesis, chapter on Hermite reduction; chapter and page not checked: unverified), with H1/H3 restated for a general maximal basis |
| P5 (residue-free path) | `residueFreeP_holds`, `integral_of_orders_P`, `deg_bound_P` | S | integrality from `span_eq_integralClosure` instead of `normal_main`; the infinity bound without `e = 1` |
| **R-B path** | `rbFactorP`, `rbAtP`, `rbBranchP`, `logBlocksP` (`P8`) | S (thin) | orchestration only; they carry `hC : ClassP` to the pieces below |
| | `ordRedP`, `ordRedP_sound`/`_complete`, `prinOfP`, `prinOfP_sound`/`_complete`, `precPP` (`P6`) | mixed | the soundness proofs already take generic `SuppFacts`; the computations use power-basis coordinates mod p and `e = 1` at infinity; restate on the basis's coordinates |
| | `remBlocksP`, `gVal_remBlocksP`, `suppFacts_supportPK`, `basisFacts_bcP` (`P8`) | S | the same over `Kᵢ`, with `OrderBasis.bc` of the class C basis |
| top level | `completeOn_M4 : CompleteOn2 S4 integrateM4` (`P8/CompleteM4.lean`) | — | §5 |

**Sizes** (survey B, `wc -l`): `Risch/AlgC/M4` 51,921 lines (top level P0/P1 10,598; P2 1,582; P3 1,799; P4 2,613;
P5 1,299; P6 15,313; P7 12,623; P8 6,094). Shared layers: `Risch/GC` 16,035 (GC/K 10,157). M1 22,871, M2 31,671,
M3 38,807.

### 3.1 Milestone 3's infinity and Puiseux machinery: what generalizes to C2 (survey D; the lead's request)

Survey D (`~/scratch/adr65/survey-D/REPORT.md`, read-only, at `58dd3e77`; six citations re-checked: `PlaceWK`,
`fibre_complete_atInf`, `InfDatum.Spec`, `InfDatum.RedCompat`, `infN3`, `biInf_max3`). The general layer that C2
feeds is in `Risch/GC`, not in M3.

**Generalizes (use as is).**
- Place and fibre witnesses and their checks: `PlaceWK`, `FibreWK`, `checkPlaceK`, `checkFibreK`, `checkSuppK`
  (`Risch/GC/Generic.lean:27–144`), defined for any monic `Curve`.
- Witness to place, `e`, `f`: `exists_expansion` (`GC/K/Expansion.lean:226`), `placeW_ramificationIdx`,
  `placeW_inertiaDeg` (`GC/K/Ideal.lean:216, 255`).
- Fibre completeness, finite and at infinity: `fibre_complete`, `fibre_complete_of_basis`, `fibre_complete_atInf`
  (`GC/K/Fibre.lean:258, 144, 281`), through `Σ e·f = n`.
- Infinity as one more fibre: `Curve.atInf`/`infExp` (`GC/Defs.lean:313, 302`), `irreducible_atInf`, `atInf_equiv`
  (`GC/K/Infinity.lean:190, 201`). C2 treats `x = ∞` as the fibre `t = 0` of `C.atInf`.
- Hensel and series: `exists_isRoot_of_isAdicComplete`, `PowerSeries.exists_root_hensel`
  (`GC/Places/Hensel.lean:24, 118`), `exists_hensel_root` (`GC/K/Expansion.lean:88`), the `Approx` algebra
  (`GC/K/Series.lean`), and raising precision (`checkPlace_extW`, `checkFibre_extend`, `exists_rep`,
  `GC/K/RepExt.lean`).
- From M3 itself (≈ 1,050 lines): `checkFibreK_of_named` (`FibreNamed.lean:26`), `place_of_hom`
  (`BridgeInf3.lean:24`), the exact readings `ordInf_exact3`/`ordInf_some_exact3`, the Laurent utilities
  (`ResInfSer.lean`, `lres`).

**Restate (≈ 1,750 lines).**
- `InfDatum.Spec` (`InfDatum.lean:54`) hard-codes `Yⁿ = F(X)` and one `e` at infinity. A general curve has several
  branch types, so it becomes a per-branch list, which is what `fibre_complete_atInf` already gives.
- `InfDatum.RedCompat` (`RedCompat3.lean:32`) compares one `(a, b, e, R)`. C2/C5 need it per place: each `eᵢ` and
  `μᵢ` reduces. §10's reduction hypotheses replace it.
- The unramified-place witness (`exists_checked_of_resMapK`, `G5/K/PlaceWit.lean:277`) with `F_y(α, y₀) ≠ 0` in place
  of `superF`; the precision search pattern (`precS3`).

**Kummer-specific (≈ 9,700 lines, 46 files; C2 replaces them).** The infinity producer (`infData3`, `fibreInfOf3`,
`checkFibre_fibreInfOf3`), whose places are the factors of `Yᵍ − ℓ` with one `e = n/gcd(n, deg T)`; the precision
bound `infN3` (`FibreInf3.lean:56`) from the K1 data; `n`-th roots of power series (`auxBranch`, `brInfK`); the
algebra `ℚ[u]/(uᵍ − c)` and `charpolyU`; conjugate sheets `y ↦ ζⁱy`; the closed-form basis at infinity `biInf` and
`biInf_max3` (`BiInfMax.lean:361`); M1's finite producer `fibreOfN` (total ramification at the roots of squarefree
`T`).

**So C2 is a producer plus a totality proof**, not a new place theory: a Newton–Puiseux producer emitting
`FibreWK` at each `π ∣ disc` and at `t` on `C.atInf` (polygon edges give `eᵢ` and `μᵢ`, then Hensel at a simple
root), and a proof that its output always passes `checkFibreK` (the analogue of `checkFibre_fibreInfOf3`), with a
precision bound from the discriminant or the polygon in place of `infN3`. The estimate in §7 stands.

## 4. Theorem K′ for the normalization (the open mathematics)

Milestone 4's T1 (`pkPrime`) needs, at the chosen prime `p`, a reduced curve over `𝔽_p` on which divisors specialise
(ADR 0062 §2.12 (a)–(d)): good reduction, the genus preserved, and principal divisors mapping to principal divisors.
For a smooth plane model, this is "the reduced plane curve is smooth" (H4's certificates reduced mod p).

For a singular plane model, the plane model mod p is singular, and its singularities may change. The natural
statement: **for almost all p, the integral basis `B` and its Round-2 certificate reduce to a basis and certificate of
the reduced curve's normalization, and the genus (computed from the places, §3) is preserved.** Then the reduced
normalization is the reduction of the normalization, and milestone 4's argument runs on it. What the certificate must
add over ADR 0025's: the reduced `MaxCert`'s checks at `p` (the denominators and the Smith witnesses invertible mod
p), and the reduction of every place witness at the singular fibres (that the places over a singular point stay
distinct, with the same `e` and `f`).

This is a paper argument first, as ADR 0062 P0 was: **stage C0**, for an independent review before any Lean. It is
the main risk: if the reduction of a singular normalization cannot be certified through the basis, the fallback is a
*smooth model* in higher dimension, which the plane-curve machinery does not cover.

## 5. Theorem shapes

As milestones 3 and 4 (`CompleteOn2`, `Risch/AlgC/M2/RB/Answer.lean:73`: `sound`, `total`, `refused_of_invalid`,
`refused_meaning`):

- **The scope**, a predicate on the input alone (rule R1 of ADR 0052):
  `SC inp := inp.Valid ∧ inp.den ≠ 0 ∧ AbsIrr inp.C`, with `F` monic in `y` over `ℚ[x]` (any `F` is made monic by
  `y ↦ y/lc`, part of the front end), and no smoothness. Per decision 4, `AbsIrr` is a **mathematical property** of the input (`F` irreducible over
  `ℚ̄(x)`), not "a certificate exists". The run decides it with a certificate either way: a certificate of absolute
  irreducibility gives the `SC` side, and a certificate of a factorization over a finite extension gives the refusal.
  Completeness then needs the decision procedure to be total on valid inputs, which is a C1 obligation.
  **The decision procedure** (v2, C0 review M8): Lemma C2′ item 1 (Trager, thesis p. 33) reads absolute
  irreducibility from the certificates. With a certified basis normal at infinity, `Σ_{δᵢ≤0}(1 − δᵢ)` is the dimension
  of the functions without poles. If it is 1 (one `δᵢ ≤ 0`, equal to 0), `F` is absolutely irreducible: the scope
  side. If it is more, `F` is not absolutely irreducible: the refusal side. (Re-check R3: this does not assume `K` is a
  field. If `F` is irreducible over `ℚ(x)`, the count is the degree of `K`'s constant field over `ℚ`, which is then
  larger than `ℚ`, and `F` factors over it; if `F` is reducible over `ℚ(x)`, the count is again larger than 1, being
  the sum over the factors.) C1's
  design draft (§11 on branch `adr65-c1`, commit 1928f6bc, not merged, awaiting sign-off) builds both certificates on
  this count.
  (Update 2026-12-14: C1 is signed off and merged, `c8ddd83e`; see the Status header for C2–C4a.)
- **The headline:** `completeOn_MC : CompleteOn2 SC integrateMC`, with `integrateMC` falling through to
  `integrateM4` on class P and to `integrateM3` on K1 inputs, as `integrateM4` does today. Statements are text-pinned
  and checked as milestone 4's are (`Test/*Statements.lean`), with sign-off on the definitions the headline depends
  on (CLAUDE.md, "Definitions need human sign-off").
- **The front end's theorem** (separate, §6 stage C7): for an expression `e` whose front end returns a plane model
  and a translation certificate that checks, `integrateMC`'s answer on the model, read back through the checked
  birational map, is an answer about `e` (`integral`: an antiderivative of `e`; `notElementary`: `e` has none), in
  ADR 0045's style (`checkSrcGC`, the reading against the stored source).

## 6. The front end (survey C)

**Today.** Expressions (ADR 0008's `Expr`, `Risch/Build/Expr.lean`) have no radical constructor: a radical is
`exp(c·log a)`, recognised by `radNode?` (`Risch/Route/XY.lean`). `toXY` reads **one** radicand (`yⁿ = a`); radicand
normalization (ADR 0024) covers `n = 2`; ADR 0045's gc route rewrites to `wⁿ − T` and checks the reading
(`checkSrcGC`). G0-F (ADR 0031, `Risch/G0F/Defs.lean`) checks that a nested-radical integrand is a root of a plane
curve (`checkG0F`), the nearest existing "tower to one plane equation" certificate, with no inverse map and no
irreducibility. Expressions become `AlgInput` only through Python (`conv.py`, scratch, ADR 0060 line 7404).

**What class C needs** (the roadmap's plan, `notes/2026-11-21-roadmap.md` lines 53–92):
- **Radicals** (several, nested): a primitive element `Y = Σ cᵢ yᵢ`, its minimal polynomial by iterated resultants
  (`scripts/g0f_producer.py` does this in Python), and a **checked birational map both ways**: each `yᵢ` as a
  rational function of `(X, Y)`, `Y` as a polynomial in the `yᵢ`, each composite checked to be the identity on the
  curve; the integrand rewritten in `X, Y`, checked equal on the curve; irreducibility of `F` over `ℚ(x)` (existing
  `checkIrrQ`/`IrrCert`) and absolute irreducibility (§5).
- **`RootOf(F)`**: the input is already a plane model; only monicity (`y ↦ y/lc`) and the irreducibility checks.
- **Systems** `F₁ = … = F_m = 0`: elimination to one plane equation needs Gröbner bases or resultants and a
  certificate that the system is one irreducible curve (dimension one, one component). Nothing exists in Lean or
  Mathlib; the Hex libraries' `HexGroebner` is at "dev 0, statements only" (`notes/mathlib-feedback.md:657`, which
  already names the class C front end as its consumer). Recommended last, as its own stage.
- **Trust split:** finding the map is untrusted (Python first, then a Lean reference finder, as for every witness);
  checking it is trusted.
- **Reach:** no corpus count of class C (singular, non-cyclic) entries exists. The triage in
  `notes/research/v2-stage2b-scope.md` §9 counts 5,309 parameter-free algebraic Rubi entries, 1,226 with several
  radical fields and 74 with nested radicals; all 194 one-radicand curves are cyclic (milestone 3 scoping). A reach
  measurement on those 1,300 entries (how many give a singular non-cyclic plane model) belongs in C7's design.

## 7. Staged plan and estimates

Estimates are new Lean lines, from the analogous built pieces (sizes in §3). Each stage stops for sign-off of its
definitions and statements, as milestones 3 and 4 did.

| stage | content | analogue (lines) | estimate |
|---|---|---|---|
| **C0** | paper argument: Theorem K′ for the normalization (§4), the genus from places, residues at singular places; numeric spike on 3–5 singular curves (nodal and cuspidal quartics, `y³ = x⁷`-type non-cyclic models); independent review | ADR 0062 P0 (docs) | docs only |
| **C1** | normalization producer: Round 2 in Lean (reference finder) emitting `OrderBasis` + `MaxCert` for finite and infinite parts; the converse of (5.53) for completeness; absolute irreducibility certificate. C0 obligations O2 (and O3's injective case, O4 for L2), §10.11. v2 (C0 review M8): **Trager's normalization at infinity** (thesis §2.3, p. 28) producing a basis normal at infinity with its `δᵢ`, and the proof that such a basis exists and the procedure terminates (HC1 needs both); the absolute-irreducibility decision as the `δ`-count (§5) | `Round2.lean` 470, `M1/P2.lean` 835, `maxcert.py` 570 | 7,500–14,000 (signed off 2026-12-13, §11.6b; v1 4,000–8,000; v2 of C0 4,800–9,500) |
| **CG** (new, §13) | genus 0: never `notElementary` on genus-0 inputs; route R (through C6, recommended) or route P (explicit parametrization: lines, conics with Legendre, singular rational curves by adjoints / `L(P)`) | — | R: 800–2,000 beyond C5/C6; P: 4,800–9,500 |
| **C2** | places from the normalization: Newton–Puiseux producer of place witnesses (`PlaceWK`) at every fibre over the discriminant and at infinity, completeness via `fibre_complete` and an existence argument for the expansions | P6's place pieces (Branch, Ram, RamWit, Fibre, AtInf ≈ 5,000), P4's branches | 6,000–12,000 |
| **C3** | Hermite on the integral basis: the basis's derivation matrix, Trager's H1/H3 for a general maximal basis, `checkHerm` reused | P3 1,799, M1's Hermite | 2,500–5,000 |
| **C4** | residues at every place from its expansion (finite and infinite), the residue polynomial and divisors; the residue-free path (P5's analogue) | P4 2,613, P5 1,299, P7 residue part | 4,000–8,000 |
| **C5** | Theorem K′ for the normalization in Lean (C0's argument): reduced bases and certificates, the prime search, the reduction model with several places per point, the genus and Riemann's inequality; C0 obligations O1, O3, O4, O5 (§10.11) | M4 top level 10,598, P2 1,582, M3's reduction model | 12,000–25,000 |
| **C6** | support, order search, `prinOfP` and the R-B path on the basis's coordinates (the soundness halves already take `SuppFacts`), over `ℚ` and `Kᵢ`; `completeOn_MC` | P6's order/prin parts, P7, P8 ≈ 25,000 | 12,000–22,000 |
| **C7** | front end: radicals and `RootOf` to one plane model with the checked birational map, the transfer theorem, routing; reach measurement | G0-F 360 + producer, ADR 0045's route 1,251, `Route/Norm` 521 | 5,000–10,000 |
| **C8** (later) | systems: elimination and the one-curve certificate | — (no analogue) | 8,000–15,000 |

**Total through C7:** 49,000–96,000 (C1's row signed off at 7,500–14,000, §11.6b; C0 v2 46,300–91,500; v1 45,500–90,000), rounded to **50,000–100,000** for the risk in C0/C5. C8 adds 8,000–15,000.
Stop triggers as in ADRs 0060/0062: report at each stage's end with the measured size, and stop if a stage exceeds
its upper estimate by 30 %.

**Order.** C0 first (risk). Then C1 and C2 (they are independent of K′ and needed by everything). C3, C4 in
parallel with C5. C6 last. C7 can start after C1 (it needs only the plane model and the checks), and could run in a
separate session.

## 8. Decisions (the lead, 2026-12-12)

**Decided by the lead (2026-12-12), verbatim:** "ADR 0065 decisions: (1) Round 2 as reference producer, van Hoeij
later behind checkMax. (2) C0 first: paper argument for Theorem K′ on the normalization, then an independent review,
before any Lean. (3) Radicals and RootOf in C7; systems deferred to C8. (4) Scope states absolute irreducibility as a
mathematical property; the run decides it with a certificate either way (not "a certificate exists" in the scope). (5)
Reference implementations first, csimp speed-ups after measurement. Also note in the ADR which parts of milestone 3's
infinity/Puiseux machinery generalize to C2 and which are Kummer-specific. Stop-and-report rule at 30% overrun per
stage agreed. Start C0."

1. **Integral bases:** Round 2 is the reference producer; van Hoeij may come later, behind `checkMax`.
2. **C0 first:** the paper argument for Theorem K′ on the normalization (§10), then an independent review, before
   any Lean.
3. **Front end:** radicals and `RootOf` in C7; systems deferred to C8.
4. **Absolute irreducibility:** a mathematical property in the scope; the run decides it with a certificate either
   way (§5).
5. **Performance:** reference implementations first; `@[csimp]` speed-ups only after measurement.
6. **Stop rule:** stop and report when a stage exceeds its upper estimate by 30 % (§7).

## 9. Not covered

- No Lean. C0 (§10) is a paper argument; its numeric evidence is partial (§10.9a: one curve; §10.9: the rest).
  (Update 2026-12-14: no longer so. C1–C3 and C4a are built in Lean and merged; see the Status header.)
- Survey reports are model-written (`~/scratch/adr65/survey-*/REPORT.md`); the claims used above were spot-checked
  against the checkout (`checkMax`, `span_eq_integralClosure`, `fibre_complete`, `SuppFacts`, the cusp tests). The
  page numbers in §2.1 marked "text layer" are unverified.
- The pre-sign-off checklist (CLAUDE.md) applies to the stages' design drafts, not to this scoping note.

## 10. C0: Theorem CK′, the single-disc Theorem K′ for the normalization (paper argument; draft v1 2026-12-12, reviewed 2026-12-13; draft v2 2026-12-13, signed off 2026-12-13, §10.11)

This section states and proves the class C analogue of ADR 0062's Theorem PK′ (ADR 0062 §2, reviewed 2026-12-08). It
follows PK′'s steps 1–7 and changes only what uses smoothness. The reader needs ADR 0062 §2.1–§2.7 (PK′), and, as there,
the library's tiny Abel and Lemma L (**TA**, **LL**, ADR 0038, proved in Lean). Everything here is a paper argument, with no
Lean. The numeric evidence is in §10.9a–§10.9a.5.

**The idea in one paragraph.** PK′ used smoothness in four places: normality of `k[x, y]/(F)` (its Lemma 1), the power
basis `yᵏ` and its degree at infinity (Lemma 2, with `F_n` squarefree), Euler's trace formula for `1/F_y` (Lemma 3),
and the Hensel factorization of `F(x_A + t, y)` with smooth reduced local rings (Lemmas 5, 6, 6′). Each has a
replacement that reads only the integral basis: the basis itself (normality by `checkMax`), a basis **normal at
infinity** (Trager) with exponents `δᵢ` in place of `k`, the **trace-dual basis** in place of `yᵏ/F_y`, and the
**idempotents** of the finite algebra `O ⊗ ℤ_p⟦t⟧` in place of Hensel factors of `F`. Good reduction becomes good
reduction of the normalization, which Trager already tests through the integral basis (thesis p. 68: "We merely need
verify that our original integral basis for our function field is still an integral basis, and that there are no
non-constant functions with no poles"; read on the page image). The steps then go through word for word.

### 10.1 Setting and notation

- `k`, `σ`, `p`, `ℤ_(p)`, `ℂ_p`, `𝔪`, bars: as in ADR 0062 §2.1 and §2.1a (a field algebraic over ℚ with a degree-one
  prime; `k = ℚ` the main case). The text writes `ℚ` and `ℤ_(p)`.
- `F ∈ ℚ[x][y]` monic in `y` of degree `n ≥ 2`, **absolutely irreducible** (irreducible over `ℚ̄(x)`). `K = ℚ(x)[y]/(F)`.
  No condition on singularities, and no condition on `deg F` versus `n`.
- `O` is the integral closure of `ℚ[x]` in `K`, and `O_∞` that of `ℚ[z]_{(z)}`, `z = 1/x`. Places of `K` are the
  points of the smooth projective model `X` (the normalization of `F = 0`); "affine" means not over `x = ∞`.
- **The integral basis.** `w_0, …, w_{n−1} ∈ K` with `O = ⊕ ℚ[x]·wᵢ`, given as `(numᵢ(x, y), denᵢ(x))` and certified by
  `checkMax` (`span_eq_integralClosure`, `Risch/GC/K/Maximal.lean:989`). For `b ∈ K`, `coefᵢ(b) ∈ ℚ(x)` are its
  coordinates. `c_{ijk} ∈ ℚ[x]` is the multiplication table: `wᵢw_j = Σ_k c_{ijk} w_k`.
- **Normal at infinity** (Trager, thesis §2.3, p. 27): integers `δ_0, …, δ_{n−1}` such that `z^{δᵢ}·wᵢ` is a
  `ℚ[z]_{(z)}`-basis of `O_∞`. It is certified by a local `checkMaxAt` at `t` on `C.atInf` (§3.1) for the basis
  `z^{δᵢ}wᵢ` rewritten in `C.atInf`'s coordinates.
- **Canonical degree.** For `b = Σ bᵢ(x)wᵢ ∈ O`: `cdeg(b) := maxᵢ (deg bᵢ + δᵢ)`, `cdeg(0) = −∞`.
- **The trace-dual basis.** `wᵢ*` with `Tr_{K/ℚ(x)}(wᵢ*·w_j) = [i = j]` (`K/ℚ(x)` is separable, characteristic 0).
  `D := det(Tr(wᵢw_j)) ∈ ℚ[x]`, the discriminant of `O`; `wᵢ* ∈ D⁻¹·O`.
- **The differentials.** `ω_{i,a} := xᵃ·wᵢ*·dx` for `1 ≤ i ≤ n − 1` and `0 ≤ a ≤ δᵢ − 2`.
- **The base point `A`** (v2, review U1). The checker receives `A` as data `(x_A, a)`, with `x_A ∈ ℚ` and
  `a = (a_0, …, a_{n−1}) ∈ ℚⁿ`. **A's check:** `a_0 = 1` and `aᵢa_j = Σ_k c_{ijk}(x_A)·a_k` for all `i, j`. So
  `wᵢ ↦ aᵢ` is a ring homomorphism `O/(x − x_A) → ℚ`. Under HC6 the fibre algebra `O/(x − x_A)` is étale over `ℚ`, a
  product of fields, one per place over `x_A`. A homomorphism to `ℚ` is then exactly one factor `ℚ`, that is, one
  `ℚ`-rational place `A` over `x_A` with `wᵢ(A) = aᵢ`. `E ≥ 0` is a divisor on `X` over `ℚ` of degree `d ≥ 1`, and
  `X_E := E − d·A`.
- **The integral model at `p`.** `O_(p) := ⊕ ℤ_(p)[x]·wᵢ` and `Ō := O_(p)/p = ⊕ 𝔽_p[x]·w̄ᵢ`, with the reduced table
  `c̄_{ijk}`.

### 10.2 Hypotheses

The last column compares with PK′'s H1–H10 (ADR 0062 §2.1).

| # | hypothesis | checked on exact data by | used where | PK′'s |
|---|---|---|---|---|
| HC1 | `F` monic, absolutely irreducible (§5, decision 4); `checkMax` passes for `w`; `w_0 = 1`, `δ_0 = 0`, `δᵢ ≥ 1` for `i ≥ 1`; the local check at infinity passes for `z^{δᵢ}wᵢ` | the certificates; inspection | Lemmas C1, C2; step 4 | H1, H2 |
| HC2 | `p`-integrality of the model: `c_{ijk} ∈ ℤ_(p)[x]`, and the table at infinity likewise (v2, M11: the condition `y ∈ O_(p)` is dropped; neither the proof nor §10.7 uses it) | inspection | `O_(p)` is a ring (with `w_0 = 1`); Lemmas C5, C9; §10.7 (d)'s chart at infinity | H1 |
| HC3 | `p` odd | — | TA, LL | H3 |
| HC4 | **good reduction of the normalization**: the reductions of both certificates check over `𝔽_p` (so `Ō` is the integral closure of `𝔽_p[x]` in its fraction ring, and `z^{δᵢ}w̄ᵢ` is a local integral basis at infinity), and `Ō` is a domain | the reduced certificates (§10.7 (c)) | **soundness uses only** (v2, M9): `Ō` normal at the maximal ideals over `x̄_A`, and `Ō` a domain (Lemma C6); completeness uses all of it (§10.7) | H4 |
| HC5 | A's check (§10.1) holds, and `x_A` and every `a_i` are in `ℤ_(p)` | the identities, over ℚ; inspection | `A` is a place (with HC6); `Ā` is defined: `w̄ᵢ ↦ ā_i` | H5 |
| HC6 | `D(x_A) ≠ 0` (the fibre of `x` over `x_A` is unramified over ℚ̄) | an evaluation | Lemma C4; `e_A = 1`, so `s = x − x_A` is a uniformizer at `A`; step 6's poles | H6 |
| HC7 | every point of `E` is affine and lies in `A`'s tube (**check (i)**) | Lemma C8, two norms with a separating `θ` | step 2 at `j = 0` | H7 |
| HC8 | `E ≠ d·A` | Lemma C8's norms over ℚ | the contradiction | H8 |
| HC9 | the Taylor matrix `M` over `k` has rank `d` mod `p` (**check (ii)**); its rows are the `ω_{i,a}`, `M_{(i,a),k}` = the coefficient of `s^{k−1}` in `(x_A + s)ᵃ·ι_A(wᵢ*)(s)`, from the Taylor expansions at `A` (v2, U1; below) | exact computation over `k` | T6 (`kernel_core`) | H9 |
| HC10 | `Ā` has a **rank-one tube**: an idempotent `ε̄ ≠ 0` of `Ō/(x − x̄_A)` with `w̄ᵢ·ε̄ = ā_i·ε̄` for all `i` (`Ā` is unramified over `x̄_A` with residue degree 1) | a witness `ε̄`, checked by multiplication | Lemmas C5, C9; steps 5, 7 | H10 |

**HC9's matrix (v2, review U1).** `M` is defined over `k`, not from the `p`-adic `εᵢ`:
- *The expansions at `A`.* By HC6 the fibre `O/(x − x_A)` is étale, and `A` is one of its factors `k` (A's check).
  Hensel's lemma over `k⟦t⟧` (`x = x_A + t`) lifts that factor's idempotent to `O ⊗ k⟦t⟧`, whose factor is `k⟦t⟧`.
  Its projection is the embedding `ι_A : K → k((s))` at `A` (`s = t`; Lemma C4). `wᵢ*` is regular over `x_A` (HC6:
  `wᵢ* ∈ O ⊗ k[x]_{(x−x_A)}`), so `ι_A(wᵢ*) ∈ k⟦s⟧`. These are its Taylor expansions at `A`.
- *Agreement with Lemma C9.* `σ(ι_A)` and Lemma C5's `ι_0` are both projections of `O ⊗ ℚ_p⟦t⟧` onto a rank-one
  factor. At `t = 0` both are the homomorphism `wᵢ ↦ aᵢ`: for `σ(ι_A)` by definition, and for `ι_0` by Lemma C5's
  `Wᵢ(0) = aᵢ`. Idempotents of `O ⊗ ℚ_p⟦t⟧` with the same reduction mod `t` are equal (uniqueness of lifts). So
  `σ(ι_A) = ι_0` on `O`, and by Lemma C9, `σ(ι_A(wᵢ*)) = εᵢ`.
- So HC9 is "rank `d` mod `p` of `σ(M)`, a matrix over `𝒪_σ`", as in PK′ (where `pkPrime` reads H9 from `taylorP` over
  `K` with a left-inverse witness). The `p`-integrality of `σ(M)` is a consequence of Lemma C9, not a separate check.

**Theorem CK′.** Under HC1–HC10, `N·X_E` is not principal for any `N ≥ 1`. The same holds over `k` (ADR 0062 §2.1a,
verbatim).

*Remarks.*
- **A singular point of the plane model is allowed everywhere**, including under `A` (a node of `F = 0` at `A`'s image:
  `A` is one of its branches, unramified over `x_A`) and in `E`. Only HC6 and HC10 restrict `A` (v2, review M2):
  - HC6 restricts the **whole fibre** over `x_A`: every place over `x_A` must be unramified. So an unramified `A` is
    also refused when another place over `x_A` is ramified: a cusp, or a branch with a vertical tangent, elsewhere on
    the line `x = x_A`, or through `A`'s own node (§10.6 row).
  - HC10 restricts `A` mod `p`: `Ā` must stay unramified over `x̄_A` with residue degree 1, as in PK′.
- **On class P (PK′'s H1, H2, H4) CK′ is PK′** (v2, review M3: smoothness alone is not enough; a smooth plane curve
  tangent to the line at infinity has `e_P = 2` there, and its `δᵢ` differ). There `wᵢ = yⁱ`, `δᵢ = i` (PK′'s Lemma 2), and by Euler (PK′'s Lemma 3)
  `w_{n−1}* = 1/F_y` and the `wᵢ*` are a triangular change of `y^{n−1−i}/F_y`. The `ω_{i,a}` span exactly
  `h·dx/F_y`, `deg h ≤ n − 3` (both have dimension `g = (n − 1)(n − 2)/2`, and each `ω_{i,a}` is such an `h·dx/F_y`). HC10
  becomes `F̄_y(Ā) ≠ 0`. **HC6 is weaker than H6** (v2, review M1; v1 had the direction reversed). Since
  `disc_y F = D·(index)²`, H6 (`F(x_A, y)` squarefree, so `disc_y F(x_A) ≠ 0`) implies HC6 (`D(x_A) ≠ 0`). On a
  singular model HC6 is strictly weaker: it allows `x_A` under a node, which is the point of class C. On class P the
  index is 1 and they coincide.
- **HC4 implies Trager's good reduction** (thesis p. 66, the definition: "the resulting polynomial remains absolutely
  irreducible and the genus of the reduced function field is unchanged"; p. 68, the test above). Lemma C2 below shows
  why the test works: the reduced `δᵢ` are the same, so the reduced genus is `Σ_{i≥1}(δᵢ − 1) = g`, and the constant
  field stays `𝔽_p`. The proof needs more than Trager's definition, namely that `Ō` *is* the normalization (Lemma
  C6); HC4 asserts exactly that.

### 10.3 Lemmas

**Lemma C1 (normality; replaces PK′'s Lemma 1).** An element of `K` with no pole at any affine place lies in `O`.

*Proof.* `O` is a Dedekind domain (the integral closure of a Dedekind domain in a finite separable extension), so it is
the intersection of its localizations at maximal ideals, which are the valuation rings of the affine places. By HC1,
`O = ⊕ ℚ[x]wᵢ`. ∎ No smoothness: the certificate replaces "regular ⇒ normal".

**Lemma C2 (degree at infinity; replaces PK′'s Lemma 2 and H2).** For `b ∈ O` and `M ∈ ℤ`:
`ord_P(b) ≥ −M·e_P` at every place `P` over `∞` iff `cdeg(b) ≤ M`. Hence `cdeg(ab) ≤ cdeg(a) + cdeg(b)`, and
`cdeg(h(x)) = deg h` (`w_0 = 1`, `δ_0 = 0`).

*Proof.* `ord_P(x) = −e_P`, so the left side says `zᴹ·b ∈ O_∞` (`O_∞` is the intersection of the valuation rings over
`∞`). `zᴹb = Σ (bᵢ·z^{M−δᵢ})·(z^{δᵢ}wᵢ)`, and `z^{δᵢ}wᵢ` is a basis of `O_∞` (HC1), so this holds iff every
`bᵢ·z^{M−δᵢ} ∈ ℚ[z]_{(z)}`, i.e. `deg bᵢ ≤ M − δᵢ`. Products: poles add. ∎

**Lemma C2′ (constants, genus, differentials; for completeness and for the shape of HC1).** Assume HC1 without the
normalization `w_0 = 1`.
1. `{b ∈ O : cdeg(b) ≤ 0}` is `H⁰(X, 𝒪) = ℚ` (absolute irreducibility). By Lemma C2 it is `⊕_{δᵢ ≤ 0} {deg bᵢ ≤ −δᵢ}·wᵢ`,
   of dimension `Σ_{δᵢ≤0}(1 − δᵢ)`. So exactly one `δᵢ` is `≤ 0`, it is `0`, and that `wᵢ` is a constant. Replacing it
   by `1` gives HC1's normalization. (This is Trager's absolute irreducibility test, p. 33: "test how many of our basis
   elements have no poles at infinity. If the answer is one, … our defining polynomial is absolutely irreducible"; read
   on the page image.)
2. **Genus.** `ℓ(M·(x)_∞) = Σᵢ max(0, M − δᵢ + 1)` by Lemma C2. For `M` large this is `nM + n − Σδᵢ`, and Riemann–Roch
   gives `nM + 1 − g`. So `g = Σᵢ δᵢ − n + 1 = Σ_{i≥1}(δᵢ − 1)`. (Trager computes `g` from the discriminant degree,
   p. 29; this form is the one the proof uses.)
3. **Holomorphic differentials.** `h·dx` is regular at the affine places iff `h ∈ O* := ⊕ ℚ[x]wᵢ*` (the complementary
   module is the inverse different, and `div(dx)` at the affine places is the different; Dedekind). At infinity the
   dual exponents give regularity iff `deg hᵢ ≤ δᵢ − 2` (`h = Σ hᵢwᵢ*`). So the `ω_{i,a}` are a basis of `H⁰(X, Ω¹)`;
   their number is `Σ_{i≥1}(δᵢ − 1) = g`, consistent with item 2. The dual-basis form at infinity, unverified in v1,
   is derived from Stichtenoth's Proposition 3.4.2 (b), Remark 3.4.4 and (4.37) in §10.9a.3 (1), in any perfect
   characteristic. The soundness proof uses only `a ≤ δᵢ − 2` (step 6) and the regularity of `wᵢ*` over `x_A` (HC6),
   not this item.

**Lemma C3 (the dual basis; replaces Euler's formula).** For `b ∈ K`, `Tr(b·wᵢ*) = coefᵢ(b)`. ∎ (Linear algebra.)

**Lemma C4 (trace and residues over an unramified fibre; PK′'s Lemma 4).** Assume HC6. For `ρ ∈ K`,
`res_{x=x_A}(Tr(ρ)dx) = Σ_{P over x_A} res_P(ρ dx)`.

*Proof.* `D(x_A) ≠ 0` makes `O ⊗ ℚ̄⟦t⟧` (with `x = x_A + t`) étale over `ℚ̄⟦t⟧`, so it is `ℚ̄⟦t⟧ⁿ` (Hensel for the
idempotents of `O/(x − x_A) ⊗ ℚ̄ = ℚ̄ⁿ`). Its `n` projections are the `n` embeddings `ι_P` of `K` into `ℚ̄((t))` over
`x ↦ x_A + t`, one per place over `x_A`, each with `t` a uniformizer. `Tr = Σ ι_P`, and residues sum. ∎ (This replaces
PK′'s branches of `F(x_A, y)`, which need not be simple at a singular point of the plane model.)

**Lemma C5 (tubes by idempotents; replaces the Hensel factorization, PK′'s Lemma 5).** Assume HC2 and HC5. Let
`Ô := O_(p) ⊗_{ℤ_(p)[x]} ℤ_p⟦t⟧` (`x ↦ x_A + t`), a finite free `ℤ_p⟦t⟧`-algebra with basis `wᵢ`. Write
`Ō/(x − x̄_A) = Π_j L̄_j` with `L̄_j` local Artinian, one per maximal ideal `Q̄_j` of `Ō` over `x̄_A`. Then:
- `Ô = Π_j Ô_j`, with `Ô_j` free of rank `r_j := dim_{𝔽_p} L̄_j` and `Ô_j ⊗ 𝔽_p⟦t⟧/(t) = L̄_j`;
- `j = 0` is `Ā`'s factor; by HC10, `r_0 = 1` and `Ô_0 = ℤ_p⟦t⟧`. Its projection `ι_0 : O_(p) → ℤ_p⟦s⟧` (`s = t`)
  sends `wᵢ ↦ Wᵢ(s)` with `Wᵢ(0) = a_i` (v2, review U1; v1 had only `≡`). Over `ℚ_p`, `ι_0` is the branch of `A`
  (Lemma C6′: the tube of `Ā` holds one place over each `t₀`, and `A` is in it).

*Proof.* Idempotents of `Ô/(p, t) = Ō/(x − x̄_A)` lift uniquely to `Ô`, in two steps (v2, review M6; this avoids the
`(p, t)`-adic completeness of `ℤ_p⟦t⟧`, which v1 left unverified):
1. lift `p`-adically to `Ô/(t) = O_(p)/(x − x_A) ⊗ ℤ_p`, which is finite free over the `p`-adically complete `ℤ_p`;
2. lift `t`-adically to `Ô`, which is free of finite rank over `ℤ_p⟦t⟧` and so `t`-adically complete.

Each step is Hensel's lemma for the idempotent equation (`IsAdicComplete.henselianRing` applied to `T² − T`, §10.9a.3
(2)), and uniqueness holds because the ideal lies in the Jacobson radical. HC10's `ε̄` is the idempotent of
`L̄_0 = 𝔽_p`.

`Wᵢ(0) = aᵢ`: `t ↦ 0` composed with `ι_0` is a homomorphism `χ : O_(p)/(x − x_A) → ℤ_p` reducing to `Ā`. Any
homomorphism `O_(p)/(x − x_A) ⊗ ℤ_p → 𝒪_{ℂ_p}` that reduces to `Ā` sends the lifted idempotent of `L̄_0` to an
idempotent reducing to 1, hence to 1, so it factors through the rank-one factor and is `χ`. A's homomorphism
`wᵢ ↦ aᵢ` is one such (HC5). ∎

*C5 is an existence lemma only* (v2, M6). The checker never needs `p`-adic idempotents: it reads `ε̄` (HC10) and HC9's
matrix over `k` (U1).

Lean: the GC/K layer has idempotent separators for places (`checkFibreK`'s separators, §3.1); whether a
lifting lemma exists is a C5 question.

**Lemma C6 (the reduced local rings; PK′'s Lemma 6).** Assume HC4. `Ā_j := Ō ⊗_{𝔽_p[x]} 𝔽_p⟦t⟧` restricted to factor
`j` is the completion of `Ō` at `Q̄_j`, a complete DVR (HC4: `Ō` is normal, so its localization at `Q̄_j` is a DVR),
free of rank `r_j = e_j f_j` over `𝔽_p⟦t⟧`; `Ō → Ā_j` is injective (`Ō` a domain, HC4; Krull); and
`v_t(N_j(a)) = f_j·v_{Q̄_j}(a)` for the module norm. *Proof:* PK′'s Lemma 6, with "smooth" replaced by "normal" and the
CRT by the idempotents of Lemma C5. ∎

**Lemma C6′ (the tube norm at a moving centre; PK′'s Lemma 6′). v2, over the places of `K ⊗ ℚ̄`** (v2 adopts the
restatement §10.9a.3 (3) proposed, recommended by the review, with its M5). Fix an extension `σ̄ : ℚ̄ → ℂ_p` of `σ`.
For `a ∈ O_(p)` let `N_j(a) := det(a | Ô_j) ∈ ℤ_p⟦t⟧`. For `t₀ ∈ 𝔪`:
- if `t₀ ∈ σ̄(ℚ̄)`: `ord_{t₀} N_j(a) = Σ ord_P(a)` over the places `P` of `K_{ℚ̄} := K ⊗ ℚ̄` with
  `σ̄(x(P)) = x_A + t₀` in tube `j`;
- if `t₀ ∉ σ̄(ℚ̄)`: `ord_{t₀} N_j(a) = 0`.

A place `P` of `K_{ℚ̄}` with `σ̄(x(P)) − x_A ∈ 𝔪` is **in tube `j`** if the homomorphism
`O_(p) → 𝒪_{ℂ_p} → 𝔽̄_p`, `b ↦ σ̄(b(P)) mod 𝔪`, factors through `L̄_j`. Each `wᵢ` is integral over `ℤ_(p)[x]` by HC2,
so `σ̄(wᵢ(P)) ∈ 𝒪_{ℂ_p}`; the map kills `p` and `x − x̄_A`, so it factors through exactly one `L̄_j`.

*Proof.* Write `a ≠ 0` (for `a = 0` both sides are `∞`).
1. *Transcendental `t₀`.* The norm of `Ô` over `ℤ_p⟦t⟧` is the product of the factor norms, and it is the base change
   of `Norm_{K/ℚ(x)}`. So `Π_j N_j(a) = Norm(a)(x_A + t)`, with `Norm(a) ∈ ℚ[x]` nonzero. If `t₀ ∉ σ̄(ℚ̄)`, then
   `Norm(a)(x_A + t₀) ≠ 0`, so no `N_j(a)` vanishes at `t₀`. This needs no places of `K ⊗ ℂ_p`.
2. *Algebraic `t₀`: normality from the certificate.* Take a number field `L ⊂ ℚ̄` containing `σ̄⁻¹(x_A + t₀)` over
   which every place over that point has degree one. `F` stays irreducible over `L(x)` (HC1: absolutely
   irreducible), so `K_L := K ⊗ L` is a field. The `checkMax` certificate mapped to `L` passes over `L` (§10.7 (c)'s
   lemma, the injective case), and `checkMax` is sound over any field (§10.9a.2). So `O ⊗ L` is the integral closure
   of `L[x]` in `K_L`, a Dedekind domain.
3. *The completion.* The completion of `O ⊗ L` along `x = σ̄⁻¹(x_A + t₀)` is `Π_P Ô_P` over the places `P` above
   it. (Standard for a Dedekind domain finite over `L[x]`; not checked against a source. It is planned as a Lean lemma
   in C5, not cited.) Each `Ô_P` is the valuation ring of `K_L`'s `P`-adic completion, `L((π))` (Stichtenoth,
   Theorem 4.2.6, p. 164, degree-one places, read on the page image). **M5's argument** replaces v1's `e`-th-root
   normalization: over `L⟦u⟧` (`u := x − x_A − t₀`) the minimal polynomial of `π` is Eisenstein (`f = 1`, totally
   ramified of index `e_P`). It stays Eisenstein over `ℂ_p⟦u⟧`, and an Eisenstein extension of a DVR is a DVR, free
   of rank `e_P`. So `Ô ⊗ ℂ_p⟦u⟧ = Π_P ℂ_p⟦u⟧[π]/(Eisenstein)`, each factor a DVR.
4. *Tubes and the norm.* The re-centred idempotent of `Ô_j` is integral and congruent to the indicator of `L̄_j`, so it
   is 1 exactly on the `P` in tube `j`. The norm formula is then PK′'s. ∎

No smoothness: PK′ used it only to identify the completion with `Π Ô_P`. *Use in step 2:* only for `φ`, whose zeros
and poles (`E` and `A`) are `ℚ̄`-places, and Lemma C7's Weierstrass count in `𝔪` sees only the zeros of the
`N_j(φ)`, which by item 1 are all in `σ̄(ℚ̄)`. v1 stated the lemma over the places of `K ⊗ ℂ_p`; that needed normality
of `O ⊗_ℚ ℂ_p` under a transcendental base change, which v2 no longer uses.

*Extension to `K`* (PK′'s re-check N2): for `c ∈ O` nonzero, `N_j(c) ≠ 0` (item 1: `Π_j N_j(c) = Norm(c)(x_A + t) ≠ 0`).
So `N_j` extends to `Kˣ`, and the formula holds with zeros minus poles.

**Lemma C7 (Weierstrass).** PK′'s Lemma 7, unchanged.

**Lemma C8 (check (i) by two norms; PK′'s Lemma 8).** Let `θ ∈ O_(p)` be a **separator** for `Ā`: `θ̄ − θ̄(Ā)` is a unit
on `Π_{j≠0} L̄_j` (witness: its inverse there). Let `u_x(T) := Π_{P∈E}(T − x(P))` and `u_θ(T) := Π_{P∈E}(T − θ(P))`.
If both are in `ℤ_(p)[T]` with `ū_x = (T − x̄_A)^d` and `ū_θ = (T − θ̄(Ā))^d`, then every point of `E` is affine and in
`A`'s tube. *Proof:* `x(P)` is integral, so `P` is affine and reduces into the fibre over `x̄_A`, into some tube `j`. If
`j ≠ 0`, `θ − θ(A)` is a unit there, so `θ(P) − θ(A)` is a unit of `𝒪_{ℂ_p}`, against `ū_θ`. ∎ In PK′, `θ = y` (Lemma 8);
at a singular point of the plane model `y` does not separate the branches, so `θ` is a witness. The converse and H8's
reading (`E = d·A` iff both norms are exact `d`-th powers over ℚ) hold as in PK′. H8's reading is sound without separation
(if a norm is not an exact `d`-th power, `E ≠ d·A`); separation in characteristic 0 is needed only for the converse,
and it follows from HC10 and the witness, not from HC6 (v2; review §3): tube 0 holds only `A` over `t₀ = 0`, so every
other place over `x_A` is in a tube `j ≠ 0`, where `θ(P) − θ(A)` is a `p`-adic unit.

*The separator exists* (v2, review G2; used by §10.7 (c)). Let `θ ∈ O` lift the idempotent of `A`'s factor of the
étale `ℚ`-algebra `O/(x − x_A)` (HC6; `O → O/(x − x_A)` is onto). Then `θ(A) = 1` and `θ(P) = 0` at the other places
over `x_A`. For every `p` outside a finite set (the primes in the denominators of `θ`'s coordinates, and those dividing
the numerator of `D(x_A)`), `θ ∈ O_(p)`, the fibre stays étale mod `p`, `θ̄` reduces to the idempotent of `Ā`'s
factor, and `θ̄ − θ̄(Ā) = θ̄ − 1 = −1` on `Π_{j≠0} L̄_j`: a unit, with inverse `−1`.

**Lemma C9 (the differentials on `A`'s disc).** Let `e_0 = Σ εᵢ·wᵢ` be the idempotent of `Ô_0` (Lemma C5),
`εᵢ ∈ ℤ_p⟦t⟧`. Then `ι_0(wᵢ*) = εᵢ(s)`. In particular every `ω_{i,a}` is integral on `A`'s disc:
`ω_{i,a} = (x_A + s)ᵃ·εᵢ(s)·ds`.

*Proof.* `D(x_A + t) ≠ 0` in `ℤ_p⟦t⟧`: `D ≠ 0` as a polynomial (characteristic 0, separable), and `D ∈ ℤ_(p)[x]` by
HC2 (`Tr(wᵢw_j) = Σ_k c_{ijk}Tr(w_k)` and `Tr(w_k) = Σ_l c_{kll}`), so `D(x_A + t)` is a nonzero element of `ℤ_(p)[t]`
(v2, review M4; v1 cited HC6 here, which is not needed). So `wᵢ* ∈ D⁻¹O` maps into `Ô ⊗ Frac ℤ_p⟦t⟧ = Π_j (Ô_j ⊗ Frac)`, and
the trace of `Ô` is the sum of the traces of the `Ô_j` (it is the base change of `Tr_{K/ℚ(x)}`). So
`Tr(wᵢ*·e_0) = Tr_{Ô_0}(π_0(wᵢ*)) = π_0(wᵢ*)` (rank 1), and `Tr(wᵢ*·e_0) = Σ_k ε_k Tr(wᵢ* w_k) = εᵢ`. ∎ This replaces
PK′'s "`1/F_y(A)` is a `p`-unit" (H10) and needs no condition on `D` at `p`. **C9 uses only HC2, HC5 and HC10**; HC6 is
used only in Lemma C4 and for step 6's poles (and to define HC9's matrix over `k`, U1).

### 10.4 The proof (PK′'s steps 1–7, with the replacements)

Suppose `N·X_E = div φ`, `φ ∈ Kˣ`.

**Step 1.** `ψ := (x − x_A)^{Nd}·φ` has no affine pole (all of `E` and `A` are affine), so `ψ ∈ O` (Lemma C1). At each
`P` over `∞`, `ord_P((x − x_A)^{Nd}) = −Nd·e_P` and `φ` is regular, so `cdeg(ψ) ≤ Nd` (Lemma C2):

`deg bᵢ ≤ Nd − δᵢ` for `ψ = Σ bᵢwᵢ`.   (1C)

Scale `φ` by a power of `p` so that every `bᵢ ∈ ℤ_(p)[x]` and not all vanish mod `p`. Then `ψ̄ ≠ 0` in `Ō`.

**Step 2.** For each tube `j` (Lemma C5): `N_j(ψ) = t^{Nd·r_j}·N_j(φ)` (`N_j(t) = t^{r_j}`). By HC7 and Lemma C6′, the
zeros minus poles of `N_j(φ)` on `𝔪` count `Σ_{P ∈ T_j} ord_P(φ)`: in `T_0` this is `Nd − Nd = 0` (the zeros `N·E` and
the pole `Nd·A`); in `T_j`, `j ≠ 0`, `φ` has no zeros or poles. So `N_j(ψ) ∈ ℤ_p⟦t⟧` has exactly `Nd·r_j` zeros in `𝔪`.
Reducing (norms commute with base change; `ψ̄`'s image in `Ā_j` is nonzero by Lemma C6's injectivity), Lemma C7 gives
`v_t(N̄_j(ψ̄)) = Nd·r_j`, and Lemma C6 gives `v_{Q̄_j}(ψ̄) = Nd·e_j = v_{Q̄_j}(t^{Nd})`.   (2C)

**Step 3.** By (2C), `t^{Nd}` divides `ψ̄` in every `Ā_j`, hence in `Ō ⊗ 𝔽_p⟦t⟧ = Π_j Ā_j`, which is free on the `w̄ᵢ`.
Comparing coordinates: `t^{Nd} ∣ b̄ᵢ(x̄_A + t)` for every `i`.   (3C)

**Step 4.** By (1C), `deg b̄ᵢ ≤ Nd − δᵢ < Nd` for `i ≥ 1` (HC1: `δᵢ ≥ 1`), so (3C) forces `b̄ᵢ = 0`; and
`b̄_0 = c̄·(x − x̄_A)^{Nd}` with `c̄ ≠ 0`. With `c ∈ ℤ_(p)` the coefficient of `x^{Nd}` in `b_0`:

`ψ/c ≡ (x − x_A)^{Nd}·w_0 = (x − x_A)^{Nd} (mod p)`, coordinatewise in the basis `w`.   (4C)

This is where `δᵢ ≥ 1` for `i ≥ 1` is used: it is exactly "the only functions without poles are the constants"
(Lemma C2′ item 1), and it is the class C form of PK′'s `deg coef_k(ψ) ≤ Nd − k`.

**Step 5.** On `A`'s branch `ι_0` (Lemma C5; `x = x_A + s`): every `ι_0(wᵢ) ∈ ℤ_p⟦s⟧`, so (4C) gives
`ψ′ := ι_0(ψ/c) = s^{Nd} + p·B(s)`, `B ∈ ℤ_p⟦s⟧`. `T_0` is `A`'s disc (`r_0 = 1`), and the rest is PK′'s step 5
verbatim: `ψ′ = u·W^N` with `u ∈ ℤ_p⟦s⟧ˣ` and `W(s) = u_x(x_A + s)`, so `φ/c = u·W^N/s^{Nd}` with
`u·W^N = s^{Nd} + p·B′`: TA's `Disc.Hyp.spec` with `Z = W^N`, `D = s^{Nd}`.

**Step 6 (the residue step, by the dual basis).** For `ω = ω_{i,a}` and `k ≥ 1`, let `η := ω·(φ/c − 1)ᵏ`,
`Ψ_k := (ψ/c − (x − x_A)^{Nd})ᵏ ∈ O`, and `ρ := xᵃ·wᵢ*·Ψ_k/(x − x_A)^{kNd}`, so `η = ρ dx`.
- *Poles over `x_A`.* `(φ/c − 1)ᵏ` has its only pole at `A`. `wᵢ*` is regular at every place over `x_A`: `D(x_A) ≠ 0`
  (HC6), so the trace form is unimodular at `x_A` and `wᵢ* ∈ O ⊗ ℚ[x]_{(x−x_A)}`. So `ρ dx` has no pole over `x_A`
  except at `A`.
- *Lemma C4:* `res_A(η) = res_{x=x_A}(Tr(ρ) dx)`. *Lemma C3:* `Tr(ρ) = xᵃ·β/(x − x_A)^{kNd}`, `β := coefᵢ(Ψ_k)`.
- *Degree:* `cdeg(ψ/c − (x − x_A)^{Nd}) ≤ Nd` (Lemma C2, both terms), so `cdeg(Ψ_k) ≤ kNd` and `deg β ≤ kNd − δᵢ`.
  So `deg(xᵃβ) ≤ kNd − 2`, and the coefficient of `(x − x_A)^{kNd−1}` is `0`: `res_A(η) = 0`.

As in PK′, this uses neither a residue theorem on `X` nor the global holomorphy of `ω` (only `a ≤ δᵢ − 2` and
regularity over `x_A`). `s = x − x_A` in both TA and Lemma C4, so no change of uniformizer.

**Step 7.** Lemma C9 makes every `ω_{i,a}` integral on `A`'s disc in `s`. TA (steps 5, 6) gives `Λ_ω(X_E) = 0` for every
listed `ω`; LL gives `Λ ≡ M·δ (mod p^{μ+1})` with `μ ≥ 1` (HC7); HC9 and T6 give `δ = 0`, so `W = s^d` and `E = d·A`,
against HC8. ∎

### 10.5 What changes from PK′, in one table

| PK′ (smooth plane) | CK′ (normalization) | where |
|---|---|---|
| Lemma 1: smooth ⇒ `k[x, y]/(F)` normal | `checkMax` ⇒ `O = ⊕ ℚ[x]wᵢ` | C1 |
| power basis `yᵏ`, `cdeg = max(deg b_k + k)`; needs H2 (`F_n` squarefree) | basis normal at infinity, `cdeg = max(deg bᵢ + δᵢ)`; no condition at infinity beyond the certificate | C2 |
| Euler: `Tr(b/F_y) = coef_{n−1}(b)` | dual basis: `Tr(b·wᵢ*) = coefᵢ(b)` | C3 |
| `ω_h = h·dx/F_y`, `deg h ≤ n − 3` | `ω_{i,a} = xᵃwᵢ*dx`, `a ≤ δᵢ − 2` | C2′, C9 |
| Hensel factors `R_j` of `F(x_A + t, y)` | idempotents of `O_(p) ⊗ ℤ_p⟦t⟧` | C5 |
| `N_j = Res_y(R_j, ·)` | `N_j = det(· | Ô_j)` | C6, C6′ |
| H4: `F̄` smooth projective | HC4: the integral basis reduces to an integral basis, constants stay constants (Trager's good reduction) | C6, §10.7 |
| H6: `F(x_A, y)` squarefree | HC6: `D(x_A) ≠ 0` | C4 |
| H10: `F̄_y(Ā) ≠ 0` | HC10: `Ā`'s tube has rank one; `ωᵢ` on the disc from the idempotent's coordinates | C5, C9 |
| Lemma 8 with `y` | Lemma 8 with a separator `θ` (a witness) | C8 |
| TA, LL, T6, Lemma 7 | unchanged | — |

### 10.6 Degenerate settings (pre-sign-off checklist item 2, for the paper argument)

| setting | what happens |
|---|---|
| `g = 0` (all `δᵢ ≤ 1`) | no `ω`; HC9 needs `d ≤ g = 0`, impossible: vacuous (correct: on a genus-0 curve every degree-0 divisor is principal). Machine-checked (v2, M10) on the nodal cubic `y² = x²(x + 1)`: `w = (1, y/x)`, `D = 4(x + 1)` squarefree, `δ = (0, 1)` (`δ₁ = 0` not integral at `∞`), local discriminant at `∞` of order 1, `g = 0` = Riemann–Hurwitz, no `ω_{i,a}`; control `δ = (0, 0)` fails Lemma C2′ item 1's count (`~/scratch/adr65/c0/m10/m10.gp`, `.out`, rc = 0) |
| `g = 1` | one `ω`, `d = 1`: the kernel of reduction of an elliptic curve is torsion-free for `p` odd, unramified — the sanity check, as in PK′ |
| `F` smooth | CK′ = PK′ (§10.2 remarks) |
| `A` over a node of the plane model | allowed: `A` is one branch, unramified (HC6); HC10 holds if the two branches stay apart mod `p`; `θ` separates them (`y` does not) |
| `A` over a cusp, or any ramified `A` | HC6 fails: refuse; another base point (the analogue of PK′'s y-chart, not covered). HC10 refuses it independently |
| `A` unramified, but **another place over `x_A` ramified** (a cusp or a vertical tangent elsewhere on `x = x_A`, or a ramified branch through `A`'s own node) (v2, review M2) | HC6 restricts the whole fibre: refuse; another base point |
| `A ∈ supp E` (PK′'s review M1) (v2, review M10) | allowed, verbatim as in PK′: step 2 counts `N·E − Nd·A` in tube 0 with multiplicity, and HC8 excludes only `E = d·A` |
| a point of `E` over a singular point | allowed: places are points of `X`, and Lemma C8 reads them through `θ` |
| `p` such that the reduced basis is not maximal (v1 said "`p` dividing the conductor", which needs a definition; v2, review §7), or where the basis stops being integral mod `p` | HC4's reduced certificate fails: another prime. Trager: good reduction at all but finitely many `p` (p. 66) |
| `p ≤ n`, or **wild ramification** in a tube `j ≠ 0` (`p ∣ e_j`) (v2, review M10) | soundness unaffected: `checkMax` is sound in any characteristic (§10.9a.2), and Lemma C6's norm formula `v_t(N_j a) = f_j·v(a)` needs no separability. Only completeness may lose these finitely many primes |
| `D(x_A) ≡ 0 (mod p)` but `≠ 0` | allowed by HC6; HC10 may still hold (another branch over `x̄_A` may ramify mod `p`: a ramified tube `j ≠ 0` is allowed, as in PK′) |
| `deg F > n` (not "`deg_y F = deg F`") | allowed: PK′ needed it for Lemma 2's form at infinity; Lemma C2 uses the certificate instead. Machine-checked on `Y³ + xY − x⁷ − 1` (§10.9a.4, E1) |
| `w_0` a constant `≠ 1` | normalized by Lemma C2′ item 1. v2 correction: `checkMax` does **not** require `w_0 = 1` (it checks only that `1` is in the span, via `c.one`; `Risch/GC/Defs.lean`, `checkMaxAt` (c0)); HC1's inspection (`num_0 = [1]`, `den_0 = 1`) does. The `m10.gp` row `w_0 = 2` is rejected by that inspection, and replacing `w_0` by `1 = w_0/2` keeps the span |
| zero or trivial witnesses: `ε̄ = 0`, `θ` constant | `ε̄ ≠ 0` is part of HC10; a constant `θ` fails the separator check unless there is one tube |
| `Ō` not a domain (`F̄` reducible) | HC4 fails; Lemma C2′ item 1 over `𝔽_p` (one `δ̄ᵢ ≤ 0` and normality) would in fact force a domain: an idempotent of `Ō` is integral at infinity, so it is a constant. v2: this is the stated route (§10.7 (c), "the domain"), with a reduced-algebra soundness lemma as C5's obligation |

### 10.7 What completeness consumes (PK′'s §2.12 (a)–(d), for the normalization)

Not needed for soundness. Assigned to C5.
- **(a) The `ω̄_{i,a}` are a basis of `H⁰(X̄, Ω¹)` and HC9 ⇔ `ℓ(dĀ) = 1`.** Under HC4 the reduced model
  `Spec Ō ∪ Spec Ō_∞` is a smooth proper geometrically irreducible curve of genus `g` over `𝔽_p` (normal over a perfect
  field ⇒ smooth; Lemma C2′ over `𝔽_p` with the same `δᵢ`). `K̄/𝔽_p(x)` is separable (the reduced certificate has
  `det T̄ ≠ 0`), so Lemma C2′ item 3 holds over `𝔽_p` with `w̄ᵢ*` = the reduction of `wᵢ*` (Dedekind's
  different–differential relation holds for separable extensions over a perfect field: Stichtenoth (4.37), p. 178,
verified, §10.9a.3 (1)).
  The reduction of `wᵢ*` is the dual basis of `w̄` because `T̄` is invertible over `𝔽_p(x)`. The reduced Taylor matrix
  is read from the reduced idempotent (Lemma C9 mod `p`), and equals `σ(M) mod p` (U1). Then (a) is PK′'s Riemann–Roch
  argument verbatim.
- **(b) The constructed `E` is affine.** A place over `∞` reduces into the fibre at infinity of the model (`z` is in
  its maximal ideal). So check (i)'s affineness is automatic, as in PK′.
- **(c) The prime search terminates (number fields).** Each condition is "finitely many nonzero elements of `k` are
  `p`-units" or "polynomial identities over `ℤ_(p)` reduce":
  - the `p`-integrality of the model and of the certificates' data (HC2);
  - the reduced certificates check (**G1**, below);
  - HC10's `ε̄`: for `p` not over the numerator of `D(x_A)`, the fibre stays étale and `Ā`'s tube has rank one;
  - a separator `θ` (**G2**: the lift of `A`'s idempotent, Lemma C8);
  - `det M_g` for `A` non-Weierstrass in characteristic 0.

  Degree-one primes: the library's `degOnePrimeNF`, as in PK′.

  **G1, one C5 lemma: `checkMax` commutes with ring maps** (v2, review G1). *Statement (planned):* let `f` be either the
  reduction `ℤ_(p) → 𝔽_p` applied to a curve, basis and certificate whose data are `p`-integral, or an injective field
  map `ℚ → L`. If `f` keeps every element of the list below nonzero, then `checkMaxAt C B c = true` implies
  `checkMaxAt (f C) (f B) (f c) = true`, and the same for `checkMax`. (The injective case is §10.9a.3 (3)(b)'s
  companion; for it the list is automatic.) *The list, read from `checkMaxAt`/`checkMax` in `Risch/GC/Defs.lean`
  (lines 249–297 at this commit)*, condition by condition (`c.p` is the certificate's squarefree polynomial, not the
  prime `p`):
  - (c0): `C.Valid` and the length tests `B.num.length = n`, `B.den.length = n`, `(num j).length ≤ n` are structural:
    `lget`, `ladd`, `lscale`, `lmul` and `leqN` produce or test list lengths independently of the coefficient values
    (read from their definitions, lines 50–61). **Nonvanishing: each `den_j`, and `det(num)`** (the `!= 0` tests);
  - (c0) `1` in the span, (c1) closure, (c2) `det T = a·w`, `a·a₂ = c.p^e`, the two Bézout identities, (c3) the Smith
    identities, (c5) the `Cw` and `ΨΦ = 1 + c.p·R` identities: equalities of polynomial expressions built by `+`, `·`,
    `−`, `derivative` and `yreduce` (reduction modulo the monic `F`, which commutes with ring maps). Preserved by any
    ring map; no nonvanishing needed;
  - (c4): `x % c.p == 0`, a remainder by `c.p`. Over `ℚ`, `x = q·c.p`. **Nonvanishing: `lc(c.p)`**: if `f(lc c.p) ≠ 0`
    (and `lc(c.p)` a `p`-unit in the reduction case) the division stays `p`-integral, so `f(x) = f(q)·f(c.p)` and
    `f(x) % f(c.p) = 0`;
  - `checkMax`'s extra tests: `c.w.natDegree = 0` is preserved; **nonvanishing: `w`** (`c.w != 0`).

  So the list is `den_0, …, den_{n−1}`, `det(num)`, `lc(c.p)`, `w`, for the finite certificate and the same four kinds
  for the certificate at infinity. v1's list (§10.7 (c) v1: "`w`, the denominators, `det`, the leading coefficient of
  `c.p`") came from a reading of the checker and agrees. In the reduction case the lemma also needs every certificate
  datum `p`-integral, which is HC2 extended to the certificate (all of `B` and `c`). The lemma is to be proved in C5
  against the code, not against this list. The **reduced certificate is then itself a valid certificate over `𝔽_p`**,
  and `checkMax` is sound over `𝔽_p` after §10.9a.2's 25-line change (`[CharZero]` is used only for separability, and
  `w ≠ 0` gives it).

  **The domain, by the `δ`-count** (review §4, adopted as the stated route; it replaces the open question in §10.6's
  last row). If both reduced certificates check, then `Ō ∩ Ō_∞` has `𝔽_p`-dimension `Σ_{δᵢ≤0}(1 − δᵢ) = 1` (Lemma C2′
  item 1 over `𝔽_p`, same `δᵢ`). An idempotent of `Ō` is integral at infinity, so it lies in `Ō ∩ Ō_∞ = 𝔽_p` and is
  0 or 1: `Ō` has no non-trivial idempotent and, being reduced and normal, is a domain. Base change to `𝔽̄_p` keeps both
  certificates valid (G1, injective case), so the same count gives geometric irreducibility. No separate irreducibility
  certificate is needed. *Proviso, a C5 obligation:* this uses the reduced-`checkMax` soundness for a reduced algebra
  that is not known to be a field; `span_eq_integralClosure` is stated for `FF C`, a field. C1's draft (§11 on branch
  `adr65-c1`, 1928f6bc, not merged; its L2, `span_eq_integralClosure_red`) needs the same generalization, so one lemma
  serves both.
- **(d) Reduction respects linear equivalence** on the smooth proper model over `ℤ_(p)` glued from `O_(p)` and the
  chart at infinity (flat: free modules; proper: finite over `ℙ¹`; smooth: flat with smooth fibres). Standard; PK′'s
  (d). **The chart at infinity** (v2, review M12; §10.1 defines `O_∞` over the local ring `ℚ[z]_{(z)}`, which is not
  a chart over `ℤ_(p)`) is `⊕ ℤ_(p)[z]·z^{δᵢ}wᵢ`:
  - it is a ring by HC2's table at infinity;
  - it is integral at every finite `z ≠ 0`, because `wᵢ ∈ O`;
  - it agrees with `O_(p)` over `x ≠ 0, ∞`: inverting `z` gives `⊕ ℤ_(p)[x, x⁻¹]·wᵢ` on both sides.

### 10.8 New mathematics against PK′ (for the estimate; no Lean in C0)

- Lemma C2 (degree at infinity from a normal-at-infinity basis): small, given the local certificate at `t`.
- Lemma C2′ items 1–2: moderate (Riemann–Roch dimension counts on the basis); item 3: the different, **larger**.
- Lemma C3: trivial. Lemma C4: the étale case of PK′'s Lemma 4, through idempotents (no `F_y`).
- Lemma C5: idempotent lifting over `ℤ_p⟦t⟧` (finite algebras over a complete local ring).
- Lemmas C6, C6′: PK′'s, with normality from the certificate instead of smoothness. v2: C6′ needs the certificate
  over a number field (G1's injective case), the completion of a Dedekind domain at a point as the product over the
  places above it (a planned Lean lemma), and M5's Eisenstein argument; no transcendental base change.
- G1's lemma (`checkMax` commutes with ring maps keeping the list nonzero) and the reduced-algebra soundness for the
  domain route (§10.7 (c)), shared with C1's L2.
- Lemma C8: the separator check (small). Lemma C9: the dual-basis component on a rank-one factor (small).
- Theorem CK′ over `k`: PK′'s §2.1a, verbatim.

### 10.9a Evidence gathered (2026-12-12): one nodal quartic, `A` on the node

Harness `~/scratch/adr65/c0/s1.gp`–`s4.gp` (PARI/GP, exact over ℚ and `ℚ(√−3)`, series to `O(x²⁵)`); output
`s4.out` (`rc = 0`). Run without the lock (correctness, not timing).

*The curve.* `F = y⁴ + x³y + 2x⁴ + 3y² − 3x² + x³`: irreducible over `ℚ(x)`; `disc_y F = x²·q(x)` with `q` irreducible
of degree 10, `q(0) ≠ 0`; top form squarefree. So the plane model has exactly one singular point, an ordinary node at
the origin with tangents `y = ±x`, and is smooth at infinity. M4 (class P) does not cover it.

*The basis.* `w = (1, y, y², (y³ + 3y)/x)`, `δ = (0, 1, 2, 2)`.

| check | result |
|---|---|
| `w₃` integral (its characteristic polynomial over `ℚ[x]`) | yes |
| `D = det Tr(wᵢw_j) = q`, squarefree, so `O = ⊕ ℚ[x]wᵢ` is maximal | yes |
| normal at infinity: each `z^{δᵢ}wᵢ` integral at `∞`, and `deg D = 10 = 2Σδᵢ` (unit discriminant at `∞`) | yes |
| genus: Trager's `deg D/2 − n + 1 = 2` = Lemma C2′'s `Σ_{i≥1}(δᵢ − 1) = 2` | yes |
| branches over `x = 0`: `A` (`y = x + …`, by the blow-up `y = x·u`, `u(0) = 1`), `B` (`u(0) = −1`), `C, D` (`y(0) = ±√−3`); residuals `O(x²⁵)` or better | yes |
| `wᵢ(A) = (1, 0, 0, 3)` | — |
| **Lemma C9**: `ι_A(wᵢ*) = εᵢ` (the idempotent of `A`'s factor, solved from all four branches) | equal to `O(x²⁴)`, all `i` |
| `εᵢ` rational, and in `ℤ_p⟦s⟧` at `p = 5, 7, 11`; **not** at `p = 3`, where `±√−3 ≡ 0` collides with the node and `A`'s tube has rank `> 1` (HC10 fails, as it should) | yes |
| **Lemma C3**: `Tr(b·wᵢ*) = coefᵢ(b)` on a test element, coordinates computed without the trace | yes |
| `ℓ(mA)` (functions `g/xᵐ`, `cdeg g ≤ m`, vanishing to order `m` on `B, C, D`) = Riemann–Roch `m − 1` for `m = 2..7`; `ℓ(2A) = 1` (`A` not Weierstrass) | 6 of 6 |

*Principal controls* (`φ = 1 + p·h`, `h ∈ L(mA)` nonconstant, `ψ = xᵐφ`; `p ∈ {5, 7, 11}`, `m ∈ {5, 7}`: 6 rows):

| check | step | result |
|---|---|---|
| (1C): `deg bᵢ ≤ m − δᵢ` | 1 | 6 of 6 |
| (4C): `ψ − xᵐ ≡ 0 (mod p)` coordinatewise | 4 | 6 of 6 (trivial on honest inputs, as in PK′) |
| the branch residue `res_A(xᵃ ι_A(wᵢ*)(φ − 1)ᵏ ds)` equals the dual-basis route `[x^{km−1}] xᵃ coefᵢ((ψ − xᵐ)ᵏ)` (Lemmas C3 + C4), `k = 1..3`, all `i`, `a ≤ max(0, δᵢ − 1)` | 6 | 108 of 108 |
| holomorphic `ω_{i,a}` (`i = 2, 3`, `a = 0`): residue `0` | 6 | 36 of 36 |
| non-holomorphic (`a = δᵢ − 1`, and `i = 0, 1`): residue nonzero (non-vacuity) | 6 | 66 of 72 |

*Negative controls.*
- **N1, a basis not normal at infinity** (`w₃′ = w₃ + x·w₂`, same claimed `δ`): the integrality-at-infinity test rejects
  `w₃′` (`z²w₃′` is not integral at `∞`), and the "holomorphic" forms built from its dual basis have nonzero step-6
  residues (2 of 6). So step 6's bound genuinely depends on normality at infinity.
- **N2, `y` as the separator at the node**: `y(A) = y(B) = 0`, so `y − y(A)` is not a unit on `B`'s tube and Lemma C8's
  separator check rejects it; `w₃` separates (`w₃(A) − w₃(B) = 6`, `w₃(A) − w₃(C) = 3`, units for `p ≥ 5`).

*What this does not test.* Lemma C6′ directly (Newton polygons of `N_j(a)` against the actual zeros, per tube), a
cuspidal or non-plane-smooth-at-infinity curve, `n ≥ 5`, a second curve, a ramified tube `j ≠ 0`, and anything mod `p`
beyond integrality (the reduced certificates of HC4). As in PK′, the principal controls are almost trivial on steps
1–4; the informative rows are Lemma C9, the residue routes and the two negative controls. (Most of this is covered by
§10.9a.1, added 2026-12-13.)

#### 10.9a.1 The rest of §10.9's numerics (2026-12-13)

**Harness.** PARI/GP, in `~/scratch/adr65/c0/`:
- helpers: `lib.gp`;
- drivers: `c6nodal.gp`, `cusp.gp`, `quint.gp`, `ramtube.gp`, `forge5.gp`, each with a matching `.out` file.

Every output line reads `PASS`, `FAIL` or `INFO`. All five runs exit with rc = 0, and the five totals lines read 52/0,
71/0, 69/0, 55/0 and 11/0: **258 checks pass and none fail**. These counts were re-read from the `.out` files. The runs
used no lock (correctness, not timing). The scripts were written and run by a sub-agent of this session; the counts
below were checked against its output files, but not every script line was re-read.

**How Lemma C6′ is tested.**
1. Decompose `Ō/(x − x̄_A)` into local factors. Each factor's locality is checked on random elements.
2. Lift the idempotents by `e ← 3e² − 2e³` over `(ℤ/p⁴⁰)⟦t⟧/(t³⁰)`, and check `e² = e`, `e_l e_m = 0` and `Σ e = 1`.
3. Compute `N_j(a) = det(M_a e_j + 1 − e_j)`, and check that `Π_j N_j` is the full norm.
4. Read the Newton polygon of each `N_j` up to its Weierstrass degree, as a multiset of (valuation, count).
5. Find the actual zeros independently:
   - factor `Norm(a)` over ℚ;
   - for each factor, build a number field and keep the primes `𝔓` with `v_𝔓(x₀ − x_A) > 0`;
   - compute `wᵢ(P)` from `θ = λ`;
   - put `P` in tube `j` iff `Σ ē_{j,i}·wᵢ(P) ≡ 1 (mod 𝔓)`.
6. Compare the two multisets, tube by tube.

**The curves.**

| curve | singularity | basis, `δ` | `g` | `A` |
|---|---|---|---|---|
| nodal quartic of §10.9a | node at 0 | as above | 2 | `x_A = 0` (on the node) |
| **cuspidal quartic** `Y⁴ + x³Y + x⁴ + Y² − x³`, non-cyclic | ordinary cusp at 0 (lowest terms `Y² − x³`), the only singular point | `(1, y, y², (y³ + y)/x)`, `δ = (0,1,2,2)`; `D = x·q₉` squarefree (maximal); normal at infinity (`deg D = 10 = 2Σδ`) | 2 both ways | `(1, 0)`, `D(1) = −31` |
| **`n = 5`** `Y⁵ + x⁴Y + 2x⁵ + (Y² − x²)(3 + Y) − 4x³` | node at 0 | `(1, y, y², y³, y(y³ + y + 3)/x)`, `δ = (0,1,2,3,3)`; `D` squarefree, degree 18 | 5 both ways | `(1, 1)` |

**Results.**

| check | result |
|---|---|
| **Lemma C6′, per tube** (honest) | **78 of 78 match**: nodal quartic 23 (p = 5, 7, 11, `A` and `B` tubes over the reduced node; `a = y − 2` at p = 7 gives two zeros of valuation 1/2 in C's tube); cusp 20 (`x_A = 1`, and over the cusp itself, a ramified rank-2 tube; slopes 1/3, 1/2, 2/3, 4/3); quintic 20 (over the node and at `x_A = 1`); ramified tubes 15 (below) |
| cusp: Lemma C9 (to `O(s²⁵)`), C3, `ℓ(mA)` = Riemann–Roch for `m = 2..7`, HC10 witness, `εᵢ ∈ ℤ_p⟦s⟧` at p = 5, 7, 11 | all pass |
| cusp principal controls (p = 5, 7, 11; m = 5, 7) | (1C) and (4C) 6/6; residue routes agree 108/108; holomorphic residues 0 in 36/36; non-holomorphic residues nonzero in 63/72 |
| quintic: Lemma C9 (to `O(s⁴⁰)`), C3; `ℓ(mA) = 1,1,1,1,2,3,4,5,6` for `m = 2..10` (`A` not Weierstrass); HC10 at p = 5, 11 | all pass |
| quintic principal controls (p = 5, 7; m = 7, 9) | residue routes agree 120/120; holomorphic residues 0 in 60/60; non-holomorphic residues nonzero in 56/60 |
| **ramified tube `j ≠ 0`** | cusp, p = 31 (`31 ∥ D(1)`): HC4 holds with `D̄` squarefree; tubes `[e, f] = [1,1], [2,1], [1,1]`; `A` has rank 1; `εᵢ ∈ ℤ₃₁⟦s⟧`; C6′ 3/3. The test element puts only one zero in the ramified tube. Quintic: p = 67, an `e = 2` tube, C6′ 4/4; p = 5, C6′ 5/5; p = 13, C6′ 3/3, two zeros of slope 1/2 in the ramified tube. HC4 is **not** certified at p = 13, so that row tests C6′ only |

**Negative controls.**

| control | outcome |
|---|---|
| (a) the **equation order** `ℤ[x, y]/(F)` at the node, p = 5 | its tubes have ranks `[2, 2]`, so `A` has no rank-one tube and the HC10 witness fails; the tube containing `A` counts `A`'s zero and `B`'s zero together (`[1, 2]` against the normal order's `[1,1]`, `[1,1]`). Its own Newton polygons still match its coarser tubes (2/2): what normality buys is the rank-one tube at `A` |
| (b) forged idempotents, permuted between tubes | rejected 68/68 (cases where every tube has the same count are skipped as uninformative) |
| (b′) the unlifted reduction `ē` (no Newton step) | caught only 19/76: `N_j mod p` depends only on `ē_j`. Recorded as INFO, **not** counted as a control |
| `A` at the cusp | refused by HC6 (`D(0) = 0`) |
| N1, a basis not normal at infinity (`w₃ + x·w₂`), cusp and quintic | rejected by the test at infinity; the forged "holomorphic" residues are nonzero (2/6 and 2/15) |
| quintic at p = 7 (`7² ∣ D(1)`, `A`'s tube has rank 2, `e = 2`) | the `ε̄` check rejects it, and `εᵢ` is not 7-integral |
| F1, `p·w₃` in place of `w₃` (same ℚ[x]-span, so every characteristic-0 check passes) | rejected mod p (`D̄ = 0`), p = 5, 7 |
| F2, `w₃ + y/p` | rejected: the table is not p-integral (HC2), p = 5, 7 |
| F3, an honest change `w₃ + (x² + 1)y` | accepted, p = 5, 7 (the honest-input control) |
| natural bad primes of the quintic (`D̄` not squarefree of full degree: 3, 5, 19, 43, 47, 401, 433, 2671, 26731) | 3, 43, 47, 2671 and 26731 rejected; 5, 19, 401 and 433 accepted by the second HC4 form (below) |

**Two caveats.**
- **HC4 in this harness is a sufficient test, not the reduced certificate.** It has two forms:
  - `D̄` squarefree of full degree;
  - or (the sub-agent's own form) the reduced plane model is smooth over each repeated factor of `D̄`, away from the
    index denominator.

  Neither form is the reduced `checkMax`/`checkMaxAt`. The second does not check infinity beyond the degree. The real
  reduced certificate, with Smith/Round-2 witnesses over `𝔽_p`, is a C5 item; §10.9a.2 makes its soundness available.
- **§10.9a's p = 5 rows for the nodal quartic.** `D̄ = q mod 5` has the factor `(x² − x + 2)²` (re-checked with
  `factormod`). So the simple "`D̄` squarefree" test does not certify HC4 at p = 5. Over those `x` the reduced curve has
  a triple root in `Y` with `F̄_x ≠ 0`: the plane model is smooth there, with `e = 3`. So the reduced basis is still
  maximal and HC4 holds by the second form. The p = 7 and 11 rows have `D̄` squarefree.

Still not tested: the reduced certificates themselves (above), and a ramified tube with two zeros at a prime where HC4
is certified. The quintic at p = 13 has such a tube, but HC4 is not certified there.

#### 10.9a.2 `checkMax` over `𝔽_p`: what `[CharZero K]` is used for (2026-12-13; the open point of §10.7 (c))

Settled by a compile probe in `~/scratch/adr65/c0/cz/`. Each file was checked with `lake env lean` against the build in
`~/scratch/wt-adr62h`, whose `Risch/GC`, `lakefile.toml` and `lake-manifest.json` are identical to `main`'s
(`git diff --stat` empty). Every run went through `heavy_run.sh --light scripts/capped.sh 16384`.

| file | what it is | result |
|---|---|---|
| `WithCZ.lean` | `Risch/GC/K/OrderGlue.lean` and `Risch/GC/K/Maximal.lean` in one file, with their imports (`Risch.GC.K.Defs`, `Risch.GC.Round2`); unchanged (the control) | rc = 0 |
| `NoCZ.lean` | the same, with `[CharZero K]` deleted from the two `variable` lines (its only two occurrences) | rc = 1, **exactly two errors**, both `failed to synthesize Algebra.IsSeparable (RatFunc K) (FF C)`: one in `mem_span_of_checkMaxAt` (its call to `Maximal.mem_of_local`), one in `span_eq_integralClosure` (its call to `DiscBound.discr_smul_mem_span`) |
| `NoCZ2.lean` | `NoCZ.lean` with three changes, 25 lines in all (listed below) | rc = 0 |
| `NoCZ3.lean` | `NoCZ2.lean` with the outputs added: `#check`, `#print axioms`, and an `example` at `K = ZMod 5` | rc = 0, no errors, no `sorry`. The statement has no `CharZero`. Axioms: `propext, Classical.choice, Quot.sound`, for the theorem and for the new lemma. The `example` elaborates |

The three changes in `NoCZ2.lean`:
1. A new lemma, `isSeparable_of_discr_ne_zero`: a basis with nonzero discriminant gives `Algebra.IsSeparable`, in any
   characteristic. The proof is by contradiction from Mathlib's `Algebra.trace_eq_zero_of_not_isSeparable`.
2. `mem_span_of_checkMaxAt` takes separability as an instance argument.
3. `span_eq_integralClosure` derives separability from the certificate. The discriminant is `a·w`. Then `a ≠ 0`, because
   `a·a₂ = pᵉ` and `p ≠ 0`; and `w ≠ 0` is one of `checkMax`'s own conditions.

So `[CharZero K]` is used **only** to obtain separability of `FF C` over `RatFunc K`. Every other lemma in the two files is
characteristic-free.

With the change, `checkMax` is sound over any field with decidable equality and needs **no new hypothesis**: its own
condition `w ≠ 0` forces separability. §10.7 (c)'s "characteristic-`p` version" is this change: about 25 lines in
`Maximal.lean`, and `mem_span_of_checkMaxAt`'s caller (the global theorem) supplies the new argument. It is a C5 item;
nothing is merged in C0.

One point is left open: the local check at infinity calls `mem_span_of_checkMaxAt` on `C.atInf`, and it must supply
separability too. Two possible sources:
- the global certificate, since it is the same function field;
- the local discriminant, when its `w ≠ 0`.

Either way, the same change makes it sound over any field.

#### 10.9a.3 The three unverified citations (2026-12-13)

**(1) The different–differential relation in characteristic `p` (Lemma C2′ item 3; §10.7 (a)). Verified.** Source:
Stichtenoth, 2nd ed. (`~/sources-local/`). Each statement below was read on the page image:
- p. 90, §3.4: the setting, "`F/K` is an algebraic function field, `F′/F` a finite separable extension";
- p. 91, Definition 3.4.1 and Proposition 3.4.2 (b): the complementary module is `C_P = Σ 𝒪_P·zᵢ*`, for
  `{zᵢ}` an integral basis at `P` and `{zᵢ*}` its dual basis;
- p. 93, Remark 3.4.4: `z ∈ C_P ⟺ v_{P′}(z) ≥ −d(P′|P)` for all `P′ | P`;
- p. 170, §4.3: "As always, `K` is assumed to be perfect";
- p. 178, Remark 4.3.7 (c), (4.37): `(dx) = −2(x)_∞ + Diff(F/K(x))`, for `x` separating.

`𝔽_p` is perfect. Under HC4, `x` is separating: the reduced certificate has `det T̄ ≠ 0`. Together these give Lemma C2′
item 3 over `𝔽_p` and over `ℚ`, **including the form at infinity, which §10.3 had marked unverified**:
- *Affine places.* The global basis `wᵢ` is an integral basis at every finite place of `ℚ(x)`, by localization.
  Combined with (4.37), `h dx` is regular at every affine place iff `h ∈ ⊕ ℚ[x]wᵢ*`.
- *Places over `∞`.* The basis there is `z^{δᵢ}wᵢ`, with dual basis `z^{−δᵢ}wᵢ*`. By (4.37), `h dx` is regular over
  `∞` iff `v_P(h) − 2e_P ≥ −d_P`, that is, `h·z⁻² ∈ C_∞`. Writing `h = Σ hᵢwᵢ*`, this holds iff each
  `hᵢ·z^{δᵢ−2}` is regular at `z = 0`, i.e. `deg hᵢ ≤ δᵢ − 2`.

This derivation is mine; the cited statements are Stichtenoth's. §10.9a's rows "holomorphic `ω_{i,a}`: residue 0"
agree with it numerically.

**(2) Lifting idempotents (Lemma C5). Not in the local sources.** Here is exactly what the lemma relies on. Every Mathlib
name below was `#check`ed on the pin (`~/scratch/adr65/c0/cite/Names.log`).
- *Existence.* `IsAdicComplete.henselianRing` (`Mathlib/RingTheory/Henselian.lean:170`) says that an `I`-adically
  complete ring is Henselian at `I`. Apply `HenselianRing.is_henselian` to `f = T² − T` at a lift `a₀` of `ē`:
  - `f(a₀) ∈ I`;
  - `f′(a₀) = 2a₀ − 1` is a unit mod `I`, because `(2a₀ − 1)² = 1 + 4f(a₀)`.

  The root `a` it returns is an idempotent lifting `ē`.
- *Uniqueness.* Let `e`, `e′` be idempotents with `e ≡ e′ (mod I)`, where `I ⊆` the Jacobson radical
  (`IsAdicComplete.le_jacobson_bot`). Then `(e − e′)³ = e − e′`, so `(e − e′)(1 − (e − e′)²) = 0`, and the second
  factor is a unit. So `e = e′`.
- *Completeness of `Ô`.* As a module, `Ô ≅ ℤ_p⟦t⟧ⁿ`, and its `(p, t)Ô`-adic topology is the product topology. So `Ô` is
  complete because `ℤ_p⟦t⟧` is `(p, t)`-adically complete. That last fact is standard and **unverified** (there is no
  local commutative-algebra text).
- *Truncations.* The numerics compute the lift by Newton iteration `e ← 3e² − 2e³` mod `(p, t)ᵏ`. A Lean version over
  truncations needs only the nilpotent-kernel lifts: `existsUnique_isIdempotentElem_eq_of_ker_isNilpotent` and
  `CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker`. Whether C5 works with `ℤ_p⟦t⟧` or with truncations is a C5
  design question.

**(3) Normality under base change (Lemma C6′). Not found in the local sources in the form used.** Stichtenoth's constant
field extensions are algebraic only, and `ℂ_p` is transcendental over `ℚ`. The lemma can avoid this fact in two steps.

- **(a) Reduction to algebraic `t₀`.** Write `a = b/c` with `b, c ∈ O`. The norm of `Ô` over `ℤ_p⟦t⟧` is the product of
  the factor norms, and it is the base change of `Norm_{K/ℚ(x)}`. So `Π_j N_j(b) = Norm(b)(x_A + t)`. Also,
  `Norm(b)(x₀) = 0` iff `b` vanishes at some place over `x₀`. Hence both sides of Lemma C6′ are `0` unless `x_A + t₀`
  is a root of `Norm(b)·Norm(c) ∈ ℚ[x]`. That puts `t₀ ∈ σ(ℚ̄)`.
  - So the lemma needs only the places of `K ⊗ ℚ̄`, with `ℚ̄` embedded in `ℂ_p` by `σ`.
  - Step 2 uses it only for `φ`, whose zeros and poles (`E` and `A`) are algebraic.
  - **Proposed for v2:** restate C6′ over the places of `K_{ℚ̄}`, adding "for `t₀ ∉ σ(ℚ̄)` both sides are 0".
- **(b) Normality over a number field from the certificate.** For such a `t₀`, take a number field
  `L ∋ t₀` over which every place over `x_A + t₀` has degree one.
  - `F` is irreducible over `L(x)`, because it is irreducible over `ℚ̄(x)` (HC1).
  - The `checkMax` certificate, mapped to `L`, passes `checkMax` over `L`. The check is ring arithmetic, division by
    polynomials with nonzero leading coefficient, and equality tests, all preserved by an injective field map. This is
    to be proved in Lean in C5.
  - `checkMax` is sound over **any** field (§10.9a.2).
  - So `O ⊗ L` is the integral closure of `L[x]` in `K_L`. Normality comes from the certificate, not from a base-change
    theorem.
- **(c) The completion.** The completion of the Dedekind domain `O ⊗ L` at `x = x_A + t₀` is the product of the
  completions at the places above it. This is standard and **unverified** (no local source).
  - Each factor is the valuation ring of `K_L`'s `P`-adic completion. That completion is `L((π))`: Stichtenoth,
    Theorem 4.2.6, p. 164, degree-one places, read on the page image.
  - `u := x − x_A − t₀` is `π^{e}` times a unit. Enlarging `L` by an `e`-th root of the unit's constant term and using
    Hensel in `L⟦π⟧` (characteristic 0), we may take `u = π^{e}`. So the factor is `L⟦u⟧[π]/(πᵉ − u)`, free of rank
    `e`.
  - Extending scalars to `ℂ_p⟦u⟧` gives `ℂ_p⟦π⟧`, a DVR. This is the splitting Lemma C6′'s proof uses.

What remains unverified is the completion splitting in (c) and the elementary `e`-th root.

#### 10.9a.4 E1: a curve ramified at infinity (2026-12-13; review E1)

`F = Y³ + xY − x⁷ − 1` (`n = 3`, `deg F = 7`), as the review proposed. Scripts `~/scratch/adr65/c0/e1/e1.gp` (output
`e1.out`, rc = 0) and `probe.gp`, written by a sub-agent of this session from `lib.gp`. The sub-agent read every non-INFO line of `e1.out`; I
re-read the δ, genus, normality-at-infinity and HC4 lines and the totals line. **77 checks, 0 failures.**

*Structure at infinity, confirmed first, without the basis.* The Newton polygon at `x = ∞` has one edge, of slope
`7/3`, with only `Y³` and `x⁷` on it. `gcd(3, 7) = 1`, so there is **one place over `∞`, `e = 3`, `f = 1`**, and `F`
is absolutely irreducible. Puiseux: `x = u⁻³`, `Y = u⁻⁷V(u)`, `V(0) = 1`. Affine part: `disc_y F = −(27x¹⁴ + 54x⁷ +
4x³ + 27)`, squarefree of degree 14, so the affine curve is smooth and `O = ℚ[x][Y]`. Genus 6 two ways:
Riemann–Hurwitz `2g − 2 = 3·(−2) + 14 + 2`, and Plücker (`15 − δ`, `δ = 9` at `[0:1:0]` by Kouchnirenko).

| check | result |
|---|---|
| Trager's normalization at infinity: `w = (1, Y, Y²)`, **`δ = (0, 3, 5)`** (0 steps); from the non-normal start `(1, Y, Y² + x³Y)`, one step, `Σδ` 9 → 8, back to `Y²` | pass |
| normal at infinity, independently: orders at `∞` of `z^{δᵢ}wᵢ` are `(0, 2, 1)`, distinct mod 3; `v_z(disc(z^δ w)) = 2 = Σ(e − 1)f`, index 1 at `∞` | pass |
| `deg D = 14 ≠ 2Σδ = 16`: `lib.gp`'s degree test does not apply here (as the review predicted) | recorded |
| Lemma C2 with `e_P = 3`: least `M` with `ord_∞(b) ≥ −3M` equals `cdeg(b)` | 30/30; plane exponents `(0, 1, 2)` mismatch 28/30 (control) |
| C2′ item 1 (one `δᵢ ≤ 0`, equal to 0); item 2 `g = 2 + 4 = 6` = Riemann–Hurwitz = Plücker | pass |
| C2′ item 3: the 6 forms `xᵃwᵢ*dx` holomorphic (orders at `∞`: 3, 0, 10, 7, 4, 1); `a = δᵢ − 1` and `w_0*dx` have poles (control) | pass |
| HC4 at `p = 5, 7, 11`, with a test that **checks infinity**: finite table `p`-integral and `D̄` squarefree of degree 14; table at infinity `p`-integral, `v_z(disc mod p) = 2`, Newton edge kept (`e = 3`), residue matrix at `∞` of rank 3 mod `p`. `p = 3` refused (control) | pass |
| `A = (0, 1)`, `a = (1, 1, 1)`, `D(0) = −27`; also `A′ = (−1, 0)` | — |
| Lemma C9 at `A` and `A′` (precision 45); Lemma C3 | pass |
| `ℓ(mA)` = Riemann–Roch for `m = 11..14` (`m ≥ 2g − 1`); plane `δ` violates it (control) | pass |
| principal controls at `A` (`p ∈ {5, 7, 11}`, `m ∈ {11, 13}`) and `A′` (`p = 5, 7`): (1C), (4C), the two residue routes agree 27/27 per row, holomorphic residues 0 (18/18) | 8/8 |
| non-holomorphic residues nonzero | 2/9 with `lib.gp`'s first `h`; 6/9 with `h` of order 1 at `∞` (below) |
| HC10 and `εᵢ` `p`-integral at `p = 5, 7, 11`; `p = 3` at `A` (`F(0, Y) ≡ (Y − 1)³`) refused; at `p = 2`, `A′` accepted and `A″ = (−1, 1)` refused (rank-2 tube) | pass |
| **N1**: forged bases `w₂ + x³w₁`, `w₂ + x⁴w₁` with the claimed `δ` rejected by the test at infinity; their "holomorphic" residues nonzero 1/90 and 8/90; the normal basis 0/90 (honest control) | pass |
| Lemma C6′ per tube at `x_A = 0` (tube ranks `[1, 2]` at `p = 5`, `[1, 1, 1]` at `p = 7`); permuted idempotents rejected 6/6 | 8/8 (weak: all zeros in `A`'s tube) |

*The non-vacuity misses explained* (the review's "not explained"). `res_A = −res_∞` for these forms, and a pole of
order `r` at `∞` sees only the `u¹ … u^{r−1}` coefficients of `p·h/(x − x_A)ᵐ`. `lib.gp` takes the first `h ∈ L(mA)`,
which vanishes to high order at `∞`, so those coefficients are often 0. With `h` chosen of order 1 at `∞` the rate
rises from 2/9 to 6/9, while the holomorphic residues stay 0 and the routes still agree.

*What E1 exercises* (review E1's list):

| item | exercised? |
|---|---|
| Lemma C2 with `e_P > 1` | yes (`e = 3`) |
| the certificate at infinity | in substance: local maximality by orders and the discriminant valuation, over ℚ and mod `p`; no `MaxCert`/`checkMaxAt` was run (the harness has none) |
| steps 4 and 6 with non-plane `δᵢ` | step 6 yes (holomorphic residues and N1 with `δ = (0, 3, 5)`); step 4 only through (1C) and `ℓ(mA)`, its mod-`p` argument not run separately |
| the `deg F > n` row | yes (7 > 3) |

*Caveats.* The curve is affinely smooth, so a singular point under `A` is not exercised here (the nodal and cuspidal
curves of §10.9a–§10.9a.1 cover it). HC4 is tested by a sufficient test, not by the reduced `checkMax`. The first
run had `gp` syntax errors and a mis-designed `p = 2` control; every figure above is from the second full run.

#### 10.9a.5 E2: one instance passing all of HC1–HC10 with `E ≠ d·A` (2026-12-13; review E2)

On the nodal quartic of §10.9a, with `A` on the node (`x_A = 0`, `a = (1, 0, 0, 3)`), by ADR 0062 §2.12's route (a
class in the kernel of reduction, then Riemann–Roch), not chosen by hand. Scripts `~/scratch/adr65/c0/e2/e2.gp`
(output `e2.out`, rc = 0), `ord.gp`, `ordrun.gp`, written by a sub-agent of this session, without the lock, capped at
8 GB. The sub-agent read every line of `e2.out`; I re-read the HC rows, the controls and the totals line. **25
checks, 0 failures.**

*The route.*
1. The class `X := N·(D_∞ − 4A)`, `D_∞` the fibre over `x = ∞` (four places), defined over ℚ, degree 0.
2. `#J(𝔽_p)` from point counts over `𝔽_p`, `𝔽_{p²}` (assuming the node is the only singularity mod `p`; checked only
   indirectly), then the order of `D̄_∞ − 4Ā` by kernel tests on `L(N·D̄_∞)` with `ord_Ā ≥ 4N`. At `p = 5`
   (`#J = 46`) the order is 2: `X = 2(D_∞ − 4A)` is principal mod 5, and `D_∞ − 4A` is not. **`p = 5`, `N = 2`.**
3. Riemann–Roch over ℚ: `dim {f ∈ L(2D_∞) : ord_A f ≥ k} = 1, 0, 0` for `k = 6, 7, 8`, so `f` is unique up to scalar
   and `X` is not principal over ℚ. `E := div f + 2D_∞ − 6A`, **`d = 2`**: one ℚ-irreducible pair of conjugate affine
   places (`Norm(f) = x⁶·(quadratic)`, `deg 8`; so `ord_A f = 6` and `E` avoids `x = 0`). `θ = w₃` (`θ(A) = 3`).
   Independently, 5 ramifies in `ℚ(x(P))` and at that prime `v(wᵢ(P) − aᵢ) = (∞, 1, 2, 1)`: `E`'s points reduce to `Ā`.

| HC | at `(E, p = 5)` | exercised |
|---|---|---|
| HC1 | pass | the harness's tests (integrality, normal at infinity, `D` squarefree of degree `10 = 2Σδ`, genus, `w_0 = 1`, `δ`-count = 1), not `checkMax` |
| HC2 | pass | 5-integral tables (finite and at `∞`); evaluated, not constraining here |
| HC3 | pass | trivial |
| HC4 | pass | the harness's second form (`D̄` has `(x² + 4x + 2)²`, over which the reduced model is smooth; agrees with the review's E3); sufficient test, not the reduced certificate |
| HC5 | pass | integers; A's check (`a_0 = 1`, `aᵢa_j = Σ c_{ijk}(0)a_k`) passes |
| HC6 | pass | `D(0) = −3888` |
| HC7 | pass, **non-trivially** | `ū_x = T²`, `ū_θ = (T − 3)²` with `u_x, u_θ ∈ ℤ_(5)[T]` not `d`-th powers over ℚ; separator witness checked on both other reduced tubes (ranks 1 and 2) |
| HC8 | pass, non-trivially | `u_x ≠ T²` over ℚ |
| HC9 | pass | `M` over ℚ from the Taylor expansions at `A` of `w₂*, w₃*` (U1), then mod 5: `M = [[1/6, 0], [1/6, 1/36]]`, `det = 1/216`, rank 2 (fails only at 2, 3) |
| HC10 | pass | `ε̄ = (3, 0, 1, 1)` mod 5, checked by multiplication |

*Conclusion, and an independent check.* CK′ gives: `N·(E − 2A)` is not principal for any `N ≥ 1`. Independently (not
via CK′; corroboration, not part of the proof): `D̄_∞ − 4Ā` has order 89 at `p = 7` and 99 at `p = 11` (also 178 at
13, 251 at 17). This uses only that **torsion of order prime to `p` injects under good reduction** (re-check R2; the
kernel of reduction is pro-`p`), standard and **unverified** against a source. If `D_∞ − 4A` had finite order `m`, then
at 7 its prime-to-7 part would reduce to a point of order 89, so `m = 7^a·89`; at 11 likewise `m = 11^b·99`. These are
incompatible (`9 ∣ 99`, `9 ∤ 7^a·89`). So `D_∞ − 4A` is not torsion, and neither is `E − 2A ∼ 2(D_∞ − 4A)`. (v2 used
the stronger "torsion injects at odd `p`".)

*Negative controls* (each fails exactly the stated HCs; all as expected): `E = 2A` → HC8; separator `y` → HC7 (fails
on `B`'s tube); `θ = 1` → HC7; `u_θ` forged to `B`'s value `(T + 3)²` with honest `u_x` (adversarial) → HC7; `ε̄ = 0`
→ HC10; `ε̄` = `B`'s idempotent → HC10; `a₃ = 2` → A's check (the script files it under HC10; in v2 A's check is part
of HC5, so this row should read HC5); same `E` at `p = 7` (not in the kernel there) → HC7; `p = 3` → HC4, HC7, HC9,
HC10.

*Caveats.* HC1's and HC4's tests are the harness's sufficient tests, not the certificates. HC3 and HC5's integrality
are never made to fail. A ramified tube holding ≥ 2 zeros is still not covered (`E` is in `A`'s unramified tube). The
`p ≤ 19` order table came from `ordrun.gp`, printed in-session and not saved; `e2.gp` re-derives what it relies on
(the `p = 5` kernel and the orders at 7, 11, 13, 17).

### 10.9 Evidence still open (proposed; the lead decides whether before or after the review)

*Update, 2026-12-13.* The lead decided "before the review". Items 1–5 below are done; §10.9a.1 has the results, and the
two citations and the `CharZero` point are in §10.9a.2–3. What is left is listed at the end of §10.9a.1. The plan is
kept as written.

PK′'s numerics (ADR 0062 §2.9) cannot distinguish a correct proof from a wrong one on genuine non-torsion rows; the
informative checks are the principal controls, Lemma C6′ tested directly, and the forgeries. The plan, in PARI/GP
(`~/scratch/adr65/c0/`), on 3–5 singular models with hand-verified integral bases (a nodal quartic, a cuspidal quartic
with `A` away from the cusp, `y³ = x⁷ + …`-type non-cyclic models, and one with a node at `A`'s image):
1. Lemma C2 and C2′: `δᵢ` from the basis; `g = Σ_{i≥1}(δᵢ − 1)` against the genus from the places (Riemann–Hurwitz);
   `ℓ(M·(x)_∞)` by the count.
2. Lemma C9: `ι_0(wᵢ*) = εᵢ` on `A`'s branch, to precision.
3. Principal controls `φ = 1 + p·h`, `h ∈ L(m·A)`: (1C), (4C), step 6's residues (zero for `a ≤ δᵢ − 2`, and the
   dual-basis route equal to the branch residue on nonzero values with `a = δᵢ − 1`).
4. Lemma C6′ directly: Newton multisets of `N_j(a)` against the actual zeros, per tube, including a tube over a node
   of the reduced plane model.
5. Forgeries: (1C) without `δᵢ ≥ 1` (a basis not normal at infinity); `y` as the separator at a node (Lemma C8 must
   need `θ`); a non-integral `w` (a basis failing HC4 mod `p`).

### 10.10 Draft v2: the review's findings and how each was resolved (2026-12-13)

The lead's list (2026-12-13) of what to change, and where each change is. Review: `notes/reviews/2026-12-adr65-c0-review.md`.

| finding | resolution | where |
|---|---|---|
| M1 (HC6 vs H6, direction) | swapped: H6 implies HC6; HC6 strictly weaker on singular models, equal on class P | §10.2 remarks |
| M3 (needs H2) | "on class P (H1, H2, H4)", with the tangent-at-infinity example | §10.2 remarks |
| M2 (HC6 restricts the whole fibre) | remark reworded; new §10.6 row "another place over `x_A` ramified: refuse; another base point" | §10.2 remarks, §10.6 |
| U1 (HC9's matrix; `A` as data) | `M` defined over `k` from the Taylor expansions `ι_A(wᵢ*)`; `σ(ι_A) = ι_0` by uniqueness of lifts, so `σ(M)`'s entries are C9's `εᵢ`; A's check `a_0 = 1`, `aᵢa_j = Σ c_{ijk}(x_A)a_k`, in HC5; C5 now has `Wᵢ(0) = aᵢ`, with proof | §10.1, §10.2 (HC5, HC9, the paragraph after the table), Lemma C5 |
| G1 (cofiniteness of the reduced certificate) | one planned C5 lemma for both the reduction and the injective case; the nonvanishing list read condition by condition from `checkMaxAt`/`checkMax` (`den_j`, `det(num)`, `lc(c.p)`, `w`; the length tests structural) | §10.7 (c) |
| G2 (separator exists) | `θ` = a lift of `A`'s idempotent of the étale fibre; the excluded primes named | Lemma C8, §10.7 (c) |
| M8 (normalization at infinity in C1; δ-count for §5) | C1's row: Trager's normalization and its existence/termination, +800–1,500 lines (4,800–9,500); total 46,300–91,500 (rounded range unchanged); §5 states the `δ`-count as the decision procedure, pointing to C1's draft | §5, §7 |
| M10 (missing degenerate rows) | rows `p ≤ n` / wild ramification, `A ∈ supp E`, the M2 row; machine-checked tests for `g = 0` (`m10.gp`) and `deg F > n` (E1); the `w_0 ≠ 1` row corrected (`checkMax` does not require `w_0 = 1`; HC1's inspection does) | §10.6 |
| C6′ v2 with M5 | restated over the places of `K ⊗ ℚ̄` via `σ̄`, transcendental `t₀` by the norm, normality from the certificate over a number field, M5's Eisenstein argument in place of the `e`-th root. Left unverified on paper: the completion of a Dedekind domain at a point splits as the product over the places above it (standard; planned as a Lean lemma in C5) | Lemma C6′, §10.8 |
| M4 (C9 does not need HC6) | HC6 dropped from C9's proof (`D ≠ 0` and HC2 suffice); C9 uses HC2, HC5, HC10 | Lemma C9 |
| M6 (C5 existence only; `(p, t)`-completeness avoidable) | two-step lift (`p`-adic, then `t`-adic); C5 is an existence lemma, the checker reads only `ε̄` and `M` over `k` | Lemma C5 |
| M9 (which part of HC4 soundness uses) | HC4's row: soundness uses normality over `x̄_A` and the domain; completeness all of it | §10.2 (HC4) |
| M11 (`y ∈ O_(p)` unused) | dropped from HC2 | §10.2 (HC2) |
| M12 (chart at infinity over `ℤ_(p)`) | `⊕ ℤ_(p)[z]·z^{δᵢ}wᵢ`, with the three properties | §10.7 (d) |
| §10.6 conductor wording | "`p` such that the reduced basis is not maximal" | §10.6 |
| review §3 (separation from HC10, not HC6) | Lemma C8's last paragraph corrected (not on the lead's list; a one-line correction the review states) | Lemma C8 |
| review §4 (the domain route) | adopted as the stated route; the reduced-algebra soundness is a C5 obligation shared with C1's L2 | §10.7 (c), §10.6 last row |
| E1 | done: `Y³ + xY − x⁷ − 1`, structure at infinity confirmed first (`e = 3`), 77 checks, 0 failures | §10.9a.4 |
| E2 | done: `(E, p = 5)`, `d = 2`, `N = 2`, on the nodal quartic with `A` on the node, by §2.12's route; all of HC1–HC10 evaluated; 9 negative controls; 25 checks, 0 failures | §10.9a.5 |
| E3 | done by the reviewer; no change | — |

### 10.11 Sign-off, and the obligations C0 carries forward (2026-12-13)

**Decided by the lead (2026-12-13), verbatim:** "C0 is signed off (re-check 1ea2c6f0 on adr65-c0-review: accept).
Apply the two optional items now since they're cheap: R2 (reword E2's corroboration to "torsion of order prime to p
injects under good reduction") and R3 (§5's wording not to assume K is a field). Record R1 (HC9's p-integrality,
checked or cited from C9), R4 (run checkMaxAt at infinity on Y³ + xY − x⁷ − 1 in C1), G1's lemma, reduced-checkMax
soundness for a non-field algebra, and the completion-splitting lemma as obligations in C1/C5's lists. Merge
adr65-c0rev and the review note to main (docs only). Then resume the C1 prototype and bring D-C1-1..4 with exact texts
and evidence for sign-off."

R2 is applied in §10.9a.5, R3 in §5. The obligations, by stage (also in §7's rows for C1 and C5):

| # | obligation | stage | source |
|---|---|---|---|
| O1 | **R1:** HC9 reduces `σ(M)` mod `p`; `σ(M)` is `p`-integral only by Lemma C9 (under HC2, HC5, HC10). The checker either runs HC9 after those checks and cites C9, or tests the integrality itself (cheap, and makes the check total). C5's design says which | C5 | re-check R1 |
| O2 | **R4:** run `checkMaxAt` on `C.atInf` (a real `MaxCert` at infinity) on `Y³ + xY − x⁷ − 1` (ramified at `∞`, `e = 3`, `δ = (0, 3, 5)`), as one of C1's tests; E1's test at infinity was a sufficient test by orders and discriminant valuation | C1 | re-check R4 |
| O3 | **G1's lemma:** `checkMax`/`checkMaxAt` commute with the reduction `ℤ_(p) → 𝔽_p` (on `p`-integral data) and with injective field maps, given `den_j`, `det(num)`, `lc(c.p)`, `w` nonzero after the map (§10.7 (c)); proved against the code | C5 (the injective case also serves C1's L1) | review G1 |
| O4 | **reduced-`checkMax` soundness for a non-field algebra:** `span_eq_integralClosure` for a reduced algebra not known to be a field (the domain route, §10.7 (c)), together with §10.9a.2's characteristic-free change | C5, shared with C1's L2 | review §4 |
| O5 | **completion splitting:** the completion of a Dedekind domain finite over `L[x]` at a point is the product of the completions at the places above it (Lemma C6′ item 3; unverified on paper, planned as a Lean lemma) | C5 | review §5, re-check |

## 11. C1: the integral-basis producer and the absolute-irreducibility decision (design; draft v1 2026-12-13; v2 2026-12-13 with §11.6a and §11.10a; for sign-off)

### 11.0 The request (the lead, 2026-12-13), verbatim

"While the C0 review runs: draft C1's design in ADR 0065 (docs only, no Lean): the Round 2 integral-basis producer and
the proof that it never refuses a valid input, ending in checkMax passing. Survey what exists before estimating
(checkMax, span_eq_integralClosure and your separability patch, milestone 3's bases, Mathlib's integral-closure API).
Include the absolute-irreducibility decision procedure with its certificates both ways. Stop for sign-off. If the review
comes back before you finish, stop and report."

### 11.1 What exists (surveys E and F, 2026-12-13)

Two read-only sub-agent surveys of `main` at `63c38de0`:
- E, the repository; its report is the hand-back message, file:line cites spot-checked where used below;
- F, Mathlib on the pin, every name `#check`ed: `~/scratch/adr65/c1/survey-F/Probe*.lean`, `probe*.out`.

| piece | status | where |
|---|---|---|
| the checker `checkMaxAt` / `checkMax`, (c0)–(c5); **one squarefree `p` per certificate** (composite allowed) | proved sound: S3 `mem_span_of_checkMaxAt`, S4 `span_eq_integralClosure` | `Risch/GC/Defs.lean:249,296`; `Risch/GC/K/Maximal.lean:973,989`; `Risch/GC/Round2.lean` (470 lines) |
| `[CharZero K]` in S3/S4 | used only for separability; the 25-line patch removes it (§10.9a.2) | `~/scratch/adr65/c0/cz/NoCZ3.lean` (not merged) |
| (c4) "every product of `k` generators is `≡ 0 mod p`" | checked by enumerating all `nᵏ` index tuples: exponential (known-debt 38: `n = e = 7` did not finish in 25 minutes) | `Risch/GC/Defs.lean` (c4) |
| the infinity isomorphism `FF C ≃ FF C.atInf` | proved | `Risch/GC/K/Infinity.lean:190,201` |
| maximality at infinity downstream | **not consumed**: `checkSupp` requires `checkMaxAt C.atInf` but no `p = t`; `SuppFacts` keeps only `BasisFacts` for `Bi` | `Risch/GC/Div/Defs.lean:110`; `Risch/GC/K/G3a.lean:134` |
| a basis normal at infinity (Trager's `δᵢ`) for a general curve | **absent** (closed form for `yⁿ = T` only: M1's `infA`, `biInf`) | `Risch/AlgC/M1/P2.lean:68,75` |
| Lean producers of bases | closed-form only (M1 `mcPow`, M3 on the normalized Kummer curve, M4 `mcPowP`). None fills (c2)–(c5): normality comes from direct proofs (M1 `powB_span`, M3 `biInf_max3`, M4 `normal_main`) | §3 |
| Round 2 producers | Python only, untrusted: `scripts/gc/maxcert.py` (570 lines; known bug with non-monic associates, patched in `prod.py`), `prod.py` (local at `t`), `prodP.py` | `scripts/gc/` |
| Round 2 in Lean; a totality theorem for `MaxCert`; HNF or Smith form over `ℚ[x]` | **absent** | — |
| linear algebra over a computable field (`solve`, `kernel`, Gaussian elimination `detGE`), xgcd with Bézout (`normXgcd_bezout`), Yun, univariate resultants | proved | `Risch/Linear/Solve.lean:55–203`; `Risch/GC/DetGE.lean`; CompPoly `EuclideanAlgorithm.lean`; `Risch/Rational/YunComplete.lean`, `Resultant.lean` |
| irreducibility over `ℚ(x)` | sound only: Rabin after specializing `x = a` (`irreducible_of_checkIrr`, `Risch/GC/Irreducible.lean:294`); not complete (`y⁴ − 2(2x+1)y² + 1` defeats it, ADR 0025) | |
| univariate factorization over ℚ and number fields | proved and total: `factorQ_spec`, `zcertOf_complete`, `factorNF` | `Risch/Fac` (4,093 lines), `Risch/AlgC/F2` |
| absolute irreducibility | one direction only, by certificate: `checkCurveG_absIrr` (a degree-1 place or Eisenstein), `factor_trivial_of_smooth` (M4). **No reducibility certificate, no complete decision, no bivariate factorization** | `Risch/GCInt/AbsIrrQbar.lean:153`; `Risch/AlgC/M4/SmoothIrr.lean:158` |
| Mathlib: integral closure is finite, free, Dedekind; `Algebra.discr_of_matrix_mulVec` (`disc(P·b) = det(P)²·disc(b)`); `IsIntegralClosure.range_le_span_dualBasis`; `Submodule.traceDual`; `IsIntegral.of_mem_of_fg`; Newton's identities (`Mathlib/RingTheory/MvPolynomial/Symmetric/NewtonIdentities.lean`) | present | survey F |
| Mathlib: computable Smith or Hermite form (`Submodule.smithNormalForm` is existence only); a ring-valued idealizer; a maximality criterion; ring-level absolute irreducibility (only the scheme-level `AlgebraicGeometry.GeometricallyIrreducible`); "zero power traces ⇒ nilpotent" (only `isNilpotent_trace_of_isNilpotent`, the converse direction) | **absent** | survey F |

### 11.2 Two corrections to §1 and §2.3

- **No converse of the Round-2 theorem is needed.** §1 item 1 and §2.3 assumed that completeness needs "a non-maximal
  order has a strictly larger idealizer" (estimated at 400–700 lines). It does not. Each round below *computes* the
  idealizer and meets a dichotomy:
  - the (c5) left inverse `Ψ` exists, and the certificate passes;
  - or a kernel vector gives a strictly larger order, still inside `O`.

  Termination comes from the discriminant's degree. Maximality of the final order then follows from the checker's
  soundness (S4), which is already proved. So the producer's correctness argument never needs to know that Round 2
  stops *only* at the maximal order.
- **The certificate at infinity is a local `checkMaxAt` at `p = t`.** §10 (HC1) needs that, plus `δᵢ`, and `checkSupp`
  does not ask for it today. C1 produces it; whether `checkSupp` should require it is a C6 question.

### 11.3 The producer

**Input.** A `Curve` `C`: `F = yⁿ + Σ aᵢ(x)yⁱ ∈ ℚ[x][y]`, `n ≥ 2`. Problem data only; the producer takes no witnesses.

**Step 0 (separability).** Compute `Δ := disc_y F = ±Res_y(F, F_y) ∈ ℚ[x]` with the existing resultant. If `Δ = 0`,
refuse with reason `notSquarefree`; the refusal carries no witness (§11.5).

**Step 1 (Round 2, finite part).** Set `p := Δ / gcd(Δ, Δ′)`, the squarefree part (computed). Start from
`Λ₀ = ℚ[x][y]/(F)` with the power basis. One round on an order `Λ` with basis `b` (coordinates over `ℚ(x)` in
`1, …, y^{n−1}`, a common denominator):
1. **The trace radical.** `T := (Tr(bᵢb_j))` from the multiplication table. Diagonalize over `ℚ[x]`:
   `U·T·V = diag(d)`, with `V` invertible (`Vi·V = 1`). A full Smith form is not needed: no divisibility chain.
   Then `gᵢ := gcd(p, dᵢ)`, `hᵢ := p/gᵢ`, and the generators are `G_j := V_{·j}·h_j`. This is (c3)'s witness set
   exactly. `{G_j}` is the trace radical `I`, which contains `pΛ`.
2. **The multiplier test** (v2: the producer diagonalizes `[Φ mod p ; p·I]` instead of `Φ`, §11.10a; the
   dichotomy and the checker's fields are unchanged). `Φ` is the matrix of `Λ → End_{ℚ[x]}(I/pI)`, `b_m ↦ (G_j ↦ b_m G_j)`, in the coordinates the
   checker's (c5) uses (`Cw`). Diagonalize: `U′·Φ·V′ = D`. It has `n` nonzero diagonal entries, because `Λ` acts
   faithfully. Let `g′ᵢ := gcd(Dᵢᵢ, p)`.
   - **If every `g′ᵢ = 1`:** `Ψ := V′·diag(Dᵢᵢ⁻¹ mod p)·U′_{top}` satisfies `Ψ·Φ = 1 + p·R`. With `k` and the (c4)
     witness (step 3), every field of the certificate is now filled. **Stop.**
   - **Otherwise:** `Λ′ := Λ-span of {V′_{·i}/g′ᵢ}`. This is the multiplier ring `(I : I) = p⁻¹·{u ∈ Λ : uI ⊆ pI}`
     (it contains `Λ`, since `p ∈ I`), so it is an order. Its index over `Λ` is `Π g′ᵢ ≠ 1`. Replace `Λ` by `Λ′`
     (Hermite-reduce to bound sizes: optional, untrusted) and repeat.
3. **(c4).** By §11.6 (D-C1-1), either `k` with the current enumeration check, or chain witnesses.

The remaining fields of the certificate:
- the structure constants `m` and `one`, by exact division in the new basis;
- `det T = a·w` with `w := lc`;
- `a₂ := p^e / a`;
- the Bézout pairs `(s, t)` for `p`, `p′` and `(al′, be′)` for `w`, `p`;
- the pairs `(alᵢ, beᵢ)` for `p`, `dᵢ`.

All are computed with the existing proved xgcd.

**Step 2 (Round 2 at infinity).** Run the same loop on `C.atInf` with `p := t`, starting from its power basis. Only the
local check `checkMaxAt` is wanted, so the cofactor `w` need not be constant.

**Step 3 (normal at infinity; Trager, thesis p. 28, read on the page image).**
- Express the finite basis `wᵢ` in the local basis `v` at infinity, mapped through `atInf_equiv`. Let `k(wᵢ)` be the
  representation orders and `N` the matrix of values at infinity.
- **While `det N = 0`:** take `c` with `Σ cᵢNᵢ = 0`, let `i₀` be the index with `cᵢ ≠ 0` and the least `k(wᵢ)`, and
  replace `w_{i₀}` by `Σ cᵢ x^{k(wᵢ) − k(w_{i₀})}wᵢ` (v2: v1 had the exponent reversed, a negative power; found by
  the prototype, §11.10a).
- This keeps the finite basis property, a unimodular change over `ℚ[x]`. It strictly raises `Σ k(wᵢ)`, which is
  bounded by `ord_∞ det M`, so it terminates (Trager, p. 28).
- Output: `δᵢ := −k(wᵢ)` (Trager scales by `x^{−k}`), and the local basis `z^{δᵢ}wᵢ` at infinity. Its certificate comes
  from Step 2's loop run on that basis.

**Step 4 (the constants; the decision).**
- `h := Σ_{δᵢ ≤ 0}(1 − δᵢ) = dim_ℚ H⁰` (Lemma C2 with Lemma C2′ item 1).
- **If `h = 1`:** accept. Normalize so that `w₀ = 1`, `δ₀ = 0` and `δᵢ ≥ 1` for `i ≥ 1` (Lemma C2′ item 1). Re-run
  Steps 1–2 on the final basis to emit its two certificates; for a basis already known to be maximal the loop stops at
  once (§11.4, T6).
- **If `h ≥ 2`:** refuse with the certificate `(c, m)` of §11.5.

**Output.** `(B, mc, Bi, mci, δ)` passing `checkMax C B mc`, `checkMaxAt C.atInf Bi mci`, and the δ check, or a
refusal. Rule 9c: every sub-problem (`Δ`, `p`, `T`, `Φ`, the trace radical, the curve at infinity) is computed from
`F`. Witnesses are only the transforms, the Bézout pairs, `Ψ`, `R`, `k` and `(c, m)`.

### 11.4 The totality proof (no refusal on a valid input), in lemmas

Let `O` be the integral closure of `ℚ[x]` in `E := ℚ(x)[y]/(F)`. `E` is reduced, not necessarily a field (§11.5).

- **T1 (invariant).** Every `Λ` the loop holds satisfies all of:
  - it is a `ℚ[x]`-order (a subring, free of rank `n`, with structure constants in `ℚ[x]`);
  - `ℚ[x][y] ⊆ Λ ⊆ O`;
  - `p` vanishes nowhere it should: `rad(disc Λ) ∣ p`.

  The base case is `Λ₀`. For the step: `Λ′ = (I : I)` is a ring, and its elements are integral, because each fixes the
  finitely generated faithful module `I`, which contains `p·1` (the determinant trick, Cayley–Hamilton). Mathlib's
  `isIntegral_of_smul_mem_submodule` assumes a domain, so for reduced `E` it is used through its Cayley–Hamilton core
  (a C1 lemma).
- **T2 (progress).** If some `g′ᵢ ≠ 1`, then `Λ ⊊ Λ′` and `deg disc Λ′ ≤ deg disc Λ − 2`:
  `disc Λ′ = disc Λ / det(P)²` with `det P = Π g′ᵢ` up to a unit (Mathlib's `Algebra.discr_of_matrix_mulVec`).
- **T3 (termination).** At most `⌊deg Δ / 2⌋` enlarging rounds. The loop runs on that fuel, and the fuel never runs out
  (T2).
- **T4 (the stop case passes).** At the stop, (c0)–(c3) and (c5) hold by construction:
  - each diagonalization satisfies its identities (D1, §11.7);
  - `Ψ·Φ = 1 + pR` by the choice of `Ψ`;
  - (c2) holds because `rad(disc Λ) ∣ p` (T1) and `p` is squarefree.
- **T5 ((c4) is satisfiable).** Every element of the trace radical is nilpotent mod `pΛ`, with index `≤ n`.
  - If `z ∈ I`, then `Tr(zʲ) ∈ (p)` for all `j ≥ 1`. Over each residue field of `ℚ[x]/(p)` (characteristic 0), Newton's
    identities make the reduced characteristic polynomial `Tⁿ`, so `zⁿ ∈ qΛ` for every prime `q ∣ p`. Hence `zⁿ ∈ pΛ`,
    since `p` is squarefree.
  - A crude product bound gives `I^{n(n−1)+1} ⊆ pΛ`; a dimension count gives `Iⁿ ⊆ pΛ`.
  - This is Trager's Lemma 6 (p. 22, verified on the image per §2.1) in the residue-characteristic-0 case. Mathlib has
    Newton's identities but not "zero power traces ⇒ nilpotent": a C1 lemma, 300–600 lines.
- **T6 (a maximal basis gets a certificate at once).** If `Λ = O` locally at `p`, the first round stops: a kernel vector
  would give `u/p ∈ O ∖ Λ` (T1, T2). Steps 3–4 use this to certify the normalized basis.
- **T7 (infinity).** T1–T6 with `ℚ[x]` replaced by `ℚ[t]` on `C.atInf` and `p = t`. Only the local statements are needed.
- **T8 (Trager's normalization terminates)** with a basis normal at infinity (p. 28).
- **T9 (the end).** On a valid input (`SC`, §5: absolutely irreducible), `Δ ≠ 0` and `h = 1` (§11.5), so the run
  accepts, and `checkMax`, `checkMaxAt C.atInf` and the δ check pass (T4, T7, T8).

### 11.5 The absolute-irreducibility decision, with certificates both ways

**Definition (for sign-off, CLAUDE.md "Definitions need human sign-off"):**
`AbsIrr C := Irreducible (C.toPolyK.map (RatFunc.map (algebraMap ℚ (AlgebraicClosure ℚ))))`, i.e. `F` is irreducible
over `ℚ̄(x)`. This is §5's mathematical property, independent of any certificate.

| outcome | certificate | checked by | soundness (paper proof) | totality |
|---|---|---|---|---|
| **refuse, `Δ = 0`** | none (`Δ` is computed) | evaluation | `AbsIrr ⇒ F` irreducible over `ℚ̄(x)` ⇒ separable (characteristic 0) ⇒ `Res_y(F, F_y) ≠ 0` (Mathlib's `Polynomial.resultant_eq_zero_iff`) | — |
| **refuse, `h ≥ 2`** | `c ∈ K` (coordinates in the basis) and `m ∈ ℚ[T]`, `m ≠ 0` | `m(c) = 0` in `E` (arithmetic mod `F`), `c ∉ ℚ` (a coordinate test), and `m ∈ ℚ[T]` (the type; v2: the prototype's forgery `c = y`, `m = T² − x` on `y² − x` passes the other two) | Suppose `AbsIrr`. Then `L := ℚ̄(x)[y]/(F)` is a field containing `E`. `m(c) = 0` makes `c` algebraic over `ℚ`, so its image is a root of `m` in `L`. `m` splits in `ℚ̄`, so that image is some `α ∈ ℚ̄`. Reduced forms in `L` are unique, so `c`'s coordinates are `(α, 0, …, 0)`, `α ∈ ℚ(x) ∩ ℚ̄ = ℚ`. So `c ∈ ℚ`, a contradiction. **Needs no Round 2 and no maximality.** | `h ≥ 2` gives `c ∈ H⁰ ∖ ℚ·1` (`1 ∈ H⁰`), and `m := charpoly` of `·c` on `H⁰` satisfies `m(c) = 0` (Mathlib's Cayley–Hamilton, `Matrix.aeval_self_charpoly`) |
| **accept, `h = 1`** | the two Round-2 certificates and `δ` | `checkMax`, `checkMaxAt C.atInf`, the δ check, exactly one `δᵢ ≤ 0` and it is `0` | Suppose `F = G·H` over `ℚ̄(x)`, nontrivially. Then `E_ℚ̄ := ℚ̄(x)[y]/(F)` has an idempotent `ε ≠ 0, 1` (CRT; `G`, `H` coprime since `Δ ≠ 0`). `ε` is integral over `ℚ̄[x]` and at infinity. Map both certificates to `ℚ̄`: they still pass (L1 below), so by **S3/S4 over `ℚ̄` for a reduced algebra** (L2) `ε` lies in the `ℚ̄[x]`-span of `wᵢ` and in the local span of `z^{δᵢ}wᵢ`, so in `H⁰ ⊗ ℚ̄ = ℚ̄` (`h = 1`, Lemma C2). An idempotent in a field is `0` or `1`: contradiction. So `F` is irreducible over `ℚ̄(x)`, and over `ℚ(x)` too | T9: on `AbsIrr` inputs `h = 1` by Lemma C2′ item 1 (it rests only on S4) |

Lemmas the acceptance row needs:
- **L1 (certificates base-change).** For an injective map of fields `φ : k → L`, `checkMax (C.map φ) (B.map φ) (c.map φ) =
  checkMax C B c`, and likewise `checkMaxAt`. The check is ring arithmetic, division by polynomials with nonzero leading
  coefficient, and equality tests, all of which `φ` preserves. The same lemma serves C0's Lemma C6′ (§10.9a.3 (3b)).
  300–600 lines.
- **L2 (S3/S4 for a reduced algebra).** `span_eq_integralClosure` restated for `E C := AdjoinRoot C.toPolyK` over
  `RatFunc K` **without** `Fact (Irreducible …)`. Its hypothesis `Δ ≠ 0` (from `checkMax`'s `w ≠ 0`) makes `E` étale,
  a finite product of separable field extensions. The abstract core (`Round2.le_of_hyp`) is stated for a commutative ring
  "without zero divisors". Where that hypothesis is used must be checked; `p` is a nonzerodivisor on `E` in any case,
  since `E` is a `ℚ(x)`-algebra. `DiscBound.discr_smul_mem_span` and the trace duality need only a nondegenerate trace
  form. **This is C1's main risk**, estimated at 1,000–2,000 lines. **Alternative** (rejected below): certify
  irreducibility over `ℚ(x)` first. But the only certificate in the library (Rabin after specialization) is not
  complete, and a complete one needs bivariate factorization or Hilbert irreducibility, both far larger.

The decision is total: Step 0 and Steps 1–4 always end in one of the three rows (T1–T8). Its two refusal rows are
`refused_meaning` (§5): each certificate proves `¬ AbsIrr`.

### 11.6 Decisions for the lead

- **D-C1-1 (the cost of (c4); a trust-base change).** With today's (c4), the producer needs a `k` with `Iᵏ ⊆ pΛ`
  (T5), and the checker enumerates `nᵏ` products. With T5's dimension bound `k = n`, that is `nⁿ`: 256 at `n = 4`, but
  about 8.2·10⁵ at `n = 7`, with the crude bound worse still. Totality would then hold in principle and fail in
  practice (known-debt 38). **Proposed** (a change to the trust base, `Risch/GC/Defs.lean`, needs sign-off): **(c4′)
  chain witnesses.**
  - Witnesses: modules `I₁ = I, I₂, …, I_k` given by generator matrices, with coordinate witnesses that each product
    `G_a · (generator of I_j)` lies in `I_{j+1}`, and that `I_k ⊆ pΛ`.
  - Cost: `k·n²` products, polynomial.
  - Soundness: `Iʲ ⊆ I_j` by induction, then the existing `prod_mem_of_gen` argument.
  - Old certificates are converted by a one-time producer. `Test/GCChecks.lean`'s forgeries are kept, with new ones for
    (c4′): a chain that skips a level, and a last level not in `pΛ`.

  Recommended: (c4′).
- **D-C1-2.** The definition `AbsIrr` above, and placing the decision in C1 (§5 assigned it there).
- **D-C1-3.** L2 (the reduced-algebra S3/S4) as the route to the acceptance certificate, rather than a separate
  irreducibility-over-`ℚ(x)` certificate.
- **D-C1-4.** The separability patch (§10.9a.2) lands in C1 (L2 rewrites the same file), not C5.

### 11.6a The four decisions: exact texts and evidence (2026-12-13; for sign-off)

The lead (2026-12-13): "resume the C1 prototype and bring D-C1-1..4 with exact texts and evidence for sign-off". Every
Lean file below was compiled with `scripts/heavy_run.sh --light scripts/capped.sh 16384 -- lake env lean` against the
build in `~/scratch/wt-adr62h`, whose `Risch/GC`, `lakefile.toml` and `lake-manifest.json` are identical to `main`'s
(`git diff --stat` empty). The PARI prototype is in §11.10a.

**D-C1-1: (c4′) chain witnesses replace (c4)'s enumeration (a change to the trust base, `Risch/GC/Defs.lean`).**

*Exact text.* Two new `MaxCert` fields, and `checkMaxAt`'s (c4) clause replaced by `checkChain c c.k c.ch c.chW n
((List.range n).map G)`:

```lean
  /-- (c4′) levels `I₂, …, I_k` of the chain, each a list of generators in coordinates -/
  ch : List (List (List (Poly K)))
  /-- (c4′) `chW[j][a][b]`: coordinates, over the generators of level `j + 2`, of `G_a · (generator b of level j + 1)` -/
  chW : List (List (List (List (Poly K))))

/-- Level `j + 1` (`j = 0`: the trace-radical generators `G`). -/
def chLevel (ch : List (List (List (Poly K)))) (G : List (List (Poly K))) (j : ℕ) : List (List (Poly K)) :=
  if j = 0 then G else ch.getD (j - 1) []

/-- **(c4′)** `G_a · I_j ⊆ I_{j+1}` for `1 ≤ j < k` (coordinate witnesses), and `I_k ⊆ p·O`. -/
def checkChain (c : MaxCert K) (k : ℕ) (ch : List (List (List (Poly K)))) (chW : List (List (List (List (Poly K)))))
    (n : ℕ) (G : List (List (Poly K))) : Bool :=
  1 ≤ k && ch.length + 1 == k && G.length == n &&
  (List.range (k - 1)).all (fun j =>
    let L := chLevel ch G j
    let L' := chLevel ch G (j + 1)
    (List.range n).all fun a => (List.range L.length).all fun b =>
      let wt := ((chW.getD j []).getD a []).getD b []
      wt.length == L'.length &&
      leqN n (cmul c n (G.getD a []) (L.getD b []))
        ((List.range L'.length).foldl (fun acc t => ladd acc (lscale (lget wt t) (L'.getD t []))) [])) &&
  (chLevel ch G (k - 1)).all (fun v => v.length ≤ n && v.all fun x => x % c.p == 0)
```

*Soundness (paper; the Lean proof replaces `hk` in `Maximal.lean`).* By induction on `j`, every product of `j`
generators of `I` lies in the `ℚ[x]`-span of level `j`: level 1 is `G`, and `G_a·Σ q_b L_j[b] = Σ q_b G_a L_j[b]`,
each term in the span of level `j + 1` by its witness. Elements of `I` are `ℚ[x]`-combinations of the `G_a`, so by
multilinearity every product of `k` elements of `I` lies in the span of level `k`, whose generators are `p·(elements of
O)`. That is `Hyp.pow_sub` (`Round2.lean`), which is all (c4) feeds. Cost: `k·n·r` products (`r` generators per level,
`r ≤ n` suffices since `p^j·O ⊆ Iʲ`), against today's `nᵏ`.

*Evidence.* `~/scratch/adr65/c1/c4chain/C4.lean` (rc = 0): the exact text above, as a stand-alone function (the
`MaxCert` fields passed as arguments, since the probe does not change `Defs.lean`), on the cusp `y² = x³` with
`Test/GCChecks.lean`'s basis and table (`k = 2`). The honest chain is accepted, and today's (c4) agrees on the same
data. **Eight forgeries rejected**: last level not in `pO`; the same with witnesses matched to the bad level; a wrong
witness for `b₁·b₁`; `k = 1` with no chain (`I ⊄ pO`); a level-count mismatch; `k = 0`; a missing generator; a level
too small to hold the products. These become permanent tests. The cost table (`nᵏ` against the chain) is in §11.10a.

*What changes besides `Defs.lean`.* `Maximal.lean`'s `hk` (its proof only); `Test/GCChecks.lean`'s certificates
re-emitted with chains (one-time producer); the statement checks that pin `MaxCert`/`checkMaxAt` text updated. The
trust base gets smaller in cost, not in what it checks: (c4′) proves the same `Hyp.pow_sub`.

**D-C1-2: the definition `AbsIrr`, and the decision placed in C1.**

*Exact text* (in `Risch/GC/Defs.lean`, beside `Curve.toPoly`):

```lean
/-- `F` is absolutely irreducible: irreducible in `K̄[x][y]`. -/
def AbsIrr {K : Type} [Field K] (C : Curve K) : Prop :=
  Irreducible (C.toPoly.map (Polynomial.mapRingHom (algebraMap K (AlgebraicClosure K))))
```

This replaces §11.5's draft text (irreducibility over `ℚ̄(x)` through `RatFunc.map`). The two agree because `F` is
monic in `y` and `K̄[x]` is integrally closed: Gauss's lemma, `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`
(`#check`ed on the pin, `~/scratch/adr65/c1/absirr/A1.log`). The new form is generic in `K` (milestone 4's `Kᵢ`),
elaborates directly, and makes the sanity tests short.

*Sanity tests, proved* (`~/scratch/adr65/c1/absirr/A2.lean`, rc = 0; axioms of both `propext, Classical.choice,
Quot.sound`):
- `absIrr_Cpos : AbsIrr ⟨2, [pC (-1) * pX, 0]⟩` (`y² − x`; Eisenstein at `x` over `ℚ̄[x]`, Mathlib's
  `Polynomial.irreducible_of_eisenstein_criterion`);
- `not_absIrr_Cneg : ¬ AbsIrr ⟨2, [pC (-2) * pX ^ 2, 0]⟩` (`y² − 2x²`, irreducible over `ℚ(x)` but
  `(y − √2·x)(y + √2·x)` over `ℚ̄`, with `√2` from `IsAlgClosed.isSquare`).

The second is the case that a check of irreducibility over `ℚ(x)` alone gets wrong. So the definition is neither
vacuous nor equal to irreducibility over `ℚ(x)`. *Placement:* the decision (`absIrrDecide`, §11.5) is in C1, as §5
assigned.

**D-C1-3: L2 (the reduced-algebra S3/S4) as the route to the acceptance certificate.**

*Exact texts.* A new semantic definition (it does not change the signed-off `OrderBasis.elem`):

```lean
/-- `E C := AdjoinRoot C.toPolyK`, with no irreducibility assumed. -/
abbrev E {K : Type} [Field K] (C : Curve K) := AdjoinRoot C.toPolyK

/-- `b_j` in `E C`: as `OrderBasis.elem`, with the denominator inverted in `RatFunc K` before mapping. -/
noncomputable def OrderBasis.elemR (C : Curve K) (B : OrderBasis K) (j : Fin C.n) : E C :=
  (∑ i ∈ Finset.range C.n, algebraMap (RatFunc K) (E C) (algebraMap (Polynomial K) (RatFunc K)
      (CPolynomial.toPoly (lget (B.num.getD j []) i))) * AdjoinRoot.root C.toPolyK ^ i) *
    algebraMap (RatFunc K) (E C) (algebraMap (Polynomial K) (RatFunc K) (CPolynomial.toPoly (lget B.den j)))⁻¹

theorem span_eq_integralClosure_red (B : OrderBasis K) (c : MaxCert K) (h : checkMax C B c = true) :
    Submodule.span (Polynomial K) (Set.range (B.elemR C)) = (integralClosure (Polynomial K) (E C)).toSubmodule

theorem elemR_eq_elem [Fact (Irreducible C.toPolyK)] : B.elemR C = B.elem C   -- (`E C` and `FF C` are the same type)
```

*Evidence: where irreducibility is used today.* `~/scratch/adr65/c1/l2probe/` (`NoFact.lean`, `NoFact.log`): the
characteristic-free `OrderGlue.lean` + `Maximal.lean` of §10.9a.2 (`NoCZ2.lean`) with every
`[Fact (Irreducible C.toPolyK)]` deleted (18 occurrences). The result is rc = 1, and the failures fall in four
groups:

| failing instance or lemma | count | cause | L2's replacement |
|---|---|---|---|
| `Inv (FF C)` | 8 | inverses of denominators taken in the field `FF C` (`OrderBasis.elem`, the `bv`/`Dall` algebra, lines 141–191) | invert in `RatFunc K`, then map (`elemR`); denominators are nonzero there |
| `Fact (Irreducible …)` | 7 | `OrderBasis.elem`/`OrderBasis.span` (`Defs.lean:324`) and their uses | `elemR`, and `span` over it |
| `Field (FF C)` | 8 | `Round2.lean`'s section variables `[Field L] [Algebra.IsSeparable K L]` in `discr_smul_mem_span`, `traceRad`, `mem_of_local`. Mathlib's `Algebra.discr_isUnit_of_basis` and `Algebra.isIntegral_trace` both need `[Field L]` (signatures `#check`ed, `~/scratch/adr65/c1/names/L2N*.log`) | (i) the discriminant is a unit **from the certificate** (`det T = a·w`, `a ∣ pᵉ`, `w ≠ 0`), not from separability of a field; (ii) a new lemma: for a finite free `K`-algebra and `A` integrally closed, the trace of an element integral over `A` is in `A` (minpoly over `K` divides the integral equation; the charpoly's roots are among its roots) |
| `Nontrivial (FF C)` | 2 | `AdjoinRoot` of a monic polynomial of degree `≥ 2` | one lemma |

**The abstract Round-2 core needs no domain**: `Hyp`, `mem_of_rad`, `exists_step`, `mem_of_p_mul` and `le_of_hyp`
are stated over `[CommRing L]` (`Round2.lean:38–130`). `smith_traceRad`'s `[IsDomain A]` is about `A = K[x]`, a
domain. This answers §11.10's open check: "no zero divisors" is used nowhere in the core. L2's risk is the four rows
above, chiefly (ii). Estimate unchanged at 1,000–2,000 lines; the risk is lower than v1 feared. *Alternative,
rejected:* certify irreducibility over `ℚ(x)` first (§11.5).

**D-C1-4: the separability patch lands in C1** (L2 rewrites the same file), not C5.

*Exact text:* §10.9a.2's three changes. The new lemma, verbatim from the probe:

```lean
theorem isSeparable_of_discr_ne_zero {F L ι : Type*} [Field F] [Field L] [Algebra F L] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F L) (h : Algebra.discr F b ≠ 0) : Algebra.IsSeparable F L := by
  by_contra H
  haveI := b.index_nonempty
  apply h
  rw [Algebra.discr_def]
  have : Algebra.traceMatrix F b = 0 := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_zero_of_not_isSeparable H]
    rfl
  rw [this, Matrix.det_zero]
```

`mem_span_of_checkMaxAt` takes `[Algebra.IsSeparable (RatFunc K) (FF C)]` as an instance argument, and
`span_eq_integralClosure` derives it from `w ≠ 0` and `a ≠ 0`. `[CharZero K]` is deleted from the two `variable`
lines. *Evidence:* `~/scratch/adr65/c0/cz/NoCZ3.lean`, rc = 0, no `sorry`, axioms clean, an `example` at `K = ZMod 5`
(§10.9a.2). For L2 the separability argument moves into the reduced setting: item (i) of D-C1-3 uses the certificate's
discriminant directly, so the lemma above is needed only for the field case `FF C` (C5's reduced certificates over
`𝔽_p`, C0 obligation O3).

**`checkMaxAt` and `p = 1` (§11.10's second open check).** Accepted. `~/scratch/adr65/c1/p1/P1.lean` (rc = 0):
`y² − 2` (`Δ = 8`) with the power basis and a certificate with `c.p = 1`, `e = 0`, `k = 1`, `Ψ = 0`, `R = −1` passes
`checkMaxAt` and `checkMax`. Controls: a wrong table entry, and `w = 0`, are rejected. This is sound: at `p = 1` the
local conditions are vacuous, and maximality comes from (c1)–(c2) with `det T` a constant. It never arises on a valid
input: if `Δ = disc_y F` is a nonzero constant, `F` defines an étale cover of `𝔸¹` over `ℚ̄`, which is trivial (char.
0), so `F` splits over `ℚ̄(x)` and is not absolutely irreducible. The §11.8 row is updated accordingly.

### 11.6b Sign-off (the lead, 2026-12-13)

**Decided by the lead (2026-12-13), verbatim:** "C1 decisions signed off: D-C1-1 (c4′ chain witnesses: checkChain and
the two certificate fields, trust base), D-C1-2 (AbsIrr as F irreducible in K̄[x][y], decided in C1), D-C1-3 (L2 via
elemR and span_eq_integralClosure_red), D-C1-4 (separability lemma in C1). Estimate 7,500–14,000 accepted. Riskiest
first: L2's trace-integrality lemma for a finite non-field algebra, and the diagonalization library over ℚ[x];
checkpoint after both. Stop rule: report if C1 projects past ~18,200 (30% over). Also include O2 (checkMaxAt at
infinity on Y³ + xY − x⁷ − 1) early."

So §7's C1 row is 7,500–14,000, with the stop at about 18,200. Build order: (1) the trace-integrality lemma (D-C1-3
(ii)); (2) the diagonalization library D1; checkpoint; O2 early.

### 11.7 Statements to be signed off at the end of C1's design (Lean shapes; names provisional)

- **D1 `diagQX`** (untrusted helper, with a spec): `diagQX M = (U, Ui, V, Vi, d)` with `U·M·V = diag d`, `U·Ui = 1`,
  `Vi·V = 1`, over `ℚ[x]`, total. `diagQX_spec` is proved.
- **`round2 C : Option (OrderBasis × MaxCert)`** (finite), **`round2At C.atInf`**, **`normInf`** (Trager), and
  **`absIrrDecide C : AbsIrrResult`** with constructors `accept (B mc Bi mci δ)`, `notSquarefree`, and
  `constants (c m)`.
- **`round2_total : Δ ≠ 0 → ∃ B mc, round2 C = some (B, mc) ∧ checkMax C B mc = true`**, and the same at infinity
  (`checkMaxAt`).
- **`absIrrDecide_accept_sound : absIrrDecide C = accept … → AbsIrr C`**.
- **`absIrrDecide_refuse_sound`**: each refusal implies `¬ AbsIrr C`.
- **`absIrrDecide_complete : AbsIrr C → ∃ …, absIrrDecide C = accept …`** (T9). With the two above, this makes the
  decision exact.
- **`checkMax_map`** (L1) and **`span_eq_integralClosure_red`** (L2).
- The (c4′) checker change, if D-C1-1 is accepted: the new `checkMaxAt` and its soundness, with the statement check
  updated.

### 11.8 Pre-sign-off checklist (items 1–2 and 5 for a design; the rest at the build)

- **Rule 9c.**
  - Problem data, all computed from `F`: `Δ`, `p`, `T`, `Φ`, the curve at infinity, the representation orders, `h`, and
    `H⁰`'s basis.
  - Witnesses: the transforms `U`, `V`, `Vi`, `U′`, `V′`; the Bézout pairs; `Ψ`, `R`; `k` or the chain; `(c, m)`.
  - No checker accepts a supplied sub-problem. The refusal certificate's `c` is a witness, but its claim (`¬AbsIrr`)
    holds for **any** `c` that passes, so it cannot be "chosen" into a false refusal.
- **Degenerate settings.**

| setting | what happens |
|---|---|
| `Δ = 0` | refused, no witness |
| `Δ` constant (`p = 1`) | never on a valid input (§11.6a: an étale cover of `𝔸¹_ℚ̄` is trivial, so `F` is not absolutely irreducible); `checkMaxAt` accepts `p = 1` (§11.6a, `P1.lean`), so the producer needs no special case |
| `n = 1` | excluded by `Valid` (`2 ≤ n`) |
| `F` reducible over `ℚ(x)` | refused: `E` has an idempotent `e ≠ 0, 1` in `H⁰`, so `h ≥ 2` and `c := e` (needs L2 for the totality of this row) |
| `F` irreducible over `ℚ(x)` but not over `ℚ̄(x)` (`y² − 2x²`, `y³ − 2`) | `h = [ℚ̃ : ℚ] ≥ 2` (the field of constants); refused with `(c, m)` |
| a constant `c` forged into the refusal | `c ∉ ℚ` fails |
| `m = 0`, or `m(c) ≠ 0` | fails |
| a non-monic input | excluded: the front end scales `y` (§5) |
| one singular point of high multiplicity | more rounds, still `≤ deg Δ / 2` (T3) |
| `p` composite, a zero divisor met in a diagonalization | none arise: diagonalization is over the PID `ℚ[x]`, and gcds with `p` are taken only at the end. No splitting of `p` and no factorization over ℚ |
| `ℚ` replaced by a number field `k` (milestone 4's `Kᵢ`) | the same algorithm, over `k[x]`; L1 transports certificates |

- **Path coverage.** Every branch of `absIrrDecide` lands in a stated lemma (§11.4–11.5). The end-to-end test at the
  build runs it on §10's three curves and `Test/GCChecks.lean`'s.

### 11.9 Estimate (new Lean lines)

| piece | lines |
|---|---|
| D1: diagonalization over `ℚ[x]` with transforms, and its spec; inverses mod `p` by Bézout | 1,200–2,000 |
| one Round-2 round: `T`, the trace-radical generators, `Φ`, the dichotomy, `Λ′` and its basis, structure constants | 1,000–1,800 |
| totality T1–T4, T6: invariants, the integrality of `(I : I)` (Cayley–Hamilton), the discriminant drop, fuel | 1,000–1,800 |
| T5: zero power traces ⇒ nilpotent in characteristic 0, via Newton's identities; plus (c4′) and its soundness if D-C1-1 is accepted | 800–1,500 |
| infinity: T7, Trager's normalization (T8), the final certificates, `w₀ = 1` | 800–1,500 |
| L1 (`checkMax_map`) | 300–600 |
| L2 (reduced-algebra S3/S4, with the separability patch) | 1,000–2,000 |
| `absIrrDecide`, its three soundness lemmas and its completeness | 800–1,500 |
| statements, statement checks, tests and forgeries | 500–1,000 |
| **total** | **7,400–13,700** |

This is **above §7's C1 row (4,000–8,000)**. The §7 row had counted the converse of (5.53) (not needed, §11.2) but not
the following:
- the diagonalization library (Mathlib's Smith form is existence only);
- the (c4) cost problem;
- L2;
- the absolute-irreducibility decision in both directions.

**Proposed:** replace the C1 row's estimate with **7,500–14,000**. The class-C total moves from 50,000–100,000 to
about 53,000–106,000.

### 11.10 Evidence

The prototype's results are §11.10a (v2); the Lean evidence for the decisions is §11.6a.

Not done: any Lean in `Risch/`. The two open checks are settled (§11.6a): `Round2`'s core uses no domain hypothesis,
and `checkMaxAt` accepts `p = 1`.

### 11.10a The prototype (2026-12-13)

`~/scratch/adr65/c1/proto/`: `prod.gp` (the producer, untrusted), `check.gp` (an independent transcription of
`checkMaxAt`/`checkMax`, `Defs.lean` lines 249–297, plus (c4′) and the refusal check; ring arithmetic, `%` by `F` and
by `c.p`, equality tests, and a check that every witness is a polynomial), `run.gp`, `proto.gp`, output `proto.out`
(rc = 0). Written by a sub-agent of this session, capped at 8 GB, `nice 19`, no lock; the sub-agent read the output
line by line, and I checked the totals line. **186 checks, 0 failures.** Every certificate below was checked by
`check.gp`, not by the producer.

*Accepted inputs (12 of 12).* Each ends with both certificates passing and the δ check (`w₀ = 1`, `δ₀ = 0`,
`δᵢ ≥ 1`); the re-run on the normalized basis stops at once (T6). Rounds: `deg disc` per round, index in brackets.

| input | n | deg Δ / deg p | finite rounds | rounds at ∞ | Trager steps | δ | h | g | D against |
|---|---|---|---|---|---|---|---|---|---|
| nodal quartic (§10.9a) | 4 | 12 / 11 | 12→10 [x] | stops | 1 | {0,1,2,2} | 1 | 2 | `q` ✓ |
| cuspidal quartic | 4 | 12 / 10 | 12→10 [x] | stops | 1 | {0,1,2,2} | 1 | 2 | §10.9a.1 ✓ |
| n = 5 nodal | 5 | 20 / 19 | 20→18 [x] | stops | 2 | {0,1,2,3,3} | 1 | 5 | §10.9a.1 ✓ |
| E1 `Y³ + xY − x⁷ − 1` | 3 | 14 / 14 | stops | 18→16 [t] | 0 | (0,3,5) | 1 | 6 | `Δ` ✓ |
| `C_cusp` (`Test/GCChecks.lean`) | 2 | 3 / 1 | 3→1 | stops | 0 | (0,1) | 1 | 0 | Lean basis ✓ |
| `C_tri` | 3 | 18 / 5 | 18→14→10 [x²−x, x²] | stops | 0 | {0,2,3} | 1 | 3 | Lean basis ✓ |
| `C_quart` | 4 | 12 / 4 | stops | stops | 0 | (0,1,2,3) | 1 | 3 | ✓ |
| `C_cuspInf` | 2 | 1 / 1 | stops | stops | 0 | (0,1) | 1 | 0 | ✓ |
| `C_cub` | 3 | 2 / 2 | stops | 6→4 | 0 | (0,1,1) | 1 | 0 | ✓ |
| `C_six` | 6 | 6 / 6 | stops | 30→28→24→18→10 | 0 | (0,1⁵) | 1 | 0 | none on file |
| `(y² − x³)² − x⁷` (high multiplicity) | 4 | 21 / 2 | 21→19→15→9→7→5→3 | stops | 0 | {0,1,1,1} | 1 | 0 | none on file |
| ordinary triple point | 4 | 12 / 5 | 12→10→6 | stops | 3 | {0,1,1,1} | 1 | 0 | none on file |

Every enlarging round had a nonconstant index and lowered `deg disc` by `2·deg(index)` (T2). On every input
`Σ_{i≥1}(δᵢ − 1) = (deg D_fin + v_t(D_∞))/2 − n + 1`, a consistency check between the normalization and the two
Round-2 discriminants (the only check for the three rows marked "none on file"). `p = 1` arose on no accepted input
(§11.6a).

*Refusals (6 of 6).* `(y − x)²(y + 1)`: `Δ = 0`. `y² − 2x²`: `h = 2`, `c = y/x`, `m = T² − 2`. `y³ − 2`: `p = 1`,
`h = 3`, `c = y`, `m = T³ − 2`. `(y² − x)(y − 1)` (reducible over `ℚ(x)`): `h = 2`, `c = 72(y² − 1)/(x − 1)`,
`m = T² − 72T`. `y⁴ − 2x⁴`: `h = 4`, `c = y³/x³`, `m = T⁴ − 8`. `y⁴ − 2x²`: `h = 2`, `c = y²/x`, `m = T² − 2`. Each
`(c, m)` passes the refusal check.

*(c4) cost, for D-C1-1.* All 24 certificates have `k ≤ n` (T5). Measured: `C_six` at `∞` (`n = 6`, `k = 5`):
7,776 products and 9,438 ms today, 144 products and 228 ms with the chain; `C_quart` (`n = 4`, `k = 4`): 256 vs 48
products, 51 vs 2 ms; `(y² − x³)² − x⁷` at `∞`: 256 vs 48, 54 vs 3 ms; at `k = 2` the costs are equal. With `k = n`:
`nⁿ` vs `(n − 1)n²` is 256 vs 48 (`n = 4`), 3,125 vs 100, 46,656 vs 180, 823,543 vs 294, 16,777,216 vs 448 (`n = 8`).
Chain forgeries on the nodal quartic, all rejected: a chain one level short; `k = 1`; level 2 as `p·I` with witnesses
solved over `ℚ(x)` (not polynomial); a generator zeroed; `L₁ ≠ G`.

*Negative controls of the checker* (all rejected; the honest certificate accepted): `Ψ` perturbed; `Ψ = R = 0`;
`k = 0`; `w = 0`; `d = 0`; `p = 1` with the original witnesses; a non-polynomial entry of `R`; basis rows permuted;
`num` padded with trailing zeros past length `n`; a zero denominator; the non-maximal power basis with a forced-stop
certificate; the power basis with the honest final certificate; the high-multiplicity order one round early with a
forced-stop certificate. Refusal controls: `c ∈ ℚ`, `m = 0`, `m(c) ≠ 0`, `m ∉ ℚ[T]`.

*What the prototype changed in the design* (all applied above):
1. Step 3's exponent sign (§11.3).
2. **Diagonalizing the exact `Φ` blows up** (on the `n = 5` curve, `Φ` is 25×5 with `deg p = 19`: over 15 minutes,
   stopped). The producer diagonalizes `[Φ mod p ; p·I]`: every `Dᵢᵢ` divides `p`; in the stop case `Ψ` is the first
   `n²` columns of the transform and `R = Ψ₁Q − Ψ₂` with `Q = (Φ − Φ mod p)/p`; when enlarging, `V′_{·i}` is reduced
   mod `g′ᵢ` first. The `n = 5` curve's Round 2 then takes about 28 s. PARI's own `matsnf` did not finish a 5×5
   polynomial matrix in about 4 minutes, so D1 (§11.9) is a real library item, at its estimate's upper end.
3. At `p = 1`, "inverse mod `p`" is 0 and breaks (c5); in the stop case the `Dᵢᵢ` are constants and `1/Dᵢᵢ` is used.
4. The refusal check must require `m ∈ ℚ[T]` (in Lean, the type does it; §11.5 now says so).

*Caveats.* The checker is a PARI transcription, not Lean's `checkMaxAt` (`%` by `F` where Lean uses `yreduce`); Lean
evidence is §11.6a's. Three discriminants have only the genus consistency check. The per-input timings in
`proto.out`'s decision lines are not meaningful (`gettime` reset inside); only the (c4) columns are. C0 obligation O2
(a real `checkMaxAt` at infinity on E1's curve) remains a build test: the prototype's certificate at infinity for it
passed `check.gp`, not Lean.

### 11.11 Build log (branch `adr65-c1b`)

**Checkpoint 1 (2026-12-13): the two riskiest items, and O2.** As the lead asked (§11.6b): stop and report after
both.

| item | where | lines | estimate it falls under | status |
|---|---|---|---|---|
| L2's trace-integrality lemma, D-C1-3 (ii) | `Risch/GC/K/TraceIntegral.lean`: `isIntegral_trace_of_free` (finite free `K`-algebra, not necessarily a field), `trace_mem_range_of_free`; `Test/Adr65TraceIntegral.lean` (on `ℚ × ℚ`, which has zero divisors) | 95 + 20 test | L2, 1,000–2,000 | proved; axioms clean; not yet used (L2 itself is next) |
| D1, the diagonalization library over `K[x]` | `Risch/GC/Diag.lean` (generic over a commutative ring with Euclidean data: elementary operations as matrix products, least-size pivot, stages by well-founded recursion, `diag_spec`: `U·A₀·V = A`, `Vi·V = 1`, `A` rectangular-diagonal, total); `Risch/GC/DiagPoly.lean` (`eucPoly` with the remainder `a − (a/b)·b`, since CompPoly's `%` is scaled by `lc⁻¹`; the checker's list format; `diagT_spec`: (c3)'s identities as `meq … = true`); `Test/Adr65Diag.lean` | 470 + 117 + 53 test | D1, 1,200–2,000 | proved; axioms clean; the stacked `[Φ mod p ; p·I]` uses the same rectangular `diag`; the gcd/Bézout fields of (c3) belong to the Round-2 round |
| O2 (re-check R4) | `Test/Adr65O2.lean`: the real `checkMaxAt` on `C.atInf` for `Y³ + xY − x⁷ − 1` with the prototype's certificate for `z^δ w`; the emitted curve equals the library's `C_E1.atInf`; 5 negative controls | 30 test | — | passes |

*Found on the way.* Function-valued matrices in executable code are recomputed at every entry (the compiler
eta-expands function-valued definitions): a 2×2 diagonalization took 45 s until the state was stored as row arrays,
after which a 25×5 runs in about 2 s. The rest of C1 keeps matrices in arrays or lists on executable paths.

*Measured.* Tests: `Adr65TraceIntegral` and `Adr65O2` about 3 s each, `Adr65Diag` 2.2 s; peak about 3 GB each.
D1 was built by a sub-agent of this session on `adr65-c1-d1` (merged into `adr65-c1b`); I re-ran its test file and
`#print axioms` for `diag_spec` and `diagT_spec` (`propext, Classical.choice, Quot.sound`).

*Projection.* 682 library lines so far against the two items' combined lower estimates (L2's part and D1:
2,200–4,000 together; the trace lemma is a fraction of L2). Both risky items came in under their estimates. Nothing
projects C1 past its 14,000 upper estimate, let alone the ~18,200 stop. Next: L2 (`elemR`,
`span_eq_integralClosure_red`, with the separability patch, D-C1-4), then the Round-2 round.

**Checkpoint 2 (2026-12-13): L2.** Lead (2026-12-13): "Checkpoint 1 accepted. … Continue: L2 (elemR,
span_eq_integralClosure_red, separability patch), then the Round-2 round. Same stop rule (~18,200); report at the next
natural checkpoint without waiting."

| item | where | lines | status |
|---|---|---|---|
| Round 2's abstract core generalized | `Round2.lean`: `discr_smul_mem_span` (any commutative `K`-algebra with a basis; the discriminant's nonvanishing a hypothesis; trace integrality by `isIntegral_trace_of_free`) and `Maximal.mem_of_local` (any nontrivial commutative `K`-algebra; `p` cancelled as a unit; `w = 0` handled: then `p` is a unit) | +46 / −16 net in `Round2.lean`, `K/Maximal.lean`, `K/OrderGlue.lean` | full `lake build` green (6,096 jobs) |
| the separability patch (D-C1-4) | `[CharZero K]` deleted from `K/Maximal.lean` and `K/OrderGlue.lean`; `span_eq_integralClosure` derives the discriminant's nonvanishing from `w ≠ 0` and `a·a₂ = pᵉ` | in the row above | **deviation from the signed-off text:** `isSeparable_of_discr_ne_zero` is not needed and was not added, because the generalized core no longer asks for separability at all. Same outcome (`checkMax` sound over any field), less code |
| L2 | `K/MaximalRed.lean`: `OrderBasis.elemR` (the signed-off body), `OrderBasis.spanR`, `span_eq_integralClosure_red` (no irreducibility; nontriviality derived from `checkMax`'s `Valid`), `elemR_eq_elem`, `spanR_eq_span`. A copy of `K/Maximal.lean`'s chain: `Fact` binders replaced by `Nontrivial (FF C)`, denominators inverted through `RatFunc` (`invA`), the order-facts proof rewritten with `linear_combination` against the unit equations. The signed-off text's `abbrev E C` was not added: `FF C` is already `AdjoinRoot C.toPolyK` with no irreducibility, so it is used directly | 1,072 | proved, axioms clean |
| L2 test | `Test/Adr65L2.lean`: `checkMax` on `(y² − x)(y − 1)`, reducible over `ℚ(x)` (prototype certificate), passes; `span_eq_integralClosure_red` applies with no irreducibility instance; 4 negative controls | 32 test | passes, 2.7 s, peak 4.1 GB |

`Test/GCChecks.lean` re-run after the change: passes (6.7 s). *Running total:* about 1,800 library lines (trace lemma
95, D1 587, L2 1,072, core changes ~46), 135 test lines. L2 came in at the low end of its 1,000–2,000. Nothing projects
past 14,000. Next: the Round-2 round.

**Checkpoint 3 (2026-12-13): D-C1-1 in the checker; the Round-2 producer runs.**

| item | where | status |
|---|---|---|
| D-C1-1, (c4′) | `Risch/GC/Defs.lean` (+26/−6): `MaxCert.ch`, `MaxCert.chW` (default `[]`), `chLevel`, `checkChain` verbatim from §11.6a; (c4)'s enumeration replaced by the `checkChain` call. Soundness: `prod_G` re-proved from the chain in `K/Maximal.lean`, `K/MaximalRed.lean`, `GC/Maximal.lean` (statements unchanged). Built by a sub-agent on `adr65-c1-c4` (12afd805, 8d720b95, 02612c4c, 92d8ea13), merged; I checked the `Defs.lean` diff against §11.6a | full build green (6,099 jobs); every test that mentions `MaxCert`/`checkMax` passes **except `Test/K0Compat.lean`** (below) |
| migration | `Risch/GC/ChainProd.lean` (57 lines, untrusted): `MaxCert.withChain` computes a compact chain (a `K[x]`-basis of `n` generators per level through D1, witnesses by exact division). Deviation from the brief's `withEnumChain`: enumerated levels would make the checker's witness sums quadratic in `nʲ` (≈ 6·10⁷ list operations for `C_six` at ∞). Certificates in 18 test files wrapped; the two kernel tests carry literal chains; `scripts/gc/emit.py`, `prod.py` emit the wrapper | forgeries: "k one too small" now also drops the last level, so it is rejected as "last level not in `pO`"; the Smith/`a`/`k` forgeries (M15, M18, M20, M21, M25) re-wrapped so their chains are honest and the intended check rejects them; `k := 0` rejected by `1 ≤ k` |
| (c4′) tests | `Test/Adr65Chain.lean`: the honest compact cusp chain passes, the 8 forgeries of §11.6a are rejected | passes, 3.5 s |
| speed | the four slowest check files: `Adr45Checks` 169 → 134 s, `Adr43Checks` 191 → 104 s, `Adr35Checks` 163 → 96 s, `Adr38Tests` 93 → 70 s (old → new checker; peak 4.5–5.6 GB unchanged) | — |
| the producer | `Risch/GC/R2Prod.lean` (≈ 200 lines, untrusted): structure constants by solving against the numerator matrix through D1; (c2)/(c3) fields; `Cw` by exact division through `G⁻¹ = diag(1/h)·Vi`; the stacked `[Φ mod p ; p·I]` diagonalization and the dichotomy; `round2` with fuel; certificates with compact chains | `Test/Adr65R2Prod.lean`: its certificates pass the real `checkMax` (cusp, `C_tri`, E1, high multiplicity) and `checkMaxAt` at ∞ (cusp, E1, high multiplicity), 6 s. By hand: nodal quartic finite and at ∞ (≈ 40 s), cuspidal quartic (≈ 29 s), all pass |

**Open: `Test/K0Compat.lean` (needs the lead's decision; a check's logic).** It freezes the pre-K0 `checkMaxAt` in
`Risch.GC.Old` and proves it equal to the generic one at `K = ℚ` (`checkMaxAt_eq`, `checkMax_eq`); under D-C1-1 that
equation is false by design, and `Old.MaxCert`'s conversion lists the old 23 fields. It fails with 4 errors, which
blocks the gate. Options: **(a, recommended)** re-freeze `Old.MaxCert`/`Old.checkMaxAt` to the new text (so the file
keeps checking K0's genericization, now of the D-C1-1 checker); `scripts/test_k0_compat.py`'s one checker control
(R4, `checkMax`'s `w`-degree line) is untouched by the change, so all its controls stay meaningful; (b) drop the two
checker equations (K0 is long done).

**Measured debt: the producer's speed on `n = 5`.** Interpreted (`#eval`), one round on the `n = 5` curve took 190 s
before the `Cw` fix (88 s of it the solve through a fresh diagonalization of `G`, now gone); the stacked
diagonalization alone is ≈ 100 s (D1's Euclidean pivoting on `30 × 5` entries of degree ≤ 18, rational
coefficients). The full finite part on `n = 5` did not finish in 30 min interpreted (the PARI prototype: 28 s). This
is a reference producer (decision 5: speed-ups after measurement); candidates are reducing the stacked block mod
`p` during elimination and a compiled run.

*Running total:* about 2,250 library lines (trace lemma 95, D1 587, L2 1,072, core changes ~46, (c4′) checker and
proofs ~230, chain producer 57, Round-2 producer ~200) plus tests. Next: the totality proofs (P1–P6: gcd/split specs
and (c2)/(c3); the solver's correctness and (c0), (c1), (c5)'s `Cw`; the stop-case `Ψ`/`R` algebra; T5; the enlarge
case's invariant and discriminant drop; `round2_total`).

**Checkpoint 4 (2026-12-13): Round 2's totality proved.** Lead (2026-12-13): "Test/K0Compat.lean: option (a) … Compact-chain
migration accepted. Record the Round-2 producer's speed (including the n = 5 total) as measured debt under decision 5.
Then the totality proofs P1–P6, as planned."

- **`Test/K0Compat.lean`** re-frozen to the signed-off §11.6a text (8a244ef5); `scripts/test_k0_compat.py`: all 5
  controls behave.
- **Speed recorded** as known-debt 44 (a5b6c0f5): the `n = 5` total exceeded 60 min interpreted (not measured to
  completion); the cuspidal quartic ≈ 29 s without the chain, > 15 min with `withChain`. Known-debt 38 marked resolved
  by D-C1-1.
- **The headline theorems** (`Risch/GC/R2Total.lean`; no hypotheses beyond the stated ones; axioms clean):
  - `round2_total [CharZero K] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hd : discOf C (powBasis C.n) ≠ 0) :
    ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true`;
  - `round2_total_at [CharZero K] (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hd : discOf C.atInf (powBasis C.n) ≠ 0) :
    ∃ B c, atInfinity C = some (B, c) ∧ checkMaxAt C.atInf B c = true`.
- **The pieces** (built by sub-agents of this session on their own branches, each merged and re-built here):

| piece | file(s) | content |
|---|---|---|
| P1 | `R2Spec.lean` (489) | `gcdB_spec` (Bézout, associated to the gcd, monic), `gcdB_bezout_one`, `sqfree_spec` (char 0), `splitAW_spec`, `expOf_spec` |
| P2 | `R2Solve.lean` (205) | `solve_spec`: the solver returns the true coordinates when they are polynomial; `tables_one_spec`, `tables_m_spec` |
| P3 | `R2Spec.lean` | `stopPR_spec`/`stopPR_meq`: `ΨΦ = 1 + pR` (needs `Phi.length = n²`, true by construction) |
| P4 (T5) | `TraceNil.lean` (245) | `pow_eq_zero_of_trace_pow` (char 0, by an idempotent and `IsIdempotentElem.eq_zero_of_trace_eq_zero`, no Newton identities), `dvd_pow_of_dvd_trace_pow` (mod a squarefree `p` over `K[x]`), `prod_mem_of_traceRadP` (products of more than `n(n − 1)` trace-radical elements lie in `pL`, by pigeonhole). The ideal bound `Iⁿ ⊆ pL` was not proved; `withChain`'s fuel was raised to `n² + 2` instead (0eaf69e4) |
| P4b | `ChainSpec.lean` (474) | `withChain_checkChain`: the chain producer's certificate passes `checkChain` given the products' divisibility; `withChain` changes only `k`, `ch`, `chW` |
| invariant | `R2Inv.lean` (90) | `R2Inv`, `R2InvLoc` (without `discDvd`, for infinity), `R2Core`; `discOf` (the producer's `det T`), `discDeg` |
| bridge | `R2Bridge.lean` (148) | `bridgeCore`: `R2Core` ⇒ the producer's tables are the true structure constants (`KR.BasisFacts`) |
| P5 | `R2Enlarge.lean` (211), `R2EnlargeMain.lean` (1,299) | `enlarge_spec'`: an enlargement keeps `R2Inv` and drops `discDeg` by ≥ 2; `Λ′ = (I : I)` (the multiplier ring) from the stacked diagonal form; integrality by a domain-free determinant trick (`isIntegral_of_mul_mem_fg`) |
| P6 | `R2Stop.lean` (334), `R2Total.lean` (401) | `stop_sound'`: a stop passes `checkMaxAt` (every clause); `round_ne_stuck`; the fuel loops; `stop_w_const` (the global cofactor is a nonzero constant); the two headline theorems |

- **Found and fixed on the way:** (i) the producer's stop branch inverted `D2ᵢᵢ` as a constant, but D1's form is
  diagonal, not Smith, so `D2ᵢᵢ` coprime to `p` need not be constant: Ψ now uses the Bézout inverse mod `p` and
  `R = (ΨΦ − 1)/p` exactly (94107bf6); (ii) D1's invariant now carries a left inverse of `U` (`diag_U_inv`,
  28ad6dd9), needed by the solver; (iii) duplicate definitions between `R2Stop` and `R2EnlargeMain` (57050587).
- **Steps 3–4, executable** (`R2Decide.lean` 236, untrusted; `R2Refuse.lean` 41): Trager's normalization (v2 sign),
  `hdim`, `absIrrDecide` (`accept`/`notSquarefree`/`constants`, plus `stuck` for fuel exhaustion, to be shown
  impossible), and the refusal checker `checkConstants`. `Test/Adr65Decide.lean`: accepts (cusp, E1 with
  `δ = (0, 3, 5)`, `C_tri`) with both certificates passing; refusals (`(y − x)²(y + 1)`, `y² − 2x²`, `y³ − 2`,
  `(y² − x)(y − 1)`) with `checkConstants` passing; 9 negative controls. **`checkConstants` is new trust-base text
  (the refusal certificate's checker): §11.5 signed off its design, not this Lean text — for sign-off.**
- **Checks:** full `lake build` green (6,113 jobs); all 16 C1-related test files pass (`Test/Adr65*.lean`,
  `GCChecks`, `K0Compat`; each ≤ 16 s, ≤ 4.2 GB).
- **Size:** 6,505 library lines added in `Risch/` since the design branch (largest: `R2EnlargeMain` 1,299,
  `MaximalRed` 1,152, `Diag` 512, `R2Spec` 489, `ChainSpec` 474), plus tests. **Remaining for C1:** `checkMax_map`
  (L1), the proofs of Steps 3–4 (Trager's normalization terminates and gives a basis normal at infinity, T8; the
  refusal soundness of `checkConstants`; the acceptance soundness via L1 + L2; completeness, T9, including
  `Δ ≠ 0` on absolutely irreducible inputs and that `absIrrDecide` is never `stuck`), and the statement checks:
  about 2,400–4,600 lines, for a projected C1 total of about 8,900–11,100 (estimate 7,500–14,000; stop at ~18,200).

**Sign-off (the lead, 2026-12-13), verbatim:** "checkConstants signed off; in its soundness proof, make explicit that
"c is not a constant" means c ∉ K in E's canonical representation. Continue: checkMax_map (L1), T8, refusal and
acceptance soundness, T9 (including Δ ≠ 0 on absolutely irreducible inputs and "never stuck"), then the statement
checks. Same ~18,200 stop."

**Checkpoint 5 (2026-12-13).** After the sign-off of `checkConstants`:

| item | where | status |
|---|---|---|
| `AbsIrr` (D-C1-2) | `Risch/GC/Defs.lean`, the signed-off text; `Test/Adr65AbsIrr.lean` proves both sanity tests | done |
| L1 | `CheckMap.lean` (362): `checkMaxAt_map`, `checkMax_map`, `atInf_map`, `checkMaxAt_atInf_map`, for any field hom (automatically injective) | proved |
| refusal soundness | `R2RefuseSound.lean` (548): `checkConstants_sound : checkConstants C c m = true → ¬ AbsIrr C`. **As the lead required**, `const_iff`/`notConst_iff` make explicit that the checker's "not a constant" clause means `c ∉ K` in E's canonical representation (coordinates over `1, y, …, y^{n−1}`, unique by `KR.powers_indep`) | proved |
| `Δ ≠ 0` on `AbsIrr` inputs | `R2RefuseSound.lean`: `discOf_powBasis_ne_zero`, `discOf_atInf_powBasis_ne_zero` (irreducibility at infinity through `t ↦ 1/t` and `scaleRoots`) | proved |
| acceptance soundness | `R2Accept.lean` (609): `checkAccept` (the acceptance check: both certificates, `mci.p = t`, the δ check, `B`'s first element `1`, `deltaRelJ`: `Biⱼ = t^{δⱼ}·φ(Bⱼ)`), `irreducible_of_checkAccept`, `accept_sound : checkAccept … = true → AbsIrr C` (base change to `K̄` by L1, L2 there, an idempotent from a factorization, the degree-at-infinity bound) | proved. **`checkAccept` is new trust-base text, for sign-off** (§11.5 named its parts, not this text) |
| T9 | `R2Complete.lean`, `R2HOne.lean`, `R2T6.lean` (T6: Round 2 stops at once on a maximal basis), `R2InfRel.lean` (the producer's element at infinity satisfies `deltaRelJ`), `R2AcceptStep.lean`: `absIrrDecide_complete_of (hn) (hl) (hA) (hT : … TragerFacts …) : ∃ …, absIrrDecide C = .accept … ∧ checkAccept … = true` | proved modulo `TragerFacts` (T8 and its consequences: the local coordinates' semantics, the Trager loop within `tragerFuel`, `h = 1` by the dimension count, the re-run invariants); a sub-agent is on it |
| producer changes | `absIrrDecide` split into `decideFrom`/`acceptStep`/`constantsStep`; `leftKernel` on D1; **`tragerFuel`** computes the exact gap `ord_t det M − Σkᵢ` (the fixed fuel was not provably enough) | `Test/Adr65Decide.lean` passes unchanged |
| statement checks | `Test/Adr65Statements.lean` pins `round2_total`, `round2_total_at`, `checkConstants_sound`, `accept_sound`, `span_eq_integralClosure_red`, `discOf_powBasis_ne_zero`, `checkMax_map`, `checkMaxAt_atInf_map`; `scripts/test_adr65_statements.py`: 2 positive, 13 negative controls pass | **draft, for sign-off** (the pinned texts and the new script); `absIrrDecide_complete` to be added when proved |

*Size:* 9,309 library lines added in `Risch/` since the design branch (`git diff --numstat origin/adr65-c1...HEAD -- Risch`). The remaining
`TragerFacts` is estimated at 500–1,200 lines: projected C1 total about 9,800–10,500 (estimate 7,500–14,000; stop
~18,200).

**Sign-off (the lead, 2026-12-13), verbatim:** "checkAccept and the statement checks (Test/Adr65Statements.lean,
scripts/test_adr65_statements.py) signed off; condition: pin absIrrDecide_complete in the same file before C1's
gate. Continue with TragerFacts; when T9 is unconditional, finish the statement checks and gate C1."

**C1 complete (2026-12-13), for the gate.** T9 is unconditional:
`absIrrDecide_complete [CharZero K] {C} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AbsIrr C) :
∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true`
(`Risch/GC/R2InfFacts.lean`; through `R2H0.lean`'s `absIrrDecide_complete_mod_inf`, `R2Trager.lean`'s T8
`trager_T8`, `hOfK_eq_one`, the re-runs). With `checkConstants_sound`, `accept_sound` and
`discOf_powBasis_ne_zero` the decision is exact: a refusal proves `¬ AbsIrr`, an acceptance proves `AbsIrr`, and
every absolutely irreducible input is accepted. The lead's condition is met: `absIrrDecide_complete` is pinned in
`Test/Adr65Statements.lean` (`scripts/test_adr65_statements.py`: 2 positive, 16 negative controls pass), with
lemma-map row RISCH-0065-5. Preflight passes. *Size:* 12,436 library lines (−37) and 1,015 test lines, counted from the merge base with `main` (`2f664d51`) so that main's own work merged in is excluded (estimate 7,500–14,000; stop ~18,200). Main merged in before the gate.

**C1 landed (2026-12-13):** merged to `main` through `gate_merge.sh` (merge `c8ddd83e`, CI record `349ba2ed`, local CI passed in 54 min).

### 11.12 Amendments to C1 and C2 (pointers, added at the lead's request, 2026-12-15)

- **Amendment C** (known-debt 44): C1's chain construction on `Iʲ + pΛ` (a mod-`p` chain) and Round-2 speed. Note: `notes/decisions/0065-amendment-C-chain.md`. Signed off by the lead (2026-12-15); merged `5eafd997` (CI record `b4f9b1bc`). It changes no checker, certificate format or pinned statement, and nothing under `Risch/GC/C5*`; C5a's test expectations were re-checked and are unchanged (its §8).

- **Amendment D** (known-debt 45, with known-debt 44's F4): C2's place producer speed (G1 precision from the fibre's largest `e`, with G1b; G2; G3 `α` from a first subresultant, verified with a fallback; G5 fast CompPoly division as a global `@[csimp]`). Note: `notes/decisions/0065-amendment-D-places.md`. Approved by the lead (2026-12-15); merged `7e317dfe` (CI record `fbd5217e`). No checker, certificate-format or pinned-statement change, and nothing under `Risch/GC/C5*`; G1 changes `fibreC2`'s body, which is not yet body-pinned (§18.17's follow-up). Its copy `Risch/AlgC/M4/P6/ApproxF.lean` (known-debt 49) goes once C5c-2 scopes `[PerfectField K]` in GC/K.

- **Amendment E** (known-debt 45): G4, a smaller residue-field generator by an integral LLL, verify and fall back.
  Note: `notes/decisions/0065-amendment-E-g4.md`. Filed design, not built (the lead chose E-(b), 2026-12-15).

- **Amendment F** (known-debt 45): C2's transport precision from `v_π` instead of degrees (the bound §12.8's transport plan, item 5,
  planned), with the consumer audit of C3, C4b and C4. Note: `notes/decisions/0065-amendment-F-precision.md`. Signed
  off 2026-12-16 (F1–F4; C4 option (ii); (α′), today's `NC` where `π = x`) and built (the note's §11).

## 12. C2: places at singular points by Newton–Puiseux (design v2, signed off 2026-12-14)

### 12.0 The request (the lead, 2026-12-13), verbatim

"After C1's gate lands: next, C2's design (places at singular points by Newton–Puiseux: the producer, and the proof
that its output always passes checkFibreK), docs only, surveying milestone 3's infinity machinery and milestone 4's
branch producers before estimating; stop for sign-off. Also in that pass: confirm the current genus-0 status
(milestone 3's caveat; anything in P or C) and add genus 0 explicitly to ADR 0065's plan: parametrizing rational
curves (line or conic; Legendre for conics without rational points; adjoint curves for singular ones), where it fits
among C1–C7, the theorem shape (every integrand answered "integral"), and a rough estimate."

### 12.1 What exists (surveys G and H, 2026-12-13, read-only, on `origin/main` = `0294063a`)

Two read-only surveys by sub-agents of this session (G: places machinery; H: genus 0). Every file and line cited
below was read at `origin/main`; line counts are `wc -l` of the blob.

**The checker side is generic and needs no change.**
- `PlaceWK`, `FibreWK`, `checkPlaceK`, `checkFibreK`, `checkSuppK` (`Risch/GC/Generic.lean`, 331 lines).
  `checkPlaceK` reads a place as `x(t) = α + c·tᵉ` (`PlaceWK.xs`, :66) and `y(t) = Σ ysᵢ tⁱ` over `K[z]/(μ)`, checks
  irreducibility of `π`, `μ`, `π(α) ≡ 0`, a Hensel clause (`f(x(t), Σ ysᵢtⁱ + tᴺZ)` vanishes below `t^M`, the `t^M`
  coefficient `h(Z)` has a simple root `z0`), a uniformizer `unif` and a residue generator `resgen` read **through the
  basis `B`** (`elemSeries`, `ord(den) + 1 < N`). `checkFibreK` adds `Σ eᵢ·deg μᵢ/deg π = n` and separators for every
  pair of places.
- Soundness: `fibre_complete_of_basis` (`Risch/GC/K/Fibre.lean:144`, needs only `BasisFacts`), `fibre_complete`
  (:258), `fibre_complete_atInf` (:281); `place_ideal*` (`K/Ideal.lean`), `exists_expansion` (`K/Expansion.lean:226`).
  These give: the listed places are distinct maximal ideals over `π` with the stated `e`, `f`, and **every** prime over
  `π` is listed.
- Assembly: `checkFibreK_of_named` (`Risch/AlgC/M3/FibreNamed.lean:26`, 66 lines, generic, `BasisFacts` only):
  `checkFibreK` from checked places, the degree sum, and separators read at named ideals.
- Infinity is the fibre `t = 0` of `C.atInf` (`Curve.atInf`, `infExp`; `irreducible_atInf`, `atInf_equiv`).

**The producer side is class-specific; nothing computes a Newton polygon.**

| piece | file(s), lines | scope | totality | reusable for C2 |
|---|---|---|---|---|
| M3's infinity producer `infData3`/`infN3`/`infW3`/`fibreInfOf3` | `M3/FibreInf3*.lean` 110 + 568 + 180 | Kummer: a one-edge Newton polygon at infinity done by hand (`wⁿ = tʳV`, `e = n/gcd(n, d)`, residual `Yᵍ − ℓ` squarefree) | yes (ℚ `checkFibre`) | as a template only |
| M3's generic bridges `place_of_hom`, `branchEmb`, `ResInfSer`, `ordInf_exact3`, `FibreBC3` | `M3/` 184, 189, 156 + 128, 199 | generic | — | yes |
| M4's place producer `placeP`, `liftYs`, `coefF`, `cwP`; `checkPlaceK_placeP` | `M4/P6/PlaceProdP.lean` 194, `PlaceMainP.lean` 299, `BranchH.lean` 236 | smooth: `F_x(α, η) ≠ 0` when `e ≥ 2`, judged against the power basis `powBK` | yes, under `SmoothProjP` | partly: the `coefF`/`liftYs` arithmetic and `hensel_conj_of` (`PlaceCheckP.lean:31`) |
| M4's fibre producers `fibreQP`, `fibreNFP`, `supportP` (one place per factor of `F(α, Y)`) | `M4/P6/SupportP.lean` 81, `FibQ*P`, `FibNF*P`, `SuppFactsP` | smooth; `hsm` used only through `fx_ne_zero_of_smooth` | yes, under `SmoothProjP` | partly: factoring over `K(α)` (`FactorDeliverable`) and the sum bookkeeping |
| ramification lemmas `normalize_branch`, `exists_lambda_c`, `ram_hensel`, `unif_order`, `taylor_shift_div` | `M4/P6/Ram.lean` 67, `RamWit.lean` 196, `RamOrd.lean` 138 | generic statements | — | **yes**: `taylor_shift_div` takes any `e` (here `ord_t F_y + 1`) |
| Newton polygon | none in Lean (`JacK/NewtonPoly.lean` is univariate p-adic), none in `scripts/`, none in Mathlib v4.35.0 | — | — | no |

So C2's new parts are: the Newton–Puiseux producer itself, the uniformizer/residue-generator/separator choice in
the coordinates of C1's maximal basis, the precision bounds, and the totality proof. The checker, its soundness and
the final assembly lemma exist.

### 12.2 The producer (v2, 2026-12-14: the prototype's corrections, §12.6a, applied)

Input: the curve `C`, C1's maximal basis `B` with its certificate (`checkMax`), a monic irreducible factor `π` of
the discriminant `D` (finite fibres), or `π = t` on `C.atInf` with the local basis (infinity). If `π` has
non-integral coefficients, the producer works with an integral monic defining polynomial (`α = w/λ`, `w` a root of
`λ^{deg π}·π(w/λ)`). Over `K(α) = K[z]/(π)` (`α` a root of `π`; for `deg π = 1` this is `K`):

1. **Rational (Duval) Newton–Puiseux at `x = α`.** Write `G(X, Y) = F(α + X, Y)` (Taylor shift in `x`, existing).
   Factor `G(0, Y)` over the current field (the existing number-field factorization, `FactorDeliverable`); for each
   irreducible factor, adjoin a root `η` (a field extension, not a choice of conjugate), shift `Y ↦ η + Y`, take the
   Newton polygon of the shifted polynomial; for each edge of slope `−p/q` (lowest terms) form the residual
   polynomial `R(Z)` and factor it **over the current field**; for each irreducible factor of `R`, adjoin a root `ζ`;
   if it is a simple root the branch is separated (`X = γ·T^q`, `Y = T^p(ζ + …)`), otherwise substitute and recurse
   (the standard step). Characteristic 0 makes every edge's `q` the ramification index and the recursion terminate
   (the intersection multiplicity with `G_Y` strictly drops at each refinement).
   **Each separated output is exactly one place** (v1's step 2, grouping conjugate branches over `K̄`, is removed:
   factoring over the current field instead of over `K̄` never splits a place into conjugates).
2. **Residue generator first.** The checker defines the residue generator `z` as `resgen`'s value at the place, so the
   producer first picks `resgen`: a small `K`-combination of the `xᵏbⱼ` (`b ∈ B`, `k < 2·deg π`) whose value at the
   place has a minimal polynomial over `K` of full degree `f·deg π`; it sets `μ` to that monic minimal polynomial, and
   only then writes `α`, `c` and the `ys` as polynomials in `z` (`x = α + c·tᵉ`, `y = Σ ysᵢ tⁱ` over `K[z]/(μ)`;
   `normalize_branch` puts `x` in this form, characteristic 0).
3. **Witness completion through `B`** (D-C2-2). The uniformizer `unif` and the separators `sep` are elements in
   `B`'s coordinates (`checkPlaceK` reads them through `elemSeries`), with `K`-rational coordinates as
   `unif : List (Poly K)` requires. Compute the expansions of the `xᵏbⱼ` at each place to precision `N`, and solve
   small linear systems over `K`: an element of `P ∖ P²` (exists because `O_P` is a DVR: `B` spans the integral
   closure, C1), and for each pair `(Pᵢ, Pⱼ)` an element vanishing at `Pᵢ` and not at `Pⱼ` (from the fibre algebra
   `O/πO = Π Lⱼ`, C0's idempotents). In the prototype these were always found among `xᵏbⱼ`, `k < 2·deg π`.
4. **Precision.** With `s = ord_t F_y(x(t), y(t))`: `N = max(s, ord den) + 3` and `M = N + s`, where `ord den` is the
   largest denominator order among the chosen `unif`, `resgen`, `sep`. Then `z0` is the true coefficient `y_N` and
   `dinv = 1/[tˢ]F_y(x(t), y(t))`, so the Hensel clause's `h` is linear. `M` needs no edge data (v1 said "from the
   last edge"; M4's `placeP` hardcodes `L + e − 1`).
5. **Infinity.** The same on `C.atInf` at `t = 0`, with the local basis `Bi` from C1.

### 12.3 The totality proof (no refusal on a valid input), in lemmas

- **P1 (Newton–Puiseux terminates)** with a separated branch set: a measure (the sum of intersection multiplicities of
  the unseparated branches with `G_Y`, or the `X`-adic valuation of the discriminant of the current factor) strictly
  drops; characteristic 0.
- **P2 (branches ↔ places).** The separated branches over `K̄`, grouped by conjugacy, are in bijection with the places
  of `K` over `π`. *Route (recommended, D-C2-1):* do not formalize Puiseux's theorem; use C0's description of the
  places over `π` by the idempotents of `O ⊗ K⟦x − α⟧` (Lemmas C5, C6: one rank-`eⱼfⱼ` factor per place, a complete
  DVR) and show each produced branch gives a ring map `O → K(θ)⟦t⟧` (`place_of_hom`, `branchEmb`, M3) landing in a
  distinct factor; then the degree count `Σ eⱼfⱼ = n` (both from the branches' degrees and from `fibre_complete`'s
  `sum_ramification_inertia`) shows no place is missed.
- **P3 (each witness passes `checkPlaceK`).** The Hensel clause by `hensel_conj_of` (`M4/P6/PlaceCheckP.lean:31`) and
  `taylor_shift_div` (`RamOrd.lean:69`) with `e := ord_t F_y(x(t), y(t)) + 1`; irreducibility certificates for `π`,
  `μ` (existing `IrrCert` machinery); `unif`/`resgen` by the linear algebra of step 3 and the precision of step 4.
- **P4 (the fibre passes `checkFibreK`).** By `checkFibreK_of_named` from P2–P3 and separators read at the named
  ideals.
- **P5 (infinity)** the same on `C.atInf` (`fibre_complete_atInf`).
- **P6 (the support passes `checkSuppK`)** over every factor of `D` and at infinity: the class C analogue of M4's
  `suppFacts_supportP`.

### 12.4 Decisions (signed off by the lead, 2026-12-14, as written)

The lead (2026-12-14), verbatim: "C2 decisions: D-C2-1 (branches to places via C0 idempotents and a degree count),
D-C2-2 (witnesses through C1's basis), D-C2-3 (no checker change) signed off. Before the build: update §12.2 to v2
with the prototype's three corrections, and retry the n = 5 degree-18 fibre with a larger PARI stack (else record it
as a prototype limitation). Genus 0: D-C2-G = Route R; CG between C5 and C6 as proposed; early in CG, check which
C5/C6 hypotheses silently assume genus ≥ 1. Proceed with C2's build, riskiest first (branches-to-places), stop rule
30% over."

Stop rule: report if C2 projects past **15,470** lines (11,900 + 30%).

- **D-C2-1 (route for P2):** the idempotent/degree-count route (reuse C0's Lemmas C5–C6 and `fibre_complete`), not a
  formalization of Puiseux's theorem. Recommended: the producer is Newton–Puiseux, but its correctness proof argues
  through the places the checker already knows exist.
- **D-C2-2:** witnesses read through C1's maximal basis `B` (not the power basis): required by `checkPlaceK`'s
  uniformizer clause at singular points (the cusp's `K[x, y]` has no element of order 1 at the cusp).
- **D-C2-3:** the checker is unchanged (no trust-base change in C2).

### 12.5 Estimate (new Lean lines)

| piece | lines |
|---|---|
| Newton polygon, edges, residual polynomials, the recursion, with fuel (executable) | 800–1,500 |
| branch series by Hensel at a separated branch; grouping into places; the checker's format | 600–1,200 |
| witness completion through `B` (expansions of the basis, the linear systems for `unif`, `resgen`, `sep`), precision | 800–1,500 |
| P1 termination | 600–1,200 |
| P2 branches ↔ places via C0's idempotents and the degree count | 1,500–3,000 |
| P3–P6 (checkPlaceK, checkFibreK, infinity, checkSuppK) | 1,200–2,500 |
| statements, statement checks, tests | 500–1,000 |
| **total** | **6,000–11,900** |

This is within §7's C2 row (6,000–12,000). The main risk is P2.

### 12.6 Evidence still to gather before sign-off (proposed)

Done: §12.6a.

### 12.6a The prototype (2026-12-13/14; the lead: "prototype C2's Newton–Puiseux place producer … with the output checked by a transcription of checkFibreK, and record results in the ADR. No library changes.")

`~/scratch/adr65/c2/proto/`: `np.gp` (Newton–Puiseux producer), `wit.gp` (witness completion through C1's maximal basis,
from the C1 prototype's Round 2), `chk.gp` (an independent transcription of `checkPlaceK`/`checkFibreK`,
`Risch/GC/Generic.lean` at `origin/main`), `proto.gp` (driver), output `proto.out` (rc = 0); `t5.gp`/`t5.out` (the
degree-18 retry). Written by a sub-agent of this session (8 GB cap, `nice 19`, no lock); it read every line of
`proto.out`, and I checked the totals line: **57 PASS, 1 FAIL**. No repository file changed.

| curve | n | finite fibres: places (e, f) | infinity | time |
|---|---|---|---|---|
| cusp `Y² − x³` | 2 | `x`: (2,1) | (2,1) | 1 ms |
| `(Y² − x³)² − x⁷` (two-level recursion) | 4 | `x`: (2,1), (2,1), `N = 21`, `M = 31`; `x − 1`: (2,1), (1,2) | (4,1) | 32 ms |
| triple point `Y⁴ + Y³ − x²Y + x⁴` | 4 | `x`: four of (1,1); `x² + 1`: (2,1), (1,2); `x² − 1/8`: (2,2) | (1,4) | 84 ms |
| tacnode `Y⁴ + Y² − x⁴` | 4 | `x`: (1,1), (1,1), (1,2); `x² ± x + 1/2`: (2,2) each | (1,1), (1,1), (1,2) | 33 ms |
| nodal quartic (§10.9a) | 4 | `x` (node): (1,1), (1,1), (1,2); degree-10 factor: (2,1), (1,2) | (1,4) | 162 s (157 s the degree-10 fibre) |
| cuspidal quartic (§10.9a.1) | 4 | `x` (cusp): (2,1), (1,2); degree-9 factor: (2,1), (1,2) | (1,4) | 71 s |
| E1 `Y³ + xY − x⁷ − 1` | 3 | degree-14 factor: (1,1), (2,1) | (3,1) | 3.8 s |
| `n = 5` nodal (§10.9a.1) | 5 | `x`: (1,1), (1,1), (1,3); **degree-18 factor: not resolved** (places computed; the witness conversion overflowed PARI's thread stack; two retries failed; > 30 min) | (1,1), (1,4) | — |

23 of 24 fibres pass the transcription, each with `Σ e·f = n`. **34 negative controls**, all rejected (on the cusp, the
two-level curve's `x`-fibre and the nodal quartic's node): wrong `e` (Hensel clause), a wrong `ys` term, a uniformizer of
order ≥ 2, `z0` and `dinv` perturbed, precision too low, `α` not a root of `π`, `μ` reducible, `resgen` perturbed, a
missing place (`Σ e·f ≠ n`), a separator vanishing at both places, one vanishing at neither; and at the cusp, no element
of `K[x, y]` (the power basis's span) has order 1, as D-C2-2 predicts.

*What the prototype changed in §12.2* (items 1–3 and 5 applied in §12.2 v2, 2026-12-14; item 4 recorded there as the observed search range):
1. **Precision:** `N = max(s, ord den) + 3` and `M = N + s`, with `s = ord_t F_y(x(t), y(t))`; then `z0` is the true
   coefficient `y_N` and `dinv` is `1/[tˢ]F_y`, so `h` is linear. `M` needs no edge data (v1 said "from the last edge").
2. **Order of steps:** the checker defines the residue generator `z` as `resgen`'s value, so the producer picks
   `resgen` first (a small combination of `xᵏbⱼ` whose value has a minimal polynomial of full degree), sets `μ` to that
   monic minimal polynomial, and only then writes `α`, `c` and `ys` in `z`.
3. **No grouping step:** rational (Duval) Newton–Puiseux, factoring residual polynomials over the current field, yields
   exactly one output per place (v1's step 2, grouping conjugate branches, is unnecessary).
4. **Uniformizers and separators** were found among `xᵏbⱼ`, `k < 2·deg π`, with `K`-rational coordinates (as
   `unif : List (Poly K)` requires), on every fibre tried.
5. Fibre factors with non-integral coefficients (e.g. `x² − 1/8`) need an integral monic defining polynomial
   (`α = w/λ`).

*Caveats.* The transcription uses PARI's `polisirreducible` in place of the irreducibility-certificate system. The cost
is number-field arithmetic (157 s for a degree-10 fibre; the degree-18 fibre unresolved): the same concern as
known-debt 44. The totality proof (P1–P6) is untouched by the prototype.

### 12.7 Amendment A: a local primitive element θ and Kummer–Dedekind (signed off 2026-12-14)

**Signed off by the lead (2026-12-14), verbatim:** "D-C2-A signed off (§12.7: A-D1–A-D6, A-S1–A-S6 replacing P1/P2).
Build in the stated order: A-S4/A-S5 (monogenicity and search totality) first, then Kummer–Dedekind, then the
Dedekind criterion. Stop rule 15,470. Schultz test goes in the next gate as planned." §12.2 v2's steps 1 and 3 and
§12.3's P1–P2 are superseded by this section.

The lead (2026-12-14), verbatim: "D-C2-A approved in principle: write §12.7 into ADR 0065 with exact texts, stating
how θ generating the local ring (index coprime at the place) is ensured or checked at every fibre; then I'll sign
off and the C2 build can start. Record the degree-18 fibre's 49 minutes as producer speed debt." (Debt: known-debt
45.)

#### 12.7.1 Why (the finding, starting the build with P2)

D-C2-1's degree count needs two facts about the Newton–Puiseux outputs before `checkFibreK_of_named`
(`Risch/AlgC/M3/FibreNamed.lean:26`) applies:
1. `Σ eᵢ·fᵢ = n` over the outputs: Newton-polygon combinatorics through the field tower. Long but elementary.
2. **Distinct outputs are distinct places.** This is needed twice: a separator for a pair exists only if the two
   places differ, and item 1 shows completeness only if no place is counted twice. Two outputs over one place would
   differ by conjugation and reparametrization. Excluding that needs the uniqueness of a place's expansion in its
   completion, Puiseux's theorem in substance (roots of `F` over the algebraic closure of `k((X))`, which Mathlib
   does not have). §12.3's P2 ("landing in a distinct factor") assumed it; D-C2-1 was chosen to avoid it.

Amendment A replaces the producer by one whose P2 is Mathlib's Kummer–Dedekind theorem. D-C2-1's idea is kept: the
idempotents of `O/πO` (its CRT decomposition) and a degree count (`deg Φ = n`). D-C2-2 and D-C2-3 are unchanged:
witnesses are read through C1's basis, and **the checker, its soundness and every trust-base file are unchanged**.

#### 12.7.2 θ generates the local ring at `π`: what is checked, and why it always succeeds

Notation: `B = (b₀, …, b_{n−1})` is C1's maximal basis (finite fibres; `checkMax`), or `Bi`, the local basis at `t`
(infinity; `checkMaxAt`). `O` is the integral closure of `K[x]` (of `K[t]_(t)` at infinity). `π` is a monic
irreducible factor of the discriminant, or `π = t`. `k = K[x]/(π)`.

- **The quantity.** For coordinates `c ∈ K[x]ⁿ`, `θ = Σ cⱼ bⱼ ∈ O`, and `d(θ) := det [coords_B(θⁱ)]_{i<n}`. Since `B` is
  a `K[x]`-basis of `O` (C1) and `θⁱ ∈ O`, the coordinates lie in `K[x]`, and so does `d(θ)`. Up to a unit,
  `d(θ)` is the index of `K[x][θ]` in `O` (`disc Φ = d(θ)²·disc B`).
- **The condition (checked by the producer, at every fibre, before θ is used):** `π ∤ d(θ)`, i.e. `d(θ) mod π ≠ 0`
  (at infinity: the numerator of `d(θ)` has no factor `t`, and `Bi`'s coordinates have denominators prime to `t`).
  This is exactly "the index is coprime to `π`", equivalently `O_(π) = K[x]_(π)[θ]`, equivalently `θ̄` generates
  `O/πO` as a `k`-algebra. **One θ is chosen per fibre**; different fibres may use different θ.
- **What it gives (A-S1, A-S2).** Adjugate: `d(θ)·bⱼ ∈ K[x][θ]` for every `j`, so `d(θ) ∈ conductor K[x] θ`. With
  `d(θ) ∉ (π)` and `(π)` maximal, `(conductor K[x] θ).comap (algebraMap K[x] O) ⊔ (π) = ⊤`. This is the hypothesis
  `hx` of Mathlib's `KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk` (`#check`ed on the pin).
- **Why the search always succeeds (A-S4, A-S5).** Over the infinite field `k` (characteristic 0), `O/πO` is
  generated by one element:
  1. CRT: `O/πO ≅ Π_P O/P^{e_P}` (`πO = Π P^{e_P}`, Dedekind).
  2. In each local factor, `θ_P = b + λu`: `b` lifts a primitive element `β` of `L_P/k`, `u` is a uniformizer, and
     `λ ∈ K` avoids at most one value. Then `g(θ_P)` (`g` the minimal polynomial of `β`) has `P`-order exactly 1,
     and the filtration `P^j/P^{j+1}` (each one-dimensional over `L_P`) gives `k[θ_P] = O/P^{e_P}`.
  3. Make the residues' minimal polynomials pairwise distinct by a **trace shift** (v2, as proved,
     `exists_local`): number the primes over `π` injectively (`idx P`); replace `β_P` by
     `β_P − Tr(β_P)/f_P + idx P` (`f_P = [L_P : k]`, nonzero in characteristic 0), still primitive, with
     `−nextCoeff(minpoly β_P) = f_P · idx P`. Equal minimal polynomials would force equal degrees and equal next
     coefficients, hence equal indices, hence the same prime. Then, for `Q ≠ P`, `g_Q(θ) ∉ P`, and the separating
     elements `Π_{Q≠P} g_Q(θ)^{e_Q}` combine the local statements (`exists_mem_sub_mem_forall`): `R[θ] + pS = S`
     (`exists_theta`). (v1 here argued `k[θ̄] ≅ Π k[Y]/(g_P^{e_P})` by dimension; the proof uses the separating
     elements instead.)

  Hence `d̄(c) := d(Σ cⱼbⱼ) mod π`, a polynomial in `c` over `k` of total degree `≤ D := n(n − 1)/2`, is not the
  zero polynomial (it is nonzero at the generator's coordinates; the `b̄ⱼ` span `O/πO` over `k`).
  `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero` (`#check`ed) then gives a point of the grid
  `{0, 1, …, D}ⁿ ⊂ K` (distinct in characteristic 0) where `d̄ ≠ 0`. **The search ends with this grid, so it never
  fails.**
- **What is not checked by the checker, and why that is safe.** `checkFibreK` does not know θ. Soundness never
  depends on θ (the checker re-verifies `Σ e·f = n`, every place and every separator from the witnesses alone,
  rule 9c). θ's condition matters only for totality, and there A-S5 makes it unconditional.
- **Evidence** (`kd.gp` → `kd.out`): a θ with `π ∤ d(θ)` was found on all 25 fibres of the 8 curves (finite and at
  infinity, including the `n = 5` degree-18 fibre), within at most 7 candidates; the grid was never reached.

#### 12.7.3 Exact texts: the producer's new definitions (untrusted; no trust-base change)

Over `K` with `[Field K] [DecidableEq K] [CharZero K]`, `C : Curve K`, `B : OrderBasis K`, `π : Poly K`:

- **A-D1 `thetaElt B c`**: the element with `B`-coordinates `c : List (Poly K)` (`length = n`).
- **A-D2 `thetaDet C B c : Poly K`**: the determinant of the `n × n` matrix whose column `i < n` is
  `coords_B(θⁱ)` (computed with the multiplication table `mtab` of C1's certificate). Over the local basis `Bi`, the
  same with entries in `K(t)`, returning the numerator and the product of the denominators.
- **A-D3 `thetaOK C B π c : Bool`**: `nred π (thetaDet C B c) != 0` (at infinity: the numerator's `t`-adic
  valuation is 0 and the denominators' are 0).
- **A-D4 `thetaCands n : List (List (Poly K))`**, in this order: the unit vectors `eⱼ`; `eⱼ + k·eₗ` (`j ≠ l`,
  `k = 1, 2, 3`); `eⱼ + k·x·eₗ` (`j ≠ l`, `k = 1, 2, 3`); then the whole grid `{0, …, D}ⁿ` (`D = n(n − 1)/2`,
  constant coordinates), lexicographic.
- **A-D5 `thetaAt C B π : Option (List (Poly K))`**: the first `c ∈ thetaCands C.n` with `thetaOK C B π c`.
- **A-D6 `fibreTheta`**: with `c := thetaAt …`, `θ := thetaElt B c`, `Φ := charpoly θ ∈ K[x][Y]` (monic, degree
  `n`). Factor `Φ(α, Y)` over `k = K[z]/(π)` (an integral monic defining polynomial when `π` has non-integral
  coefficients: `α = w/λ`, §12.2 v2) into `Π g_r^{e_r}`. For each `r`, one place:
  - `e := e_r`;
  - the uniformizer `π` if `e_r = 1`, and `g̃_r(θ)` (`g̃_r` a lift of `g_r` to `K[x][Y]`) if `e_r ≥ 2`;
  - the residue generator `θ + κ·x`, with `κ` the least of `0, 1, …, (f·deg π)²` whose residue has a minimal
    polynomial over `K` of full degree `f·deg π`; then `μ` is that monic minimal polynomial;
  - the series: on the θ-model `Φ(x, θ) = 0` at `(α, η_r)` by M4's smooth producer (`placeP`, `ram_hensel`,
    `normalize_branch`, `taylor_shift_div`; these use smoothness only through `Φ_x(α, η) ≠ 0` when `e ≥ 2`,
    survey G). Then `y(t) := r(x(t), θ(t))`, where `y = Σ rᵢ(x) θⁱ` and the denominators of the `rᵢ` divide a power
    of `d(θ)`, so they are prime to `π`;
  - the precision of §12.2 v2: `N = max(s, ord den) + 3`, `M = N + s`;
  - the witnesses written in `z` (§12.2 v2 step 2).
  The separator for the pair `(r, r')` is `g̃_r(θ)`.

  `none` from `thetaAt` cannot happen (A-S5); the producer returns `none` on it anyway (no partial function).

#### 12.7.4 Exact texts: statements to prove (replacing §12.3's P1–P2; P3–P6 keep their roles)

- **A-S1 `det_smul_mem_adjoin`** (v2, as proved; the lead, 2026-12-14): for any basis `b : Basis (Fin n) R S` and
  `θ ∈ S`, `b.det (θ⁰, …, θⁿ⁻¹) • s ∈ Algebra.adjoin R {θ}` for every `s ∈ S`. Specialized to `R = K[X]`, `S = O` and
  C1's basis (`bOC`, `thetaDet` through `toPoly_thetaDet`) inline in `epsC_int` (`Assemble.lean`).
  *v1 text:* `thetaDet_smul_mem`: `thetaDet C B c • b ∈ Algebra.adjoin K[X] {θ}` for every `b ∈ O`.
- **A-S2 `conductor_sup_eq_top`** (v2, as proved; the lead, 2026-12-14): for any such `b`, `θ` and maximal `p`,
  `b.det (θ⁰, …, θⁿ⁻¹) ∉ p → (conductor R θ).comap (algebraMap R S) ⊔ p = ⊤`. Specialized inline in
  `thetaCurve_locSmooth` (`ThetaSmooth.lean`), with `p = (π)` and `thetaOK` read through `thetaOK_iff`.
  *v1 text:* `conductor_sup_of_thetaOK`: `thetaOK C B π c = true → (conductor K[X] θ).comap (algebraMap K[X] O) ⊔
  Ideal.span {π} = ⊤`.
- **A-S3 `kd_prime`** (v2, as proved; the form A-S6 needs): under A-S2, for a monic irreducible `ḡ` with
  `ḡᵉ ∣ minpoly R θ mod p` (`e ≥ 1`), `P := span(pS ∪ {g(θ)})` is a prime of `S`, `P ≠ ⊥`, and `pS ≤ Pᵉ` (Mathlib's
  `KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk`, `…_symm_apply_eq_span`,
  `…emultiplicity_factors_map_eq_emultiplicity`). *Not proved, and not needed for totality:* the full bijection
  with `ramificationIdx = multiplicity` and `inertiaDeg = deg g` (v1's text). The checker re-reads `e` and `f` from the
  witnesses' series, and `Σ e·f = n` is the degree of `Φ mod π`.
- **A-S4 `exists_theta`** (v2 name): some `θ ∈ S` has `R[θ] + pS = S` (§12.7.2, items 1–3).
- **A-S5 `thetaAt_isSome`**: `(thetaAt C B π).isSome`, from A-S4, `d̄`'s degree bound and the Combinatorial
  Nullstellensatz. (Abstract core proved: `exists_grid_theta`; the executable bridge is next, §12.8.)
- **A-S6 `dedekind_unif`** (Dedekind's criterion, one direction; v2, as proved): under A-S2, with `p = (π)`,
  `minpoly R θ = gᵉ·h + π·F₁`, `ḡ` monic irreducible and coprime to `h̄`, and `e ≥ 2`: `g(θ) ∉ P²` and `F₁(θ) ∉ P`.
  On `R = K[x]` this gives `Φ_x(α, η) = π′(α)·F₁(α, η) ≠ 0` at a root `η` of `g` (the specialization, §12.8).
- **P3′** (each place passes `checkPlaceK`), **P4′** (`checkFibreK` by `checkFibreK_of_named`, with `Q r := P_g`
  and the separators of A-D6), **P5′** (infinity, on `C.atInf` with `Bi`), **P6′** (`checkSuppK`): as §12.3's P3–P6,
  with the places from A-S3.
- **Removed:** P1 (Newton–Puiseux termination) and P2 (branches ↔ places).

Hypotheses inherited unchanged: factoring over `k` (`FactorDeliverable`, as M4) and C1's certificates.

#### 12.7.5 Evidence (`~/scratch/adr65/c2/proto/`; PARI, `nice 19`, capped, no lock; no repository file changed)

- `kd.gp` → `kd.out`. On all 25 fibres of the 8 curves:
  - θ was found (§12.7.2);
  - the Kummer–Dedekind `(e, f)` lists have `Σ e·f = n` and equal Newton–Puiseux's on every fibre §12.6a resolved;
  - the θ-model is smooth at every `e ≥ 2` factor (A-S6's conclusion, 25 of 25).

  Place-finding takes milliseconds per fibre (2.3 s on the degree-18 fibre).
- `kdw.gp` → `kdw.out`: full witnesses by the θ-route, checked by `chk.gp`, the same `checkFibreK` transcription
  as §12.6a:
  - **22 of 22 fibres attempted pass** (all curves except the `n = 5` curve's degree-18 fibre and its infinity);
  - the degree-18 fibre's witness completion did not finish in the run's 90-minute limit, so the run stopped before
    the `n = 5` infinity fibre (Newton–Puiseux passed that one in §12.6a).
- **The degree-18 retry (Newton–Puiseux, `t8.gp` → `t8.out`)**: with `threadsizemax` and `parisizemax` set on the
  `gp` command line (set inside the script they were ignored: `t6`, `t7`), the places `(2, 1)` and `(1, 3)` were
  found in 49 min. The checker step did not complete: the run's 2-hour limit expired during it (`rc=124`; corrected
  2026-12-14, after the run finished). **Recorded as a prototype limitation and as known-debt 45.**

#### 12.7.6 Estimate (amendment A)

| piece | lines |
|---|---|
| A-D1–A-D5 (executable), A-S1, A-S2 | 600–1,200 |
| A-S3: Kummer–Dedekind transported to `OC C`; places, `e`, `f`, `P = (π, g̃(θ))` | 800–1,500 |
| A-S4, A-S5: the monogenic fibre algebra, the grid | 900–2,000 |
| A-S6: Dedekind's criterion, one direction | 400–900 |
| A-D6: series from M4's smooth producer on the θ-model, localized at `π`; `y` transported | 900–1,800 |
| P3′–P4′ | 1,000–2,000 |
| P5′–P6′ | 600–1,200 |
| statements, statement checks, tests | 500–1,000 |
| **total** | **5,700–11,600** |

This is within §12.5's 6,000–11,900. The stop rule (15,470) is unchanged. The main risk moves from Puiseux-type
uniqueness (not in Mathlib) to A-S4, which is finite-algebra work. **Build order, riskiest first:** A-S4/A-S5, then
A-S3, then A-S6, then the rest.

#### 12.7.7 Decision D-C2-A (for the lead's sign-off)

Adopt amendment A: §12.2 v2's steps 1 and 3 (Newton–Puiseux; witness search) are replaced by A-D1–A-D6, and §12.3's
P1–P2 by A-S1–A-S6, as written above. Steps 2, 4 and 5 of §12.2 v2 (residue generator first, precision, infinity)
stay. D-C2-2 and D-C2-3 are unchanged.

### 12.8 The C2 build (branch `adr65-c2b`, worktree `~/scratch/wt-adr65c2b`)

**Checkpoint 1 (2026-12-14; accepted by the lead, who asked for §12.7's texts to match: done, A-S3 and §12.7.2 item 3 v2): the abstract mathematics of amendment A is proved, in the signed order.** New files in
`Risch/GC/C2/`, imported from `Risch.lean`. Every theorem is general: `R`, `S` arbitrary, with `S` Dedekind and
finite over `R`, `p` maximal, `R ⧸ p` of characteristic 0. No project types yet. No `sorry`. `#print axioms` on
`exists_grid_theta`, `kd_prime`, `dedekind_unif`, `conductor_sup_eq_top`: `propext, Classical.choice, Quot.sound`.

| statement | Lean | file | lines |
|---|---|---|---|
| A-S4: `S ⧸ pS` is monogenic (`R[θ] + pS = S`) | `exists_theta`; F1 `pow_le_span_sup`, F2 `exists_mem_sub_mem_pow'`, F3 `taylor_unif`, F4 `exists_mem_sub_mem_forall`, local data `exists_local'` | `Mono.lean`, `MonoLocal.lean` | 156 + 260 |
| A-S5 (abstract): the determinant form and the grid | G1 `det_pow_notMem`; G2 `exists_grid` (generic determinant `gdet`, degree `≤ n(n − 1)/2` per variable, Combinatorial Nullstellensatz); `exists_grid_theta` | `Grid.lean` | 227 |
| A-S1, A-S2 | `det_smul_mem_adjoin`, `conductor_sup_eq_top` | `Conductor.lean` | 57 |
| A-S3 (the part used) | `kd_prime`: `P = span(pS ∪ {g(θ)})` is a nonzero prime with `pS ≤ Pᵉ` | `Dedekind.lean` | 134 (with A-S6) |
| A-S6 | `dedekind_unif`: for `e ≥ 2`, `g(θ) ∉ P²` and `F₁(θ) ∉ P` (`minpoly = gᵉh + πF₁`) | `Dedekind.lean` | |
| **total** | | | **834** |

Notes:
- A-S3 is proved in the form A-S6 and the witnesses use, not the whole bijection. That a factor's multiplicity is
  the ramification index and its degree is `f` is not needed for totality. The checker re-reads `e` and `f` from the
  series, and the count `Σ e·f = n` is the degree of `Φ mod π`.
- The trace normalization (`exists_local`: `−nextCoeff(minpoly) = deg · index`) is how distinct primes get distinct
  residue minimal polynomials. It replaces §12.7.2's "choose `β_P` with pairwise distinct minimal polynomials" with a
  choice the proof can name.
- Against §12.7.6: A-S4/A-S5 at 643 lines, under the 900–2,000 estimate; A-S1/A-S2, A-S3, A-S6 at 191 lines so far.
  The bridges to the project's types (below) are still to come and belong to the same rows.

**Next (in order):**
1. Instantiate at `R = K[X]`, `S = OC C`, `p = (π)` (and `C.atInf`, `t`). Also `minpoly = charpoly` when the index is
   nonzero, and `F₁(θ) ∉ P ⇒ Φ_x(α, η) ≠ 0`.
2. The executable A-D1–A-D5 (`thetaDet` against `Basis.det`) and `thetaAt_isSome`.
3. A-D6 and P3′–P6′.

**Progress 2 (2026-12-14): specialization and the θ search are done** (branch `adr65-c2b`, commits `9cab43d4` …
`8ecdec39`; no `sorry`):
- `Theta.lean` (A-D1–A-D5, executable): `powC`, `thetaMat`, `thetaDet` (`mdet`), `thetaOK`, `thetaSmall`,
  `gridSearch` (depth-first, lazy), `thetaAt`; `thetaOK_of_thetaAt`, `gridSearch_isSome`.
- `ThetaBridge.lean`: `bOC` (the checked basis as a Mathlib basis of `OC C`), `toPoly_thetaDet`, `thetaOK_iff`;
  **`thetaAt_isSome`** (A-S5 at a finite fibre: the search never fails).
- `ThetaModel.lean`: `thetaCurve` (A-D6's `Φ` by Cramer with exact division); `thetaCurve_toPoly`
  (`Φ = minpoly K[X] θ` when the index is nonzero), `thetaCurve_irreducible`.
- `ThetaSmooth.lean` (A-S6 specialized): **`thetaCurve_locSmooth`**, so the θ-model satisfies M4's local smoothness
  at `π`.
- M4 refactor (`da30f899`): M4's place and fibre lemmas take `LocSmooth D π`, a local hypothesis, instead of
  `SmoothProjP`; `SuppFactsP`'s statements are unchanged.
- C2 library lines so far: 1,449, plus about 15 net in M4.

**Next: P3′–P4′.** M4's fibre producer runs on the θ-model at `π`; each place witness is transported to `C`. The
transport keeps `x(t)`, sets `y(t) = r(x(t), θ(t))`, and re-expresses `unif`, `resgen` and the separators in `B`'s
coordinates through `powC`. A general completeness lemma then says that a witness built from a true expansion, with
enough precision, passes `checkPlaceK` through any basis. It uses the Hensel conjuncts (`ram_hensel` with
`e := s + 1`, `hensel_conj_of`) and the order readings (`sord_eq_of_approx`). The precision is set from
`e·(v_π(disc) + v_π(Dall))`.

**Progress 3 (2026-12-14): P3′'s core is proved** (`Complete.lean`, `cb8b334d`): `checkPlaceK_of_series`, a
completeness lemma for the place check through any basis `B`, stated with true series. C2 library lines: 1,596.

**The transport plan (P3′, the rest).** For each place `wθ` that M4's producer gives on the θ-model at `π`:
1. `Yθ`, the exact `θ`-series: the Hensel root of `wθ`'s check (`exists_hensel_root`). `εθ : FF(Cθ) → L((t))`.
2. `χ : FF(Cθ) ≃ FF C`, `Y ↦ θ` (`thetaCurve_toPoly`; bijective because `y ∈ K(x)[θ]`), and `ε_C := εθ ∘ χ⁻¹`.
3. `ys_C`: `y = Σ ρᵢ(x) θⁱ` with `ρ = V⁻¹c`, where `c` is `y`'s `B`-coordinates (polynomial, by Cramer from `B`'s
   matrix) and `V` is `thetaMat`; the denominator is `d(θ)`, and `d(α) ≠ 0`. Executable: the truncated series of
   `Σ (adj V·c)ᵢ(x(t)) θ(t)ⁱ` times the inverse of `d(x(t))` (a new `sinvT`, with an `Approx` lemma).
4. `unif`, `resgen` and the separators: `wθ`'s `powBK`-coordinates `v` become `B`-coordinates by
   `toB v = Σ vᵢ·powC u i`. The values agree (`zOC (toB v) = χ(v(x, Y))`), so
   `numT C B w Y_C (toB v) = ε_C(element)·denT`, with the element's series of order `1` (or value `z`) read back
   from `wθ`'s check (`sord_approx`).
5. Precision. `s = ord ε_C(F_y(y)) ≤ e·v_π(N(F_y(y)))`, by `Algebra.dvd_algebraMap_intNorm_self`. The norm is
   computable as the determinant of multiplication by `F_y(y)` in the `y`-power basis. `ord denT = e·v_π(Dall)`.
   `M4`'s producer is called with `N` above both.
6. P4′: `checkFibreK_of_named` on the transported places, the degree sum carried over from `Cθ`'s fibre
   (the same `e` and `μ`), and the separators transported as in item 4.

**Progress 4 (2026-12-14): P3′ is proved.** `placeTr_check` (`PlaceTrCheck.lean`, `4374744b`; axioms `propext,
Classical.choice, Quot.sound`). A place witness that M4's producer gives on the θ-model, once transported
(`placeTr`), passes `checkPlaceK` on `C` through C1's basis `B`. Its hypotheses: the θ-witness's own check, `thetaOK`,
and the precision `NC ≥ e·(deg N(F_y(y)) + deg D) + 3`. The pieces:
- `Expand.lean`: what any expansion gives;
- `ThetaExp.lean`: `chiTheta`, `exists_expansionY`;
- `ThetaEps.lean`: `det_mul_y`, `epsC_props`;
- `ToB.lean`: `toB`, `readings_of_check`;
- `Bound.lean`: `order_aeval_le`, `order_le_norm`;
- `NormFy.lean`: `normFyE` as the norm;
- `SeriesInv.lean`, `YCoords.lean`, `Assemble.lean` (`epsC_int`), `TransportDefs.lean`.

C2 library lines: 2,890, plus about 15 net in M4.

**Design note for P5′ (infinity), producer side only.** C1 gives at infinity a basis `Bi` maximal at `t` only
(`checkMaxAt`), while P3′'s transport uses a globally maximal basis (`span_eq_integralClosure`, `exists_coords`). The
producer will compute a **global** maximal basis of `C.atInf` with C1's global producer. That basis passes `checkMaxAt`
(`checkMaxAt_of_checkMax`), so `checkSuppK` accepts it as `Bi`, and the finite-fibre machinery applies unchanged at
`π = t`. The checker and the certificate format are unchanged. The cost is C1's producer run on `C.atInf`
(known-debt 44's concern).

**Next:** P4′ (the fibre: M4's `fibreP` on the θ-model, places by `placeTr`, separators by `toB`, `checkFibreK` from
the θ-fibre's check), then P5′ and P6′ (`supportC`, `checkSuppK`).

**Progress 5 (2026-12-14): P4′, P5′ and P6′ are proved; C2's totality holds over `ℚ`.** All have axioms `propext,
Classical.choice, Quot.sound` and no `sorry`:
- **P4′** `checkFibreK_fibreTr` (`FibreC2.lean`, `da5f834d`): M4's θ-fibre, once transported (`fibreTr`: places by
  `placeTr`, separators by `toB`), passes `checkFibreK` on `C` through `B`.
- **The finite-fibre producer** `fibreC2` with `checkFibre_fibreC2` (`FibreProd.lean`, `5e66bc68`). For **any** monic
  irreducible `π ∈ ℚ[x]`, `thetaAt` finds `u` (A-S5); M4's `fibreP` runs on `thetaCurve` at precision `NC + 1`, with
  `NC := n·(deg normFyE + deg denExcept) + 3`; `fibreTr` transports the result, which then passes `checkFibreK`.
  - M4's lemmas are used under local smoothness: `checkFibre_fibreP_loc` and `fibreP_ys`, from
    `thetaCurve_locSmooth`.
  - The bound `e ≤ n` comes from the checker's degree sum (`e_le_of_checkFibreK`).
  - Since `π` is arbitrary, C6 can reuse the lemma over the integrand's poles (M4's `supportP` uses `V`'s factors).
- **P5′ and P6′** `supportC2` with `supportC2_total` (`SupportC2.lean`, `66bedcb8`). For every curve over `ℚ` with
  `2 ≤ n`, `low.length = n` and `F` irreducible over `ℚ(x)`, `supportC2` returns bases and a support that
  `checkSuppK` accepts:
  - the bases are C1's global producer `finite` on `C` and on `C.atInf` (the design note of progress 4: the global
    basis at infinity passes `checkMaxAt`);
  - the fibres are `fibreC2` over the monic irreducible factors of the discriminant (`factorQ`), and over `t` on
    `C.atInf`;
  - the factors' distinctness comes from `factorQ_spec`.
- **Scope as built:** over `ℚ` only. M4's place producer `fibreP` is over `ℚ`; C6's `Kᵢ` will need its number-field
  counterpart. The checker, the certificate format and the trust base are unchanged (D-C2-3).

**Tests** (`Test/Adr65C2.lean`, `3963f34f`; 33 s, peak RSS 4.6 GB):
- `supportC2` on the cusp `y² = x³` passes the real `checkSuppK`, with the places `(e, f) = (2, 1)` over `x = 0` and at
  infinity.
- `fibreC2` at the tacnode `y⁴ + y² − x⁴` over `x = 0` passes `checkFibreK`, with three places `(1,1), (1,1), (1,2)`.
- The θ from `thetaAt` passes `thetaOK`.
- Negative controls, all rejected: `e` relabelled to 1, a `y`-coefficient perturbed, the place dropped, the separators
  emptied, and `θ·x` (whose index is divisible by `x`).

**Timings** (interpreted `#eval`, scratch, no lock), for one fibre over `x`:

| curve | places | time |
|---|---|---|
| two-level `n = 4` | `(2,1)²` | 77 s |
| triple point | `(1,1)⁴` | 35 s |
| tacnode | `(1,1)², (1,2)` | 19 s |

Whole support: the cusp in 0.13 s; the tacnode (three fibres plus infinity) in 63 s. These belong to the producer-speed
debt (known-debt 45). The precision `NC` is a proof bound and is generous: the two-level curve carries 123 coefficients
per place.

**Size:** C2 library lines 3,472, plus about 15 net in M4; the stop rule is 15,470.

**Scope (the lead, 2026-12-14): C2 is complete over `ℚ` only.** `supportC2_total` is stated for curves over `ℚ`,
because M4's place producer `fibreP` (which `fibreC2` runs on the θ-model) is over `ℚ`. C6's constant fields `Kᵢ` need a
number-field version of the place producer, through M4's place producer over number fields; the rest of C2 (A-S1–A-S6,
the transport, P3′–P4′'s checks) is stated over a general field `K` or for a general Dedekind extension. Recorded as
known-debt 47.

**Remaining for C2:**
- lemma-map rows for A-S1–A-S6 and P3′–P6′;
- factoring the setup that `placeTr_check` and `placeTr_data` duplicate (about 120 lines; untrusted proof code);
- the gate, with the Schultz test (`m3-schultz`, `acfdf276`) batched in.

CG's obligation (§13.3) waits for CG.

## 13. Genus 0 (added at the lead's request, 2026-12-13)

### 13.1 Status today (survey H)

| milestone / class | genus 0 today | evidence |
|---|---|---|
| M1/M2 (ADRs 0054, 0058) | out of scope: `superM1` needs `supGenus ≥ 1`; `refused .outOfScope` | `Risch/G5/Defs.lean:36-39`, `Test/Adr54.lean:101` |
| M3 (ADR 0060, K1) | out of scope: `kumSqf` needs `kumGenus ≥ 1` after the `S·Qⁿ` normalization; "genus 0 is not needed" (ADR 0060 :145-147) | `Risch/AlgC/M3/Scope.lean:29-32, 62-68`; `RunK1.lean:331-338`; `Test/Adr60S1Tests.lean:30, 41` |
| M4 (ADR 0062, P) | lines and conics excluded by `ClassPShape`'s `3 ≤ C.n`; smooth `n ≥ 3` has genus ≥ 1; non-P inputs fall to `integrateM3`, so `outOfScope` (inferred) | `Risch/AlgC/M4/TopDefs.lean:57-58`; `Test/Adr62NormTests.lean:227` |
| C (this ADR) | `SC` (§5) has **no genus conjunct**, so genus 0 is formally in scope; CK′ is vacuous at `g = 0` (§10.6); no stage covered it until this section | §5, §10.6 |
| older routes G0-Q, G0K, G0-F, G0X (ADRs 0009, 0012, 0031, 0028) | checkers for parametrization certificates from Python producers; no completeness; conics without a ℚ-point only over `ℚ(√d)` (G0K: 122 of 152 such conics answered) | `Risch/G0*/` |
| README | "Not covered: algebraic integrands on curves of genus 0" | `README.md:46` |

So genus 0 is today the one class of absolutely irreducible curves that every AlgC milestone refuses, and class C's
scope must either handle it or exclude it explicitly.

### 13.2 The mathematics

On a genus-0 curve every degree-0 divisor is principal (Riemann's inequality: `ℓ(D) ≥ deg D + 1 − g = 1`), so every
integrand has an elementary integral; the answer is always `integral`. Two routes:
- **(R) Through the general algorithm.** C6's order search succeeds at `N = 1` on genus 0 (Davenport's FIND-ORDER
  "can always return 1", `notes/research/v2-scope.md:202`), and the principal-divisor search (`L(D)` with C5's
  Riemann's inequality for the normalization) finds the function. No parametrization, and no constant extension beyond
  the residues' field: a `K`-rational degree-0 divisor principal over `K̄` is principal over `K` (`Pic⁰` is trivial).
  The theorem needs Riemann's inequality for the normalization (C5 already plans it).
- **(P) By parametrization** (the lead's list). Find `K(C) ≅ K(t)` explicitly and reduce to rational integration:
  - *a line* (`n = 1` after the front end, or `deg F = 1` in `y`): trivial;
  - *a conic*: with a rational point, lines through it; without one, Legendre's algorithm either finds a point or
    certifies none, and then the conic has a point over a quadratic extension (intersect with any rational line), so
    the parametrization and the rational integration run over `K(√d)`;
  - *a singular rational curve of degree `n`*: the adjoint curves of degree `n − 2` through the singular points (with
    the multiplicities the conductor prescribes) cut a linear system of dimension 1 after fixing `n − 3` simple points,
    giving the parametrization; in this ADR's terms, the adjoint conditions are read off C1's integral basis, and the
    parametrization is `L(P)` for a degree-1 place `P` (dimension 2 by Riemann–Roch), or `L(−K/2)`-type for a conic
    model when no degree-1 place exists (`−K` has degree 2 and is always rational).
  The answer is then pulled back through the checked birational map (C7's machinery).

### 13.3 Where it fits, and the theorem shape

- **Placement.** After C2 (it needs C1's basis and C2's places: a degree-1 place, `L(D)` computations) and C5's
  Riemann's inequality; before C6's `completeOn_MC`, so that the headline covers genus 0. Proposed as a stage **CG**
  between C5 and C6 (route R folds it into C6 instead; route P is its own stage).
- **Theorem shape** (with the scope `SC` unchanged, no genus conjunct):
  `integral_of_genus0 : SC inp → genusMC inp = 0 → ∃ a, integrateMC inp = .integral a ∧ <a checks as an antiderivative>`,
  i.e. on genus-0 inputs the run never answers `notElementary` (nor refuses, nor `unknown`). With route R this is a
  corollary of C6's completeness plus "every degree-0 divisor is principal"; with route P it is the rational
  integrator's completeness transported through the parametrization.
- **Decision D-C2-G: route R, signed off by the lead (2026-12-14)**; CG sits between C5 and C6 as proposed.
  **Obligation for CG (the lead):** early in CG, check which of C5's and C6's hypotheses silently assume genus ≥ 1
  (e.g. CK′'s vacuity at `g = 0`, §10.6; any `1 ≤ genus` in a scope or a lemma), and list them in CG's design.
- *Original text of the decision (v1):* route R (no parametrization; genus 0 handled by the general algorithm, with the
  never-`notElementary` corollary) or route P (explicit parametrization, the lead's list). Recommendation: **R** for
  the headline (it needs no Legendre, no adjoint curves, and no constant extension), with P as an optional later
  stage if explicit rational parametrizations are wanted for presentation.

### 13.4 Rough estimate

| route | content | lines |
|---|---|---|
| R | the corollary `integral_of_genus0` from C6's completeness and Riemann's inequality (C5); genus from the δ's (C1); tests on lines, conics with and without ℚ-points, the nodal cubic | 800–2,000 (beyond C5/C6) |
| P | lines and conics with a point 500–1,000; Legendre's algorithm with a proof (find a point or certify none) 1,500–3,000; parametrization over `K(√d)` 500–1,000; singular rational curves via `L(P)` / adjoints 1,500–3,000; transport through the birational map 800–1,500 | 4,800–9,500 |

These are rough: no prototype and no survey of the rational integrator's transport interface yet.

## 14. C3: Hermite reduction on the integral basis (design v1, 2026-12-14, for sign-off)

### 14.1 What exists, and what C3 adds

- **The checker is reused unchanged.** GI-D1's `checkDeriv` and `checkHerm` (`Risch/GCInt/Defs.lean`, ADR 0032) take any
  `OrderBasis`, and their soundness (`deriv_bE`, `herm_sound`, `Risch/GCInt/Herm.lean`) needs no maximality. C3 adds
  no checker and no trust-base change.
- **P3's producer is half generic.** `sysMat`, `solveModV`, `hermStep` and `hermLoop` (`M4/P3/HermP.lean`) depend only on
  `(n, V, T, M)`. Only `derivP` (the power basis), `hermV` (which calls `derivP`), and the proofs' H1/H3 are tied to class
  P: H1 (`val_EFx_le`) and H3 (`dvd_of_trager`, `det_coprime`) are proved through smoothness of the plane model and
  `ℂ_p`-points.
- **C3 adds:**
  - a derivative matrix for a general basis;
  - H1 and H3 for C1's maximal basis, with no smoothness, by Trager's own argument, which is stated for any
    integral basis;
  - the totality of Hermite reduction on that basis.

### 14.2 The mathematics (Trager's thesis, pp. 45–48, checked against the page images, 2026-12-14)

- **`E`.** Trager p. 45: "Let `E` be the least common denominator of `wᵢ′` for all `i`."
- **Lemma [1]** (p. 45): "If `v_p w ≥ 0` and `v_p(z − a) > 0` then `v_p(z − a)w′ ≥ 0`."
  - Hence `E` is squarefree (Trager: "Fortunately that is always the case").
  - So `V := rad(g.d·E)` satisfies condition (4) with `U = 1`: `E | UV`, `gcd(U, V) = 1`, `gcd(V, V′) = 1`.
- **Lemma [2]** (pp. 46–47): "If `u` is a nonzero function such that `v_p u ≠ 0` and `p` is a finite place … then
  `v_p u′ = v_p u − r` where `r` is the ramification index."
  - Trager proves it in the completion at `p`: `x = a₀ + a_r t^r + …`.
  - We use C2's checked expansions for this: `fibre_complete` gives every prime over `π` an expansion `ε` whose
    `t`-order is that prime's valuation, and `fibreC2` gives a checked fibre for every monic irreducible `π`.
- **Uniqueness modulo `V`** (pp. 46–47, system (6)/(11)). Suppose the `Sᵢ = UV^{k+1}(wᵢ/V^k)′` were not a local integral
  basis at `V`.
  - Then (7)–(8) give `F = Σ UTᵢwᵢ/V^k` with `v_pF < v_p(1/V^{k−1})` at some `p` over `V`.
  - Lemma [2] then gives `v_pF′ < v_p(1/V^k)`, while (8) writes `F′ = G/V^k` with `G` integral. This is a
    contradiction.
  - "Thus the determinant of the coefficient matrix must be relatively prime to `V`" (p. 48).
- **Characteristic 0** is used in Lemma [2] (the order `j ≠ 0` survives `i·cᵢ`). C3 is over `ℚ`, like `checkHerm`.

### 14.3 Exact texts: definitions (untrusted producers; draft `~/scratch/adr65/c3/draft/Draft.lean`, sha256 `8fd1e205…`)

- **C3-D1 `derivC C B : DerivW`.** For each `j`:
  - `P_j` is the power-basis coordinates of `R·d_j²·w_j′`, where `w_j = N_j(y)/d_j`, `F_y·Q ≡ R (mod F)` (P3's
    `resP`, `qP`), and `y′ = −F_x·Q/R`. Then
    `P_j = yreduce(R·(d_j·∂ₓN_j − d_j′·N_j) − d_j·∂_yN_j·(F_x·Q mod F))`.
  - The coordinates on `B` are by Cramer on `Nmᵀ` (`Nm_{kl}` = the `y^l`-coefficient of `N_k`):
    `c_{jk} = d_k·det(Nmᵀ with column k := P_j) / (R·d_j²·det Nm)`, reduced by the gcd.
  - `E` is the monic lcm of the reduced denominators, and `M_{jk} = c_{jk}·E` (an exact division).
- **C3-D2 `hermC C B g : HermW`.** This is `hermP` with `derivC` in place of `derivP`:
  - `V = monic(rad(g.d·E))`, `T = V/E`, `N = deg g.d + 1`;
  - `hermLoop n V T M (N − 1) (g.c·V^N/g.d)`, unchanged;
  - `h = (L.1, V^{N−1})`, `r = (L.2, V)`, and the Bézout pair of `(V, V′)`.

### 14.4 Exact texts: statements (draft, with `sorry` in scratch only)

Context: `{C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}`, and GI-D6's local instance
(`FF C` with the extension of `d/dx`).

- **C3-S1 `checkDeriv_derivC`**: `checkMax C B mc = true → checkDeriv C B (derivC C B) = true`.
- **C3-S2 `squarefree_derivC_E`** (Lemma [1]): `checkMax C B mc = true → Squarefree (tp (derivC C B).E)`.
- **C3-S3 `val_deriv`** (Lemma [2]): for `P : HeightOneSpectrum (OC C)` and `z ≠ 0` with `valuation P z ≠ 1`,
  `valuation P z′ = valuation P z * ofAdd (P.asIdeal.ramificationIdx ℚ[X])`.
- **C3-S4 `dvd_of_trager_C`** (pp. 46–47).
  - Hypotheses: `checkMax C B mc = true`, `V ≠ 0`, `IsCoprime V V′`, `IsCoprime U V` and `T·E = U·V`;
    `hM : ∀ i, ιA E * (bE C B i)′ = Σₖ ιA (M i k) * bE C B k`; and `1 ≤ k`.
  - Conclusion: if `V | zCoord C Bv U V T M k j` for every `j`, then `V | Bv i` for every `i`.
  - `zCoord` is P3's, which is basis-free.
- **C3-S5 `det_coprime_C`** (p. 48): under the same hypotheses, `IsCoprime (trMat U V T M k).det V`.
- **C3-S6 `checkHerm_hermC`** (C3's totality): `checkMax C B mc = true → g.d ≠ 0 →
  checkHerm C B (derivC C B) g (hermC C B g) = true`.

The full Lean texts are in the draft (§14.3's file).

### 14.5 Pre-sign-off checklist

**1. Rule 9c.** The witnesses are `B` and `mc` (C1's certificate) and `DerivW` and `HermW`, all produced and all checked
by `checkDeriv`/`checkHerm`. `C` is problem data. `g` (the integrand's coordinates on `B`) is computed by the run from
`f` and the witness `B` (C6's source check, GI's `checkSource`); C3 receives it and never chooses it.

**2. Degenerate settings** (machine-checked: `Tests.lean`, `Deg.lean`):

| case | result |
|---|---|
| `g.c = 0` | passes `checkHerm` (zero `h`) |
| `g.d = 1` (no finite poles) | passes (zero steps, `V = rad(E)`) |
| `g.d` coprime to `E` | passes |
| `g.d` with a square factor (`(x² + 2)²`) | passes |
| non-maximal `B` (the power bases of `y² = x³`, `y² = x⁵`) | still passes on the tested `g` |
| characteristic `p`, zero derivation | out of scope: `checkHerm` is over `ℚ` with `d/dx` |

The non-maximal row needs comment. For radical curves the matrix is diagonal and system (11)'s determinant
`Π(k − cᵢ)` never vanishes. So `checkMax` is a sufficient hypothesis of S1–S6, not shown to be necessary. It is used by
S2 and S4 (integrality, through `span_eq_integralClosure`).

**3. Honest-input controls.** These pass `checkDeriv` and `checkHerm` with `E` squarefree:
- the cusp `y² = x³` (`E = x`, exactly);
- the tacnode `y⁴ + y² − x⁴`;
- the triple-point cubic;
- `y³ = x⁷ + 1 + xy` (`E` of degree 14);
- the two-level `n = 4` curve;
- the smooth cubic `y³ = x³ + 1`, where `derivC`'s `E` has the same degree as `derivP`'s, so class P agrees.

**4. No unstated signatures.** D1, D2 and S1–S6 are stated above. The chain rule for an expansion
(`d/dt ε(z) = ε(z′)·dε(x)/dt`) is an internal lemma of S3, whose exact form will be fixed at the build.

**5. Path coverage.** `hermC` has one path: `derivC`, then `hermV`, then the loop, then the Bézout pair. The end-to-end
test is `∫ dx/(x·y)` on the cusp, where `1/(xy) = (y/x)/x³` gives `g = e₁/x³`; it passes the real `checkHerm`.

**6. Stand-ins.** None. Every test runs the computed `derivC`, `hermC` and C1's `finite`.

**7. Failure-site table** (for `checkHerm C B (derivC C B) g (hermC C B g) = true`):

| failure site | excluded by |
|---|---|
| `checkDeriv` fails (shape, a zero `dᵢ`, `E = 0`, the row identities) | `checkDeriv_derivC` |
| `E ∤ V`, so `T = V/E` is inexact | `squarefree_derivC_E` |
| Cramer modulo `V` is wrong: `det` not invertible mod `V` | `det_coprime_C`, `dvd_of_trager_C` |
| a step's numerator is not divisible by `V` | `dvd_of_trager_C`, `checkHerm_hermC` |
| `r.d` is not squarefree, or the Bézout pair fails | `checkHerm_hermC` (`V = rad(…)`, P3's `normXgcd_inv`) |
| `g.d = 0` | `checkHerm_hermC`'s hypothesis `g.d ≠ 0` |

`python3 scripts/check_failure_sites.py notes/decisions/0065-class-c.md --section "14.5 Pre-sign-off checklist" --draft
~/scratch/adr65/c3/draft/Draft.lean`: "failure-site check passed (6 rows)", exit 0.

**8. Mutation table** (shared harness: `python3 scripts/mutate_common.py ~/scratch/adr65/c3/draft/mutants.json --root
~/scratch/wt-adr65c2b`, run under `scripts/heavy_run.sh`; exit code 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (6.4 s, peak 5305 MB)
M1 wnum without R: 4 #guard failures, 0 other errors -> caught
M2 coord without d_k: 4 #guard failures, 0 other errors -> caught
M3 coord den with one d_j: 4 #guard failures, 0 other errors -> caught
M4 coord with column 0: 5 #guard failures, 0 other errors -> caught
M5 lcm as product: 3 #guard failures, 0 other errors -> caught
M6 E := 1: 5 #guard failures, 0 other errors -> caught
M7 no gcd reduction: 5 #guard failures, 0 other errors -> caught
M8 V without E: 3 #guard failures, 0 other errors -> caught
M9 one step fewer: 4 #guard failures, 0 other errors -> caught
M10 r.d = V²: 4 #guard failures, 0 other errors -> caught
M11 T = V: 4 #guard failures, 0 other errors -> caught
M12 fxQ without Q: 5 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
```

The checkers' own negative controls in the tests (`M` perturbed, `E·x`, `h` perturbed, `r.d²`) are all rejected.

**Timings** (interpreted `#eval`, scratch, no lock), `derivC` plus `hermC` per curve:

| curve | time |
|---|---|
| cusp | 36 ms |
| triple point | 0.4 s |
| tacnode | 1.0 s |
| two-level | 1.5 s |
| `y³ = x⁷ + 1 + xy` | 3.0 s |

### 14.6 Estimate

| piece | lines |
|---|---|
| D1–D2 (the draft) | 100–150 |
| S1: Cramer correctness of the coordinates, `F_y·Q ≡ R`, and the exact division by the lcm | 500–900 |
| the chain rule for C2's expansions, and S3 (Lemma [2]) | 400–800 |
| S2 (Lemma [1]): Dedekind (`mem_integers_of_valuation_le_one`) with S3 at every height-one prime, through `fibreC2` and `fibre_complete` | 300–600 |
| S4: H3 in valuation form, reusing P3's `order_wronskian` | 400–800 |
| S5: P3's `det_coprime` skeleton | 100–200 |
| S6: P3's `deriv_vval`, `loop_val`, `checkHerm_of_val` and `solve_correct` generalized from `powB` to `B` | 300–600 |
| tests and the statement check | 200–300 |
| **total** | **2,300–4,350** |

The total is within §7's row (2,500–5,000); the stop rule (30 % over the upper estimate) is 6,500 lines.

### 14.7 Decisions (for the lead's sign-off)

- **D-C3-1.** The definitions C3-D1 and C3-D2 as written (untrusted producers). The checker and the trust base are
  unchanged.
- **D-C3-2.** The route for S2–S4: valuations at the height-one primes of `O`, each realized by a C2 expansion
  (`fibreC2` at the prime's `π`, then `fibre_complete`), as Trager does in the completion.
  - This is over `ℚ` only, as `checkHerm` and C2's producer are. `Kᵢ` waits for known-debt 47's number-field place
    producer.
  - The alternative, smoothness and `ℂ_p`-points as in P3, does not apply to singular models.
- **D-C3-3.** The statements C3-S1 to C3-S6 as written, to be pinned in `Test/Adr65Statements.lean` before C3's gate,
  as C1's and C2's were.

### 14.8 The C3 build (branch `adr65-c3b`, worktree `~/scratch/wt-adr65c3b`; 2026-12-14)

**Status: C3-S1 to C3-S6 are proved**, with no `sorry`. The axioms are `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms` on `checkHerm_hermC`, `det_coprime_C`, `val_deriv`, `squarefree_derivC_E`, `checkDeriv_derivC`,
`dvd_of_trager_C`).

| statement | Lean name | file | commit |
|---|---|---|---|
| chain rule along an expansion (Trager p. 47) | `eps_deriv` | `C3/Chain.lean` | `adfefb15` |
| Lemma [2] in series form | `order_eps_deriv`, `order_eps_deriv_ge` | `C3/Order.lean` | `0e70b836` |
| **S3** (Lemma [2], valuation form) | `val_deriv` (with `val_deriv_core`) | `C3/Val.lean` | `a8090cae` |
| **S4** (uniqueness mod `V`) | `dvd_of_trager_C` | `C3/Trager.lean` | `5bac6811` |
| **S5** (`det` coprime to `V`) | `det_coprime_C` | `C3/Trager.lean` | `365d37b3` |
| D1, D2 (verbatim from the draft) | `derivC`, `hermC` | `C3/Defs.lean` | `71eaec6d` |
| **S1** | `checkDeriv_derivC` (with `derivC_matId`) | `C3/DerivC.lean`, `C3/Lcm.lean` | `f5ab4bd9` |
| **S2** (Lemma [1]) | `squarefree_derivC_E` | `C3/Lemma1.lean` | `12b31fa6` |
| **S6** (totality) | `checkHerm_hermC` | `C3/HermC.lean` | `ed415d66` |

**How D-C3-2 was realized.** At each height-one prime `P` of `O`:
- `exists_under` gives the monic irreducible `π` below `P`;
- C1's `finite` gives the basis, `fibreC2` gives a checked fibre at `π`, and `fibre_complete` gives an expansion `ε`
  at `P`, with `v_P = exp(−ord ε)` (`valuation_eq`) and `e_P = w.e`.

`v_P(π) = exp(−e_P)` comes from Mathlib's `ramificationIdx_eq_multiplicity`. Lemma [2] is proved on power series,
where Mathlib has no Laurent-series derivative:
- every `z` is written as `Q(x, y)/q(x)` (`exists_biv`);
- the cleared identity is `D²·ε(z′)·X′ = N′D − ND′`;
- P3's `order_wronskian` then gives the orders.

**Proposed amendment: S3 v2 (for the lead's sign-off).** As proved, `val_deriv` has two more hypotheses than the
signed-off text: `(hn : 2 ≤ C.n) (hl : C.low.length = C.n)`.
- They are needed because the route builds a basis (C1's `round2_total`) and a fibre (`fibreC2`), both stated for
  valid curves.
- S1, S2 and S4 to S6 are unaffected: their hypothesis `checkMax C B mc = true` implies both, through
  `BasisFacts.order.valid`.
- The statement stays true without them for any curve whose `FF C` is a function field. But proving that would need
  a basis-free route (completions at a prime of a Dedekind domain), which Mathlib does not yet support for
  derivations.
- The ADR's statement check will pin the v2 text.

**Size.** 1,696 library lines in `Risch/GC/C3/` (11 files), against the estimate of 2,300–4,350 (§14.6) and the
stop rule of 6,500.

**Tests.** `Test/Adr65C3.lean` (`f575f138`): 4.8 s, peak 4.7 GB. These are §14.5's draft tests, now run against the
library definitions. A deliberately false guard fails, so the guards execute.

**Remaining before C3's gate:**
- the statement pin of S1–S6 in `Test/Adr65Statements.lean`, with controls, as a diff for the lead's approval;
- the lemma-map rows;
- both after C2's follow-up gate lands on `main`, so that they build on C2's pin and rows.

## 15. C4: residues on the integral basis (design v1, 2026-12-14, for sign-off)

### 15.1 Scope, and a proposed split

§7's C4 row covers residues at every place (finite and infinite), the residue polynomial and divisors, and the
residue-free path. **Proposed: split it** (D-C4-0):
- **C4a** (this design): the residues, both residue polynomials, the residue-zero and rational-residue tests, and the
  residue divisor over `ℚ`.
- **C4b** (a later design): the residue-free path, P5's analogue. It needs its own pole bound at infinity on a basis
  normal at infinity (C1's `δᵢ`), and a linear system on `derivC`. P5 alone is 1,299 lines.

**Inputs.** C1's `(B, mc)`, C2's places (`fibreC2` at any monic irreducible `π`, and on `C.atInf` at `π = x` with
C1's global basis `Bi`), and C3's remainder `r = (Σ Aₖ bₖ)/V` (`hermC`, `checkHerm`; `V` monic squarefree).

### 15.2 What exists (survey, sub-agent, 2026-12-14; file:line spot-checked where used)

- **Milestone 4 cannot be reused as is.** Every residue statement of P4, P5, P7 and P8 takes `ClassP`. The definitions
  use:
  - the power basis: `resFinP = Res_x(V, Res_y(F, Z − a))`, `ResPoly.lean:111`;
  - points `(α, β)` on the plane model: `resReadFinP`, `P7/ResDivP.lean:36`;
  - `e = 1` at infinity: `resInfP` over the roots of `topF`, and `resPolyInfP`, `P8/ResDivPK.lean:57`.
- **Basis-general and reusable:**
  - M1's `res_FD` (`M1/ResAt.lean:22`), `res_lsubst`, `hensel_unique`, `DOver` (`M1/DPlaceOver.lean:88`);
  - the resultant tools `resL`, `resGE` and `interpMonic`;
  - **ADR 0035's readers `resFinAt`/`resInfAt`** (`GCInt5/Defs.lean:51`, `:74`). They read the residue of `r dx` at a
    listed place, finite or at infinity with any `e`, from the witness's series on any `OrderBasis`, given a quotient
    series `q`. They are proved equal to the residue: `GReal.res_fin_read`, `res_inf_read`
    (`GCInt5/ResRead.lean:349`, `:236`).
- **Gaps:**
  - the readers take ℚ's `PlaceW`, while C2 emits `PlaceWK ℚ`. Only `PlaceW.toK` exists; C4 adds its inverse `ofK`;
  - no residue reader or residue polynomial exists over `PlaceWK`;
  - M4's `deg_P` (`[L : Ck(x)] = n`) comes from smoothness (§15.6, D-C4-4).

### 15.3 The mathematics, and the `e_P` factor (Trager pp. 56–58, checked against the page images 2026-12-14)

- **Residue at a place** (p. 57, Theorem). "The residue of `fdx` at any place `p` with branch index `r` centered over a
  root of `D(x)` is equal to the value of `rg/D′` at that place." With `r = A/V` (`A = Σ Aₖbₖ` integral, `V`
  squarefree), the residue at `P` over a root `α` of `V` is **`res_P = e_P·A(P)/V′(α)`**. At a finite place off `V`
  it is 0, because `r` is regular there.
- **The residue polynomial** (pp. 57–58). "The roots of `R` are the residues of `fdx` divided by the branch orders."
  Trager's (7), `R(Z) = Res_X(Res_Y(ZD′ − g, F), D)`, has roots `res_P/e_P`, not `res_P`. Since every `e_P ≥ 1` is an
  integer:
  - the splitting field and the `ℚ`-span of the roots are those of the residues;
  - "all residues 0" and "all residues rational" are the same tests on the roots.
  So the e-factor is harmless for the tests, and the divisor (§15.4, D5) reads the residue itself, `e_P` included.
- **Why not (7) on a singular model.** The inner `Res_Y(·, F(x₀, Y))` runs over the roots `β` of `F(x₀, ·)` with
  multiplicity, not over places. At a singular point several places share one `β` but can have different `A(P)`. The
  prototype's node `y² = x²(x + 1)` with `r = (1 + y/x)/x` has two places over `x = 0`, with residues 2 and 0.
  Moreover `A` is not a polynomial in `y` there (`A = 1 + y/x`).
- **The basis form.** Let `M_A(x)` be the matrix of multiplication by `A` on `B` (from C1's table `m3`), and put
  **`R_fin(Z) := Res_x(V, det(Z·V′·I − M_A))`**.
  - Its roots are exactly `{A(P)/V′(α) : V(α) = 0, P | α} = {res_P/e_P}`.
  - **⊆:** `A − A(P)` is not a unit in `O/(x − α)O`, so `M_A(α) − A(P)` is singular. Concretely, the vector
    `(bⱼ(P))ⱼ` is an eigenvector: `A·bᵢ = Σ Mᵢⱼ bⱼ` evaluated at `P`, and it is nonzero because `1 ∈ span B`.
  - **⊇:** if `λ` is an eigenvalue of `M_A(α)`, then `A − λ` is a non-unit of the finite algebra `O/(x − α)O`, so it
    lies in a maximal ideal. That ideal is a prime `P | α`, and `A(P) = λ`.
- **At infinity** the remainder can have higher-order poles, so no formula of the finite kind applies. The residues
  are read by `resInfAt` at C2's places on `C.atInf` (any `e`), and **`R_∞ := Π_w N_{ℚ(θ_w)/ℚ}(Z − ρ_w/e_w)`**.
  Completeness of the places at infinity is `fibre_complete_atInf`.

### 15.4 Exact texts: definitions (draft `~/scratch/adr65/c4/draft/Draft.lean`, sha256 `306f041a…`; frozen copy `draft-v1-frozen/`)

- **C4-D0 `ofK`:** `PlaceW.toK`'s inverse (field by field).
- **C4-D1 `multMat`, `rFinC`, `resFinC`:**
  - `M_A[i][j] = Σₖ Aₖ·m3 k i j`;
  - `rFinC z = resGE(V, det(z·V′·I − M_A))`;
  - `R_fin` is interpolated at `0..D` with `D = n·deg V`, then made monic.
- **C4-D2 `readFinC`, `readInfC`:** GCInt5's `resFinAt`/`resInfAt`, with the quotient series computed by the run as
  `q = num·(den/t^o)⁻¹` (C2's `sinvT`). The readers check `q` themselves, so `q` is a witness and the run supplies it.
- **C4-D3 `resInfC`:** `R_∞ = Π_w N(Z − ρ_w/e_w)` over `fibreC2` on `C.atInf` at `x` with C1's `Bi`, interpolated and
  made monic. It is `none` if a reading fails.
- **C4-D4 `resZeroC`, `resRatC`:**
  - `resZeroC`: both polynomials are monomials;
  - `resRatC`: every irreducible factor of both is linear (`factorQ`).
- **C4-D5 `resDivC` (exact text at C4a's build, for sign-off with it):** over `ℚ`, when `resRatC`:
  - `m` is the lcm of the readings' denominators;
  - the entries are `m·reading` at every place of the support;
  - the output has M4's shape `ℕ × WSuppK ℚ W × Mults`.

### 15.5 Exact texts: statements (draft, `sorry` in scratch only)

Hypotheses in each: `checkMax C B mc = true` and `IsCoprime V V′`.
- **C4-S1 `readFin_root`** (Trager p. 57; the `e_P` factor). At every place `w` of `fibreC2` over a factor `π` of `V`,
  the reading `v` exists and `R_fin(v/e_w) = 0` in `ℚ(θ_w)`.
- **C4-S2 `root_readFin`** (the converse). Every root `z ∈ ℚ̄` of `R_fin` is `σ(v/e_w)` for such a place and an
  embedding `σ : ℚ(θ_w) → ℚ̄`.
- **C4-S3 `readFin_eq_res`** (the reading is the residue). For any expansion `ε` at `w` (`IsExpansion`), the reading
  is the coefficient of `t⁻¹` in `ε(r)·dX/dt`, with `X = α + c·tᵉ`. This is the algebraic form of `res_fin_read`.
  `readInf_eq_res` is its analogue at infinity, with the same text on `C.atInf`.
- **C4-S4 `resZeroC_iff`.** `resZeroC = true` iff every reading, finite and at infinity, is zero.
- **C4-S5 `resRatC_iff`.** `resRatC = true` iff every reading is rational.
- **C4-S6 `resDivC_spec`** (exact text at the build). `m·res_P = k·wdivFun(P)` at every place, in M4's `DOver` shape.

### 15.6 Pre-sign-off checklist

**1. Rule 9c.**
- **Witnesses:** `B`, `mc`, `Bi`, `mci` (C1's certificates), C2's place witnesses, C3's `HermW`, and the quotient series
  `q` (checked inside the readers).
- **Problem data:** `C` and the integrand. `r` is computed by the run (`hermC` from `g`, checked by `checkHerm`).
- **Cited sub-problems:** the fibres are over the factors of `V` (computed by `factorQ` from the run's `r`) and over
  `x` at infinity. Nothing is chosen.

**2. Degenerate settings** (machine-checked in `Tests.lean` unless noted):

| case | result |
|---|---|
| ramified place, `A(P) ≠ 0` (`y² = x`, `1/x`; cusp, `1/x`; `y³ = x`, `1/x`) | reading `= e·root`: 2, 2, 3; `R_fin(res/e) = 0` |
| ramified at infinity (`e = 2, 3`) | readings −2, −2, −3; `R_∞ = Z + 1` on `y² = x` |
| ramified place, `A(P) = 0` (cusp, `(y/x)/x`) | reading 0, `resZeroC` true |
| singular point, two places with different `A(P)` (node) | readings 2 and 0, both roots |
| no finite poles, residues only at infinity (`(x + y)dx` on `y² = x² + 1`) | readings `∓1/2`, `resZeroC` false |
| `V = 1`, `A = 1` (no residues) | `resZeroC` true |
| irrational residues (`1/(x² − 2)` on the node) | `resRatC` false |
| zero derivation, characteristic `p` | out of scope (`ℚ`, `d/dx`) |

**3. Honest-input controls.** All the rows above have ordinary inputs. The residue theorem `Σ_P trace(res_P) = 0` was
checked in the prototype on every case (`~/scratch/adr65/c4/proto/Run2.lean`: `some 0` eight times).

**4. No unstated signatures.** D0–D4 and S1–S5 are in the draft. D5 and S6 are fixed at the build, in M4's
`resDivP`/`resDivP_spec` shape, and come back for sign-off with it.

**5. Path coverage.** The path is `hermC` → `r` → `resFinC`/`resInfC` → `resZeroC`/`resRatC` → `resDivC`. Each test
curve runs through every stage except D5 (not drafted). Every branch lands in a stated statement or in C4b
(residue-free) or C6 (logarithmic part).

**6. Stand-ins.** The tests pass `r` directly instead of running `hermC` on an integrand. `r` is already reduced
(squarefree `V`), so `hermC` returns it unchanged (C3-S6). At the build the tests run `hermC` first.

**7. Failure-site table** (for "the residues and their tests are correct"):

| failure site | excluded by |
|---|---|
| a reading fails (`resFinAt` returns `none`: the `q` check or the truncation) | `readFin_root` |
| a residue is not `e_w` times a root of `R_fin` | `readFin_root`, `readFin_eq_res` |
| a root of `R_fin` that is no residue (so the tests decide wrongly) | `root_readFin` |
| a place at infinity is missed, or a reading there is wrong | `resZeroC_iff`, `resRatC_iff` |
| the residue-zero test decides wrongly | `resZeroC_iff` |
| the rational-residue test decides wrongly | `resRatC_iff` |

`check_failure_sites.py … --section "15.6 Pre-sign-off checklist" --draft ~/scratch/adr65/c4/draft/Draft.lean`:
"failure-site check passed (6 rows)", exit 0.

**8. Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr65/c4/draft/mutants.json --root
~/scratch/wt-adr65c4`, under `heavy_run.sh`; exit code 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.6 s, peak 5409 MB)
M1 multMat without A: 2 #guard failures -> caught
M2 rFinC without V′: 1 -> caught
M3 rFinC with +M: 4 -> caught
M4 resFinC one point short: 2 -> caught
M5 readFinC without the shift: 4 -> caught
M6 resInfC without 1/e: 1 -> caught
M7 resZeroC with ||: 1 -> caught
M8 resRatC accepts quadratics: 1 -> caught
M9 normAt with v − z: survives (equivalent: N(z − v) = (−1)^{deg μ}·N(v − z); resInfC normalizes to monic)
M10 resZeroC ignores infinity: 1 -> caught
summary: 9 caught, 1 equivalent, 0 unexplained survivors
```

M6, M7 and M10 survived the first run. They were caught after adding the `R_∞ = Z + 1` and the conic tests.

**Prototype timings** (interpreted, scratch, no lock):
- `y² = x`, the cusp, `y³ = x` and the node: 30–370 ms each.
- The tacnode with `V = x(x − 1)`: 30 s. `R_fin` has degree 8, and the `4×4` determinant is computed by `mdet`'s Laplace
  expansion at each of nine points. At the build this goes through `detGE`, as M4's `rFinAtQ` (§2.26.2) does.

### 15.7 Estimate (C4a)

| piece | lines |
|---|---|
| D0–D4 and `resDivC` | 200–350 |
| S1: `res_FD` on the basis (`A` regular at finite places) and the eigenvector argument | 500–900 |
| S2: non-units of `O/(x − α)O` lie in a maximal ideal; primes ↔ C2's places | 500–1,000 |
| S3: GCInt5's `res_fin_read`/`res_inf_read` in algebraic form; the `ofK`/`toK` bridge; `checkPlace_toK` | 400–800 |
| the resultant, interpolation and norm correctness (M4's `interpMonic_map`, `resL_coeffL` reused) | 300–700 |
| S4/S5 | 300–600 |
| D5/S6 (P7's `resDivP_spec` shape) | 500–1,000 |
| tests and the statement check | 200–300 |
| **total** | **2,900–5,650** |

C4b (residue-free) is estimated separately at its design: 1,500–3,000.

### 15.8 Decisions (for the lead's sign-off)

- **D-C4-0.** Split C4 into C4a (this design) and C4b (the residue-free path, its own design next).
- **D-C4-1.** The finite residue polynomial in basis form, `R_fin = Res_x(V, det(Z·V′·I − M_A))`, in place of Trager's
  (7) on `y`, which does not separate the places at a singular point. Its roots are `res_P/e_P` (§15.3). The `e_P`
  factor does not affect the tests. The divisor reads residues directly.
- **D-C4-2.** The residues at infinity read from C2's places on `C.atInf` by GCInt5's `resInfAt` (any `e`), with the
  run computing `q`; `R_∞ = Π_w N(Z − ρ_w/e_w)`. No algebraic formula at infinity.
- **D-C4-3.** Over `ℚ` only (known-debt 47). The `Kᵢ` divisor (P8's `resDivPK` analogue) moves to C6, with the
  number-field place producer.
- **D-C4-4.** C4's statements are algebraic: about C2's places and expansions (S3 ties readings to `ε`). The link to the
  semantic realizations (`AlgReal`, `DPlace`) is C6's. It needs `[L : Ck(x)] = n` for every algebraically closed `Ck`
  of characteristic 0, from `AbsIrr` over `ℚ̄`. That is a transfer M4 got from smoothness. It is recorded as obligation
  O-C6-1.

### 15.9 Sign-off of C4's design, and the list of what is deferred to C6

**Decided by the lead (2026-12-14):** D-C4-0, D-C4-1 and D-C4-2 approved. D-C4-3 and D-C4-4 approved, with two asks:
- (a) keep one list of everything deferred to C6, to be sized before C6 starts;
- (b) scope O-C6-1 now (no build). Then build C4a.

**(a) Deferred to C6** (the one list; update it whenever a stage defers something):

| # | item | from | why deferred | size (rough; to be redone before C6) |
|---|---|---|---|---|
| C6-1 | the number-field place producer: `fibreC2`/`supportC2` over `Kᵢ` (through M4's `fibreNFP`) | C2 (known-debt 47) | M4's place producer is over `ℚ` | 1,500–3,500 |
| C6-2 | the residue divisor over the `Kᵢ` (P8's `resDivPK` analogue) | C4 (D-C4-3) | needs C6-1 | 800–1,500 |
| C6-3 | **O-C6-1**: `[L : Ck(x)] = n` for every algebraically closed `Ck` of characteristic 0, from `AbsIrr` | C4 (D-C4-4) | the semantic link (`AlgReal`, `DPlace`) is C6's | 150–400 (below) |
| C6-4 | the semantic link of C4's algebraic statements: every `DPlace` of a realization corresponds to one of C2's places, with `res` equal to the reading (GI's `GReal.complete`, `res_fin_read`/`res_inf_read`) | C4 (D-C4-4) | needs C6-3 | 600–1,200 |
| C6-5 | the residue-free path C4b, if it is not built before C6 | C4 (D-C4-0) | its own design | 1,500–3,000 |
| C6-6 | Liouville with zero residues: on a residue-free input with no algebraic antiderivative, `∫r dx` is not elementary (the logarithmic part vanishes) | C4b (D-C4b-3) | semantic, like C6-4 | 300–700 (M4's P5 `completeOn_M40` argument, restated) |
| C6-7 | Theorem CK′ (and C5a's good reduction) over the `Kᵢ`, if C6's R-B path needs it there. **Required for class C's completeness** (D-C5c5-2, §19.31): number-field base points, because a usable rational `A` need not exist (the Fermat quartic `x⁴ + y⁴ = 1`, `x⁴ + y⁴ + 1 = 0`; §19.30.3). The intended plan is to build C6-7 rather than return `unknown`; the final choice is made at C6's design, with its cost | C5 (D-C5-4); C5c-5 (D-C5c5-2) | C5 is over `ℚ`, like C2 and C4 | 2,000–5,000 (rough: C5a and C5b's statements over a number field, with C6-1's places; to be redone with C6-1) |
| C6-8 | the computable `taylorC` (HC9's Taylor matrix: A's branch to order `d` by Newton iteration over `ℚ[s]/(sᵈ)`, the dual basis by `adj(T)/D`) and its equality with C5b's spec-level `taylorC` | C5b (D-C5b-2) | as M4-D21's `taylorPK` was P2's | 600–1,500 (rough; M4's P2 analogue with the branch computed from C1's table) |
| **total** | C6-1 to C6-8 | | | **7,450–16,800** (without C6-5, which C4b's build now covers: **5,950–13,800**; C6-7 added 2026-12-14, D-C5-4; C6-8 added 2026-12-15, D-C5b-2) |

**(b) Scoping O-C6-1.** `AbsIrr C` is defined as
`Irreducible (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))`, irreducibility in `K̄[x][y]`
(`GC/Defs.lean:112`). The transfer to an arbitrary algebraically closed `Ck ⊇ ℚ` is **short, by C1's certificate, with
no descent or specialization argument:**
1. `AbsIrr C` (with `2 ≤ n`, `low.length = n`) gives a passing acceptance certificate: C1's T9,
   `absIrrDecide_complete` (`R2AcceptStep.lean`).
2. `checkAccept_map` (`R2Accept.lean:582`) moves it along `φ = algebraMap ℚ Ck`.
3. `irreducible_of_checkAccept` (`R2Accept.lean:468`, "over any field of characteristic 0") then gives `F`
   irreducible in `Ck[x][y]`.
4. Gauss's lemma (`F` is monic) gives irreducibility over `Ck(x)`, so `[Ck(x)[y]/F : Ck(x)] = n`.

This is the same route `accept_sound` takes into `ℚ̄`. Estimate: 150–400 lines, consisting of the `mapC`/`toPoly`
compatibility, Gauss's lemma through Mathlib's `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` (to be
`#check`ed at C6), and `finrank` of `AdjoinRoot`.

The descent route was not needed. It would show that irreducibility over `ℚ̄` survives any algebraically closed
extension, by specializing a factorization's coefficients through the Nullstellensatz, and would be several times
larger.

### 15.10 The C4a build (branch `adr65-c4a`, worktree `~/scratch/wt-adr65c4a`): progress 1 (2026-12-14)

**Proved** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):

| piece | Lean | file | commit |
|---|---|---|---|
| D0–D4, verbatim from the draft | `ofK`, `resFinC`, `readFinC`, `readInfC`, `resInfC`, `resZeroC`, `resRatC` | `C4/Defs.lean` | `d49d9550` |
| **S3 finite** (the reading is the residue) | `readFin_eq_res`, core `res_fin_alg` | `C4/ReadRes.lean` | `708261e0` |
| **S3 at infinity** | `readInf_eq_res`, core `res_inf_alg` | `C4/ReadRes.lean` | `4f99bbfc` |
| eigenvector step | `det_eigen`: `det(A(P)·I − M_A(α)) = 0` | `C4/Eigen.lean` | `199b6806` |
| value step (Trager p. 57) | `res_value`: residue `= e·A(P)/V′(α)` | `C4/Value.lean` | `fa505956` |
| polynomial step | `resFinC_map`: `R_fin ↦ P/lc(P)`, `P = Π_{V(α)=0} det(Z·V′(α)·I − M_A(α))` | `C4/PolyC.lean` | `e30abc5f` |
| reader existence | `resFinAt_some`, `readFinC_some` (precision `e + ord dall(X) < e + NC`) | `C4/Exist.lean` | `6177aed5`, `fac029d2` |
| **S1** | `readFin_root` (core `readFin_root_W`) | `C4/Root.lean` | `6ae04d7f` |

**Statement change, for sign-off: S1 v2 (and S2, S4, S5 likewise) adds `(hVm : (tp R.d).Monic)`.**
- `R_fin` is computed by sampling `z ↦ Res_x(V, det(z·V′·I − M_A))`. For a non-monic `V`, `resGE`'s factor
  `lc(V)^{deg_x N(·, z)}` depends on `z`, because the degree of the inner determinant can drop. The samples are then not
  values of one polynomial, and the interpolant is meaningless.
- `hermC`'s `V` is monic by construction (`hermVw = monic(rad(g.d·E))`), so the run is unaffected.
- The draft's texts had only `IsCoprime V V′`. The pin will use the v2 texts.

**Remaining:**
1. **S2** (the converse). An eigenvalue `λ` of `M_A(α′)` (`α′ ∈ ℚ̄` a root of `V`) makes `1⊗A − λ` a non-unit of
   `ℚ̄ ⊗_{ℚ[x]} O`, which therefore lies in a maximal ideal. The quotient is `ℚ̄`
   (`IsAlgClosed.algebraMap_bijective_of_isIntegral`), giving `φ : O → ℚ̄` with `x ↦ α′` and `A ↦ λ`. Its kernel is a
   prime over `π`, one of C2's places (`fibre_complete`). The witness's residue generator gives `σ : ℚ(θ) → ℚ̄` with
   `σ ∘ κ = φ`, so `σ(v/e) = λ/V′(α′) = z`. Estimate 500–900.
2. S4/S5. The `→` directions follow from S1 and `R_∞`'s norm product. The `←` directions need S2. Estimate 300–600.
3. D5/S6 (`resDivC`, exact text with this build), the tests and the statement pin. Estimate 800–1,500.

**Size:** 1,130 C4a lines, against the 2,900–5,650 estimate.

### 15.11 The C4a build: progress 2 (2026-12-14), and D5/S6 for sign-off

**Decided by the lead (2026-12-14):** the monic-`V` hypothesis (S1, S2, S4, S5 v2) is approved, on condition that a
lemma proving `hermC`'s `V` monic is used where C4 meets C3. That is `hermC_V` (`C4/HermLink.lean`, `8d7d7c26`).
S2's plan is approved.

**Proved since progress 1** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):

| piece | Lean | file | commit |
|---|---|---|---|
| C3 → C4: `hermC`'s `V` is monic and squarefree | `hermC_V`; S1 on `hermC`: `readFin_root_hermC` | `C4/HermLink.lean` | `8d7d7c26` |
| an eigenvalue gives a point | `exists_hom_of_eigen` (`1⊗A − λ` a non-unit of `Ck ⊗ O`, a maximal ideal) | `C4/Hom.lean` | `f5c80440` |
| the reading's value at a witness | `readFin_value_W` (factored out of S1) | `C4/Root.lean` | `3deea1e5` |
| the embedding step | `exists_sigma` (`σ ∘ κ = φ`, `σ(θ) = φ(resgen)`) | `C4/Sigma.lean` | `9dacfd84` |
| **S2 v2** | `root_readFin`; `leftMulMatrix_bOC` (`M_A` transposed), `exists_factor_root` | `C4/Root2.lean` | `344bd168` |
| S2 on `hermC` | `root_readFin_hermC` | `C4/HermLink.lean` | `bb2e2112` |
| D4 in root form | `isMonoZ_iff_roots`, `allLinear_iff_roots`, `ev_u_iff` | `C4/Mono.lean` | `55e5801d` |
| S4/S5, finite halves | `resFin_mono_iff`, `resFin_lin_iff` | `C4/ResFin.lean` | `ab3cbf17` |
| `R_∞` over `ℚ̄` | `normAt_map`, `normPoly_map`, `normPoly_root_iff` (roots = conjugates of `v/e`) | `C4/NormPoly.lean` | `c7086464` |
| **S4 v3, S5 v3** and on `hermC` | `resZeroC_iff`, `resRatC_iff`; `resZeroC_iff_hermC`, `resRatC_iff_hermC` | `C4/ResInf.lean` | `a369739d` |

**Statement change, for sign-off: S4 v3 and S5 v3 add `(hn : 2 ≤ C.n) (hl : C.low.length = C.n)`.**
- The `→` direction at infinity needs every `μ_w` of the fibre at infinity irreducible. That fact is used through
  `ℚ(θ_w)` being a field, so an embedding into `ℚ̄` is injective. The `←` direction needs every `μ_w` monic, for `R_∞`'s
  norm formula.
- Both come only from the fibre's checks, which need `checkMax C.atInf Bi mci = true` and `C.atInf` irreducible. The
  valid-curve hypotheses give both: `round2_total` on `C.atInf` and `irreducible_atInf`, since `finite` is a function.
  These are the hypotheses of C2's `supportC2_total` and of C3's S3 v2.
- Without them, a `μ_w` with a repeated root breaks the `→` direction. For example, `μ = X²` and `u = X` have every
  conjugate `0`, yet `u ≠ 0`.

**C4-D5 and C4-S6: exact texts, for sign-off** (draft `~/scratch/adr65/c4/d5/D5.lean`; typechecks, `sorry` in
scratch only):

```lean
/-- **C4-D5a. The residue support:** C2's fibres over the factors of `V` (computed by `factorQ` from the run's `r`),
and over `x` on `C.atInf` with C1's basis `Bi`. -/
def resSuppC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) : Option (Risch.GC.K.WSuppK ℚ WQ) :=
  match Risch.GC.R2.finite C.atInf with
  | none => none
  | some (Bi, mci) => some ⟨(Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1),
      fibreC2 F S C.atInf Bi mci pX⟩

/-- **C4-D5b. The residue divisor** (M4's shape `ℕ × WSuppK × Mults`): the readings' constant terms `q`, their common
denominator `m`, and the entries `m·q`, at every place of `resSuppC`. -/
def resDivC (C : Curve) (B : OrderBasis) (mc : MaxCert) (R : BElt) :
    Option (ℕ × Risch.GC.K.WSuppK ℚ WQ × Mults) := do
  let s ← resSuppC C B mc R
  let qs ← s.fins.mapM fun fw => fw.places.mapM fun w => (readFinC C B R (ofK w)).map (·.coeff 0)
  let qi ← s.inf.places.mapM fun w => (readInfC C B R (ofK w)).map (·.coeff 0)
  let m := Risch.AlgC.M1.denLcmL (qs.flatten ++ qi)
  pure (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩)

theorem resDivC_spec {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
    (hB : checkMax C B mc = true) (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (R : BElt)
    (hR : IsCoprime (tp R.d) (Polynomial.derivative (tp R.d))) (hVm : (tp R.d).Monic)
    (hrat : resRatC C B mc R = true) :
    ∃ m s mD Bi mci, resDivC C B mc R = some (m, s, mD) ∧ Risch.GC.R2.finite C.atInf = some (Bi, mci) ∧
      s.fins = (Risch.AlgC.factorQ R.d).map (fun qe => fibreC2 F S C B mc qe.1) ∧
      s.inf = fibreC2 F S C.atInf Bi mci pX ∧
      1 ≤ m ∧ Risch.GC.K.checkSuppK S C B mc Bi mci s = true ∧ Risch.GC.K.checkMults s mD = true ∧
      (∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (Risch.GC.K.OC C)),
        Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal →
          ∃ q : ℚ, readFinC C B R (ofK s.fins[k].places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inl v) : ℚ) = m * q) ∧
      (∀ i (hi : i < s.inf.places.length) (w : Risch.GC.K.InfPlace C),
        Risch.GC.K.PlaceIs C.atInf s.inf.places[i] w.1.asIdeal →
          ∃ q : ℚ, readInfC C B R (ofK s.inf.places[i]) = some (pC q) ∧
            (Risch.GC.K.wdivFun C s mD (.inr w) : ℚ) = m * q) ∧
      (∀ v : HeightOneSpectrum (Risch.GC.K.OC C),
        algebraMap (Polynomial ℚ) (Risch.GC.K.OC C) (tp R.d) ∈ v.asIdeal →
          ∃ k, ∃ hk : k < s.fins.length, ∃ i, ∃ hi : i < s.fins[k].places.length,
            Risch.GC.K.PlaceIs C s.fins[k].places[i] v.asIdeal)
```

- **Why this is M4's `resDivP_spec`, algebraically (D-C4-4).** `PlaceIs w P` says that some expansion `ε` at `w` has
  valuation `P`. S3 says that, for every such `ε`, the reading is the `t⁻¹` coefficient of `ε(r)·dX/dt`, that is, the
  residue. So the two `wdivFun` conjuncts are `wdivFun(P) = m·res_P` at every listed place.
- **Off the support.** At an unlisted finite place, `wdivFun = 0` (`wdivFun_inl_zero`). The last conjunct says such a
  place does not contain `V`, so `r = A/V` with `A ∈ O` is regular there. Every infinite place is listed
  (`inf_listed_of`, through the `checkSuppK` conjunct). C6-4 only has to identify `DPlace`s with these places.
- **Rule 9c.** The support is computed from the run's `r` (`factorQ` of its `V`) and from `x` at infinity. The
  readings are computed by the run, with `q` checked inside the readers. Nothing is chosen.
- **Why `checkSuppK`.** `SuppFacts` asks for checked fibres with distinct `π`s, nothing about the discriminant. So
  `wdivFun_inl`/`wdivFun_inr` (G3b) give the entries, and C5 can use `s` directly.
- **Evaluated** (`~/scratch/adr65/c4/d5/D5eval.lean`, `#eval` of the draft's definitions):

  | curve, `r` | `m` | finite entries | entries at ∞ |
  |---|---|---|---|
  | `y² = x`, `r = 1/x` (ramified, `A(P) ≠ 0`) | 1 | `[[2]]` | `[−2]` |
  | node `y² = x²(x+1)`, `r = (1 + y/x)/x` | 1 | `[[2, 0]]` (two places over `x = 0`) | `[−2]` |
  | conic `y² = x² + 1`, `r = x + y` | 2 | none | `[−1, 1]` |

  These are the prototype's residues (§15.6), and each divisor has degree 0.

**Size:** 2,369 C4a lines (from the merge base), against the 2,900–5,650 estimate (stop at 7,345). D5/S6 and the
tests remain.

### 15.12 The C4a build: progress 3 (2026-12-14), complete

**Decided by the lead (2026-12-14):** S4 v3 and S5 v3 approved (the valid-curve hypotheses, as for `supportC2_total`
and C3's S3 v2). D5/S6 approved as in §15.11. The lead checked the three examples by hand.

**Proved** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):

| piece | Lean | file | commit |
|---|---|---|---|
| D5, verbatim from §15.11 | `resSuppC`, `resDivC` | `C4/ResDiv.lean` | `8e1be982` |
| the support passes `checkSuppK` | `checkSupp_resSupp` | `C4/ResDiv.lean` | `8e1be982` |
| every finite place containing `V` is listed | `listed_of_mem` (through `O/v` and `exists_factor_root`) | `C4/ResDiv.lean` | `8e1be982` |
| **S6**, and on `hermC` | `resDivC_spec`, `resDivC_spec_hermC` | `C4/ResDiv.lean` | `8e1be982` |

**Tests:** `Test/Adr65C4.lean` (`c994489d`; 5 s, 4.8 GB peak RSS):
- the draft's tests, against library names;
- the run's path, with `hermC` run first on an integrand with a double pole;
- `resDivC` on §15.11's three examples, with the degree-0 check `Σ k_P·deg P = 0`;
- negative controls: each divisor with one entry perturbed fails the degree check.

A copy with one expected value changed fails, as it should.

**Statement pin** (trust base, `08d7dc9f`, for the lead's approval before merging). It covers S1 v2, S2 v2, S3 (finite
and at infinity), S4 v3, S5 v3, S6 and `hermC_V` in `Test/Adr65Statements.lean`, with 16 negative controls in
`scripts/test_adr65_statements.py`. **Lemma map:** RISCH-0065-16 to 19 (`addfabe7`); the full `check_lemma_map.py`
passed with 0 warnings.

**Size:** 2,657 C4a library lines, plus 115 test lines. The estimate was 2,900–5,650.

## 16. C4b: the residue-free path (design v1, 2026-12-14, for sign-off)

### 16.1 Scope

C4a decides whether every residue of `r dx` is zero (`resZeroC`, S4). C3's `hermC` gives `∫g dx = h + ∫r dx` with
`r = A/V`, `V` squarefree. **C4b decides, when every residue is zero, whether `∫r dx` is algebraic: whether some
`w ∈ FF C` has `w′ = r`.** If such a `w` exists, the run answers `integral` with `h + w`.

The `notElementary` answer on a residue-free input also needs Liouville's theorem: with all residues zero, the logarithmic
part vanishes. That is semantic, like C4a's link to `DPlace` (D-C4-4), so it goes to C6 as C6-6 (§16.8).

**Inputs.**
- From C1, the acceptance certificate `(B, mc, Bi, mci, δ)` (`absIrrDecide = .accept …`, `checkAccept`). The basis `B`
  is normal at infinity: `Bi_j = t^{δ_j}·φ(B_j)` (`deltaRelJ`, `delta_elem`), `Bi` is a local integral basis at `t`
  (`checkMaxAt C.atInf Bi mci`), and `δ₀ = 0`, `B₀ = 1`.
- From C3, `derivC`'s `(E, M)` on `B` (`E·b_i′ = Σ_k M_ik b_k`) and `hermC`'s `r = (Σ A_k b_k)/V` on the same `B`.
- From C4a, `resZeroC` (S4 v3).

C3 and C4a hold for every `B` that passes `checkMax`, so the run uses C1's acceptance basis throughout. Their statements
do not change.

### 16.2 The mathematics (Trager, thesis Ch. 4 §3, pp. 49–50, checked on the page images)

- **No finite poles.** Let `w′ = r`. At a finite place `P`, `ord_P r ≥ −e_P`, because `A ∈ O` and `V` is squarefree, so
  `ord_P V ∈ {0, e_P}`. If `ord_P w = −k < 0`, C3's S3 v2 (Trager's Lemma [2]) gives `ord_P w′ = −k − e_P < −e_P`, a
  contradiction. So `w ∈ O = span_{ℚ[x]} B` (`span_eq_integralClosure`).
- **The bound at infinity** (Trager's Lemma [3], p. 49: at a place `p` over `∞` with ramification `r` and `v_p u ≠ 0`,
  `v_p u′ = v_p u + r`).
  - Let `K_r = max_j (deg A_j + δ_j) − deg V`. Then `t^{K_r}·φ(r) = Σ_j (A_j/V)(1/t)·t^{K_r − δ_j}·Bi_j` is integral at
    `t`, so `ord_p r ≥ −e_p·K_r`.
  - If `w` has a pole at `p`, then `ord_p w = ord_p r − e_p ≥ −e_p·(K_r + 1)`.
  - So with `K = max(0, K_r + 1)`, `t^K·φ(w)` is integral at `t`. It lies in `Bi`'s local span (`mem_span_of_checkMaxAt`
    on `C.atInf`).
  - Writing `w = Σ a_j B_j` gives `t^K φ(w) = Σ a_j(1/t)·t^{K − δ_j}·Bi_j`. Comparing coordinates in the basis `Bi`:
    **`deg a_j ≤ K − δ_j`**, and `a_j = 0` when `K < δ_j`.
- **The linear system.** `w = Σ_j a_j B_j`, with `a_j = Σ_{i ≤ K − δ_j} c_{ij} x^i` and unknowns `c_{ij} ∈ ℚ`. Then
  `E·V·w′ = V·Σ_k (E a_k′ + Σ_j a_j M_jk)·b_k`, so `w′ = r` iff, for every `k`, **`V·(E a_k′ + Σ_j a_j M_jk) = E·A_k`**
  in `ℚ[x]`. This is linear in the `c_{ij}`. The rows are the coefficients of `x^m`, with degrees bounded by the data.
- **Why not Trager's Theorem [1]** (p. 50: with zero residues and *no poles at infinity*, the Hermite remainder is zero
  iff the integral is algebraic). Its hypothesis needs a preliminary change of variable that moves a regular point to
  infinity. That transforms the curve, so C1–C4a would be rerun on another curve. The bounded system handles poles at
  infinity directly, as M4's P5 does (`deg_bound_P`, `linP_iff`), and only needs C1's `δ`.

### 16.3 Exact texts: definitions (draft, to be frozen at sign-off)

- **C4b-D1 `kC`:** `K = max(0, max_j (deg A_j + δ_j) − deg V + 1)`, computed from the run's `r` and C1's `δ`.
- **C4b-D2 `unkC`:** the unknowns `(i, j)` with `j < n` and `i ≤ K − δ_j`.
- **C4b-D3 `sysC`:** the coefficient matrix and right-hand side of `V·(E a_k′ + Σ_j a_j M_jk) = E·A_k` (rows `(k, m)`),
  computed from `derivC`, `hermC`'s `r`, `δ`, `K`. Solved by M1's `solveF`, which returns a solution or an
  inconsistency vector. Both are witnesses, checked by multiplication.
- **C4b-D4 `algPartC`:** `w = Σ_{(i,j)} c_{ij} x^i B_j` as a `BElt`.

### 16.4 Exact texts: statements

Hypotheses in each: `checkAccept C B mc Bi mci δ = true` (C1), `2 ≤ C.n`, `C.low.length = C.n`, `g.d ≠ 0`, with
`r = (hermC C B g).r`.
- **C4b-S1 (soundness).** If `sysC` returns a solution `cs`, then `(algPartC cs)′ = r` in `FF C` (GI-D6's derivation).
- **C4b-S2 (the bound).** If `w ∈ FF C` and `w′ = r`, then `w` is `Σ_{(i,j) ∈ unkC} c_{ij} x^i B_j` for some `c`. This
  is the mathematics of §16.2.
- **C4b-S3 (the decision).** `sysC` returns a solution iff some `w ∈ FF C` has `w′ = r`. If it returns an
  inconsistency vector, no such `w` exists.

S1 needs neither residue hypothesis nor `δ`: it is exact algebra on `derivC`. S2 is where C1's normality at infinity
and C3's S3 v2 are used.

### 16.5 Proof plan and risks

1. S1 and S3's `⇐` direction: the coordinate identity `E·V·w′ = Σ_k (…)·b_k` from `derivC`'s `M`, the analogue of P5's
   `deriv_wsum`/`sys_iff`. Plus `solveF`'s soundness, which M1 proves.
2. S2 at finite places: C3's `val_deriv` and `span_eq_integralClosure`. Short.
3. **S2 at infinity, the riskiest part.**
   - The chain rule `φ(z′) = −t²·(φ z)′` between the derivations of `FF C` and `FF C.atInf`.
   - Trager's Lemma [3], from C3's `val_deriv` applied on `C.atInf`.
   - Integrality at `t` from the valuations at the places over `t`. G3's `val_bridge_inf` gives the valuations at
     C2's places on `C.atInf`, and `fibre_complete_atInf` says they are all of them.
   - Then `mem_span_of_checkMaxAt` (local), and the coordinate comparison through `delta_elem`.
   - **Fallback:** G3's `LSpace` machinery, which already characterizes `L(D)` by valuations, with `D = K·(x)_∞`.
4. The run: `residueFreeC` wired after `resZeroC` in the class C driver, which is C6's or the top level's.

### 16.5a Prototype (`~/scratch/adr65/c4b/draft/All.lean`, `#eval` on C1's acceptance basis)

The first draft of D1 had `deg A_j − δ_j`. The prototype rejected `(y)′` on `y² = x³ + 1`: it computed `K = 0`, so
`w = y` (`deg a₁ = 0 ≤ K − δ₁ = −2`) was excluded. The sign is `+δ_j`, as §16.2 now derives.

| curve, integrand | `δ` | `K` | `resZeroC` | system |
|---|---|---|---|---|
| `y² = x³ + 1`, `(y)′` | `[0, 2]` | 2 | true | solution |
| `y² = x³ + 1`, `dx/y` (holomorphic, not exact) | `[0, 2]` | 0 | true | **inconsistent** |
| cusp `y² = x³`, `(b₁)′` | `[0, 1]` | 1 | true | solution |
| node `y² = x²(x + 1)`, `(b₁)′` | `[0, 1]` | 1 | true | solution |
| `r = 0` | `[0, 2]` | 0 | true | solution |

### 16.6 Pre-sign-off checklist

Draft `~/scratch/adr65/c4b/draft/Draft.lean` (sha256 `f4a1a452…`; frozen copy `draft-v1-frozen/`) and `Tests.lean`
(13 `#guard`s, all passing).

**1. Rule 9c.**
- **Witnesses:** C1's acceptance certificate `(B, mc, Bi, mci, δ)`, C3's `HermW`, and `solveF`'s solution or
  inconsistency vector. Each is checked: `checkAccept`, `checkHerm`, and `Σ c_t·col_t = rhs` or the vector's identity.
- **Problem data:** `C` and `g`.
- **Computed by the run:** `r = (hermC C B g).r`, `K = kC`, the unknowns `unkC` and the system `sysC`. Nothing is
  chosen.

**2. Degenerate settings** (machine-checked in `Tests.lean` unless noted):

| case | result |
|---|---|
| `r = 0` | solution (`w = 0`), `K = 0` |
| `K < δ_j` (no unknowns for `b_j`) | `dx/y`: `K = 0 < δ₁ = 2`, inconsistent, correctly |
| `V = 1` (no finite poles) | `(xⁱ b_j)′` with `E = 1` on the elliptic curve; solutions found |
| singular curve, `δ₁ = 1` | the cusp and the node: solutions found |
| characteristic `p` | does not apply (`ℚ` only, D-C4-3) |
| `g.d = 0` | excluded by the hypothesis `g.d ≠ 0`, as C3's S6 |

**3. Honest-input controls.** `(y)′`, `(x·y)′`, `(x²·y)′` and `(x)′` on `y² = x³ + 1`, `(b₁)′` on the cusp and the
node, and `(x²·b₁)′` on the cusp: each has a solution, and the solution satisfies the system (`check`).

**4. Inconsistent inputs.** `dx/y` (holomorphic) and `x·dx/y` (second kind, pole at infinity) on `y² = x³ + 1` are
residue-free and inconsistent. Neither has an algebraic antiderivative: they are the classical non-exact differentials
of an elliptic curve.

**5. Path coverage.** Every example runs C1's `absIrrDecide`, `derivC`, `hermC`, `resZeroC` and `sysC` in order
(`run`). There are no stand-ins.

**6. Stand-ins.** None.

**7. Failure-site table** (for "`sysC` decides whether `∫r dx` is algebraic"):

| failure site | excluded by |
|---|---|
| a returned solution does not give `w′ = r` | `sysC_sound` |
| the bound `K` excludes an antiderivative (finite poles, or poles at infinity beyond `K − δ_j`) | `algPart_of_deriv` |
| the system is inconsistent although an antiderivative exists | `sysC_iff` |
| a solution is returned although no antiderivative exists | `sysC_iff`, `sysC_sound` |

`check_failure_sites.py … --section "16.6 Pre-sign-off checklist" --draft ~/scratch/adr65/c4b/draft/Draft.lean`:
"failure-site check passed (4 rows)", exit 0.

**8. Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr65/c4b/mutants.json --root <worktree>`; exit 0):

| mutant | `#guard` failures | result |
|---|---|---|
| M1 bound with `−δ_j` (the first draft's error) | 7 | caught |
| M2 bound without `+1` | 8 | caught |
| M3 bound ignores `δ` | 7 | caught |
| M4 unknowns `i < K − δ_j` | 8 | caught |
| M5 unknowns ignore `δ` | 1 | caught, by the shape guard only |
| M6 right-hand side without `E` | 7 | caught |
| M7 columns without `V` | 7 | caught |
| M8 unknowns over `j < n − 1` | 7 | caught |
| M9 bound by `min` | 8 | caught |

Summary: 9 caught, 0 equivalent, 0 survivors.
- M5 enlarges the set of unknowns, which keeps the system sound and complete, only larger. It is caught only because a
  guard pins the number of unknowns.
- The bound itself (M1–M3, M9) is caught by the honest inputs whose antiderivatives sit exactly at `K − δ_j`.

### 16.7 Size

| piece | lines |
|---|---|
| D1–D4, `solveF` glue | 200–400 |
| S1, S3 `⇐` (coordinate identity) | 300–500 |
| S2 finite | 150–300 |
| S2 at infinity (chain rule, Lemma [3], integrality at `t`, coordinates) | 600–1,200 |
| tests, statement pin | 200–300 |
| **total** | **1,450–2,700** |

This is within D-C4-0's estimate of 1,500–3,000.

### 16.8 Decisions (for the lead's sign-off)

- **D-C4b-1.** The bounded linear system on C1's normal-at-infinity basis (M4's P5 route), not Trager's Theorem [1] with
  a change of variable (§16.2).
- **D-C4b-2.** The run uses C1's acceptance basis `B` (normal at infinity) for C2, C3 and C4a as well. Their statements
  are for any `B` with `checkMax`.
- **D-C4b-3.** Algebraic statements only. "Residue-free and no `w` ⇒ not elementary" (Liouville with zero residues)
  becomes C6-6 in §15.9's list.

### 16.9 Sign-off

**Decided by the lead (2026-12-14):** C4b's design is signed off, and D-C4b-1, D-C4b-2 and D-C4b-3 are approved. The
lead checked the finite and infinity bounds, and confirmed that the elliptic tests (`dx/y` and `x·dx/y`, both
inconsistent) are the right ones. C6-6 is therefore no longer only proposed. With the sign-off, the lead asked for a running total of the C6 items' sizes in §15.9's list, which is added.

The Status-header update was withdrawn from this stage by the lead (2026-12-14): the integrator session made it on
`explog-scope` (`a968559c`). This branch's version had already been merged to `main` (`64fe7246`), so it was removed
again here, to let the integrator's text land unchanged.


### 16.10 The C4b build (branch `adr65-c4b`, worktree `~/scratch/wt-adr65c4b`), 2026-12-14: complete, pin for approval

**Proved** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):

| piece | Lean | file | commit |
|---|---|---|---|
| the chain rule into any Laurent field | `adjoin_xy`, `ld_map`: `ld(ψ z) = ψ(z′)·ld(ψ x)` for every `ψ : FF C → L((s))` | `C4b/Chain.lean` | `660517f5` |
| Trager's Lemma [3] (p. 49), order form | `order_deriv_inf` | `C4b/Chain.lean` | `3154f21d` |
| the coordinate bound at infinity | `coord_bound` (C1's `local_mem`, `deg_bound`), `phiInf_eq` (C1's `φ` is G3's) | `C4b/InfBound.lean` | `ad971d3c` |
| the bound from valuations | `bound_of_val` (Mathlib's `mem_integers_of_valuation_le_one` on `O_∞`) | `C4b/InfBound.lean` | `52a5ff1c` |
| infinite places as Laurent maps | `inf_place_series` (G3's `val_bridge_inf_of`, `inf_listed_of`, `orderTop_t`) | `C4b/InfVal.lean` | `85e04a29` |
| `r`'s valuation at infinity; Lemma [3] applied | `val_r_le`, `val_w_le` | `C4b/InfVal.lean` | `fe1550b6`, `e1922eb6` |
| no finite poles (Lemma [2], C3's S3 v2) | `mem_OC_of_deriv` | `C4b/FinBound.lean` | `a03cef3a` |
| S2, abstract form | `antideriv_bound` | `C4b/FinBound.lean` | `223dd3e3` |
| D1–D4, verbatim from the frozen draft | `kC`, `unkC`, `sysC`, `algPartC` | `C4b/Defs.lean` | `41b7f4a4` |
| **S1** | `sysC_sound` (`col_identity_C`, `deriv_algPart`) | `C4b/Sound.lean` | `b2672e9a` |
| **S2** | `algPart_of_deriv` | `C4b/Bound.lean` | `e65c4b0f` |
| **S3** | `sysC_iff` (`coord_eq_of_sum`) | `C4b/Iff.lean` | `5159641f` |

The riskiest step (§16.5 item 3) needed no fallback to G3's `LSpace`. At infinity the valuations are read through C2's
fibre on `C.atInf` with C1's global basis, and the coordinates through the acceptance basis `Bi`. The two meet because
valuations are intrinsic to the places.

**Tests:** `Test/Adr65C4b.lean` (`13eb9fa3`): the draft's 13 guards against the library names, 6 s, 4.8 GB. A copy with
one wrong expected value fails.

**Statement pin** (trust base, for the lead's approval before merging): S1–S3 in `Test/Adr65Statements.lean` (`section
C4b`), with 8 negative controls in `scripts/test_adr65_statements.py`. **Lemma map:** RISCH-0065-20 to 22.

**Size:** 1,141 C4b library lines (`Risch/GC/C4b/`, 8 files), under the 1,450–2,700 estimate: M4's P5 system, C1's coordinate argument and G3's valuation bridge were reused.

## 17. C5: Theorem K′ for the normalization in Lean (design v1, 2026-12-14, for sign-off)

### 17.1 Survey: what M3's and M4's torsion and principal-divisor machinery C5 can reuse

Requested by the lead with C4b's pin approval (2026-12-14). It was written by a read-only sub-agent on the `adr65-c4b`
checkout. The report below is verbatim, saved with `scripts/extract_subagent_report.py` to
`~/scratch/review-c5-survey/REPORT.md` (70 lines). It is model-written.

The main session spot-checked it against the checkout before use, and each claim held:
- 28 of `Risch/GC/K`'s 34 files carry `CharZero` (`DivDefs.lean:17` is `[CharZero K]`);
- Mathlib's idempotent lifting is nilpotent-only (`OrthogonalIdempotents.lift_of_isNilpotent_ker`,
  `Mathlib/RingTheory/Idempotents.lean:275`);
- `checkMax_map` is at `GC/CheckMap.lean:337`;
- `span_eq_integralClosure_red` is at `GC/K/MaximalRed.lean:1130`;
- `accept_sound` sits in a `[CharZero K]` section and is pinned with it (`Test/Adr65Statements.lean:69`).

> ## Survey: what M3's and M4's torsion and principal-divisor machinery C5 can reuse (read-only, `adr65-c4b` checkout, 2026-12-14)
>
> **Summary.** Three large blocks can be reused as they are:
> - **The p-adic kernel.** Tiny Abel, LL and T6, reached through `Risch.G5.disc_kernel5`, which is the last line of `pkPrime_of_steps`.
> - **The basis-agnostic place and divisor layer in `Risch/GC/K`**: `SuppFacts`, `wdivFun`, `LSpace`/`L_basis`, `prin_sound`, `checkPrin_complete`, `reduced_unique`.
> - **Three C1 lemmas that already discharge most of O3 and O4**:
>   - `checkMax_map` (`Risch/GC/CheckMap.lean:337`, the injective-field-map case of O3);
>   - `span_eq_integralClosure_red` (`Risch/GC/K/MaximalRed.lean:1130`, soundness for a non-field algebra, no `CharZero` binder);
>   - `coord_bound` (`Risch/GC/C4b/InfBound.lean:22`, one direction of Lemma C2).
>
> The biggest new work is the core of PK′ itself. M4's 10,598 top-level lines work point by point on the plane model `K[x][y]/(F)` over `ℂ_p`, using parametrizations, Hensel factors `R_j` of `F(x_A+t, y)` and resultant norms. All of that is tied to smoothness and has to be rebuilt as CK′'s idempotents of `O ⊗ ℤ_p⟦t⟧` with module norms (Lemmas C5, C6, C6′, plus O5). The second big item is a reduction model over `𝔽̄_p` with several places per point:
> - M3's and M4's reduced models are point models (`PtK3`, `Risch/AlgC/M3/RedModel3.lean:22`) that identify a place with a point.
> - `Risch/GC/K` is written with `[CharZero K]` section variables (e.g. `DivDefs.lean:17`, `Place.lean:22`, `Fibre.lean:22`), so it does not apply to the reduced curve as it stands.
>
> **Key: G** = reuse as is; **A** = adapt (restate on C1's basis or C2's places); **N** = new for class C. File paths are under `Risch/` unless noted.
>
> | piece | Lean names (file:line) | lines | assumes | verdict | note |
> |---|---|---|---|---|---|
> | T1 statement and assembly | `pkPrime` `AlgC/M4/Top.lean:33`; `pkPrime_of_steps` `PKSteps.lean:169` | 147 + 190 | `ClassPShape`, `topF` separable, `SmoothProjP` of `redBivσ` (H4), `IsPlaceAt` (place named by `(x_A,y_A)`), check (i) on `x` and `y`, `taylorP` | A | The skeleton (step 1 → step 2–4 → step 5–6 → `disc_kernel5`) carries over. The hypotheses become HC1–HC10: `vA` from a place witness with A's vector `a`; the separator `θ` replaces `y` in check (i). |
> | Tiny Abel, LL, T6 | `disc_kernel5` `G5/Base/DiscKernel.lean:20`; `Disc` `JacK/Cp/TinyAbel.lean:75`; `kernel_core` `JacK/KernelCore.lean:30` | (JacK 20,395; G5/Base 4,626) | power-series data only | **G** | CK′ step 7 says "unchanged" (§10.4). |
> | Degree-one primes, p-integrality, left inverse | `DegOnePrime`, `Realizes`, `DegOnePrimeSystem` `G5/K/Defs.lean:32,38,44`; `pIntK`/`pUnitK` `:93,95`; `leftInvPK` `:143`; `degOnePrimeNF` `NumField/ServiceNF.lean:37` | — | none | **G** | Used verbatim by HC2, HC5, HC9 and the prime service. |
> | Step 1 (ψ ∈ O, degree) | `pk_step1` `PKSteps.lean:128`; `Step1.lean`; Lemma 1 `Normality.lean` (424); Lemma 2 `InfDeg.lean` (556) | 156 (+980) | `normal_main` (smooth ⇒ power basis integral), `cdeg = max(deg b_k + k)`, `InRK` (power coordinates, `G5/K/RedDefs.lean:49`) | A | Lemma C1 is `span_eq_integralClosure`. Lemma C2 needs `coord_bound` (`C4b/InfBound.lean:22`, over ℚ only) plus its converse. Coordinates change from `yᵏ` to `wᵢ`. |
> | Steps 2–4 (tubes, reduction, CRT, step 4) | `pk_step234` `PKSteps.lean:137`; `Step234a–e` | 1,065 | point identity on `ℂ_p`-points (`PointPlace`, `B1` with `SmoothCp`); Hensel factors `R_j`; `F̄` irreducible via `SmoothIrr` | **N** (some G inside) | Hensel factors become idempotents (C5) and resultants become `det(·|Ô_j)` (C6, C6′). G inside: `TubeAlg` (CRT, step 4's degree lemmas, 114), `Recentre` (168), `Weierstrass` (Lemma 7, 158), parts of `TubeCount` (175). |
> | Lemmas 5, 6, 6′ | `hensel_zpt` `HenselZpT.lean:37`; `FactorLift` (237); `LocalFactor` (433); `TubeFactor` (180); `TubeNorm` (81); `L6`/`L6Defs`/`ParAt` (488); `ReducedTube` (441) | 2,637 total | `SmoothCp`, monic polynomial factors, `AdjoinRoot R̄` local DVR at smooth points | **N** | Replaced by Lemmas C5, C6, C6′ and O5. Mathlib lifts idempotents only modulo a nilpotent ideal: `OrthogonalIdempotents.lift_of_isNilpotent_ker` and `CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker` (`Mathlib/RingTheory/Idempotents.lean:275,326`). I found no adic-complete version by grep. Non-monic Hensel: `exists_root_of_isAdicComplete` `M4/Hensel.lean:20` (G). |
> | Steps 5–6 (A's branch, ψ′ = u·Wᴺ, residues) | `pk_step56` `PKSteps.lean:150`; `Step56a–i` | 1,436 | A's branch from `F_y(A)` a unit (H10, `exists_branchZp` `Step56a.lean:39`); Euler (`lemma3_main` `Lemma34.lean:17`); `ω_h = h/F_y`, `holoIdxP` `TopDefs.lean:64` | A | ι_A comes from the rank-one idempotent (C5, C9). Euler is replaced by the trace-dual basis (C3; Mathlib `Module.Basis.traceDual`, `Mathlib/RingTheory/Trace/Basic.lean:551`, not yet used in the repo). `ω_{i,a}` replaces `holoIdxP`. G: Laurent and sheet toolkit `Step56e`/`Step56g` (173), `unit_split`/`disc5` assembly. |
> | Bridges B1–B5 | `B1` (402), `B2` (213), `Bridge4` (156), `B5 leftInv_of_det_unit_aux` `B5.lean:134`, `PointCount` (201) | 1,212 | B1 and `PointCount` use smoothness and points; `B5` uses `F_y(A)` and the `taylorEntry` branch | A/N | B2's norm-root lemma and B5's adjugate argument are reusable; B1 (places = points) is N. |
> | Smoothness and class-P infrastructure | `GoodRed` (326), `SmoothIrr` (288), `SmoothCpProof` (149), `Chart` (246), `ClassPB*` (625), `smooth_aff_red`/`smooth_inf_red` `C2.lean:296,322` | 2,084 | H4 as smoothness certificates | **N (dropped)** | HC4 replaces them: reduced `checkMax`/`checkMaxAt` (O3, reduction case) plus the δ-count domain route (§10.7 (c)). |
> | O3 (G1), injective case | `checkMaxAt_map`, `checkMax_map`, `atInf_map` `GC/CheckMap.lean:320,337,351` | 362 | any field hom | **G** | Done in C1 (L1). |
> | O3 (G1), reduction ℤ_(p) → 𝔽_p | — | — | nonvanishing list `den_j`, `det(num)`, `lc(c.p)`, `w`; `p`-integral data | **N** | Not a field hom, so CheckMap does not apply. Estimated at about 1–2× CheckMap. |
> | O4 (non-field `checkMax`) | `span_eq_integralClosure_red` `GC/K/MaximalRed.lean:1130` | 1,152 | `Nontrivial (FF C)`; no `CharZero` binder in the file | **G** (core) | Still needed: §10.7 (c)'s δ-count over `𝔽_p`. `irreducible_of_checkAccept` (`GC/R2Accept.lean:468`) sits in a `[CharZero K]` section (`:417`); whether that is essential is unverified. |
> | H8 / check (i) | `CheckI`, `normCoord`, `charpolyAt` `TopDefs.lean:94,119,113` | (in 218) | `x`, `y` coordinates; the y-reading assumes smooth points | A | Same norms with the witness `θ` in place of `y` (Lemma C8). |
> | Certificate and checker | `PKCertK` `M4/P2/Check.lean:23`; `checkPK` `:57`; `checkPK_sound` `P2/Sound.lean:26` | P2 1,582 | carries `sq`, `aff`, `inf` (H2/H4), `sep` (H6 as Bézout for `F(x_A,·)`); `basePK` needs `μ` linear, `e = 1` | A | Drop `sq`/`aff`/`inf`. Add: reduced `MaxCert`s (HC4), A's vector `a` (HC5), `D(x_A) ≠ 0` (HC6), `ε̄` (HC10), `θ` plus its inverse (C8), HC9's matrix with O1's integrality. `checkRepOldK` and `checkPrinK` are G. Trust-base sign-off needed. |
> | Prime search | `primeTestsP` `P7/PrimeP.lean:53`; `goodTestP` `:34`; `infRowsP` `:44` (`w.e == 1`); `primeP_spec` `P7/PrimeCofP.lean:371`; `RedHypP` `P6/RedHyp.lean:38`; `primeSearch_cofinite` `Top.lean:53` | ~1,600 incl. `SmoothCertP` 588 | `smoothCertP`, `sepTestK (topK C)`, `e = 1` at ∞, `PtCondP` (point conditions) | A | Cofinite lemmas for polynomial tests are G: `divTest_cofinite` `PrimeCofP.lean:60`, `sepTest_cofinite` `:107`, `curveInt_cofinite` `:114`. The smoothness and `e = 1` rows become HC4/HC10 rows (§10.7 (c) list). |
> | Base point and non-Weierstrass existence | `basePtP` (`P7/BasePtP.lean`, 278); `exists_nonWeierP` (`P7/WronskiExists.lean`, 256); `Wronski*` (753) | ~1,290 | `F_y ≠ 0`, `holoIdxP` monomials | A | Wronskian of the `ω_{i,a}` instead of `h/F_y`. Needs C2′ item 3 (the different) for completeness. |
> | Genus and Riemann | `holoIdxP`, `genusP` `P6/Model.lean:44`; `riemann_P` `P6/Riemann.lean:286` (535); `sum_ordP_zero` `P6/DegZero.lean:23` (124); `riemann_core3` `M3/RiemCore3.lean:22` (586) | ~1,250 | the point model `PtK3`; `SmoothProjP` or the Kummer genus `kumGenus` | A/N | Genus is `Σ_{i≥1}(δᵢ−1)` (C2′ item 2). Riemann should be restated on `GC/K` places (`LSpace` `GC/K/DivDefs.lean:53`, `L_basis` `GC/K/G3b.lean:955`) by counting conditions on `deg bᵢ ≤ M − δᵢ`. `riemann_core3`'s argument is the template; its statement is K1-specific. |
> | Reduction model | M4: `redDivσP` `P6/RedModelP.lean:48`, `OverPlσP` `:21`, `LinEqP` `P6/PrinP.lean:26`. M3: `InfDatum.RedCompat` `M3/RedCompat3.lean:32` (77), `RedModel3` (165) | ~400 | places = points (`PtK3`), one datum `(a, b, e, R)` at ∞, `redPt3` | **N** | Several places per point, and over `𝔽̄_p`. "M3's reduction model" in §7 is `RedModel3`/`InfDatum.RedCompat`; HC4 replaces `RedCompat` (survey D). Needs either `GC/K` without `CharZero` or a new place model over `𝔽̄_p`, plus `redDiv` through the tubes (Lemma C6′'s tube membership). |
> | Torsion theorem and pigeonhole | `torsion_iff_red_P` `P7/TorsionP.lean:176`, `_div` `:52`; `exists_reducedP` `P7/ReducedP.lean:49`; `eq_dA_of_linEqP` `P7/EqDAP.lean:124`; `linEqP_redDivσP` `P7/RedPrinP.lean:242`; `torsion_of_frob_countP` `P6/TorsP.lean:35`; M3 `torsion_of_frob_count3` `M3/OrdBound3.lean:159`, `torsion_iff_red_bK3` `M3/TorTexts3.lean:25` | ~2,050 (M4) | `SmoothProjP`, `PtK3`, `holoIdxP`, `degP` through `cntP` | A | The argument shape carries over (Riemann → reduce → F-S1 in char p → T1). Every ingredient is point-model-specific. Whether this belongs to C5 or C6 is for the design to fix. |
> | Order search and prin (C6 per §7) | `ordRedP` `P6/OrdRedP.lean:100`; `ordRedP_sound` `P6/RedHyp.lean:118`; `ordRedP_complete` `P6/OrdCompMainP.lean:32`; `prinOfP` `P6/PrinOfP.lean:58`; `prinOfP_sound`/`_complete` `P6/PrinSpecP.lean:161,35`; `precPP` `P6/PrinKerP.lean:33` (`e == 1` at ∞) | ~1,000 | soundness takes generic `SuppFacts` plus `hsm`/`RedHypP`; computations in power coordinates mod p | A (C6) | Survey B's reading confirmed. |
> | Generic divisor layer | `SuppFacts` `GC/K/G3a.lean:134`; `wdiv_exists_of` `:157`; `wdivFun` `GC/K/DivDefs.lean:86`; `PrincipalRel` `:56`; `L_basis` `G3b.lean:955`; `prin_sound` `G4a.lean:309`; `checkPrin_complete` `PrinComplete.lean:780`; `reduced_unique`/`reduced_principal` `G4b.lean:196,218`; `checkSuppK`/`checkPrinK` `GC/Generic.lean:144,271`; `fibre_complete` `GC/K/Fibre.lean:258` | GC/K ≈ 12,200 (incl. Maximal, MaximalRed); GC/Div 1,910 (the ℚ copy) | any `OrderBasis` with `span = integralClosure`; `[CharZero K]`; `Fact (Irreducible …)` | **G** over K or ℚ | Takes C1's maximal basis and C2's witnesses directly: `supportC2_total` `GC/C2/SupportC2.lean:48` gives `checkSuppK`. Not usable over `𝔽_p` without generalizing (unverified how much). |
>
> **Riskiest new items for C5.**
> 1. **Lemmas C5, C6, C6′ (idempotent tubes and module norms).** They replace 2,637 lines of resultant and Hensel-factor machinery that does not transfer. Mathlib lifts idempotents only across nilpotent kernels, so the two-step adic lifting and the norm formula `v_t(N_j a) = f_j·v(a)` are new.
> 2. **O5, completion splitting.** Unverified even on paper (§10.11), with no Lean analogue; Lemma C6′ item 3 depends on it.
> 3. **The reduced curve's place theory with several places per point.** The existing reduced models identify places with points (`PtK3`), and `GC/K` carries `[CharZero K]` throughout. Either option, de-`CharZero`-ing `GC/K` or building a new model, is unmeasured.
> 4. **O3's reduction case.** `checkMax` commuting with `ℤ_(p) → 𝔽_p` is not a field-hom statement. The `%`-by-`c.p` step (c4) and the nonvanishing list have to be proved against the code.
> 5. **C2′ item 3 (dual basis = holomorphic differentials, the different).** Completeness (§10.7 (a)) and non-Weierstrass existence need it. Mathlib has `differentIdeal` (`Mathlib/RingTheory/DedekindDomain/Different.lean:481`) and `Submodule.traceDual` (`:58`); the repository uses neither yet.
> 6. **Base field.** C1–C4b are stated over `Curve` (ℚ): `supportC2`, `coord_bound`. T1 and the torsion theorem are over `K` (the `Kᵢ`). If C5 or C6 need CK′ over `k`, C2's and C4b's results need `K` versions.
>
> **Rough line estimate for C5** (new Lean lines; my judgement from the analogue sizes above, not measured):
>
> | part | analogue (lines) | estimate |
> |---|---|---|
> | CK′ steps 1–7 on basis coordinates and places | Top/PKSteps/Step* 2,994 | 3,000–5,000 |
> | Lemmas C5/C6/C6′ and O5 | Lemmas 5/6/6′ 2,637 | 3,000–6,000 |
> | Lemmas C2 (converse), C2′, C3, C4, C8, C9; O1 | `InfDeg`, `Lemma34`, `Normality` ~1,080 | 1,800–3,600 |
> | O3 reduction case and the δ-count domain route | `CheckMap` 362 | 600–1,200 |
> | Certificate, checker and prime search (cofinite) | P2 1,582; P7 prime ~1,600 | 2,000–3,500 |
> | Completeness: non-Weierstrass base point and (d) | `Wronski*`/`BasePtP` ~1,290 | 1,500–3,000 |
> | Reduced model, several places per point, `redDiv` | `RedModelP`/`RedCompat` ~400, but new | 3,000–7,000 |
> | Riemann on places and the torsion theorem (if in C5) | ~1,250 + ~2,050 | 2,000–4,000 |
> | **Total new or adapted** | | **≈ 17,000–33,000** |
>
> Reused as is, not counted: roughly 15,000+ lines (`GC/K` with `MaximalRed`, `CheckMap`, the JacK/G5 kernel stack, `Recentre`, `Weierstrass`, `TubeAlg`, the Hensel and Laurent toolkits).
>
> Against §7's 12,000–25,000 for C5, the low end is consistent if the torsion theorem and the reduced model's divisor theory go to C6. With them in C5 the upper end exceeds §7 by about 30 %, which is the stop trigger. The main swing factor is risk 3: generalizing `GC/K` to characteristic p versus a new reduced place model.
>
> **Verification and limits.** Read-only throughout: no repository files changed and no build run. Every file:line and size above comes from grep, `wc -l` or reading the file in this checkout. Survey B's G/S readings were spot-checked against the code (`pkPrime`, `checkPK`, `RedHypP`, `ordRedP_sound`, `riemann_P`, `precPP`, `infRowsP`) and agree. Unverified:
> - whether `CharZero` is essential in `GC/K` and in `irreducible_of_checkAccept`;
> - whether Mathlib has an adic idempotent-lifting lemma (grep only);
> - all of the line estimates.

### 17.2 Scope, a proposed split, and the estimate

§7's C5 row is "Theorem K′ for the normalization in Lean (C0's argument): reduced bases and certificates, the prime
search, the reduction model with several places per point, the genus and Riemann's inequality; C0 obligations O1, O3,
O4, O5". The survey's estimate for all of it is 17,000–33,000 new or adapted lines. §7's estimate is 12,000–25,000. The
low end agrees if the reduced curve's divisor theory and the torsion theorem go to C6; with them, the upper end is 30 %
over, which is the stop rule's trigger. **Proposed split (D-C5-0)**, each part with its own design:

| part | content | C0 obligations | estimate (survey's rows) |
|---|---|---|---|
| **C5a** (this design) | good reduction of the normalization at `p` (HC2 + HC4) as one check, its soundness over `𝔽_p`, G1's reduction case, the prime search with totality | O3, O4 | 2,000–3,600 |
| **C5b** | Theorem CK′ in Lean: HC5–HC10 as checks, steps 1–7, Lemmas C1–C9 (C5/C6/C6′ idempotent tubes and module norms), the reused `disc_kernel5` | O1, O5 | 8,000–15,000 |
| **C5c** | the reduced curve's places and divisors over `𝔽̄_p` (several places per point), Riemann on places, completeness (§10.7 (a), (d)), the torsion theorem | — | 6,000–13,000 |

Total: 16,000–31,600. C5c could also go to C6 (D-C5-3).

### 17.3 C5a: the mathematics

- **HC4 is C1's acceptance check run over `𝔽_p`.** HC4 asks for three things, each of which the reduced `checkAccept`
  gives:
  - **the reduced finite certificate checks.** `checkAccept` includes `checkMax`.
  - **the reduced certificate at infinity checks.** `checkAccept` includes `checkMaxAt` on `C.atInf` at `t`, with the
    same `δ` and `Bi = z^δ·B` (`deltaRelJ`).
  - **`Ō` is a domain.** By §10.7 (c), the `δ`-count with `δ₀ = 0` and `δᵢ ≥ 1` means an idempotent of `Ō` is integral
    at infinity, hence constant. These are `checkAccept`'s remaining conditions.

  So C5a defines `goodRedC p` as: the acceptance certificate `(B, mc, Bi, mci, δ)` that C1's `absIrrDecide` returns is
  `p`-integral, and its reduction passes `checkAccept` over `ZMod p`. The reduced data are computed from C1's
  certificate. **No new witness** is involved.
- **Soundness (S1)** is C1's `irreducible_of_checkAccept` and `span_eq_integralClosure_red`, taken over `𝔽_p` and,
  through `checkMax_map`, over `𝔽̄_p`. `irreducible_of_checkAccept` and its `Phi`/`Delta` sections sit in a
  `[CharZero K]` section (`GC/R2Accept.lean:202, 295, 417`). §10.9a.2 measured that `CharZero` is used only for
  separability, which `w ≠ 0` gives (a 25-line patch at the time, for `checkMax`).
  - D-C5-2 proposes a characteristic-free companion lemma.
  - C1's pinned `accept_sound` stays as it is, and becomes a corollary of the new lemma.
- **G1's reduction case (S2)**, O3. Each condition `checkAccept` tests is one of two kinds:
  - a polynomial identity, which reduction preserves on `p`-integral data;
  - a nonvanishing test, from the list in §10.7 (c): `den_j`, `det(num)`, `lc(c.p)` and `w` for both certificates.

  `badBound` multiplies 2, every denominator of the data, and the numerators of the listed leading coefficients. A prime
  that does not divide `badBound` keeps the data integral and the listed polynomials nonzero. S2 is to be proved against
  the code, as §10.7 (c) asks, not against this list.
- **The prime search (S3).** `badBound + 1` is odd. Each of its prime factors is odd and divides neither `badBound` nor
  2, so it is good by S2 and lies below `badBound + 2`. The search tries `p = 0, 1, 2, …` with `fuel = badBound + 3`,
  as a loop that builds no list.

### 17.4 Exact texts: definitions (draft `~/scratch/adr65/c5/draft/Draft.lean`, sha256 `2b2c475b…`; frozen copy `draft-v1-frozen/`)

- **C5a-D1** `redRat`, `redP`, `redL`, `redM`, `redM3`, `redC`, `redB`, `redMC`: coefficient-wise reduction of a `ℚ`
  curve, basis and certificate at `p`, `none` if some denominator is divisible by `p`. (The library's `Risch.GC.redQ`,
  `GC/Defs.lean:140`, reduces a polynomial and leaves integrality to a separate check. D1 tests integrality itself, so
  no reduced datum exists without it. The build may define `redP` through `redQ` plus that test.)
- **C5a-D2 `goodRedC p C B mc Bi mci δ`**: all reductions exist and `checkAccept` passes over `ZMod p`.
- **C5a-D3 `badBound`**: `2 × Π (denominators of all the data) × Π |num(lc f)|` over `nonvanish` (G1's list for both
  certificates).
- **C5a-D4 `primeSearchC`**: `searchFrom (odd prime p with goodRedC p) (badBound + 3) 0`.

### 17.5 Exact texts: statements

- **C5a-S1 `goodRedC_sound`.** `goodRedC p … = true` implies two things for the reductions `C'`, `B'`, `mc'`:
  - `C'` is absolutely irreducible: `C'.toPoly` mapped to `𝔽̄_p` is irreducible;
  - `B'.spanR C' = integralClosure 𝔽_p[x] (FF C')`.
- **C5a-S2 `goodRedC_of_not_dvd`.** Under C1's `checkAccept` over `ℚ`, every prime `p ∤ badBound` has
  `goodRedC p = true`.
- **C5a-S3 `primeSearchC_spec`.** Under the same hypothesis, `primeSearchC` returns an odd prime `p` with
  `goodRedC p = true`.

### 17.6 Prototype and pre-sign-off checklist

**Prototype** (`~/scratch/adr65/c5/proto/`, `#eval`): C1's certificate reduced and checked with the real
`checkAccept` over `ZMod p`, for `p ≤ 23`:

| curve | bad primes (reduction refused) |
|---|---|
| `y² = x³ + 1` | 2, 3 |
| cusp `y² = x³` | 2 |
| node `y² = x²(x + 1)` | 2 |
| `Y³ + xY − x⁷ − 1` (O2's curve) | 2, 3 |
| `y² = x³ − 49x` (reduction mod 7 is a cusp) | 2, 7 |
| `y² = x³ + 25` (reduction mod 5 is a cusp) | 2, 3, 5 |

In every bad case C1's certificate stops being `p`-integral, so the reduced check never reached a refusal on its own
there. The forgery control does reach it: `δ₁` raised by one is refused at `p = 11` on three curves, while the honest
certificate passes.

**1. Rule 9c.**
- **Witnesses:** C1's acceptance certificate, computed by `absIrrDecide` and checked.
- **Problem data:** `C`.
- **Computed by the run:** the reductions, `badBound` and the search. Nothing is chosen.

**2. Degenerate settings** (machine-checked in `Tests.lean`):

| case | result |
|---|---|
| `p = 2` | refused by the search (HC3); also not 2-integral on every test curve |
| genus 0 (cusp, node) | good reduction at 3 |
| a curve with good reduction only from 5 on | `y² = x³ + 1`: the search returns 5 |
| a prime of bad reduction where `F`'s coefficients are integral | `y² = x³ − 49x` at 7: refused |

**3. Honest inputs.** Good primes are accepted on all six curves.

**4. Forgeries.** A perturbed `δ` is refused. Open for the build: a forgery that is `p`-integral but whose reduced
`checkMax` fails (the prototype's bad primes all fail integrality first). It becomes a permanent test.

**5. Path coverage.** Every test runs `absIrrDecide`, the reductions, `checkAccept` over `ZMod p` and the search. There
are no stand-ins.

**7. Failure-site table** (for "`primeSearchC` returns a prime of good reduction of the normalization"):

| failure site | excluded by |
|---|---|
| the reduction is not the normalization's (reduced basis not maximal, or `Ō` not a domain) | `goodRedC_sound` |
| the search finds no prime | `goodRedC_of_not_dvd`, `primeSearchC_spec` |
| the search returns `p = 2` or a composite | `primeSearchC_spec` |

`check_failure_sites.py … --section "17.6 Prototype and pre-sign-off checklist" --draft
~/scratch/adr65/c5/draft/Draft.lean`: "failure-site check passed (3 rows)", exit 0.

**8. Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr65/c5/mutants.json --root <worktree> --timeout 300`;
exit 0; log `draft-v1-frozen/mut3.log`):

| mutant | result |
|---|---|
| M1 `redRat` ignores the denominator test | caught (1 `#guard`) |
| M2 `goodRedC` accepts a non-integral reduction | caught (7) |
| M3 `goodRedC` drops the certificate at infinity (`checkMax` only) | caught (1) |
| M4 the search allows `p = 2` | caught (1: `y³ = x` is good at 2, and the search must still return 5) |
| M5 the search skips the reduction test | caught (2) |
| M6 `searchFrom` never advances | caught by the 300 s timeout; its value-level guard fails on its own (1) |
| M7 `redP` drops the constant term | caught by timeout; its value-level guard fails on its own (1) |
| M8 `redMC` passes `e + 1` | caught by timeout; its value-level guard fails on its own (1) |

Summary: 8 caught, 0 survivors.
- **v1's first run** had two survivors, M1 and M4:
  - M4: every test curve was bad at 2, until `y³ = x`, which is good at 2, was added;
  - M1: the garbage reduction then failed `checkAccept` anyway, until a direct `redRat` guard was added.
- **M6–M8 are caught only by timeout in the harness**, because the end-to-end guards hang under them and the harness
  counts nothing from a killed compile. Each has a value-level guard, placed first in `Tests.lean`. Compiled against
  those guards alone, each mutant fails exactly one (`~/scratch/adr65/c5/draft/val_M{6,7,8}.lean`).

**Memory and time** (draft and tests): 27 s, 4.0 GB peak RSS. A first version of `primeSearchC` scanned
`List.range (badBound + 3)` and used 20 GB, because `badBound` is huge; the fuel loop fixes this.

### 17.7 Size (C5a)

| piece | lines |
|---|---|
| D1–D4 | 200–300 |
| S1: characteristic-free `irreducible_of_checkAccept` and its sections (the separability patch), over `𝔽̄_p` through `checkMax_map` | 800–1,500 |
| S2: G1's reduction case against the code | 600–1,200 |
| S3: the bound's prime factor and the search | 200–400 |
| tests, statement pin | 200–300 |
| **total** | **2,000–3,700** |

### 17.8 Decisions (for the lead's sign-off)

- **D-C5-0.** Split C5 into C5a (this design), C5b (Theorem CK′'s proof, with HC5–HC10 as checks) and C5c (the reduced
  curve's places and divisors, Riemann, completeness and the torsion theorem). Each gets its own design.
- **D-C5-1.** HC4 is one check: C1's acceptance certificate reduced at `p` and run through the real `checkAccept` over
  `𝔽_p`. No separate reduced certificates, irreducibility certificate or smoothness certificate (unlike M4's
  `smoothCertP`).
- **D-C5-2.** S1 by a new characteristic-free companion of `irreducible_of_checkAccept`, with separability from
  `w ≠ 0` (§10.9a.2). The pinned C1 statements (`accept_sound [CharZero K]`) stay unchanged and become corollaries. No
  trust-base change in C5a beyond its own pin.
- **D-C5-3.** The estimate: 16,000–31,600 over C5a–c against §7's 12,000–25,000. The lead decides one of:
  - keep C5c in C5, with the revised estimate as the stop-rule reference;
  - move C5c's torsion theorem and reduced divisor theory to C6.

  Recommended: keep C5c in C5. The torsion theorem is what C6's R-B path consumes, and C6 is already large.
- **D-C5-4.** `ℚ` only, as C2 and C4. CK′ over the `Kᵢ` is added to §15.9's list as C6-7 (its size to be redone with
  C6-1).
- **Obligations:** O3 and O4 are in C5a (S2, S1). O1 and O5 are in C5b.

### 17.9 Sign-off (2026-12-14)

**Decided by the lead (2026-12-14):**
- **D-C5-0** (split into C5a, C5b, C5c) approved.
- **D-C5-1** (HC4 as one reduced `checkAccept` over `ZMod p`) approved.
- **D-C5-2** (a characteristic-free companion; `accept_sound` unchanged) approved.
- **D-C5-3:** C5c stays in C5, with the revised estimate (16,000–31,600) as the reference. Each sub-stage gets its own
  stop rule at its design. C5a's is 30 % over §17.7's upper estimate: 4,810 lines.
- **D-C5-4** (`ℚ` only; CK′ over the `Kᵢ` as C6-7) approved. C6-7 is added to §15.9's running total.

For C5a's build, the lead asked for two things:
1. the harness must catch M6–M8 by a guard, not only by timeout (for example with smaller inputs);
2. the forgery that is `p`-integral but fails the reduced `checkMax` stays an open item. If none can exist, the build
   says why.

Then §17 merges docs-only, with the C4b status line, and C5a is built.


### 17.10 C5a build: D3 v2 (signed off 2026-12-14)

**The finding.** `checkAccept` builds the curve at infinity from `C.infExp` (`GC/Defs.lean:328`), which reads the degrees
of `F`'s coefficients `low_i`. If `q` divides the leading coefficient of some `low_i`, reduction can lower that degree.
Then:
- the reduced `infExp` can change;
- the reduced curve at infinity is then not the reduction of `C.atInf`;
- `deltaRelJ`'s exponents `E·r` change with it.

G1's list (§10.7 (c): `den_j`, `det(num)`, `lc(c.p)`, `w`) reads only the certificates, so nothing guaranteed that such
a `q` divides `badBound`. S2 as stated could have failed there.

`deltaRelJ`'s own `N` (the largest degree of the basis data) is safe. Both sides of its identity scale by the same
power of `t` when `N` drops.

**D3 v2** (signed off by the lead, 2026-12-14): `badBound` also multiplies the numerators of the leading coefficients of
the nonzero `low_i`. The filter matters: an unfiltered zero `low_i` would make `badBound = 0`. S2's and S3's texts are
unchanged. The approval adds two points:
- **Denominators of `F`.** `badBound`'s `dens` already covers them: its list starts with `coeffsL C.low`, every
  coefficient of every `low_i`. So the curve itself is `q`-integral whenever `q ∤ badBound`.
- **The forgery**, a curve whose leading coefficient vanishes mod `q` while `q` does not divide the old bound. None was
  found among 144 curves (`y² or y³ = c·x^d + e` and `y³ + c·x^d·y + e`, `c ∈ {3, 5, 7, 9, 15, 21}`,
  `d ∈ {3, 4, 5, 7}`, `e ∈ {1, 2}`, at `q = 3, 5, 7`; `~/scratch/adr65/c5/draft/ProbeF.lean`). In every case such a `q`
  also divided the old bound, because C1's certificates carry those leading coefficients through their discriminant
  data. That is not proved in general, which is why D3 v2 is the fix rather than an argument.

### 17.11 C5a build (2026-12-14): S1–S3 proved; for the pin's sign-off

Branch `adr65-c5a` (worktree `~/scratch/wt-adr65c5a`). No `sorry`. The three headlines depend only on `propext`,
`Classical.choice` and `Quot.sound` (`#print axioms`, run on each).

| Statement | Lean | File | Commit |
|---|---|---|---|
| D-C5-2 (the characteristic-free companion) | `accept_sound_any`; `[CharZero K]` dropped from `GC/K/Infinity.lean`'s file variable and from `R2Accept`'s Phi/Delta/Final sections (`accept_sound`, pinned, unchanged: now a corollary) | `GC/R2Accept.lean`, `GC/K/Infinity.lean` | `0f1faff7`, `2d4e006f` |
| D1–D4 (D3 v2) | verbatim from the frozen draft, namespace `Risch.GC.C5` | `C5/Defs.lean` | `54c55b6e`, `79757737` |
| **S1** | `goodRedC_sound` | `C5/Sound.lean` | `bcd3e2ad` |
| **S2** | `goodRedC_of_not_dvd` (core `goodRedC_of_not_dvd'`, `checkAccept_red`, `checkMaxAt_red`) | `C5/Red*.lean` | `c08e8ebb` … `82809583` |
| **S3** | `primeSearchC_spec` (`badBound_ne_zero`, `searchFrom_spec`) | `C5/RedSearch.lean` | `82809583` |

**How S2 is proved.** Reduction is a ring map on `q`-integral data (`rc` on the subring `PI q`), so every identity of
C1's acceptance check transfers. The `==`, `leqN` and `meq` tests transfer true ⇒ true with no hypothesis. The
remainder tests `x % p == 0` (the chain, (c4′)) transfer when `lc(p)` is a `q`-unit. The divisibility lifts to
`ℤ_(q)[x]` through the monic `p·lc⁻¹`. What remains are the nonvanishing tests and the degrees:
- `den_j ≠ 0`, `det(num) ≠ 0` and `w ≠ 0`, with `deg w = 0`;
- `C.infExp`, which fixes the curve at infinity (D3 v2);
- `deltaRelJ`'s `N`, which may drop under reduction. Both sides then differ by the same power of `t`, which cancels:
  `recip_shift`, `deltaRelJ_rc`.

`q ∤ badBound` gives these:
- integrality comes from the denominators (`IL_of_coeffsL`, `IMC_of_coeffs`);
- nonvanishing comes from the numerators of the leading coefficients (`lc_cast_ne`).

`nonvanish` lists `det` of the transposed matrix; `mdet_T` identifies the two. S3 proves `badBound ≠ 0` from the
certificate. `mci.w ≠ 0` follows from `al'·w + be'·x = 1`, since C1's certificate at infinity has `p = x`. The odd prime
`minFac(badBound + 1)` does not divide `badBound`, and lies below the search's fuel.

**Size.** 1,579 lines under `Risch/GC/C5/` (11 files), plus 12 changed in `R2Accept`/`Infinity`. Tests are 105 lines.
That is under §17.7's estimate (2,000–3,700) and well under the stop rule (4,810).

**The harness catches M6–M8 by a guard (the lead's item 1).** The specs are re-targeted to the library (rule 10:
`draft` = `Risch/GC/C5/Defs.lean`). M6–M8 make every prime bad, so `primeSearchC` runs to `badBound + 3`. Every `n = 3`
curve's `badBound` carries `3¹⁶` (`y³ = x`: `7.7·10⁸`), so a search guard on such a curve times out under them. The
search guards are therefore split by bound:
- `Test/Adr65C5a.lean` searches only curves with `badBound ≤ 12,288` (Cell `2¹²·3`, the cusp `2¹³`, the node `2¹²`).
  Under M6–M8 its searches finish and fail by value.
- `Test/Adr65C5aSearch.lean` keeps the one guard that needs a curve good at `2` (`y³ = x`, M4).

A new mutant, M9, drops D3 v2's factor. Its guard: with Cell's certificates, `badBound` is `0 mod 7` for
`y² = −7x³ − 1` and `3 mod 7` for Cell.

Commands, run from `~/scratch/wt-adr65c5a`: `scripts/heavy_run.sh python3 scripts/mutate_common.py
~/scratch/adr65/c5a/mut/specA.json --root ~/scratch/wt-adr65c5a --strict-listings --timeout 300`, then the same with
`specB.json`.

```
== specA (tests: Test/Adr65C5a.lean)
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (18.3 s, peak 4716 MB)
M1 redQ ignores the denominator test: 1 #guard failures, 0 other errors -> caught
M2 goodRedC accepts a non-integral reduction: 6 #guard failures, 0 other errors -> caught
M3 goodRedC drops the certificate at infinity: 1 #guard failures, 0 other errors -> caught
M5 primeSearch skips the reduction test: 1 #guard failures, 0 other errors -> caught
M6 searchFrom never advances: 4 #guard failures, 0 other errors -> caught
M7 redP drops the constant term: 9 #guard failures, 0 other errors -> caught
M8 redMC passes the ℚ exponent e + 1: 9 #guard failures, 0 other errors -> caught
M9 badBound drops the lc(low) factor (D3 v2): 1 #guard failures, 0 other errors -> caught
summary: 8 caught, 0 equivalent, ..., 0 caught by a timeout [], ...
exit=0
== specB (tests: Test/Adr65C5aSearch.lean)
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.7 s, peak 4718 MB)
M4 primeSearch allows p = 2: 1 #guard failures, 0 other errors -> caught
summary: 1 caught, 0 equivalent, ..., 0 caught by a timeout [], ...
exit=0
```

All nine mutants are caught by a guard, none by a timeout. M4 is the only mutant run against spec B: there M6–M8 would
time out again, which is why the guards are split.

**The open item: a `p`-integral reduction that fails the reduced check (the lead's item 2).** None was found. A scan of
147 curves (`y² = c·x^d + e` shapes, `c ∈ {1, 2, 3, 5, 7, 11, 13}`, `e ∈ {−1, 1, 2, 3, 5, 7, 13}`, `d ∈ {1, 2, 3}`) at
`q = 3, 5, 7, 11, 13` gave 735 pairs. Of these, 546 are `q`-integral, and every one of the 546 passes the reduced
`checkAccept` (`~/scratch/adr65/c5a/t/F2.lean`). Every bad prime in the tests fails at integrality.

I cannot show that none can exist. S2's proof shows exactly what such a forgery needs: integrality plus one of the
following vanishing mod `q`:
- a `den_j`, `det(num)` or `w`;
- `lc(p)` (which breaks a remainder test);
- `lc(low_i)` (which changes `infExp`).

Only some of these are tied to integrality by an identity the certificate carries. For example, `al'·w + be'·p = 1`
and `s·p + t·p′ = 1` keep `p` squarefree mod `q` and coprime to `w`, but nothing ties `den_j` to it.

It does not matter for C5a. By S2, any such `q` divides `badBound`. The search never needs it, and S1 uses only
`goodRedC = true`. The item stays open as a question about C1's certificates, not as a gap.

**The pin (trust base, for sign-off).** `Test/Adr65Statements.lean` gains section C5a: S1–S3 verbatim from the frozen
draft, each with `type_of%` `rfl` and `#same_binders`. `scripts/test_adr65_statements.py` gains nine negative controls:
- the irreducibility conjunct dropped, and irreducibility over `𝔽_q` only;
- `q` implicit, in S1 and in S2;
- S2 without `checkAccept`, and with `q ∣ badBound`;
- S3 without `q ≠ 2`, without good reduction, and without `checkAccept`.

Run: `Adr65Statements negative control passed (2 positive, 73 negative controls)`.

**Checks run on the branch.**
- `lake build Risch`: 6,227 jobs, success.
- `Test/Adr65C5a.lean`: 17.6 s, peak about 4 GB.
- `Test/Adr65C5aSearch.lean`: 2.5 s.
- `check_lemma_map.py --text-only`: passed. RISCH-0065-23 to -25 were added.

## 18. C5b: Theorem CK′ in Lean (design v1, 2026-12-15, for sign-off)

C5b proves C0's Theorem CK′ (§10.2) over `ℚ` (D-C5-4), at the level of ADR 0062's T1 `pkPrime`. Every hypothesis is either
checked on exact data or stated through the degree-one prime `R`. The certificate format and the checker that produce
these hypotheses from a run belong to C6 (§7), as P2 did for M4.

Draft: `~/scratch/adr65/c5b/draft/Draft.lean` (compiles; `sorry` only in the three internal step statements; T1 is
proved from them). Tests: `Tests.lean` and `Degenerate.lean` beside it, each appended to the draft.

### 18.1 What C5b reuses, and what is new

| piece | source | verdict |
|---|---|---|
| tiny Abel, LL, T6 (step 7) | `Risch.G5.disc_kernel5` | as is |
| `DegOnePrime`, `pIntK`, `leftInvPK`, `CheckI`, `normCoord`, `xOC` | `G5/K/Defs.lean`, `AlgC/M4/TopDefs.lean` | as is (over `ℚ`) |
| HC1 (absolute irreducibility, maximal basis, normal at infinity, `δ`) | `accept_sound`, `span_eq_integralClosure`, `coord_bound` (C4b) | as is; Lemma C2's converse is new |
| HC2 + HC4 (integrality, good reduction) | C5a: `goodRedC`, `goodRedC_sound` | as is |
| the trace matrix and discriminant from the table | C5a's `trM` | as is |
| step 1 (`ψ ∈ O`, `cdeg ψ ≤ Nd`) | M4's `pk_step1` shape; Lemmas C1, C2 | adapt |
| steps 2–4 (tubes, reduction, CRT) | M4's `Step234*`; `TubeAlg`, `Recentre`, `Weierstrass` | **new core** (Lemmas C5, C6, C6′, O5) |
| steps 5–6 (A's disc, residues by the dual basis) | M4's `Step56*`; Laurent/sheet toolkit | adapt (Lemmas C3, C4, C9) |

### 18.2 Definitions (exact texts in the draft)

- **C5b-D1 `discB n mc`**: `D = det(Tr(wᵢw_j))` from C1's table (HC6).
- **C5b-D2 `checkPtA n mc xA a`**: A's check, `a₀ = 1` and `aᵢa_j = Σ_k c_{ijk}(x_A)a_k` (HC5).
- **C5b-D3 `IsPlaceA C B v xA a`**: `x − x_A ∈ v` and every `wᵢ − aᵢ ∈ v`.
- **C5b-D4 `checkTube R n mc xA a ε̄`** (HC10): `ε̄ ≠ 0`, `ε̄² = ε̄`, `w̄ᵢε̄ = āᵢε̄` in `Ō/(x − x̄_A)` (`fibMul`, `fibE`).
- **C5b-D5 `checkSep R n mc xA a ε̄ θ η̄`** (Lemma C8's separator): `θ ∈ O_(p)` and `(θ̄ − θ̄(Ā))·η̄ = 1 − ε̄` in the
  reduced fibre. `thetaA` is `θ(A)`.
- **C5b-D6 `holoIdxC n δ`**: the pairs `(i, a)`, `1 ≤ i < n`, `a ≤ δᵢ − 2`.
- **C5b-D7 `taylorC n mc xA a δ d`** (HC9; spec level, noncomputable, as M4-D21): Taylor coefficients of
  `(x_A + s)ᵃ·ι_A(wᵢ*)`, with `ι_A` the branch `branchC` (the unique `W` with `W₀ = 1`, `Wᵢ(0) = aᵢ`, and the
  table's relations over `ℚ⟦s⟧`) and `wᵢ*` from `adj(T)/D`. The computable version and its equality are C6's, as
  `taylorPK` was P2's.

### 18.3 The statement

**C5b-T1 `ckPrime`** (draft text): under
- HC1 `checkAccept C B mc Bi mci δ` with `2 ≤ C.n` and `C.low.length = C.n`;
- `R` realized by `σ`, HC3 `R.p ≠ 2`, HC2 + HC4 `goodRedC R.p …`;
- HC5 `checkPtA`, `x_A` and the `aᵢ` `p`-integral, and `vA` the place `A` (`IsPlaceA`);
- HC6 `D(x_A) ≠ 0`;
- HC7 `CheckI` on `normCoord E x` and `normCoord E θ`, with `checkSep` for `θ`;
- HC8 `E ≠ d·A`; HC9 `leftInvPK R L (taylorC …) d`; HC10 `checkTube`;

no `N·(E − d·A)`, `N ≥ 1`, is principal.

**Internal statements** (exact texts in the draft, as M4-I7–I9; checked by composing into T1, as the lead ruled for
M4's on 2026-12-09):
- **C5b-I1 `ck_step1`** (step 1; Lemmas C1, C2, C2′): from `N·X_E = (φ)`, `ψ = (x − x_A)^{Nd}·c₀φ = Σᵢ bᵢ(x)wᵢ`
  (`InB`, C4b's `coord_bound` form) with `deg bᵢ + δᵢ ≤ Nd` (1C), every coefficient `p`-integral, one a `p`-unit.
- **C5b-I2 `ck_step234`** (steps 2–4; Lemmas C5, C6, C6′, C8): `b̄₀ = c̄·(T − x̄_A)^{Nd}`, `c̄ ≠ 0`, and `b̄ᵢ = 0` for
  `i ≥ 1` (4C). Same conclusion as M4's `pk_step234`, coordinates `wᵢ` for `yᵏ`.
- **C5b-I3 `ck_step56`** (steps 5–6; Lemmas C3, C4, C9): the `g = |holoIdxC n δ|` discs for tiny Abel, the vanishing
  residues, the rank condition, and `W = sᵈ ⇒ E = d·A`. Same conclusion as M4's `pk_step56`, `holoIdxC` for
  `holoIdxP`.

**T1's proof is in the draft and compiles:** it composes I1–I3 with `Risch.G5.disc_kernel5` (unchanged), exactly as
M4's `pkPrime_of_steps`. So the three internal statements are exactly what T1 needs; the build proves them.

### 18.4 Proposed split (D-C5b-0), each with its own stop rule

| part | content | estimate | stop rule (×1.3) |
|---|---|---|---|
| **C5b-1** | D1–D7; Lemmas C1, C2 (with the converse), C2′ item 1, C3, C4, C8; steps 1, 4 and 6 (degree and residues over `ℚ`) | 2,500–4,500 | 5,850 |
| **C5b-2** | Lemmas C5, C6, C6′ (idempotent tubes, module norms, O5's completion splitting), steps 2–3 | 3,500–7,000 | 9,100 |
| **C5b-3** | Lemma C9, steps 5 and 7, T1's assembly through `disc_kernel5` | 1,500–3,000 | 3,900 |

Total 7,500–14,500, inside §17.2's 8,000–15,000 for C5b. C5b-2 carries the risk (survey risks 1–2).

**Update (2026-12-15):** with amendment B adopted, C5b-2's and C5b-3's estimates and stop rules are restated in
§18.14: 6,700 and 4,550.

### 18.5 Rule 9c table

| input of T1 | kind |
|---|---|
| `C` | problem data |
| `B`, `mc`, `Bi`, `mci`, `δ` | witnesses (C1's certificate, checked by `checkAccept`) |
| `R`, `σ` | the prime (C5a's search; any prime with the checks) |
| `x_A`, `a`, `vA` | witnesses (A; checked by `checkPtA`, `IsPlaceA`) |
| `ε̄`, `θ`, `θO`, `η̄` | witnesses (checked by `checkTube`, `checkSep`, `hθO`) |
| `E`, `d` | the claim's data (as M4's T1) |
| `L` | witness (left inverse, `leftInvPK`) |
| `taylorC`, `discB`, `normCoord` | computed from the data and witnesses, never supplied |

### 18.6 Pre-sign-off checklist

**Test data.** C1's producer (`absIrrDecide`, interpreted) does not finish on §10.9a's nodal quartic within 20 min
(`~/scratch/adr65/c5b/t/P2.lean`, `rc = 124`; known-debt 44: the `(c4′)` chain). So the tests use curves where it
finishes, with `A`'s characters solved from the fibre algebra (`sympy`; `~/scratch/adr65/c5b/t/fib.py`), not searched:

| curve | C1's basis | over `x_A` | used for |
|---|---|---|---|
| `y² = x³ + 1` | `1, y` | — | D1, D6 values |
| `y² = x²(x³ + 1)` (node) | `1, y/x` | `x_A = 0`: `w² = 1`; `x_A = 2`: `w² = 9`, `A = (1, 3)`; `x = −1` ramified | D2, D4, D5 away from `0`; HC6 control |
| `y³ + y = x⁴` | `1, y, y²` | — | D1, D6 (`g = 3`) |
| `(y² − x²)(y² + 1) + x⁵` | `1, (y + y³)/x, y², −y` | `x_A = 0`: the node's branches `(1, ±1, 0, 0)` and a degree-2 point | D1–D6 |

On the quartic, `D(0) = −16`. Mod 3 and 7 the fibre over `x̄ = 0` is `A`'s rank-one tube, the other branch and a
non-split degree-2 point; mod 5 the degree-2 point splits. `A`'s tube is `ε̄ = (2, 2, 2, 0)` mod 3 (`(3, 3, 3, 0)` mod 5);
the separator `θ = w₁` with `η̄ = (0, 2, 1, 0)` mod 3. Draft + tests: 39 s, 4.7 GB peak RSS.

**1. Rule 9c.** §18.5's table. Every executable check (`checkPtA`, `checkTube`, `checkSep`, `leftInvPK`) reads `mc`, `δ`
and the witnesses only; `discB`, `holoIdxC`, `taylorC`, `thetaA`, `normCoord` are computed.

**2. Degenerate settings** (machine-checked in `Tests.lean` / `Degenerate.lean` unless marked):

| case | result |
|---|---|
| genus 0 (`δᵢ ≤ 1`) | `holoIdxC = []`, and `leftInvPK R L [] d` is false for every `L` and `d ≥ 1` (the `(0,0)` entry is `−1`): T1 vacuous, as it must be |
| `d = 0` | HC9 holds trivially (`leftInvPK R [] [] 0`); excluded by `hd : 1 ≤ d` |
| `n = 2`, genus 1 | `holoIdxC` has one pair on `y² = x³ + 1` and the nodal `y² = x²(x³+1)` |
| `δ₀ ≠ 0`, `δᵢ ≤ 1` (witness outside the call-site shape) | `holoIdxC 2 [3, 2] = [(1, 0)]` (`i = 0` never contributes), `holoIdxC 3 [0, 1, 0] = []` |
| `a = 0` (satisfies every product equation) | refused by `a₀ = 1` |
| truncated `a` (`getD`'s default supplies the right value) | refused by the length test |
| `ε̄ = 0` (idempotent, `wᵢε̄ = aᵢε̄`) | refused by `ε̄ ≠ 0` |
| `ε̄` with two nonzero blocks (A's tube plus the other branch; mod 5, A's tube plus a split point) | refused; and `A`'s tube is the only vector of `𝔽_p⁴` that passes (exhaustive, `p = 3, 5`) |
| `θ = 1` (no separation) | refused; `θ = w₂ + 1` (equal on both branches): no `η̄` in `𝔽₃⁴` passes (exhaustive) |
| a non-`p`-integral `θ` whose residue is a valid separator (`w₁ + (1/3)w₂`; `ratRes 3 (1/3) = 0`) | refused by the integrality test only |
| a non-`p`-integral left inverse with `L·M = I` exactly | refused |
| `D(x_A) = 0` with a passing `checkPtA` (`x = −1` on the nodal `n = 2` curve) | HC6 is not implied by A's check: both hold, so `hD` stays a hypothesis |
| `E = 0` | not principal for degree reasons (`deg = −Nd`); T1 needs no extra hypothesis (stated, not tested) |
| characteristic `p` | out of scope: T1 is over `ℚ` (D-C5-4) |

**3. Honest inputs.** Both rational branches pass `checkPtA`; `A`'s tube passes `checkTube` mod 3 and 5; `θ = w₁`
passes `checkSep`; on the `n = 2` curve at `x_A = 2` all three pass (not only at `0`).

**4. Forgeries.** The rows above marked "refused" are the adversarial ones (zero vector, truncated encodings, zero
idempotent, two-block idempotent, the `1/3` separator, the exact-but-non-integral left inverse). All are permanent
tests.

**5. Path coverage.** T1 has one exit (`¬ principal`); its proof in the draft passes through I1, I2, I3 and
`disc_kernel5`, with no other branch. End-to-end evidence that the hypotheses are jointly satisfiable on a real curve with
`A` on a node: §10.9a (PARI, 258 checks). The Lean end-to-end test (computing `taylorC`'s computable version and
`leftInvPK` on a run) is C6's, as P2's was for M4: `taylorC` is spec-level here.

**6. Stand-ins.** None: every test runs `absIrrDecide` for the certificate.

**7. Failure-site table** (for "no positive multiple of `X_E` is principal"):

| failure site | excluded by |
|---|---|
| `ψ` has a pole off `A` or at infinity beyond `Nd` (not in `O`, or (1C) fails) | `ck_step1` |
| `ψ` vanishes mod `p` after scaling | `ck_step1` |
| `ψ̄` is not `c̄·(x − x̄_A)^{Nd}` (a tube miscounted, a coordinate `b̄ᵢ ≠ 0` for `i ≥ 1`) | `ck_step234` |
| a residue `res((Δ j).Dᵏ, ω·Bᵏ)` is nonzero (step 6) | `ck_step56` |
| the Taylor rank fails (HC9) | `ck_step56` |
| `W = sᵈ` without `E = d·A` | `ck_step56`, `ckPrime` |

`check_failure_sites.py … --section "18.6 Pre-sign-off checklist" --draft ~/scratch/adr65/c5b/draft/Draft.lean`:
"failure-site check passed (6 rows)", exit 0.

**8. Mutation table** (`python3 scripts/mutate_common.py ~/scratch/adr65/c5b/mutants.json --root <worktree> --memory-max
16384`; exit 0; draft sha256 `90e89ad6…`; frozen copy, spec and log in `~/scratch/adr65/c5b/draft-v1-frozen/`):

| mutant | result |
|---|---|
| M1 `discB` takes an `(n−1)`-minor | caught (5 `#guard`) |
| M2 `checkPtA` drops `a₀ = 1` | caught (1: the zero vector) |
| M3 `checkPtA` drops the length | caught (1: the truncated `a`) |
| M4 `checkPtA` evaluates the table at `0` | caught (3) |
| M5 `checkTube` drops `ε̄ ≠ 0` | caught (3) |
| M6 `checkTube` drops `ε̄² = ε̄` | caught (3) |
| M7 `checkTube` drops `w̄ᵢε̄ = āᵢε̄` | caught (3) |
| M8 `checkTube` checks `w₀` only | caught (3) |
| M9 `fibMul` evaluates the table at `0` | caught (1: `x_A = 2`) |
| M10 `checkSep` drops `θ`'s `p`-integrality | caught (1: the `1/3` forgery) |
| M11 `checkSep` drops `θ(A)` | caught (1) |
| M12 `checkSep` drops `ε̄` on the right | caught (2) |
| M13 `thetaA` evaluates `θ` at `0` | caught (1: `x_A = 2`) |
| M14 `holoIdxC` runs to `δᵢ − 1` | caught (6) |
| M15 `holoIdxC` includes `i = 0` | caught (1: `δ₀ = 3`) |
| M16 `checkSep` drops `θ`'s length | caught (1) |

Summary: 16 caught, 0 survivors, none by timeout. Base: 40.7 s, 5.4 GB peak. Not mutated: D3 `IsPlaceA` and D7
`taylorC`/`branchC` (propositional or noncomputable; no `#guard` can read them; C6's computable `taylorC` gets its own
tests). M9 and M13 are caught only by the `x_A = 2` tests, added for that reason; M10 only by the `1/3` forgery.

### 18.7 Decisions (for the lead's sign-off)

- **D-C5b-0.** The split C5b-1 / C5b-2 / C5b-3 of §18.4, by internal statement: C5b-1 = I1 (with Lemmas C3, C4 over `ℚ`,
  used by I3), C5b-2 = I2, C5b-3 = I3 (branch, Lemma C9, residues) and the assembly (already in the draft). Each sub-stage
  gets its stop rule from §18.4 (5,850 / 9,100 / 3,900).
- **D-C5b-1.** The definitions D1–D7 and T1's statement as in the draft. I1–I3 are internal (as M4-I7–I9): no sign-off
  needed if their texts change, since T1's proof checks them.
- **D-C5b-2.** `taylorC` stays spec-level (noncomputable, through `branchC`'s choice); its computable form and the
  equality are C6's, as M4-D21 / P2.
- **D-C5b-3.** The nodal quartic of §10.9a stays PARI evidence. The Lean tests use curves where the producer finishes;
  a test on the quartic waits for known-debt 44.
- **Obligations (§10.11).** O1: HC9 tests the integrality of the Taylor matrix itself (`leftInvPK` checks
  `M.all (·.all (pIntK R))`), so the check is total and does not cite Lemma C9; C9 is still used in step 7 (`ck_step56`),
  for `ω_{i,a}` integral on A's disc. O5 (the completion splitting, Lemma C6′ item 3) is in C5b-2 (`ck_step234`).
  Lemma C2's converse (§18.1) is in C5b-1.

### 18.8 Sign-off (2026-12-15)

The lead signed off C5b's design v1:
- **D-C5b-0** approved: the split C5b-1 / C5b-2 / C5b-3, with stop rules 5,850 / 9,100 / 3,900.
- **D-C5b-1** approved: D1–D7 and T1's text as in the draft (sha256 in §18.6 item 8); the step statements I1–I3 are
  internal.
- **D-C5b-2** approved: `taylorC` spec-level in C5b. Its computable form and the equality are added to §15.9's C6 list as
  **C6-8**, with the running total updated.
- **D-C5b-3** approved: the nodal quartic of §10.9a stays PARI evidence for now.
- Also asked: known-debt 44 records that it blocks practical class C use on ordinary nodal quartics and should be fixed
  before class C is announced; the fix is to be estimated when convenient (no build now).

Next: C5b-1 (I1, with Lemmas C1, C2 and its converse, C2′ item 1, and Lemmas C3, C4 over `ℚ`; stop rule 5,850).

### 18.9 C5b-1 build (2026-12-15)

Branch `adr65-c5b1` (`~/scratch/wt-adr65c5b1`). Everything is proved, with no `sorry`; the axioms are `propext`,
`Classical.choice` and `Quot.sound` (`#print axioms` on each theorem below).

| piece | Lean | file | lemma map |
|---|---|---|---|
| D1–D7 and `InB`, the signed-off texts verbatim (namespace `Risch.GC.C5b`) | `discB`, `checkPtA`, `IsPlaceA`, `checkTube`, `checkSep`, `holoIdxC`, `taylorC`, … | `Risch/GC/C5b/Defs.lean` | — |
| step 1 (Lemma C1 through `span_eq_integralClosure`; Lemma C2 through C4b's `bound_of_val`; M4's scaling) | `step1_main` | `Step1.lean` | RISCH-0065-26 |
| C5b-I1 with T1's hypotheses, the signed-off text | `ck_step1` | `Steps.lean` | RISCH-0065-26 |
| Lemma C2's converse | `val_le_of_bound` | `InfConv.lean` | RISCH-0065-29 |
| Lemma C3 (trace-form dual basis of C1's basis) | `dualB`, `trace_mul_dualB` | `Dual.lean` | RISCH-0065-27 |
| Lemma C4 (distinct branches send `y` to distinct roots, so M4's `lemma4_trace` applies) | `trace_eq_sum_branches` | `Dual.lean` | RISCH-0065-28 |
| the draft's tests and degenerate checks, unchanged except the namespace | — | `Test/Adr65C5b.lean` (38 s, 4.3 GB) | — |

**Size:** 517 library lines (`Risch/GC/C5b/`), plus 141 test lines, against the estimate of 2,500–4,500 and the stop
rule of 5,850. The estimate assumed new infinity and trace work. Instead, C4b's `bound_of_val`, M4's `psi_mem_OC`,
scaling and `lemma4_trace`, and Mathlib's `traceForm` dual basis carried it.

**Scope notes.**
- Lemma C2′ item 1 (exactly one `δᵢ ≤ 0`) is not needed for soundness. Step 4 uses `δᵢ ≥ 1` for `i ≥ 1`, which
  `checkAccept` checks directly. It stays a completeness remark.
- Lemma C4 is the trace identity given the `n` branches. Their existence (Hensel over `ℚ⟦s⟧` for the étale fibre,
  HC6) belongs with `branchC` in C5b-3.
- Lemma C3 is stated with Mathlib's dual basis. Its identification with `adj(T)/D` (D7's form) is C5b-3's, where
  `taylorC` is used.

**No statement pin.** C5b-1 adds no signed-off statement: D1–D7 are definitions, and I1 is internal (D-C5b-1). T1's pin
comes with C5b-3.

**Checks run:** `lake build Risch` (6,235 jobs), `check_lemma_map.py --text-only`, `check_imports.py`, `preflight.sh`,
all passed.

### 18.10 Amendment B: a shorter proof of §10.4's steps 2–4 (adopted with changes by the lead, 2026-12-15; §18.14)

**Status.** Proposed by the C5b-2 build session, 2026-12-15. The lead asked for three checks: (1) this full text,
(2) HC4's usage with a counterexample search (§18.11), and (3) an independent top-level review. The review
(`notes/reviews/2026-12-adr65-amendB-review.md`) recommended adopting B with changes M1 and M2. The lead accepted, and
the changes are applied: B.4a (M1) and §18.14 (M2, L1–L3). T1's signed-off text, HC4 included, is unchanged.

**Why.** §10.4's steps 2–3 count the zeros of each tube's norm. That uses Lemma C6 (HC4: each reduced tube is a DVR),
C6′ (zeros of a tube norm are places, through O5's completion splitting) and C7. A read-only survey (2026-12-15) found
none of the three available. M4's point machinery (`OverPlC`, `ncard_overPlC`, `parXY`, `b1_main`, `lemma6'`) needs
`SmoothCp`, which fails at a node, and Mathlib has neither adic idempotent lifting nor a completion splitting. The
argument below needs none of them.

#### B.0 Setting

- `R := ℤ_p⟦t⟧`, `L := ℚ_p⟦t⟧`, `R̄ := 𝔽_p⟦t⟧`, with `x ↦ x_A + t` and `ℚ → ℚ_p` through `σ`.
- `𝒜_L := Lⁿ` with `(u ⋆ v)_k = Σ_{i,j} u_i v_j c_{ijk}(x_A + t)`. This is `O ⊗_{ℚ[x]} L` in C1's basis, a commutative
  `L`-algebra, because the table's identities hold in `ℚ[x]`.
- For `g = Σ gᵢ(x)wᵢ ∈ O`, write `ĝ := (gᵢ(x_A + t))ᵢ`. Then `g ↦ ĝ` is a ring homomorphism `O → 𝒜_L`.
- **HC2** (the table is `p`-integral; it holds when `goodRedC` reduces C1's certificate at `p`) makes `𝒜_R := Rⁿ` a
  subring. Its reduction is `𝒜̄ := R̄ⁿ` with table `c̄(x̄_A + t)`.
- `𝒜_R/(p, t) = F̄ := 𝔽_pⁿ` with table `c̄(x̄_A)`. This is the reduced fibre in which `checkTube` and `checkSep` are stated
  (`fibMul`).
- `𝒜_L/(t) = F := ℚ_pⁿ` with table `c(x_A)`, which is `O/(x − x_A) ⊗ ℚ_p`.
- `ψ = (x − x_A)^{Nd}·c₀φ`, `b`, (1C) and the `p`-integrality of the `bᵢ` are as in step 1 (I1, proved in C5b-1), so
  `ψ̂ ∈ 𝒜_R`.
- The goal (3C): `t^{Nd}` divides every coordinate of `ψ̂ mod p`, i.e. `t^{Nd} ∣ b̄ᵢ(x̄_A + t)` for all `i`.

#### B.1 A's tube from the separator (replaces Lemma C5's idempotent lifting)

`θ ∈ O_(p)` (`checkSep`'s `pIntK`), so `θ̂ ∈ 𝒜_R`. Let `χ_θ ∈ R[T]` be the characteristic polynomial of multiplication by
`θ̂` on `Rⁿ`, monic of degree `n`. Write `λ̄₀ := θ̄(Ā) = res(thetaA)`.

- **B1.1** `χ̄_θ = (T − λ̄₀)·Ḡ` in `𝔽_p[T]`, with `Ḡ(λ̄₀) ≠ 0`.
  - `checkTube`: `ε̄` is a nonzero idempotent, and `w̄ᵢε̄ = āᵢε̄`. So `uε̄ = Ā(u)ε̄` for every `u ∈ F̄`, where
    `Ā(u) = Σ uᵢāᵢ`. Hence `ε̄F̄ = 𝔽_p·ε̄` has dimension 1, and `θ̄` acts on it as `λ̄₀`.
  - `checkSep`: `(θ̄ − λ̄₀)·η̄ = 1 − ε̄`. So `θ̄ − λ̄₀` is invertible on `(1 − ε̄)F̄`, with inverse multiplication by
    `η̄(1 − ε̄)`.
  - `F̄ = ε̄F̄ ⊕ (1 − ε̄)F̄` is `θ̄`-stable, and the characteristic polynomial is the product of the two.
  - **Uses:** HC10 (`checkTube`), the separator (`checkSep`), HC5 reduced (`Ā` is a character of `F̄`, from `checkPtA`
    and `a` `p`-integral).
- **B1.2** M4's `hensel_zpt`: `χ_θ = (T − λ)·G` with `λ ∈ R`, `λ ≡ λ̄₀` and `G ≡ Ḡ` mod `(p, t)`. `T − λ̄₀` and `Ḡ` are
  coprime because `Ḡ(λ̄₀) ≠ 0`.
- **B1.3** `ε₀ := G(λ)⁻¹·G(θ̂)`.
  - `G(λ) ∈ Rˣ`: its reduction is `Ḡ(λ̄₀) ≠ 0`, and `R` is local.
  - Cayley–Hamilton gives `(θ̂ − λ)G(θ̂) = 0`. With `G(T) − G(λ) = (T − λ)H(T)`, that gives `G(θ̂)² = G(λ)G(θ̂)`.
  - So `ε₀² = ε₀` and `θ̂ε₀ = λε₀`.
- **B1.4** `ε₀ ≡ ε̄` mod `(p, t)`, and `ε₀` has rank one.
  - On `ε̄F̄`, `Ḡ(θ̄)` is `Ḡ(λ̄₀)`. On `(1 − ε̄)F̄`, `Ḡ(θ̄) = 0` by Cayley–Hamilton for that summand. So
    `Ḡ(λ̄₀)⁻¹Ḡ(θ̄) = ε̄`.
  - `ε₀𝒜_R` is a direct summand of `Rⁿ` whose reduction `ε̄F̄` is spanned by `ε̄`. By Nakayama (`R` local),
    `ε₀𝒜_R = R·ε₀`.
  - So `ûε₀ = ι₀(u)ε₀` for a unique `ι₀(u) ∈ R` (`ε₀ ≠ 0`, `R` a domain), and `ι₀ : 𝒜_R → R` is a ring homomorphism.
- **B1.5** `ι₀(ŵᵢ)(0) = aᵢ` (Lemma C5's argument).
  - `χ_A : 𝒜_R/(t) → ℤ_p`, `wᵢ ↦ aᵢ`, is a ring homomorphism (HC5, with `a` `p`-integral).
  - `χ_A(ε₀(0))` is an idempotent of `ℤ_p` reducing to `Ā(ε̄) = 1`. (`ε̄ = ε̄² = Ā(ε̄)ε̄` and `ε̄ ≠ 0`.) So it is `1`.
  - Applying `χ_A` to `u(0)ε₀(0) = ι₀(u)(0)ε₀(0)` gives `χ_A(u(0)) = ι₀(u)(0)`.
  - **Uses:** HC5.

#### B.2 The tubes other than A's: characteristic 0 at `t = 0` only

- **B2.1** `F` is reduced.
  - If `z ∈ F` is nilpotent, then so is every `zu`, so `Tr_F(zu) = 0` for all `u`.
  - Hence `Σ_j z_j T_{jk}(x_A) = 0` for every `k`, where `T` is the trace matrix of C5a's `trM`.
  - `det T(x_A) = D(x_A) ≠ 0` (HC6), so `z = 0`.
  - **Uses:** HC6. This is the only place in steps 2–4 that uses it.
- **B2.2** Let `𝔪_A := vA` and `J := ⋂ P`, over the maximal ideals `P ≠ 𝔪_A` of `O` containing `x − x_A`. For
  `g ∈ J`, `ĝ(1 − ε₀) ∈ t·𝒜_L`.
  - It suffices that `ĝ(0)(1 − ε₀(0)) = 0` in `F`. By B2.1 and Jacobson's lemma for finite-dimensional algebras, it
    suffices that this element lies in every maximal ideal `𝔐` of `F`.
  - `𝔐`'s contraction to `O` is a maximal ideal `P` containing `x − x_A`, since `F` is integral over the image of `O`.
  - If `P ≠ 𝔪_A`, then `ĝ(0) ∈ 𝔐`, since `g ∈ P`.
  - If `P = 𝔪_A`, then `F/𝔪_AF = (O/𝔪_A) ⊗ ℚ_p = ℚ_p`. So `𝔐 = ker(χ_A ⊗ ℚ_p)`, and `1 − ε₀(0) ∈ 𝔐` by B1.5.
  - `𝔪_A = ker χ_A` by `IsPlaceA`: `x − x_A` and every `wᵢ − aᵢ` lie in `vA`, and they generate `ker χ_A`. Both
    ideals are maximal.
  - **Uses:** HC5 (`IsPlaceA`, `checkPtA`), B1.5, B2.1.
- **B2.3** `ψ ∈ J^{Nd}`.
  - For `P ≠ 𝔪_A`: `v_P(ψ) = v_P(x − x_A)^{Nd}·v_P(c₀φ)`, with `v_P(x − x_A) ≤ e^{−1}` and
    `v_P(φ) = e^{−N·E(P)} ≤ 1`. (`E ≥ 0`, and `φ`'s only pole is at `A`.) So `ψ ∈ P^{Nd}`.
  - `O` is Dedekind and these `P` are finitely many and distinct, so `⋂ P^{Nd} = (⋂ P)^{Nd}`.
  - **Uses:** `N·(E − d·A) = (φ)` and `E ≥ 0`.
- **B2.4** `(1 − ε₀)ψ̂ ∈ t^{Nd}·𝒜_R`.
  - Write `ψ = Σ_k ∏_{m ≤ Nd} g_{k,m}` with `g_{k,m} ∈ J`. Then
    `(1 − ε₀)ψ̂ = Σ_k ∏_m (ĝ_{k,m}(1 − ε₀)) ∈ t^{Nd}·𝒜_L`, by B2.2 and because `1 − ε₀` is idempotent.
  - It also lies in `𝒜_R`. An element of `Rⁿ` that is divisible by `t^{Nd}` in `Lⁿ` is divisible by it in `Rⁿ`
    (coefficientwise).
  - Reducing: `t^{Nd}` divides `(1 − ε̄₀)·ψ̂ mod p` in `𝒜̄`.

No norms, zero counts or reduced normality are needed here. The only input is that `φ` has no pole over `x_A` except
at `A`, read at `t = 0` through the étale fibre.

#### B.3 A's tube: a lower bound on zeros

Let `ℂ_p` be the completed algebraic closure. Take a finite place `v` with `E(v) > 0`; `E` is affine (`hEaff`). Take a
`ℚ`-algebra homomorphism `χ : O → ℂ_p` with kernel `v`. There are `f_v = [O/v : ℚ]` of them.

- **B3.1** `|χ(x) − x_A| < 1` and `|χ(θ) − θ(A)| < 1`.
  - `χ(x)` is a root of `u_x = normCoord E x`, and `χ(θ)` of `u_θ = normCoord E θ`. M4's `charpolyAt_root`
    (`B2.lean`) is generic in the element.
  - M4's plane-free `checkI_root` turns `ū = (T − ā)^d` into the disc bound.
  - **Uses:** HC7 (check (i) for `x` and for `θ`).
- **B3.2** Define `χ̂ : 𝒜_R → 𝒪_{ℂ_p}`, `(fᵢ) ↦ Σ fᵢ(t₀)·χ(wᵢ)`, with `t₀ := χ(x) − x_A`. It is a ring homomorphism:
  - `fᵢ(t₀)` converges since `|t₀| < 1`;
  - `χ(wᵢ) ∈ 𝒪_{ℂ_p}`, since by HC2 `wᵢ` is integral over `ℤ_(p)[x]` and `χ(x)` is integral;
  - `χ(wᵢ)χ(w_j) = Σ c_{ijk}(x_A + t₀)χ(w_k)`.
  
  It satisfies `χ̂(ĝ) = χ(g)` for `g ∈ O_(p)`.
- **B3.3** `χ̂(ε₀) = 1`.
  - Lift `η̄` to `η'` with constant coordinates. `(θ̂ − θ(A))η' − (1 − ε₀) ∈ (p, t)𝒜_R`, by `checkSep` and B1.4
    (`ε₀ ≡ ε̄`).
  - `χ̂` maps `(p, t)𝒜_R` into `𝔪_{ℂ_p}`, and `χ̂(θ̂) − θ(A) ∈ 𝔪_{ℂ_p}` by B3.1.
  - So `1 − χ̂(ε₀) ∈ 𝔪_{ℂ_p}`. Since `χ̂(ε₀)` is idempotent, it is `1`.
  - Hence `χ(g) = χ̂(ĝε₀) = ι₀(ĝ)(t₀)` for `g ∈ O_(p)`.
  - **Uses:** the separator (`checkSep`), HC7 for `θ`, HC10 (through B1.4).
- **B3.4** Distinct `(v, χ)` give distinct `t₀`.
  - If `t₀ = t₀'`, then `χ = χ'` on `O_(p)` by B3.3, hence on `O = O_(p)·ℚ`.
- **B3.5** `ordAt_{t₀} ι₀(ψ̂) ≥ N·E(v)`.
  - `ψ ∈ v^{N·E(v)}`. For `v = vA` this is `v(ψ) ≤ e^{−Nd}·e^{−N(E(vA) − d)}`, as in M4's `psi_mem_OC`.
  - Write `p^a ψ` as a sum of products of `N·E(v)` elements of `v ∩ O_(p)`. Each such `g` has `ι₀(ĝ)(t₀) = χ(g) = 0`.
  - `orderAt` is additive on products and at least the minimum on sums (M4's `orderAt_mul`), and a constant `p^a`
    does not change it.
- **B3.6** `Σ_{t₀ ∈ 𝔪} ordAt_{t₀} ι₀(ψ̂) ≥ N·Σ_v E(v)f_v = N·d`.
  - The sum is over the distinct points of B3.4.
  - `Σ_v E(v)f_v = d` is M4's `d_eq`, from check (i) for `x`. It is plane-free.
  - **Uses:** HC7 (for `x`).
- **B3.7** `t^{Nd} ∣ ι₀(ψ̂) mod p`.
  - If the reduction is `0`, this is trivial.
  - Otherwise M4's `weierstrass_count'` gives its `t`-order as the sum in B3.6.
  - Since `ψ̂ε₀ = ι₀(ψ̂)ε₀`, `t^{Nd}` divides `ψ̂ε̄₀ mod p` in `𝒜̄`.

#### B.4 (3C), and step 4 unchanged

- `ψ̂ = ψ̂ε₀ + ψ̂(1 − ε₀)`, so by B2.4 and B3.7 `t^{Nd}` divides every coordinate of `ψ̂ mod p`: (3C).
- Step 4 is §10.4's (M4's `eq_zero_of_dvd_comp`, `eq_C_mul_of_dvd_comp`). It uses (1C) and `δᵢ ≥ 1` for `i ≥ 1`
  (HC1).
- Steps 5–7 go through with the three replacements of B.4a (review M1; v1 said "unchanged", which was wrong). Step
  5's branch is `ι₀` (B1.4–B1.5), and Lemma C9's idempotent is `ε₀`.

#### B.4a What steps 5–7 took from Lemma C6′, and where B supplies it (review M1)

§10.4's steps 5–7 used three facts that came, in §10, from Lemma C6′'s identification of zeros with places, and in M4
from the point identity under `SmoothCp`. Under B they come from B's own lemmas.

- **(i) Step 5: `ord_{t₀}ψ′ = N·ord_{t₀}W` at every `t₀` of the open disc.** Here `ψ′ := ι₀(ψ̂)/c` and
  `W(s) := u_x(x_A + s)`. This is the hypothesis of M4's `dvd_of_orderAt_le`, which gives `ψ′ = u·Wᴺ`.
  - By (4C), `ψ′ ≡ s^{Nd}` mod `p`. So by `weierstrass_count'`, `ψ′` has exactly `Nd` zeros in the disc, counted with
    multiplicity.
  - `u_x = ∏_v charpoly(x | O/v)^{E(v)}` has degree `d` (`d_eq`).
  - By B3.4, the values `χ(x)` over all `(v, χ)` with `E(v) > 0` are pairwise distinct. So each `t₀ = χ(x) − x_A` is a
    root of `W` of multiplicity exactly `E(v)`, and `W` has no other roots.
  - By B3.5, `ord_{t₀}ψ′ ≥ N·E(v) = N·ord_{t₀}W` at each of them.
  - Both totals are `Nd`. So equality holds at every root of `W`, and `ψ′` has no other zeros in the disc.
- **(ii) Step 6: the branches over `x_A` other than `A`'s.** Each such branch `ι` at `s = 0` is a character of
  `O/(x − x_A)` other than `χ_A`. Its kernel contracts to a maximal ideal `≠ 𝔪_A` containing `x − x_A`, so it kills
  `J`.
  - By B2.3, `ψ ∈ J^{Nd}`, so `ι(ψ) ∈ s^{Nd}·Ω⟦s⟧`, and likewise `ι(ψ/c − (x − x_A)^{Nd})`.
  - `wᵢ*` is regular there (HC6).
  - Step 6's residue at those branches therefore vanishes with no identification of branches with places. Lemma C4
    (`trace_eq_sum_branches`) is stated over distinct embeddings.
- **(iii) Step 7: `W = sᵈ ⇒ E = d·A`.**
  - If `W = sᵈ`, then every `t₀` is 0, so `χ(x) = x_A` for every `(v, χ)` with `E(v) > 0`.
  - By B3.3, `χ(g) = ι₀(ĝ)(0) = χ_A(g)` (B1.5) for every `g ∈ O_(p)`. So `χ = χ_A`, `v = vA` and `f_v = 1`.
  - `E` is affine (`hEaff`) and `Σ E(v)f_v = d`, so `E = d·A`.

**Cost:** 150–300 lines, in C5b-3 (§18.14).

#### B.5 Where each hypothesis is used in T1's proof under amendment B

| hypothesis | used in |
|---|---|
| HC1 (`checkAccept`) | step 1 (Lemmas C1, C2), step 4 (`δᵢ ≥ 1`), step 6 (Lemma C2) |
| HC2 (`p`-integral table; from `hgood`'s reduction) | B.0 (`𝒜_R` a ring), B3.2 (`χ(wᵢ)` integral), step 5, Lemma C9 |
| HC3 (`p ≠ 2`) | step 7 (`disc_kernel5`) |
| **HC4** (`checkAccept` over `𝔽_p`, i.e. `goodRedC` beyond the reduction) | **nowhere** (§10.4 used it only in Lemma C6) |
| HC5 (`checkPtA`, `IsPlaceA`, `a` `p`-integral) | B1.1, B1.5, B2.2, step 5 |
| HC6 (`D(x_A) ≠ 0`) | B2.1; step 6 (Lemma C4, `wᵢ*` regular over `x_A`) |
| HC7 (check (i) for `x` and `θ`) | B3.1, B3.6 |
| the separator (`checkSep`) | B1.1, B3.3 |
| HC8 (`E ≠ d·A`) | step 7 |
| HC9 (`leftInvPK`) | step 7 |
| HC10 (`checkTube`) | B1.1, B1.4 (hence B3.3, step 5, Lemma C9) |

HC4 being unused is the red flag the lead named. §18.11 treats it.

**What changes if adopted.**
- §10.4's steps 2–3 are replaced by B.1–B.4.
- Lemmas C6 and C6′ and obligation O5 leave T1's proof.
- §10.2's HC4 stays in T1's signed text (lead, 2026-12-15).

**Estimate.** Superseded by §18.14 (review M2: B.1 and B.3 are shared by I2 and I3).

### 18.11 Amendment B, item (2): HC4 is unused; search for a counterexample (2026-12-15)

**Where HC4 is used.** Under amendment B, nowhere in T1's proof (§18.10 B.5). `hgood` is still used for HC2: the
existence of the reduction means C1's table is `p`-integral. Its reduced `checkAccept` (HC4 proper) is never read. In
§10.4's own proof HC4 enters only through Lemma C6, the reduced tubes being DVRs. Amendment B replaces that use with HC6
at `t = 0` (B2.1) for the tubes other than A's, and with the rank-one tube (HC10) for A's.

**Why it can hold.** The theorem is local at A's residue disc, apart from step 4's degree bound, which is over `ℚ`.
For elliptic curves this is the classical fact that points reducing to the same nonsingular point of an integral
Weierstrass model differ by a point of the kernel of reduction. That kernel is torsion-free for `p ≥ 3`, whatever the
reduction elsewhere (formal group, `v(x) ≥ 1 > 1/(p−1)`). HC10 is exactly "Ā is a smooth point of `Spec Ō`".

**Search** (`~/scratch/adr65/c5b/hc4/`, PARI, Cantor's algorithm, `nice 19`, no lock; 30 min timebox; 5 min used).
- Curves: `y² = f(x)`, `f` monic and squarefree in `ℤ[x]`.
  - Degree 3: coefficients in `[−4, 4]`, integral points with `|x| ≤ 40`.
  - Degree 5: coefficients in `[−2, 2]`, integral points with `|x| ≤ 20`.
- C1's basis is `{1, y}` with `δ = (0, g + 1)`.
- At an odd prime `p ≤ 31` dividing `disc f`, `ȳ² = f̄` has a repeated root. So `{1, y}` is not maximal over `𝔽_p[x]`
  and HC4 fails.
- For integral points `P ≠ A` with `P ≡ A mod p` and `y_A` a `p`-unit, every other check passes:
  - HC2;
  - HC5;
  - HC6 (`D(x_A) = 4y_A² ≠ 0`);
  - HC7 with `d = 1` (`u_x = T − x_P`, `u_θ = T − y_P`);
  - HC8;
  - HC9 (the `k = 0` Taylor coefficient `1/(2y_A)` is a `p`-unit);
  - HC10 (the fibre `y² = ȳ_A²` splits);
  - the separator `θ = y`.
- So T1 under amendment B says `P − A` is not torsion. The search tests `P − A` for order ≤ 60.

| run | curves with ≥ 2 points | pairs tested | `P − A` torsion (order ≤ 60) |
|---|---|---|---|
| genus 1, main (HC4 fails, all others pass) | 429 | 176 | **0** |
| genus 2, main | 1,610 | 152 | **0** |
| control: `y_A ≡ 0 mod p` (genus 1 and 2) | — | 844 | **106**: 74 with `y_A = 0` (HC6 fails); 32 with `y_A ≠ 0`, `y_A ≡ 0 mod p` (HC6 holds, only HC10 fails), orders 2, 3, 4 |

- **Example control hit** (32 such): `y² = x³ + 1`, `p = 3`, `P = (−1, 0)`, `A = (2, 3)`. `P − A` has order 3, and HC10
  fails: the fibre over `x̄ = 2` is `y² = 0`.
- **Arithmetic check:** Cantor's arithmetic reproduces known orders before the search (`t0.gp`). On `y² = x³ + 1` they
  are `6, 3, 3`. On `y² = x⁵ + 1` they are `10, 5`. A non-torsion difference on the rank-2 curve `y² = x³ + 17` gives
  `0` (`t0.gp`).

**The general reason (review L3; recorded from the review's §3.1).** For `k = ℚ` and odd `p`, the statement without
HC4 also follows from standard arithmetic geometry. The literature citations are given from memory and are
**unverified** against the sources: Lipman's resolution, Raynaud's theorem on `Pic⁰` of a regular model and the Néron
model, and the remark that Chabauty–Coleman's local arguments need only a smooth residue disc (as in
Katz–Zureick-Brown).
1. HC2 makes `Spec O_(p) → 𝔸¹_{ℤ_(p)}` finite and flat. HC10 says its fibre over `x̄_A` has a length-one factor `𝔽_p` at
   `Ā`, so the map is étale there and `Spec O_(p)` is smooth over `ℤ_(p)` at `Ā`.
2. Take a proper flat model containing `Spec O_(p)`, and resolve it to a regular model without changing the smooth
   locus (Lipman).
3. By HC7, the closures of `A` and of `E` meet the special fibre only at `Ā`. So `𝒪(Ē − d·Ā)` is trivial on every
   component, and its class lies in the kernel of reduction `J¹(ℚ_p)` of the Néron model (Raynaud).
4. `J¹(ℚ_p)` is the formal group's group of points, which is torsion-free for `p ≥ 3`.
5. So `N·(E − d·A) ~ 0` forces `E ~ d·A`. Then HC9 gives `ℓ(d·A) = 1`, so `E = d·A`, against HC8.

Good reduction elsewhere on the special fibre is never used. Amendment B is the explicit, local form of this argument.
The review also ran a `d = 2` search on genus 2 and 3, with a positive control: 0 torsion in 1,044 HC4-failing
divisors, and 84+ hits in the control (review §3.2).

**Reading.** No counterexample was found. The control finds torsion as soon as A's tube condition HC10 is dropped,
including 32 cases where HC6 still holds. That is consistent with amendment B: the local condition at Ā, not global
good reduction, blocks torsion. The search is evidence, not proof. It covers `d = 1`, small curves, and
hyperelliptic models only.

### 18.12 Amendment B, item (3): brief for an independent review (rule 10, top-level; for the lead to start)

> **Read-only review of ADR 0065 amendment B (§18.10–§18.11).** Work in `~/scratch/review-adr65-amendB/` and change no
> repository files. Write your report to `REPORT.md` there, and print it.
>
> Read §10.1–§10.4 (C0's Theorem CK′, signed off), then §18.10 (amendment B, a replacement proof of steps 2–4) and
> §18.11 (hypothesis usage and a counterexample search).
>
> Decide whether B.0–B.4 prove (3C) from T1's hypotheses. Check each step:
> - B1.1–B1.5: the char-poly factorization from `checkTube`/`checkSep`, the lift, rank one, `ι₀(·)(0) = χ_A`.
> - B2.1–B2.4: reducedness from HC6, the Jacobson argument, `ψ ∈ J^{Nd}`, the descent from `ℚ_p⟦t⟧` to `ℤ_p⟦t⟧`.
> - B3.1–B3.7: the disc bounds, the extension `χ̂`, `χ̂(ε₀) = 1`, distinctness, the order bound, the count, Weierstrass.
>
> Specifically:
> - (i) Is any hypothesis used that T1 does not have, or used beyond what it gives? Example: HC2's integrality of the
>   `wᵢ` at points of `E`.
> - (ii) Is HC4's absence a real gap? Try to construct a counterexample with HC4 false and every other hypothesis true,
>   including `d > 1` and non-hyperelliptic curves. If B is right, explain why none exists.
> - (iii) Do steps 5–7 (§10.4) still go through with `ι₀`/`ε₀` from B.1 in place of Lemma C5's?
>
> Grade findings High/Medium/Low, and end with a verdict: adopt B, adopt B with changes, or keep §10.

### 18.13 C5b-2: what both routes share, built while the review runs (2026-12-15)

The lead asked for this on 2026-12-15: build only the parts §10's route and amendment B both need, and wait for the
review before choosing a route. All of it is proved, with no `sorry` and clean axioms. It is 644 library lines.

| piece | Lean | file |
|---|---|---|
| step 4: (3C) and (1C) give I2's conclusion (4C) | `step4_main` (with `delta_facts`) | `Step4.lean` |
| the algebra of a multiplication table: a `CommRing` from the identities, and base change along ring maps | `IsTab`, `Table`, `TabAlg`, `TabAlg.map` | `TabAlg.lean` |
| C1's table over `ℚ[x]`: `w₀ = 1`, identities by linear independence, coordinates unique and multiplicative | `tab1`, `elemR_zero`, `coord_unique`, `InB_mul`, `InB_one` | `CTab.lean` |
| HC2 from `goodRedC`: every table entry is `p`-integral | `table_den` | `RedInt.lean` |
| `Ô` over `ℤ_p⟦t⟧` at `x = x_A + t`, its reduction over `𝔽_p⟦t⟧`, `ψ̂`, and the bridge to step 4 | `evL`, `shiftZp`, `tabZp`, `tabFp`, `psiHat`, `red_shiftZp`, `dvd_resPoly_of_red` | `ZpTab.lean` |

**Tests** (`Test/Adr65C5b.lean`, 39 s in total):
- a Gaussian-integer table: `(1+i)(1−i) = 2`, `i² = −1`, and `(1+i)² ≡ 0` after base change to `𝔽₂`;
- a non-commutative table that `decide` rejects (negative control).

**Left until the route is chosen.**
- What remains of I2 is producing (3C), i.e. divisibility by `t^{Nd}` in every tube.
- Amendment B would do it by B.1–B.3; §10 by Lemmas C5, C6, C6′ and C7.

`lake build Risch` succeeds (6,240 jobs). Lemma map rows RISCH-0065-30 and -31 are added.

### 18.14 Amendment B adopted with changes (lead, 2026-12-15): what was changed, and C5b-2/C5b-3 re-planned

**Review.** An independent top-level review, `notes/reviews/2026-12-adr65-amendB-review.md`. Its REPORT.md is copied
verbatim there, and the provenance check passed. The verdict is "adopt B with changes (M1, M2)". The lead accepted it
and asked for the following changes, all applied:
- **M1:** B.4a (§18.10) supplies the three facts steps 5–7 took from C6′:
  - (i) step 5's order equality, from B3.4–B3.5, the Weierstrass count of `ψ′` and (4C);
  - (ii) step 6's other branches, from B2.3's `J^{Nd}`;
  - (iii) `W = sᵈ ⇒ E = d·A`, from B3.3.
- **M2:** B.1 and B.3 become standalone lemmas, shared by I2 and I3 (below). The estimates and stop rules are
  restated (below).
- **L1** (the lead left it to the build session): **keep the table algebra.** `TabAlg`/`Table` are built and tested,
  with the identities proved in about 320 lines (§18.13). The tensor-product form would need `O_(p)` as a
  `ℤ_(p)[x]`-algebra, which does not exist in the code. The table form is also the one `fibMul`, `checkTube` and
  `checkSep` are stated in.
- **L2:** the plumbing is done as needed:
  - `χ(c)` is a root of `charpolyAt v c` directly from `χ`, without M4's `OverPlC`;
  - the count of embeddings of `O/v` into `ℂ_p` (Mathlib's `AlgHom` count for a separable extension);
  - `orderAt` of a sum is at least the minimum;
  - `orderAt(p^a·f) = orderAt f`.
- **L3:** the Néron-model argument is recorded in §18.11, with its literature citations marked unverified.

**Shared lemmas (M2)**, stated from T1's hypotheses, with no `φ`:

| lemma | content | built in | used by |
|---|---|---|---|
| **B-A** (B1.1–B1.5) | `ε₀ ∈ 𝒜_R` idempotent, `≡ ε̄` mod `(p, t)`; `ι₀ : 𝒜_R → ℤ_p⟦t⟧` a ring homomorphism with `ûε₀ = ι₀(û)ε₀`; `ι₀(ŵᵢ)(0) = aᵢ` | C5b-2 | I2 (B.2, B.3); I3 (step 5's branch, Lemma C9, U1) |
| **B-J** (B2.1–B2.3) | `F` reduced; `g ∈ J ⇒ ĝ(1 − ε₀) ∈ t·𝒜_L`; for any `ψ` with `ψ ∈ P^{Nd}` at every `P ≠ A` over `x_A`, `ψ ∈ J^{Nd}` | C5b-2 | I2 (B2.4); I3 (B.4a (ii)) |
| **B-P** (B3.1–B3.4) | for `v` with `E(v) > 0` and `χ : O → ℂ_p` with kernel `v`: the disc bounds, `χ(g) = ι₀(ĝ)(t₀)`, and distinct `(v, χ)` give distinct `t₀` | C5b-2 | I2 (B3.6); I3 (B.4a (i), (iii)) |
| **B-Z** (B3.5–B3.6) | for any `ψ ∈ O_(p)` with `ord_v ψ ≥ N·E(v)` at every finite `v`: `Σ_{t₀ ∈ 𝔪} orderAt_{t₀} ι₀(ψ̂) ≥ N·d` | C5b-2 | I2 (B3.7); I3 (B.4a (i)) |

**Re-estimate and stop rules (×1.3 on the upper end, as in D-C5b-0).**

| part | content | estimate | stop rule (was) |
|---|---|---|---|
| C5b-1 | built: 517 lines (§18.9) | — | 5,850 (unchanged; met) |
| **C5b-2** | the shared setting and step 4, built: 644 lines (§18.13); B-A 600–1,200; B-J 500–1,000; B-P and B-Z 1,000–2,000; I2's assembly 300 | **3,050–5,150** | **6,700** (was 9,100) |
| **C5b-3** | step 5 with B.4a (i) (M4's `dvd_of_orderAt_le` and `Step56*` reused); Lemma C9 and U1 from B-A; step 6 with B.4a (ii) and Lemmas C3, C4; B.4a (iii); T1's assembly (in the draft) | **1,700–3,500** | **4,550** (was 3,900) |

C5b's total is now 5,300–9,200 lines, against 7,500–14,500 at D-C5b-0.

**Next:** build C5b-2 on route B. In order: B-A, then B-J and B-P/B-Z, then I2 (`ck_step234`) from these and
`step4_main`.

### 18.15 C5b-2 build (2026-12-15): C5b-I2 proved by amendment B

Branch `adr65-c5b1` (C5b-1 and C5b-2 batched, lead 2026-12-15). Everything is proved, with no `sorry`; the axioms are
`propext`, `Classical.choice` and `Quot.sound` (`#print axioms` on `ck_step234`, `step234_main`, `tubeA_C`,
`DvT_psi_sub_eps`, `dvd_red_iota_psi`, `chiHat_eps`).

| piece (§18.14) | Lean | files |
|---|---|---|
| shared setting (§18.13) | `TabAlg`, `tab1`, `tabZp`, `table_den`, `step4_main` | `TabAlg`, `CTab`, `RedInt`, `ZpTab`, `Step4` |
| table algebras as `S`-algebras; Cayley–Hamilton; base change of `χ` | `TabAlg.mulMat`, `TabAlg.aeval_charpoly`, `TabAlg.charpoly_map'` | `TabLin` |
| **B-A** (B1.1–B1.5) | `charpoly_tube_split`, `exists_tube_idem` (M4's `hensel_zpt`), `exists_iota` (Nakayama), `tubeA_C` | `FibSplit`, `TubeA`, `InstA` |
| **B-J** (B2.1–B2.4) | `coordO`, `eq_zero_of_isNilpotent`, `trMat_tabQ_det` (= `σ(D(x_A))`), `chiQ`, `kappaQ_mul_sub_eps`, `chi_zeta_eps`, `idealJ`, `psi_mem_Jpow`, `DvT_psi_sub_eps` | `BJ`, `BJ2`, `BJ3` |
| **B-P** (B3.1–B3.4) | `evAt`, `chiHat`, `norm_chi_wO_le` (Cayley–Hamilton), `norm_chiHat_lt`, `chiHat_eps`, `charpolyAt_root_hom`, `disc_chi` | `BP`, `BP2` |
| **B-Z** (B3.5–B3.7) | `zpO`, `hatS`, `exists_nat_mul_mem_pow`, `le_orderAt_psi`, `exists_points`, `dvd_red_iota_psi` (M4's `weierstrass_count'`, `d_eq`) | `BZ`, `BZ2` |
| **C5b-I2** | `psi_mem_vpow`, `step234_main`, `ck_step234` (the signed-off internal text) | `BJ2`, `I2`, `Steps` |

**Size:** C5b-2 is 2,915 library lines, against §18.14's estimate of 3,050–5,150 and stop rule 6,700. C5b in total is
3,432 lines (C5b-1 517).

**Notes for C5b-3** (per §18.14, M2):
- B-A, B-P and B-Z are stated from T1's hypotheses and take `ψ` as a parameter. I3 reuses them for B.4a: `tubeA_C`,
  `chiHat_eps`, `exists_points` and `le_orderAt_psi`.
- `dvd_red_iota_psi` contains the injectivity and counting argument that B.4a (i) needs. To get the equality of
  orders, C5b-3 adds the upper bound from the Weierstrass total.
- Two existing M4 lemmas were reused unchanged with `K = ℚ` through generic statements: `d_eq` and
  `kappa_finite`/`natDegree_charpolyAt`. A second `Algebra ℚ (O/v)` instance (from `O/v` being a field) made a direct
  ℚ restatement of `charpolyAt`'s exponent and of the embedding count time out, so both are proved generically over
  `K` (`charpolyAt_root_hom`, `exists_points`) and specialized.

**Checks run:**
- `lake build Risch` (6,252 jobs);
- `Test/Adr65C5b.lean`;
- `check_lemma_map.py --text-only` (rows RISCH-0065-32 to -36);
- `check_imports.py`;
- `preflight.sh`.

**Next:** gate C5b-1 and C5b-2 together (the milestone), then C5b-3's design notes (I3, B.4a) for the build.

### 18.16 C5b-3 build (2026-12-15): C5b-I3 and Theorem CK′ (T1) proved

Branch `adr65-c5b3`. Everything is proved, with no `sorry`. The axioms are `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms` on `ckPrime`, `ck_step56`, `step5_C`, `step6_C`, `rank_omega`).

**The texts are the signed-off draft's.** `ck_step1`, `ck_step234`, `ck_step56` and `ckPrime` (statement and proof)
are character-for-character those of `draft-v1-frozen/Draft.lean`, checked by script. T1 is proved exactly as the
draft proved it: from the three steps and `Risch.G5.disc_kernel5`.

| piece | Lean | file |
|---|---|---|
| B.4a (i): step 5's order equality | `points_data` (refactored out of `dvd_red_iota_psi`), `eq_of_finsum_eq'`, `le_orderAt_W`, then M4's `dvd_of_orderAt_le` | `BZ2`, `Step5` |
| B1.5 exactly (`ι₀(ŵᵢ)(0) = aᵢ`, not only mod `p`) | `cc_iota_basis` (via `χ_A ∘ ζ` and `chi_zeta_eps`) | `Step5` |
| B.4a (iii): `W = sᵈ ⇒ E = d·A` | `place_eq_A` (a character with `x ↦ x_A`, `wᵢ ↦ aᵢ` has kernel `v_A`), `E_eq_single` (M4's degree count, made generic over `K`) | `Step5` |
| step 5 | `step5_C` | `Step5` |
| the trace of a table algebra | `TabAlg.tr`, `tr_vD_mul` (Lemma C3, denominator cleared), `tr_mul_rankOne`, `dvd_tr` | `TabTr` |
| Lemma C9 | `iota_vD`: `ι₀(vᵢ) = D̂·ε₀ᵢ`, with `vᵢ = Σⱼ adj(T)ᵢⱼŵⱼ` | `C9` |
| U1 | `branch_eq_iota`: `σ(Wᵢ) = ι₀(ŵᵢ)` for `taylorC`'s ℚ-branch `W` (`χ_W(ε₀)` is an idempotent of `ℚ_p⟦s⟧` with constant term `χ_A(ε₀(0)) = 1`) | `C9` |
| HC9 → the rank condition | `map_taylorSer` (`taylorC`'s rows map to `ω_{i,a} = (x_A + s)ᵃε₀ᵢ`, integral), `rank_omega` | `C9` |
| B.4a (ii): step 6 | `step6_C` | `Step6` |
| C5b-I3, T1 | `step56_main`, `ck_step56`, `ckPrime` | `I3`, `Steps` |

**Two departures from §18.10's sketch. Neither changes a statement.**
- **Step 6 is done in `Ô`, not branch by branch.** B.4a (ii) planned Lemma C4 (`trace_eq_sum_branches`) over the
  branches over `x_A` in `ℂ_p`. The build instead uses the trace of the table algebra:
  - `ι₀(ρ̂) = Tr(ρ̂ε₀) = Tr(ρ̂) − Tr(ρ̂(1 − ε₀))`;
  - `Tr(ρ̂)` is `(x_A + t)ᵃ·D̂·βᵢ(x_A + t)`, of degree at most `kNd − 2` (Lemmas C3 and C2);
  - `t^{kNd}` divides `Tr(ρ̂(1 − ε₀))` (B2.4).

  The fact B.4a (ii) uses, `ψ ∈ J^{Nd}`, is the same. It enters through B2.4 instead of branch by branch. Lemma C4
  (C5b-1) is therefore not used by T1's proof. It stays proved in `Dual.lean`, and C6 or a later stage can delete it
  or keep it. `ck_step56`'s docstring still cites "Lemmas C3, C4, C9", because it is the signed-off text (docstrings
  are not compared).
- **U1 needs no Hensel's lemma over `ℚ⟦s⟧`.** `branchC` is `h.choose` when a branch exists over `ℚ⟦s⟧`, and `0`
  otherwise.
  - If a branch exists, `branch_eq_iota` identifies it with `ι₀`.
  - If not, every row of `taylorC` is zero, so HC9's `leftInvPK` check fails (`d ≥ 1`), and `rank_omega`'s second
    case derives `False`.

  So under T1's hypotheses the branch exists. This is a consequence of HC9 (and of HC6 mathematically); the build
  does not construct it.

**Size.** C5b-3 is 1,361 library lines (`Step5`, `TabTr`, `C9`, `Step6`, `I3`, plus the `points_data` refactor and
`ck_step56`/`ckPrime`). The estimate was 1,700–3,500 and the stop rule 4,550 (§18.14). C5b's total is 4,793 lines:
C5b-1 517, C5b-2 2,915, C5b-3 1,361.

**T1's pin (trust base; for the lead's sign-off before the gate).** `Test/Adr65Statements.lean` gets a section C5b
with:
- T1 verbatim from the frozen draft (sha256 `90e89ad6…`), with `type_of% … := rfl` and `#same_binders`, as for
  C5a;
- **new for this stage:** the bodies of D1–D7 (`discB`, `checkPtA`, `IsPlaceA`, `fibMul`, `fibE`, `checkTube`,
  `thetaA`, `checkSep`, `holoIdxC`, `atA`, `branchC`, `taylorC`), each checked by `rfl` against the draft's text.
  T1's type names these constants, so a drift in a body would change T1's meaning without changing its type. The
  earlier stages pinned only theorems. These checks are an addition the lead can keep or drop.

`scripts/test_adr65_statements.py` gets 19 negative controls:
- 12 on T1: each of HC3, HC6, HC8, HC9, HC10, the separator, good reduction, check (i) for `θ` and `E` affine
  dropped; `N = 0` allowed; a weaker conclusion; `C` made implicit;
- 7 on the bodies: `checkTube` without `ε̄ ≠ 0`, `checkSep` without `θ`'s integrality, `checkPtA` without `a₀ = 1`,
  `IsPlaceA` without `x − x_A ∈ v`, `holoIdxC` with one differential too many, `taylorC` without `D⁻¹`, `fibMul`
  with the table transposed.

**Checks run:**
- `lake build Risch` (6,266 jobs);
- `Test/Adr65C5b.lean`, with new trace and rank-one tests on toy tables and a negative control (58 s, 4.4 GB);
- `Test/Adr65Statements.lean`;
- `scripts/test_adr65_statements.py` under `heavy_run.sh`: "2 positive, 92 negative controls" passed;
- `check_lemma_map.py --text-only`, with rows RISCH-0065-37 to -41;
- `check_imports.py`;
- `preflight.sh`.

**Next:** the lead's sign-off on T1's pin, then the gate for C5b-3. Then C5c (D-C5-0, D-C5-3: C5c stays in C5),
not C6. v1 of this record said "C5 is then complete", which was wrong; the lead corrected it (§18.17).

### 18.17 T1's pin signed off; body pinning adopted (lead, 2026-12-15)

**Decision.** The lead approved T1's pin, including the D1–D7 body pins, and asked that they be kept. **Rule (ADR
0065, from C5b on):** every definition named in a pinned statement has its body pinned too, by a verbatim copy checked
by `rfl` (or, where `rfl` cannot see the body, by the equivalent check below), with negative controls on the bodies.
The rule is recorded here for ADR 0065's stages. Whether it should also become a project rule in `CLAUDE.md` (rule 15)
is for the lead.

**Follow-up (scoped, not built): pin the bodies of the definitions named in C1–C5a's pinned statements.**
`Test/Adr65Statements.lean` pins 36 statements for C1–C5a. Their types name about 55 project definitions:
- **ADR 0065's own** (about 40):
  - C1: `checkMax`, `checkMaxAt`, `checkConstants`, `checkAccept`, `absIrrDecide`, `discOf`, `powBasis`,
    `OrderBasis.span`/`spanR`, `IrrCert`, `IrrCertSystem`, `R2.finite`, the `CM.map*`;
  - C2: `thetaAt`, `fibreC2`, `supportC2`, `factorQ`, `FactorDeliverable`;
  - C3: `derivC`, `checkDeriv`, `hermC`, `checkHerm`, `BElt`/`BElt.val`;
  - C4a: `readFinC`, `readInfC`, `resFinC`, `resZeroC`, `resRatC`, `resDivC`;
  - C4b: `sysC`, `unkC`, `kC`, `algPartC`, `vecL`, `evalMod`;
  - C5a: `redC`, `redB`, `redMC`, `goodRedC`, `badBound`, `primeSearchC`.
- **Shared with earlier ADRs** (about 15): `Curve` and its fields, `atInf`, `FF`, `OC`, `phiInf`, `InfPlace`,
  `PlaceIs`, `PlaceWK`, `IsExpansion`, `BasisFacts`, `checkFibreK`, `checkSuppK`, `checkMults`, `wdivFun`,
  M4's `P3.trMat`/`zCoord`, `NumField.ZCert`, `PQ`. Their owners are ADRs 0057–0062 and 0033. Pinning them belongs
  with those ADRs' statement checks, or in a shared file, and the lead should say which.

**Method.**
- `rfl` against a verbatim copy, as for D1–D7, works for structurally recursive and non-recursive definitions.
- For definitions compiled by well-founded recursion, and for `structure`s, `rfl` cannot see the body. There a small
  command does the job instead: `#same_body copy repo` compares the two constants' `ConstantInfo.value?` (or, for a
  structure, its fields and their types) after instantiation. It is written once next to `#same_binders` and gets its
  own negative controls.
- About one negative control per definition, on a clause that matters (a dropped conjunct, a changed bound).

**Estimate.** 700–1,200 test lines plus about 55 controls; about 1.5–3 hours of lake time for the control script under
`heavy_run.sh`. The `#same_body` command and the controls on it are a trust-base change and need sign-off. **No build
now** (lead).

## 19. C5c: the reduced curve, Riemann's inequality and the torsion theorem (design v1, 2026-12-15, for sign-off)

**The plan is unchanged since §17.** D-C5-3 (§17.9) keeps C5c in C5, with the revised estimate as the reference:
"the reduced curve's places and divisors over `𝔽̄_p` (several places per point), Riemann on places, completeness
(§10.7 (a), (d)), the torsion theorem", 6,000–13,000 lines (§17.2).

### 19.0 The requests (the lead, 2026-12-15), verbatim

> T1 pin approved, including the D1–D7 body pins: keep them, and adopt body-pinning as the rule for definitions named
> in pinned statements. Add a follow-up item to pin the bodies of the definitions named in C1–C5a's pinned statements
> (scope it; no build now). Then run the C5b-3 gate. Note: C5 isn't complete after this; per D-C5-0, C5c (reduced
> places and divisors, Riemann's inequality, the torsion theorem, completeness) comes next. Draft its design for
> sign-off after the gate, unless the plan has changed, in which case point me to where.

> Agree with the separability-hypothesis direction for GC/K. In the C5c design, please settle: (1) that HC4 (the
> reduced checkAccept) implies separability of the reduced function field over 𝔽_p(x), ruling out inseparable cases
> like y^p = x (e.g. via a nonzero reduced discriminant or n < p); if it doesn't, add the needed condition to the
> good-reduction test. (2) Which pinned statements (C1–C5b) the CharZero → separability change touches; they should be
> unchanged over ℚ.

The C5b-3 gate passed: merge `c384e8af`, record `63bb41f2`.

### 19.1 What C5c delivers, and the one structural decision

C5c proves the class-C analogue of class P's `torsion_iff_red_P` (ADR 0062 §2.28; `Risch/AlgC/M4/P7/TorsionP.lean`).
For a degree-0 divisor `D` on `C` over `ℚ`, if `N·D̄ ∼ 0` on the reduced curve, then `N·D` is principal if and only if
`D` is torsion. C6 consumes this on the R-B path. The proof follows TorsionP's outline (its module docstring, steps
1–5), with the plane-specific pieces replaced:

| class P (TorsionP) | class C (C5c) |
|---|---|
| plane points `PtK3` over `𝔽̄_p` as the reduced places | **GC/K's places of the reduced curve over `𝔽̄_p`** (§19.5): several places per point, as GC/K already allows |
| `riemann_P` from plane adjoints | Riemann's inequality on GC/K places from the integral basis and its `δ`-count (§19.7 L1) |
| `linEqP_redDivσP` (plane local orders) | reduction of principal divisors on the model glued from `O_(p)` and the chart at infinity (§10.7 (d); §19.7 L3) |
| `eq_dA_of_linEqP` (F-S1 at `p`) | F-S1 at `p` by the trace and the dual basis, C5b's step-6 technique mod `p` (§19.7 L4) |
| `pkPrime` | `ckPrime` (C5b, pinned) |
| `B5` (a left inverse at `d` from `det M_g`) | the same for `taylorC` (§19.7 L6; not found in the library, survey 2026-12-15) |

**The structural decision (D-C5c-1).** The reduced curve is a GC/K curve over `K̄ = AlgebraicClosure (ZMod p)`. GC/K
today has `[CharZero K]` on every section, so it cannot be used there. The lead agreed (2026-12-15) to replace
`[CharZero K]` by a per-curve separability hypothesis. §19.2 gives the mechanism, §19.3 answers question (1), §19.4
answers question (2).

### 19.2 D-C5c-1: GC/K from `[CharZero K]` to per-curve separability

**What `CharZero` is used for (probe, 2026-12-15).** `~/scratch/adr65/c5c/probe/` holds copies of GC/K's files with
`[CharZero K]` deleted. Each was compiled with `heavy_run.sh --light scripts/capped.sh 16384` against C5b-3's build.

| file | errors without `CharZero` | first cause |
|---|---|---|
| `DivDefs` | 3 | all three are instances: `IsDedekindDomain (OC C)`, `IsDedekindDomain (OC C.atInf)`, and the `CharZero` instance passed at line 33 |
| `Place` | 18 | the missing Dedekind instance, plus a few direct uses (e.g. `yOC`, `Place.lean:158`) |
| `Valuation` | 4 | the Dedekind instance |
| `G4a`, `G4b`, `G3b` | 22, 58, 69 | mostly the cascade |
| `Ideal`, `Rep`, `Fibre`, `Expansion` | 39, 12, 26, 6 | mostly the cascade |
| `Series` | 0 | — |

The Dedekind instances come from `integralClosure.isDedekindDomain` / `IsIntegralClosure.isDedekindDomain`
(`#check`ed). They need `[Algebra.IsSeparable (RatFunc K) (FF C)]`, and in characteristic 0 that comes from
`PerfectField.ofCharZero` and `Algebra.IsAlgebraic.isSeparable_of_perfectField` (both `#check`ed; the second is already
used in `Risch/GC/C2/MonoLocal.lean:36`). This agrees with §10.9a.2, which found the same for `checkMax`.

**The change.**
- GC/K's sections drop `[CharZero K]`. Every declaration that needs the Dedekind instances takes **Mathlib's own
  class** `[Algebra.IsSeparable (RatFunc K) (FF C)]` as an instance argument after `[Fact (Irreducible C.toPolyK)]`.
  No new class or definition is introduced, so nothing new needs sign-off as a definition.
- One global instance, `[CharZero K] → Algebra.IsSeparable (RatFunc K) (FF C)`, proved by the two lemmas above. Every
  call site over `ℚ` (and over the `Kᵢ` of C6) finds the hypothesis by instance search, so their source text is
  unchanged.
- The direct uses of `CharZero` found by the probe (beyond the instance cascade) are re-proved from separability or
  kept with a local `[CharZero K]` where they are genuinely characteristic-0 facts. The build lists each one. Any
  statement that keeps `CharZero` cannot be used on the reduced curve, so C5c's proofs show which ones they need.
- `checkMax` (§10.9a.2's 25-line change) and the reduced curve's separability (§19.3) are the same lemma.

### 19.3 Question (1): HC4 implies separability; no new condition

**Claim.** If the reduced `checkAccept` passes over a field `F` of any characteristic, then `FF C'` is separable over
`F(x)`. In particular the reduced function field of any curve that passes `goodRedC p` is separable over `𝔽_p(x)`, and
over `𝔽̄_p(x)` after base change. **The good-reduction test needs no new condition.**

**Proof.**
- `checkAccept` includes `checkMax` (§17.3). `checkMax` tests `det T = a·w` (T the trace matrix of the basis, read from
  the table), `a·a₂ = c.pᵉ`, `w ≠ 0` and the Bézout identity `s·c.p + t·c.p′ = 1` (`Risch/GC/Defs.lean`, `checkMaxAt`
  and `checkMax`).
- The Bézout identity gives `c.p ≠ 0`, so `a ≠ 0` from `a·a₂ = c.pᵉ`, and `w ≠ 0` is tested. Hence `det T ≠ 0`.
- `det T` is the discriminant of the basis: `discr_bK` (MaximalRed) proves `discr = κ(det Tlist)`.
- If `FF C'` were not separable over `F(x)`, its trace form would be zero (`Algebra.trace_eq_zero_of_not_isSeparable`,
  `#check`ed), so every discriminant would be 0. Contradiction.

This is §10.9a.2's `isSeparable_of_discr_ne_zero`, about 25 lines, and it holds in every characteristic. For the base
change to `𝔽̄_p`, the mapped certificate still passes (`checkMax_map`, the injective case), so the same lemma applies
there directly.

**`y^p = x` and the like.** Over `𝔽_p`, `y^p − x` defines a purely inseparable extension, so every basis has
discriminant 0. No certificate can then satisfy `det T = a·w` with `a, w ≠ 0`, and the reduced `checkMax` rejects
every certificate, honest or forged. **`n < p` is not needed and would be too strong.** `y⁵ = x` at `p = 3` has
`n > p`, is separable, and passes (below).

**Evidence** (`~/scratch/adr65/c5c/sep/`, `#eval` through C5a's `goodRedC` on the certificate C1 returns; the C5a
test's harness, compiled under `heavy_run.sh` with a 10-minute limit):

| curve | `goodRedC` at the inseparable prime | at two other primes |
|---|---|---|
| `y³ = x` | `p = 3`: false | `5`, `7`: true |
| `y⁵ = x` | `p = 5`: false | `3`, `7`: true |
| `y³ = x² + 1` | `p = 3`: false | `5`, `7`: true |
| `y⁵ = x² + x` | `p = 5`: false | `3`, `7`: true |

In all four cases `p ∣ badBound`.

**How the four are rejected (`Which.lean`).** For `y³ = x` and `y³ = x² + 1` at 3, the finite and infinite
certificates `redMC` are `none`: C1's certificates are not 3-integral (`w = −27`). So the test rejects before the
reduced `checkMax` runs. The claim above covers every certificate. To show that the reduced check also rejects on its
own, the build adds a **rule-9b forgery as a permanent test**: a 3-integral certificate for `y³ − x` built directly
over `ZMod 3` (power basis, `w` forged nonzero), which `checkMax` must reject at `det T = a·w`.

### 19.4 Question (2): which pinned statements the change touches

**Method** (`~/scratch/adr65/c5c/cz.lean`). A meta command lists, for each pinned C1–C5b statement in
`Test/Adr65Statements.lean`, two things:
- whether the statement has its own `[CharZero _]` binder;
- every constant in its elaborated type whose own type has a `[CharZero _]` binder. Instance arguments appear in the
  elaborated type, so this list is complete.

A second pass lists the same for the **bodies** of the 12 body-pinned C5b definitions and of `PrincipalRel`. All 37
pinned statements were found. Run time: about 3 seconds. (A first version looped forever: its binder walk advanced
only on `CharZero` binders. That is the run stopped after 2 h 40 min on 2026-12-15. The rerun had a 15-minute limit
and the fix was tested on three names first.)

| result | statements | touched by D-C5c-1? |
|---|---|---|
| a GC/K constant with `[CharZero K]` in the type | **`ckPrime`** (C5b-T1), through `Risch.GC.K.PrincipalRel` | yes, and this is the only one |
| own `[CharZero K]` binder | `round2_total`, `round2_total_at`, `accept_sound`, `discOf_powBasis_ne_zero`, `absIrrDecide_complete` (C1), `thetaAt_isSome` (C2) | no: these are in `Risch.GC.R2`, `.AC` and `.C2`, not GC/K, and keep their binder (D-C5-2 already kept `accept_sound` as it is) |
| only Mathlib instances on concrete fields (`RatFunc.instCharZero`, `AlgebraicClosure.instCharZero`, `DivisionRing.toRatAlgebra`, `Differential.instAdjoinRoot…`) | `val_deriv`, `dvd_of_trager_C`, `det_coprime_C` (C3), `root_readFin` (C4a), `sysC_sound`, `algPart_of_deriv`, `sysC_iff` (C4b) | no: these are Mathlib's instances for `ℚ`, `RatFunc ℚ` and `ℚ̄` |
| none | the other 23 | no |

Bodies:
- Of the 12 C5b body pins, only `IsPlaceA` mentions a `CharZero` constant, and only Mathlib's (`RatFunc.instCharZero`).
- `PrincipalRel`'s body uses `Place.val`, which carries GC/K's `[CharZero K]`.
- `val_deriv`'s Dedekind instance is `Risch.GC.instDedekindOC`, which is specific to `ℚ` (`Curve ℚ`) and not in GC/K.

**Why the touched statements are unchanged over `ℚ`.** After D-C5c-1, `PrincipalRel` and `Place.val` take
`[Algebra.IsSeparable (RatFunc K) (FF C)]` instead of `[CharZero K]`. At `K = ℚ` the global instance of §19.2 supplies
it, so:
- `ckPrime`'s statement text, its pinned copy and the body pins are **byte-for-byte unchanged**.
- Its elaborated type changes only in which instance term fills that argument. The pinned copy re-elaborates the same
  way, so `type_of% … = type_of% …` stays `rfl`, and `#same_binders` sees the same binders.

**Acceptance criterion for C5c-1 (proposed):**
- `git diff origin/main -- Test/Adr65Statements.lean scripts/test_adr65_statements.py` is empty;
- the statement check passes, with its 2 positive and 92 negative controls;
- `#czreport` re-run afterwards shows `ckPrime` with no `CharZero` constant from GC/K.

**An interaction with §18.17's follow-up.** If C1–C5a's body pins land first and pin a GC/K definition by a
`fun … [CharZero K] …` copy, C5c-1 would change pinned text. Recommended order: **C5c-1 first**. The follow-up then pins
the new binders.

### 19.5 The reduced curve and its places

- **`C̄`.** `redC p C` (C5a-D1) gives `C' : Curve (ZMod p)`. `C̄ := C'.mapF (algebraMap (ZMod p) K̄)` with
  `K̄ = AlgebraicClosure (ZMod p)`. `Curve.mapF` is a new coefficient-wise map: today's `Curve.baseChange`
  (`Risch/GC/K/BaseChange.lean:22`) starts only from `Curve ℚ`. This is a definition in a statement, so it is pinned.
- **Its instances.**
  - `Fact (Irreducible C̄.toPolyK)` from `goodRedC_sound` (C5a-S1: absolute irreducibility over `𝔽̄_p`).
  - Separability from §19.3, applied to the mapped certificate.
  - The Dedekind instances then come from GC/K after D-C5c-1.
  - `DecidableEq K̄` is classical. Nothing is computed on `C̄`.
- **Places.** `Place C̄ = HeightOneSpectrum (OC C̄) ⊕ InfPlace C̄` and `Divisor C̄ = Place C̄ →₀ ℤ`
  (`Risch/GC/K/DivDefs.lean:41, 50`). Several places over one point (a node of the reduced plane model) are
  native. This is the main reason for D-C5c-1 over a separate reduced model.

### 19.6 Reducing a divisor (D-C5c-2: the definition)

`redDiv p σ C D : Divisor C̄`, extended linearly from places. This is a new trusted definition, named in the headline,
so it is body-pinned. Two candidates:

**(a) Specialization of ideals (recommended).**
- Affine place `v`: let `𝔭 = v ∩ O_(p)`, where `O_(p) = ⊕ ℤ_(p)[x]·wᵢ` is a ring by HC2. The ring map
  `O_(p) → OC C̄` sends `wᵢ ↦ w̄ᵢ`. `redDiv(v)` is the factorization of `𝔭·OC C̄` in the Dedekind domain `OC C̄`,
  read through `normalizedFactors`. Places at infinity are handled the same way on the chart at infinity
  `⊕ ℤ_(p)[z]·z^{δᵢ}wᵢ` (§10.7 (d)).
- This is the textbook specialization of a cycle on the smooth proper model. Its degree is `[κ(v) : ℚ]` by flatness.
- It needs no residue-field identification for `ℂ_p`.
- Its body is short to pin.
- Proofs that use points (L3, L5) need a bridge lemma: `redDiv`'s multiplicity at `w̄` equals the number of `ℂ_p`-points
  of `v` (C5b's `points_data`) whose reduction is `w̄`.

**(b) Points.** Sum over `v`'s homomorphisms `O → ℂ_p` and reduce each one. This is class P's `ptsRedσP` shape and
uses C5b's points machinery directly. It needs a field isomorphism between `ℂ_p`'s residue field and `K̄`. I have not
found one on the pin (not checked exhaustively). Points that are not `p`-integral reduce to infinity through the
second chart.

Recommended: (a), with the bridge lemma.

### 19.7 The proof, in lemmas (names provisional)

All statements are over `ℚ` unless they say `C̄`. Hypotheses follow `ckPrime` and `torsion_iff_red_P_div`.

- **L0 `isSeparable_of_checkMax`** (any `K`). §19.3. About 25–60 lines.
- **L1 Riemann's inequality on GC/K places** (`riemannC`). For a divisor `D` on `C` over `ℚ`,
  `ℓ(D) ≥ deg D + 1 − g` with `g = Σ_{i≥1}(δᵢ − 1)`, the `δ`-genus of C0's Lemma C2′ items 1–2, not yet in Lean.
  - Route: count `L(m·∞)` on the integral basis. `⊕ ℚ[x]_{≤ m − δᵢ}·wᵢ` lies in `L` for the divisor of `x`'s poles, by
    the normal-at-infinity basis. Then step down by single places: `dim L(D + P) / L(D) ≤ deg P`.
  - Class P's `LSpace` and `class_cost` are reusable; the plane-adjoint count is not.
  - L1 is needed only over `ℚ` (for L2). On `C̄`, L4 uses the trace argument and not Riemann's inequality.
- **L2 `exists_reducedC`.** `N·D ∼ E − d·A` with `E ≥ 0` reduced along `A` and `1 ≤ d ≤ g`, or `N·D` principal.
  Hess's maximal-`r` argument, as `exists_reducedP` (generic per the survey; reuse with GC/K's `LSpace`).
- **L3 `redDiv_principal`** (§10.7 (d)). If `PrincipalRel C D 0 φ`, then `∃ φ̄, PrincipalRel C̄ (redDiv D) 0 φ̄`.
  - Scale `φ` by a power of `p` so that its reduction `φ̄` is defined and nonzero (Gauss-norm normalization on
    `O_(p)`).
  - Compute `ord_{w̄}(φ̄)` by counting the zeros and poles of `φ` in `w̄`'s residue disc: M4's `tube_order_eq`
    (`Risch/AlgC/M4/P6/Tube.lean:23`) and C5b's `eq_of_finsum_eq'`, with the bridge lemma of §19.6 (a).
  - The largest single item.
- **L4 `eq_dA_of_lin_C`** (F-S1 at `p`).
  - Hypotheses: `Ē ≥ 0`, `deg Ē = d`, `Ē ∼ d·Ā` on `C̄`, and `taylorC … d` of rank `d` mod `p` (a left inverse,
    `leftInvPK`). Conclusion: `Ē = d·Ā`.
  - Proof: a nonconstant `f̄ ∈ L(d·Ā)` is integral over `𝔽̄_p[x]`. Its coordinates `Tr(f̄·w̄ᵢ*)` are polynomials, and their
    degrees are bounded by Lemma C2. Their principal parts at `x̄_A` are read from `Ā`'s idempotent, so
    `Σ_k c_k·M_{(i,a),k} = 0` with `c ≠ 0`, contradicting rank `d`.
  - This is the residue theorem on `ℙ¹` only, and C5b's step-6 technique (`step6_C`) read mod `p`. No Riemann–Roch,
    canonical divisor or different is needed.
- **L5 check (i) from `Ē = d·Ā`.**
  - `E` is affine: places at infinity reduce to `C̄`'s places at infinity (§10.7 (b)), and `Ā` is affine.
  - `CheckI R (normCoord C E (xOC C)) xA d` and the same for `θ`: every point of `E` reduces to `Ā`, so the reduced
    norm polynomial is `(X − x̄_A)^d`. Class P's `checkI_root`, `checkI_of_roots` and `exists_hom_of_root` are generic
    (survey).
- **L6 `leftInv_of_le`** (the B5 analogue). A left inverse of `taylorC … g` mod `p` gives one of `taylorC … d` for
  every `d ≤ g`. The witness at `g` is the torsion theorem's hypothesis; the one at `d` is computed (rule 9c, §19.9).
- **L7 assembly, `torsion_iff_red_C`.** By contradiction, as TorsionP's steps 1–5:
  - L2;
  - `Ē ∼ d·Ā` from L3 and `N·D̄ ∼ 0`;
  - L4;
  - L5;
  - `E ≠ d·A` (else `N·D` is principal);
  - `ckPrime` at that `d` with L6's left inverse.

**The headline's shape (text; to be elaborated as Lean at C5c-1's end, §19.10 D-C5c-5).**

    theorem torsion_iff_red_C (C : Curve ℚ) [Fact (Irreducible C.toPolyK)] (hn : 2 ≤ C.n)
        (hl : C.low.length = C.n) {B Bi : OrderBasis ℚ} {mc mci : MaxCert ℚ} {δ : List ℤ}
        (hA : checkAccept C B mc Bi mci δ = true)
        (R : DegOnePrime ℚ) [Fact R.p.Prime] (σ) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
        (hgood : goodRedC R.p C B mc Bi mci δ = true)
        -- A, its tube and the separator: exactly ckPrime's hypotheses on A (hPA … hsep)
        (Lg : List (List ℚ)) (hLg : leftInvPK R Lg (taylorC C.n mc xA a δ (genusC δ)) (genusC δ) = true)
        (D : Divisor C) (hdeg : D.deg = 0) (N : ℕ) (hN : 1 ≤ N)
        (hred : ∃ φ̄, PrincipalRel (redCurve R.p C hgood) (N • redDiv R.p σ C B mc hgood D) 0 φ̄) :
        (∃ φ, PrincipalRel C (N • D) 0 φ) ↔ ∃ k, 1 ≤ k ∧ ∃ φ, PrincipalRel C (k • D) 0 φ

`genusC δ = Σ_{i≥1}(δᵢ − 1)` is new and small. `Divisor.deg` uses GC/K's place degrees. No degree on GC/K divisors was
found (`git grep`, 2026-12-15). Class P has `degK3` (`Risch/AlgC/M3/RedModel3.lean:48`), on points. A GC/K `Divisor.deg`
weighted by residue degrees is new and pinned.

### 19.8 Completeness (§10.7 (a), (d)): what C6 needs, and a proposed narrowing (D-C5c-4)

- **(d)** is L3.
- **(b)** is in L5.
- **(c)** is C5a's.
- **(a)** says the `ω̄_{i,a}` are a basis of `H⁰(X̄, Ω¹)` and that HC9 holds exactly when `ℓ(dĀ) = 1`.
  - Soundness uses only "rank `d` ⇒ `ℓ(dĀ) = 1`", and L4 proves that directly.
  - C6 needs something else: that hypotheses passing the torsion theorem **exist**, namely an `A` with `det M_g` a
    `p`-unit. Over `ℚ`, `det M_g` at `A` is the Wronskian, at `A`, of the `g` functions `x^a·wᵢ*` (§10.2, HC9's
    matrix), with respect to `d/dx` (`A` is unramified). These functions are linearly independent over `ℚ` (distinct
    `wᵢ*`-coordinates, distinct powers `x^a`). In characteristic 0 their Wronskian is a nonzero element of `FF C`, so it
    vanishes at only finitely many places, and for a fixed `A` it is a `p`-unit for all but finitely many `p`.
- **Proposed (D-C5c-4):** replace (a)'s two-way statement by L4 (soundness) plus **L8 `wronskian_ne_zero`**, a
  general Wronskian lemma in a differential field of characteristic 0: linear independence over the constants implies
  a nonzero Wronskian. Mathlib has only `Polynomial.wronskian` for two polynomials (`#check`ed). L8 is new, about
  400–800 lines, and does not need the different or Riemann–Roch.
- The basis statement in (a) (C2′ item 3) would then not be built. It is only needed for the converse "`ℓ(dĀ) = 1` ⇒
  rank `d`", which nothing consumes.

### 19.9 Rule 9c table

| input | kind |
|---|---|
| `C`, `D`, `N` | problem data (from `f` in C6) |
| `B`, `mc`, `Bi`, `mci`, `δ` | witnesses, checked by `checkAccept` |
| `R`, `σ` | witnesses (a degree-one prime and its realization), checked by `Realizes` |
| `xA`, `a`, `ε`, `θ`, `η` | witnesses for `A`, its tube and the separator, checked by `checkPtA`, `checkTube`, `checkSep` (C5b) |
| `Lg` | witness (a left inverse at `g`), checked by `leftInvPK` |
| `redCurve`, `redDiv`, `genusC`, `taylorC`, `E`, `d`, the left inverse at `d` | **computed** from the above inside the proof or by pinned definitions; never supplied |
| `φ̄` (`hred`) | the hypothesis C6 discharges by a checked computation on `C̄` |

### 19.10 Pre-sign-off checklist (design-level: items 1, 2, 5; the rest at each sub-stage's build)

1. **Rule 9c:** §19.9. `E` and `d` are not inputs: L2 constructs them. Contrast `ckPrime`, where they are hypotheses.
2. **Degenerate settings** (each becomes a machine-checked test where feasible):
   - **Characteristic `p` of the reduced curve:** §19.3 and its four-curve table, plus the forgery test.
   - **`p = 2`:** excluded by `hp2`, as in `ckPrime`.
   - **`g = 0`** (e.g. a conic): `taylorC … 0` is empty and L1 makes every degree-0 divisor principal, so both sides
     are true. Test: a conic with a nonzero `D`.
   - **`g = 1`, `d = g`:** test on `y² = −x³ − 1` (C5a's `Cell`).
   - **`D = 0`; `N = 1`:** both sides true. Test.
   - **Several places over one reduced point:** a node of `C̄` under a point of `D`; `redDiv` must split it. Test on
     C5a's `Cnode` at a good prime.
   - **A singular point under `A`** (allowed by HC6/HC10, §10.2): test on the nodal quartic of §10.9a.
   - **Inputs outside the call-site shape:** `D` of nonzero degree. The statement assumes `deg D = 0`; L2 is checked
     to fail without it, as a stated reason backed by a counterexample.
   - **Degenerate witnesses:** `ε = 0` is rejected by `checkTube` (C5b's tests,
     `Test/Adr65C5b.lean:81`). `Lg` empty or zero must be rejected by `leftInvPK`; that guard is a new test.
5. **Path coverage:** C6's R-B path on a class-C example flows through `goodRedC` → `ckPrime`'s witnesses →
   `torsion_iff_red_C`. The end-to-end test is C6's. At C5c the stand-in is `hred` hand-discharged on `Cell` with
   `D = (P) − (∞)` torsion of known order, recorded as a stand-in (item 6).

### 19.11 Definitions and statements to pin (body-pinning rule, §18.17)

- **New definitions in the headline:** `Curve.mapF`, `redCurve`, `redDiv` (and its affine and infinite parts),
  `genusC`, `Divisor.deg`.
- **Existing definitions named in the headline that are not yet body-pinned:** `PrincipalRel`, `Divisor`, `Place`,
  `leftInvPK`. These are in §18.17's follow-up list as shared or C5b; C5c pins those it names.
- **Statements:** `torsion_iff_red_C`, and L0 (`isSeparable_of_checkMax`), because §19.3's answer rests on it.
- **Not pinned:** L1–L8, which are internal.

### 19.12 Split, estimate and stop rules (D-C5c-0)

| part | content | estimate | stop rule (+30 %) |
|---|---|---|---|
| **C5c-1** | D-C5c-1 (GC/K to separability; §19.2's probe has about 250 errors, mostly cascade), L0, `Curve.mapF`/`redCurve`, the headline's Lean shape elaborated with `sorry` in scratch and pinned | 500–1,200 | 1,560 |
| **C5c-2** | L1 (Riemann on GC/K places, the `δ`-genus), L2 | 2,000–4,000 | 5,200 |
| **C5c-3** | `redDiv` and its bridge lemma, L3 | 2,000–4,000 | 5,200 |
| **C5c-4** | L4, L5, L6, L7; S9 (L5's per-place support facts, moved from C5c-3, §19.25) | 1,650–3,300 | 4,290 |
| **C5c-5** | L8 (the Wronskian lemma; completeness) | 400–800; re-estimated 850–1,700 (D-C5c5-4, §19.30) | 1,040; now 2,210 |

Total: 6,100–12,500, inside §17.2's 6,000–13,000. C5c-1 comes first because nothing on the reduced curve elaborates
before it. Gates at milestones: C5c-1 alone (it touches GC/K, which C6 also uses), then C5c-2 to C5c-5 together.

### 19.13 Coordination

- **Amendment C** (`notes/decisions/0065-amendment-C-chain.md`, branch `adr65-amendC`, debt-44 session; signed off)
  changes C1's chain construction only. It does not change checkers, certificate formats, pinned statements or
  `Risch/GC/C5*`. C5a's test expectations were re-checked and are unchanged. C5c reads C1's certificates only through
  `checkAccept`, so it is unaffected. §11 gets a pointer when it merges.
- **Amendment D** (`notes/decisions/0065-amendment-D-places.md`, branch `adr65-amendD`, approved in principle) changes
  `fibreC2`'s body (G1: precision from the fibre's largest `e`).
  - C5c's statements do not name `fibreC2`.
  - D-C5c-1 does touch GC/K files that C2's producer imports (`Fibre`, `Expansion`). Whichever merges second rebases.
    Both are mechanical: D-C5c-1 changes binders, amendment D changes bodies.
  - §11 gets a pointer when it merges.
- **§18.17's body-pin follow-up:** C5c-1 should land first (§19.4).

### 19.14 Decisions for the lead

- **D-C5c-0.** The split and stop rules of §19.12.
- **D-C5c-1.** GC/K takes `[Algebra.IsSeparable (RatFunc K) (FF C)]` (Mathlib's class) instead of `[CharZero K]`, with
  a global instance from `CharZero`. Pinned statements stay byte-identical (§19.4's criterion).
- **Question (1) settled.** The reduced `checkAccept` forces separability, by `w ≠ 0`, `a ≠ 0` and `discr = det T`.
  The good-reduction test needs no new condition, and `n < p` is not adopted (§19.3). A forged 3-integral
  certificate for `y³ − x` over `ZMod 3` becomes a permanent test.
- **Question (2) settled.** Of the 37 pinned statements, only `ckPrime` is touched (through `PrincipalRel` and
  `Place.val`), and it stays unchanged over `ℚ` (§19.4).
- **D-C5c-2.** `redDiv` by specialization of ideals, (a), with the bridge lemma to C5b's points.
- **D-C5c-3.** The reduced curve is a GC/K curve over `AlgebraicClosure (ZMod p)` (`redCurve`). No separate reduced
  place model.
- **D-C5c-4.** Completeness (a) narrowed to L4 plus the Wronskian lemma L8. C2′ item 3 (the different) is not built.
- **D-C5c-5.** Checklist item 4 for the headline is met at C5c-1's end: the Lean shape is elaborated after the
  generalization, since it cannot be elaborated on today's GC/K, and it is pinned for sign-off before C5c-2 starts.

### 19.15 From `𝔽̄_p` to the `𝔽_q` computation C6 runs (added at the lead's request, 2026-12-15)

`torsion_iff_red_C` states its hypothesis `hred` over `K̄ = AlgebraicClosure (ZMod p)`. C6 cannot compute over `K̄`;
it works over a finite field `𝔽_q`, `q = p^k`, chosen so that every place of `C` in `D`'s support reduces to places
rational over `𝔽_q`, i.e. the residue fields of the reduced places of `redDiv D` lie in `𝔽_q`.

C6 then finds `N` and a function `φ_q` on the reduced curve over `𝔽_q` with `div φ_q = N·D̄_q`: the Riemann–Roch
space `L(N·D̄_q)` is computed from the reduced integral basis, and `div φ_q` is checked place by place, as a witness
(rule 9c). Such an `N` always exists, since `Pic⁰` of a curve over a finite field is finite; C6's totality argument
needs this.

The bridge is one lemma, **L9 `principal_baseChange`**: under the constant-field extension `𝔽_q ⊂ K̄`, `φ_q` maps to
`φ̄ ∈ FF C̄`, and `PrincipalRel` over `𝔽_q` for `N·D̄_q` gives `PrincipalRel C̄ (N • redDiv D) 0 φ̄`, which is `hred`.
Two facts make it true:
- a constant-field extension of a separable function field is unramified, so the valuations at the places above a
  place agree with it;
- `redDiv D` is the pullback of `D̄_q` (the places of `C̄` above an `𝔽_q`-place are its conjugates, each with
  multiplicity 1).

Only this easy direction is used. The converse is Hilbert 90: a divisor rational over `𝔽_q` that is principal over
`K̄` is already principal over `𝔽_q`. Nothing in the torsion test consumes the converse, so it is not built.

L9 depends on how C6 represents divisors and places over `𝔽_q`, so it is assigned to **C6**, not to C5c's estimate.
C5c's statements stay over `K̄`, where several places per point and the Dedekind theory are uniform.

### 19.16 Sign-off (the lead, 2026-12-15)

**Decided:** D-C5c-0 through D-C5c-5 as written in §19.14, including the narrowing of completeness (a) in D-C5c-4, and
pinning the headline at the end of C5c-1 for the lead's sign-off.

**Added before the build:** §19.15, on the connection to the `𝔽_q` computation.

**Ordering:** C5c-1 goes before the C1–C5a body-pinning follow-up, as proposed.

§19 merges docs-only, and C5c-1's build starts.

### 19.17 C5c-1 build (branch `adr65-c5c1`, 2026-12-15): built; the headline and the pin await the lead's sign-off

**Commits:** `997b7463` (D-C5c-1), `d4b49551` (L0), `a89f567c` (the C5c definitions and the reduced curve's
instances), the test file, and `11275c15` (the pin, for sign-off).

**D-C5c-1 as built.**
- GC/K's sections take `[PerfectField K]` in place of `[CharZero K]`.
- Declarations that use the Dedekind instances take `[Algebra.IsSeparable (RatFunc K) (FF C)]`.
- `Risch/GC/K/Sep.lean` has two instances:
  - `sep_of_charZero`, a global instance from `CharZero`, so every characteristic-0 call site is unchanged;
  - `sep_atInf`, the transfer to the chart at infinity, through `x ↦ 1/x` (`sigE`) and S5, via Mathlib's
    `Algebra.IsSeparable.of_equiv_equiv`.

**Three departures from §19.2's wording, approved by the lead (2026-12-15).**
1. **`PerfectField`.** `Ideal.lean`'s `ev2_derivative_ne` needs "an irreducible polynomial over `K` is separable"
   (now `PerfectField.separable_of_irreducible`). `𝔽_p` and `𝔽̄_p` are perfect.
2. **`phiInf` and its users choose from `atInf_equiv_any`** instead of `atInf_equiv`, which keeps its pinned
   `[CharZero K]`. The value is the same by proof irrelevance, and ADR 0057's body pin passes.
3. **ADR 0057's pinned `phiInf_unique` and `fibre_complete_atInf`** picked up the new binders, so the general
   versions are now `…_sep`, and the pinned names are wrappers whose text is byte-identical to the pinned text.

§19.4 had checked only ADR 0065's pins. Running every statement check found these two, in ADR 0057.

**L0** (`Risch/GC/K/SepCert.lean`): `isSeparable_of_checkMaxAt` and `isSeparable_of_checkMax`, by `discr_bK`,
`Algebra.trace_eq_zero_of_not_isSeparable` and `Matrix.det_zero`.

**The C5c definitions** (`Risch/GC/C5c/Defs.lean`).
- `Kbar p = AlgebraicClosure (ZMod p)` with classical equality.
- `redCurve` and `redBasis` use C1's `CM.mapC` and `CM.mapB`. They replace the design's `Curve.mapF`, so there is
  no new map definition.
- `placeDeg` and `Divisor.deg` follow class P's `cntP`.
- `genusC`.
- `redDiv` by D-C5c-2 (a):
  - `redIdeal P` is the ideal of `OC C̄` spanned by the reductions of the `ℤ[x]`-lattice elements `Σ cᵢ bᵢ`
    with `v_P < 1`;
  - `redIdealInf P` is the same with `Bi` on `C.atInf` through `phiInf`;
  - `factorsFin` and `factorsInf` read the prime factors with multiplicity, the latter only over `t = 0`;
  - `redPlace` is the sum of the two charts;
  - `redDiv` is linear.

**The reduced curve's instances** (`Risch/GC/C5c/RedInst.lean`).
- `fact_redCurve` comes from C5a-S1 and `toPoly_mapC`, with Gauss for monic `F`.
- `sep_redCurve` comes from the reduced `checkMax`, `checkMax_map` (to `𝔽̄_p`) and L0.

**The headline (D-C5c-5), for sign-off.** `torsion_iff_red_C` elaborates against the built definitions, with
`sorry` in scratch only. The frozen copy is `~/scratch/adr65/c5c/draft-v1-frozen/Headline.lean`, sha256
`77974a1d…`. The text is §19.7's, with these refinements:
- the reduced curve's instances are instance hypotheses, which callers discharge by `fact_redCurve` and
  `sep_redCurve` (both Props, so rule 9c holds);
- `hdeg` is `Divisor.deg C D = 0`;
- `hred` is `∃ φ, PrincipalRel (redCurve p C) (N • redDiv p C B Bi D) 0 φ`.

**Checks as run** (every Lean run under `heavy_run.sh --light scripts/capped.sh 16384`, with time limits):

| check | result |
|---|---|
| `lake build` | green, 6271 jobs |
| all 67 `Test/*Statements*.lean` | pass. The first run had 66 passing; ADR 0057's two were fixed by item 3 |
| `Test/Adr65Statements.lean` with the pin | compiles |
| `scripts/test_adr65_statements.py` | passed: 2 positive, 108 negative controls (16 new), 15 m 34 s |
| `Test/Adr65C5c1.lean` | passes, 1 m 37 s, 4.07 GB peak. Two mutants (the char-3 determinant guard and `!good 3 C3`) fail at their guards |
| axioms | `sep_of_charZero`, `sep_atInf`, `isSeparable_of_checkMax`, `fact_redCurve`, `sep_redCurve`, `phiInf_unique`, `fibre_complete_atInf`, `redDiv`, `ckPrime`: `propext`, `Classical.choice`, `Quot.sound` only |
| `check_imports.py` | passed |

What `Test/Adr65C5c1.lean` covers:
- the instances over `ℚ` and `ZMod 5`;
- a negative control showing no separability instance over `ZMod 5` without the hypothesis;
- §19.3's four curves;
- the `y³ − x` forgery: over `ZMod 3` the trace determinant is 0 and the forged `a = w = 1` is rejected; over
  `ZMod 5` the honest control is nonzero.

**Size.** 452 library lines (+452/−125 over 31 files), 89 test lines and 171 trust-base lines, about 710 in all.
§19.12 estimated 500–1,200, with a stop rule at 1,560.

**Not yet done:** the gate, which comes with C5c-2 to C5c-5 (§19.12 gates C5c-1 alone because it touches GC/K;
the lead decides).

### 19.18 C5c-1 signed off (the lead, 2026-12-15)

> C5c-1 signed off: headline torsion_iff_red_C (frozen sha256 77974a1d…) and the pin diff 11275c15. Gate C5c-1 on
> its own now. During the gate, write sync_build.sh (no compiling during your own gate); run its self-test after the
> gate lands, then bring it for sign-off. After C5c-1 merges, tell the debt-44 session GC/K is generalized (its G2 is
> waiting on that). Then C5c-2.

### 19.19 Known-debt 49: `[PerfectField K]` scoped in GC/K (2026-12-15; gated on its own, the lead)

C5c-1 had put `[PerfectField K]` on every GC/K section's `variable` line, so every declaration took it. That
included `Risch/GC/K/Series.lean`, whose series and `Approx` lemmas need no assumption on `K`. Amendment D's G2
needed them over every field, so it copied them into `Risch/AlgC/M4/P6/ApproxF.lean` (known-debt 49).

**The change.** The binder stays only on the 20 GC/K files that use "an irreducible polynomial over `K` is
separable": `Ideal.lean` (`ev2_derivative_ne`) and every GC/K file that imports it.

Five former `[CharZero K]` files are now characteristic-free: `Series`, `Expansion`, `Valuation`, `Place` and
`Elem`.

No pinned text changes.

**Checks** (each run under `heavy_run.sh --light scripts/capped.sh 16384`):
- `lake build`: green, 6,284 jobs.
- All 67 `Test/*Statements*.lean`: pass.

**Gating.** The lead decided this goes through its own gate, ahead of C5c-2, because it is a foundational GC/K
change. After it lands, the debt-44 session can delete `ApproxF.lean`; the lead coordinates that.

### 19.20 C5c-2 build (branch `adr65-c5c2`, 2026-12-16): L1 and L2 proved; not yet gated

Both lemmas hold over any perfect field `F`, not only `ℚ` (§19.7 needed only `ℚ`). Every statement takes C1's
acceptance certificate (`checkAccept`). Nothing here is pinned (§19.10).

| piece | file | main declarations |
|---|---|---|
| L1a, the pole divisor of `x` | `C5c/Riemann.lean` | `xInf`; `deg_xInf : deg (x)_∞ = n`, unconditional (`Σ e·f = n` at `t`) |
| L1c, the span count | `C5c/RiemannSpan.lean`, `C5c/RiemannRev.lean` | `L(m·(x)_∞) = span_F{x^a·w_j : a + δ_j ≤ m}` (`LSub_xInf_eq_span`); `ell_xInf : ℓ(m·(x)_∞) ≥ n·m + 1 − g` |
| L1d, one place costs its degree | `C5c/RiemannCost.lean` | `ell_cost`, `ell_le_of_le`, `finiteDimensional_LSub` |
| L1b, polynomial divisors | `C5c/RiemannDiv.lean`, `C5c/RiemannDivOf.lean` | `divOf`; `deg_divOf_poly` |
| L1e, Riemann's inequality | `C5c/RiemannIneq.lean` | `riemannC : deg D + 1 − g ≤ ℓ(D)` |
| L2 | `C5c/Reduced.lean` | `deg_divOf`; `exists_reducedC`; `exists_reducedC_deg` |

**L1c.** The reverse inclusion uses C1's coordinate bound at `t`, ported from `C4b.coord_bound` to any `F` as
`coord_boundF`. As a result `L(m·(x)_∞)` is finite-dimensional, and its dimension is `Σ_j (m − δ_j + 1)⁺`.

**L1d.** The argument is generic over a Dedekind domain (`cost_one`). It approximates mod `P` with Mathlib's
`exists_valuation_sub_lt_of_integer`, and it is applied once to the finite places and once, through `φ`, to the
places at infinity.

**L1b.** `Σ_{P | q} deg P = [FF : F(x)]·deg q` comes from `relNorm`. The separability of the fraction fields
needed for that is transferred from `FF C / F(x)`.

**L2: departure from §19.7.** The plan proved that principal divisors have degree 0 by a norm argument; the code
derives it from L1 instead. If `deg div z = d > 0`, Riemann gives `ℓ(k·div z) ≥ k·d + 1 − g`, while
multiplication by `z^k` embeds `L(k·div z)` in `L(0)`, so `ℓ(k·div z) ≤ ℓ(0)`; for `k > ℓ(0) + g` the two bounds
conflict. This avoids the norm-at-infinity machinery (the G5 port and the `σ`-transport of norms) that §19.7's plan
expected to cost 600–1,000 lines.

**Size.** About 1,650 library lines, against §19.12's estimate of 2,000–4,000 and its stop rule of 5,200.

**Checks**, each run under `heavy_run.sh --light scripts/capped.sh 16384`:
- every new file compiles with no `sorry`;
- `#print axioms` on `riemannC`, `deg_divOf`, `exists_reducedC` and `exists_reducedC_deg` shows only
  `propext`, `Classical.choice` and `Quot.sound`;
- `check_imports.py` and `check_lemma_map.py --text-only` pass;
- a full `lake build`: green, 6,297 jobs.

Lemma-map rows RISCH-0065-44 and -45 were added.

Not yet run: the statement checks and the gate.

### 19.21 C5c-3 route, and a question on `redPlace` at `x = 0` and `x = ∞` (2026-12-16, for the lead)

**The route for L3.** It is algebraic: no `ℂ_p` points and no residue-field identification. Write `φ = a/b` with
`a, b` in the lattice `Λ = ⊕ ℤ_(p)[x]·wᵢ` and `ā, b̄ ≠ 0` (scale by powers of `p`). By linearity it suffices to
show `redDiv(div a) = div ā` for `a ∈ Λ` with `ā ≠ 0`. That has three parts:
1. **An inequality at every place of `C̄`.** For a place `w̄` of `C̄`, `ord_{w̄}(ā) ≤ redDiv(div a)(w̄)`.
   - `Λ` is a ring (HC2), so the reductions satisfy `sp(I)·sp(J) ⊆ sp(I·J)`.
   - `sp(a·O) = ā·Ō`, because `Ō` is a domain.
   - Hence `ā·Ō ⊇ Π sp(v)^{ord_v a}`, and in the Dedekind ring `Ō` that is the inequality.
   - At infinity the same argument runs on `Λ_∞ = ⊕ ℤ_(p)[t]·Biⱼ` with `t^M·φ(a)`.
2. **Flatness.** `deg redPlace(P) = deg P` for every place `P`. This is the bridge lemma: `Λ/(Λ ∩ P)` has
   `ℤ_(p)`-rank `deg P`, read in the two charts.
3. **Degrees.** `deg div ā = 0`: this is L2's `deg_divOf` on `C̄`, which is accepted over `K̄` because `goodRedC`
   is the reduced `checkAccept`, and C5c-2 proved L1/L2 over any perfect field. `deg redDiv(div a) = 0` follows from
   flatness and `deg div a = 0`. A divisor that is `≥ 0` and has degree 0 is 0, so the inequality is an equality.

**The question: places at `x = ∞` read in the affine chart, and at `x = 0` read in the chart at infinity.**
`redPlace P = factorsFin (redIdeal P) + factorsInf (redIdealInf P)` (D-C5c-4, body-pinned) applies both charts to
every place. For a place `w` at infinity, `redIdeal (inr w)` is the ideal of `Ō` generated by the reductions of
lattice elements that vanish at `w`. No polynomial in `x` vanishes at `w`.
- With one place at infinity this ideal is `⊥` (no nonzero lattice element vanishes there), and `factorsFin ⊥ = 0`.
- With several places at infinity (for example `y² = x⁴ + …`, where `y − P(x)` vanishes at `w₊` and at one affine
  point), it is generated by functions that have affine zeros.
- That it is `⊤` (no spurious affine factors) follows from Riemann–Roch on `C̄` together with the genus being
  preserved under reduction. I believe this is true, but I see no proof from what is in Lean. L1 gives only lower
  bounds on `ℓ`, and the argument needs `ℓ(D̄) ≤ deg D̄ + 1 − g` for large degree.
- The same issue arises for a place with `x(v) = 0` in the chart at infinity, where `t = ∞`.

Without this, flatness, and with it L3, cannot be proved for those places.

**Proposed amendment to D-C5c-4** (a change to a trusted, body-pinned definition, so it needs sign-off). Read each
place only in the charts that contain it:

    noncomputable def redPlace (P : K.Place C) : K.Divisor Cb :=
      match P with
      | .inl v => factorsFin Cb (redIdeal p C B P) +
          if algebraMap (Polynomial ℚ) (K.OC C) Polynomial.X ∈ v.asIdeal then 0
          else factorsInf Cb (redIdealInf p C Bi P)
      | .inr _ => factorsInf Cb (redIdealInf p C Bi P)

- Mathematically this is the same divisor: a place at `x = ∞` reduces to points at `x̄ = ∞`, and a place at `x = 0`
  to points at `x̄ = 0`.
- In every (place, chart) pair that remains, the place lies inside the chart, so a polynomial in `x` (respectively
  `t`) vanishes at it, and the rank argument for flatness goes through.
- The headline's text does not change. The pin of `redPlace`'s body and its controls would change.

**Alternative.** Keep the definition and prove that the spurious factors vanish. That needs Riemann–Roch's upper
bound on `C̄` and the genus comparison: a large new item, beyond C5c-3's budget.

**Estimate with the amendment.** 2,400–3,600 lines, inside 2,000–4,000:

| piece | lines |
|---|---|
| lattice and reduction plumbing, `φ` compatibility | 600–900 |
| the inequality | 500–800 |
| flatness | 900–1,500 |
| assembly | 300–400 |

**Decision (the lead, 2026-12-16): amendment approved, as proposed.** Each place is read only in the charts that
contain it.

*Why.*
- It is the same divisor: places at `x = ∞` reduce to points with `x̄ = ∞`, and places at `x = 0` reduce to points
  with `x̄ = 0`.
- The old form would need Riemann–Roch's upper bound on `C̄`, which is not in Lean, before flatness could be proved
  for those places.

*Built.*
- `Risch/GC/C5c/Defs.lean`: `redPlace` is now a `match` on the place:

  | place | reading |
  |---|---|
  | `inl v` | `factorsFin`, plus `factorsInf` unless `x ∈ v` |
  | `inr w` | `factorsInf` only |

- Body pin (`Test/Adr65Statements.lean`): the single `redPlace` `rfl` example is replaced by one for `.inl v` and one
  for `.inr w`.
- Controls (`scripts/test_adr65_statements.py`): the control "redPlace without the chart at infinity" now targets the
  `.inl` branch. Two new controls restore the old behaviour:
  - reading places with `x = 0` in the chart at infinity (`if False`);
  - reading places at infinity in the affine chart (adding `factorsFin`).
- Library (`Risch/GC/C5c/RedBasic.lean`):
  - `accept_red`: `C̄` is accepted over `𝔽̄_p`;
  - `elemR_zero_of_accept`: `w₀ = 1` over any field;
  - `redPlace_inr_inl`, `redPlace_inl_of_not_mem`, `redPlace_inl_of_mem`;
  - `redIdeal_eq_top_of_mem`: a finite place over `x = 1/p` has no affine factors.
- Tests (`Test/Adr65C5c3.lean`), both on `y² = x⁴ + x + 1` with good reduction at 5:
  - (1) Several places at infinity. The fibre at `t = 0` is `w² − 1`, which gives two places at infinity
    (`#guard`). `redPlace` puts no affine factor at either.
  - (2) Places over `x = 1/5` exist (lying over). Their `x` is not 5-integral. At such a place `redPlace` is exactly
    `factorsInf (redIdealInf …)`, so the chart at infinity is still applied.
  - Negative control: the file with one `#guard` flipped (`infExp == 3`) fails.
- Checks: `scripts/test_adr65_statements.py` passed (2 positive, 110 negative controls), run under `heavy_run.sh`;
  full `lake build` green (6,298 jobs).

### 19.22 Flatness at mixed finite places: two routes (2026-12-16, for the lead)

A finite place `v` with `v ∩ ℚ[x] = (μ)` is **mixed at `p`** when `μ` has both `p`-integral and non-integral roots.
For primitive `μ̃ ∈ ℤ[x]` that means `p ∣ lc(μ̃)` while `μ̄` is not constant. For a fixed `p` there are infinitely
many mixed places: `p·x² + x + 1` has one root of valuation 0 and one of valuation −1. Flatness at such a `v` needs
two separate bounds: the affine part at most the number of integral points, and the part over `t̄ = 0` at most the
number of non-integral points. Each chart alone gives only `≤ deg v`.

**(a) Split over `ℤ_p` by the Newton polygon.**
- Factor `μ̃ = g·h` over `ℤ_p`: `g` monic of degree `deg μ̄` (the integral roots) and `h ≡ unit (mod p)`.
- Then `M ⊗ ℤ_p = M_g × M_h`, where `M = Λ/(Λ ∩ v)`. `M_h/p = 0`, and `M_g` is free of rank `(deg v/deg μ)·deg g`.
  Since `M/pM = (M ⊗ ℤ_p)/p`, the affine bound follows, and the same argument at infinity gives the other.
- **Mathlib check (v4.35.0, `grep`, 2026-12-16).** `HenselianLocalRing`, `IsAdicComplete.henselianRing` and
  `PadicInt.hensels_lemma` lift *simple roots* only. There is no lifting of coprime factorizations and no
  Newton-polygon theory. Both would be new: Hensel's factor lifting with one monic factor, by Newton iteration or
  from the root-lifting form over `ℤ_p[x]/(g₀)`.
- **Size:**

  | piece | lines |
  |---|---|
  | factor lifting | 500–900 |
  | the `ℤ_p` base change of `M` and the splitting | 600–1,000 |
  | glue to `redIdeal` / `redIdealInf` | 300–500 |
  | **total** | **1,400–2,400** |

  That puts C5c-3 at about 4,000–6,000, at or over its 5,200 stop rule. Uncertainty is high: the base change of a
  non-finitely-generated `ℤ_(p)`-module is the least familiar part.

**(c) Avoid mixed places by the choice of `p`.** Add a hypothesis to `torsion_iff_red_C`: `p` is unmixed for `D`'s
places (C6 picks `p` after computing `D`, and only the finitely many primes dividing some `lc(μ̃)` are excluded).
- **It does not cover the proof's auxiliary divisors.**
  - L7 applies L3 to `φ` with `div φ = N·D − E + d·A`, where `E` comes from L2 (Riemann over `ℚ`). `E` exists by
    the proof; the algorithm never computes it, so no hypothesis fixed before the proof can name its places.
  - L4 needs `deg Ē = d`, which is flatness at `E`'s places.
  - `φ = a/b` adds the zeros of `a` and `b`. These can be confined to the fibres of the poles and zeros of `φ`
    (take `b ∈ ℤ[x]`), so they add no new mixedness beyond `E`'s.
- So (c) works only if `E` is also unmixed. Since every `p` has infinitely many mixed places, a hypothesis like
  "unmixed for all places of degree ≤ g" cannot be met.
- **Cost of the headline change,** if it did work: the pinned headline, its pin and its controls, and a new
  executable `unmixed` test in C6 (small: a check on each place's `x`-polynomial).

**Recommendation: (a).** (c) cannot discharge `E`, so it does not remove the mixed case from the proof. (a) is the
only route that proves L3 as stated. Two steps:
1. Prove the non-mixed parts first, then factor lifting as a self-contained Mathlib-style file, which pins down
   the estimate early.
2. Bring an updated C5c-3 estimate to the lead before building the `ℤ_p` base change, if it then projects past the
   stop rule.

### 19.23 Brief for a time-boxed design review of L3/L4's bridge (rule 10, top-level; for the lead to start)

The lead decided (2026-12-16): (c) fails because `E` is internal to the proof. Before committing to (a), an
independent review looks for a cheaper route.

> **Read-only design review: what L3/L4 need from the reduction of divisors, and the cheapest proof of it.**
> - Work in `~/scratch/review-adr65-flat/` and change no repository files. Read the branch `adr65-c5c2` at
>   `eac71c38` or later, in a detached worktree. Write your report to `REPORT.md` there, and print it.
> - **Time box:** about 3 hours of work. If a question is still open then, report what you have.
> - **Tools:** Lean probes under `scripts/heavy_run.sh --light scripts/capped.sh 16384`, and PARI under `nice -n 19`
>   with no lock.
>
> **Read:**
> - §19.6–§19.7 (the plan: `redDiv`, L1–L7);
> - §19.20 (C5c-2 as built: Riemann's inequality `riemannC`, principal divisors of degree 0 `deg_divOf`,
>   `exists_reducedC`, over any perfect field);
> - §19.21 (the algebraic route for L3 and the amended `redPlace`);
> - §19.22 (mixed places; routes (a) and (c)).
>
> Definitions: `Risch/GC/C5c/Defs.lean` (`redIdeal`, `redIdealInf`, `factorsFin`, `factorsInf`, `redPlace`,
> `redDiv`). Lemmas already proved: `Risch/GC/C5c/{RiemannIneq,Reduced,RedBasic,RiemannCost,RiemannDivOf}.lean`.
>
> **Questions.**
> 1. **What do L3 and L4 actually need?**
>    - Is per-place flatness (`deg redPlace P = deg P` for every place) needed?
>    - Or only degree preservation of whole divisors (`deg redDiv E = deg E`) and `redDiv(div φ) = div φ̄`?
>    - Trace L7's use (L2 → L3 → L4 → L5) and list the minimal statements.
> 2. **Is there a cheaper route to them?**
>    - In particular: a per-place inequality (either direction) plus an aggregate equality. An example is how the
>      reduced polynomial's `x`-degree drops, counting the roots that go to `x̄ = ∞` through the leading coefficient.
>    - Or the inequality `div ā ≤ redDiv(div a)` (§19.21, step 1) with exact degree totals on `C` and `C̄`.
>    - Check whether such an argument handles mixed places (§19.22) without splitting `μ̃` over `ℤ_p`.
> 3. **The Riemann–Roch route's real cost.** This route keeps the old two-chart `redPlace`, or gets flatness from
>    global sections `L(m·x_∞)`.
>    - What upper bound on `ℓ` on `C̄` would be needed: `ℓ(D) ≤ deg D + 1 − g` for `deg D ≥ 2g − 1`, or less?
>    - What does it take from what is in Lean? Available: Riemann's inequality, `ell_cost`, the exact
>      `ℓ(m·x_∞) = Σ(m − δⱼ + 1)⁺`, and `deg_divOf`.
>    - Estimate it in lines.
> 4. **Route (a)** (§19.22). Is its estimate (1,400–2,400 lines) realistic? Is there a lighter form, for example
>    idempotent lifting in `ℤ_p[x]/(μ̃)` or working over `PadicAlgCl` instead of factor lifting?
>
> **Report.** Grade findings High/Medium/Low. End with a recommendation:
> - (a) as planned;
> - a named cheaper route, with its lemma list and estimate;
> - or the Riemann–Roch route.

**§19.23 addendum (2026-12-16): what changed after the brief was written.** Read `adr65-c5c2` at `dc5b83cb` or
later. These are now proved (no `sorry`) and can be cited:
- `Risch/GC/C5c/RedIntegral.lean`: `goodRedC` makes the curve, both bases and both tables `p`-integral.
- `Risch/GC/C5c/RedLattice.lean`:
  - the lattice `⊕ ℤ_(p)[x]·wᵢ` and its reduction, both multiplicative (`LamF_mul`, `LamK_mul`);
  - division in the lattice (`div_lattice`);
  - the specialization of ideals (`spI`), with `spI(I)·spI(J) ⊆ spI(I·J)` and `sp(a·O) ⊆ ā·Ō` (`spI_span_le`).
- `Risch/GC/C5c/RedIneq.lean`:
  - Dedekind counting (`count_le_of_prod_le`);
  - `redIdeal ≤ spI` and `redIdeal ≠ ⊥`;
  - **the affine inequality** `div_le_redDiv_aff`: `ord_{w̄}(ā) ≤ redDiv(div a)(w̄)` at every finite place of `C̄`,
    for lattice elements `a` with `ā ≠ 0`.

Not built yet:
- the inequality in the chart at infinity. It needs the correspondence between finite places with `x ≠ 0` and the
  primes of `OC C.atInf` not over `t`, which GC/K does not have;
- flatness;
- the assembly of L3.

Question 2 of the brief should take the affine inequality as given.

### 19.24 C5c-3's route: the sections squeeze (the lead, 2026-12-16, after the §19.23 review)

The design review (`notes/reviews/2026-12-adr65-flat-review.md`) showed two things:
- per-place flatness is not on L3/L4's critical path;
- the mixed-place obstacle of §19.22 is removed by bounding both charts inside **one** Riemann–Roch space on `C̄`.

The lead adopted its recommendation. **Route (a), the Newton-polygon splitting over `ℤ_p`, is retired**, and
§19.22's (c) stays rejected. This section supersedes §19.21's flatness step and §19.21's remark that the old
`redPlace` "needs Riemann–Roch's upper bound". The sandwich S4 below is enough. The amended `redPlace` stays.

**What L3–L7 need (review H-1):**
- **M1:** `redDiv(div φ) = div φ̄`. It suffices for `a ∈ Λ` with `ā ≠ 0`.
- **M2:** `redPlace A` is one place of degree 1.
- **M3:** `deg Ē = d`, a corollary of M1, M2 and `deg_divOf` on `C̄`.
- **M4:** L5's per-place support facts.

**The proof (review H-2, H-3):**
- **The inequality** `div ā ≤ redDiv(div a)`, in both charts.
- **A per-place upper bound** `deg redPlace P ≤ deg P`, mixed places included, with no Hensel:
  - the lattice `V_m ∩ Λ_m`, where `V_m = L(m·x_∞ − P)`, reduces to a space of the same dimension;
  - that space lies in `L(m·x̄_∞ − redPlace P)` on `C̄`;
  - both `ℓ`'s are exact by the sandwich.
- **`redDiv x_∞ = x̄_∞`.**
- **The squeeze:** `deg redDiv(div a) ≤ 0 = deg div ā`, so the pointwise inequality is an equality. Per-place
  flatness follows as a by-product.

**Plan:**

| id | lemma | status / lines |
|---|---|---|
| plumbing | lattice, reduction, `spI`, division, the affine inequality, `Zq` PID | **built: 1,185 lines** (`RedBasic`, `RedIntegral`, `RedLattice`, `RedIneq`, `ZqPID`), plus the 99-line test |
| S1 | place correspondence: finite places with `x ≠ 0` ↔ primes of `OC C.atInf` not over `t`; `(t^M a)‾ = t̄^M ā` | 400–700 together with S2 (**review M-4**) |
| S2 | `div_le_redDiv_inf`: the inequality at `t̄ = 0` (generic copy of the affine one) | (with S1) |
| S3 | a saturated `ℤ_(p)`-sublattice of `Λ_m` reduces to a space of the same `K̄`-dimension | 250–400 (PID instance done) |
| S4 | sandwich: tight `ℓ` along `D₀ ≤ D ≤ D₂`, from `ell_cost` and the exact `ℓ(m·x_∞)` | 80–150 |
| S5 | `deg redPlace P ≤ deg P` for every place (review H-2) | 300–500 |
| S6 | `redDiv x_∞ = x̄_∞` (H-3 step 1) | 50–100 |
| S7 | squeeze: `redDiv(div a) = div ā`, with flatness as a corollary | 150–250 |
| S8 | L3 assembly (`φ = a/b`, `φ̄ = ā/b̄`) | 150–300 |
| S9 | **review M-1:** L5's support facts by lying-over (`p ∤ lc(μ̃_P)`; the roots of `μ̄_P` are `x̄_A`) | 150–300 |
| S10 | **review L-2:** `redPlace A = single w̄_A 1` | 80–150 |

**Fallback (review L-1).** If S3 stalls, use local principalization at the contraction of each place of `C̄`, with
Krull's intersection theorem and minimal primes. It is exact, needs no degrees, and is still Hensel-free. Cost:
700–1,100 lines. It would make S3–S5 unnecessary.

**Risks checked before building:**
- **S3's PID instance:** added (`ZqPID.lean`).
- **H-2 step 3 on a mixed place:** passes. The test used `y² = x³ + x + 1` at `p = 5`, with `P` over `5x² + x + 1`
  of degree 4, for `m = 6, …, 9`. Dimensions are `2m − 4`, the reduction has full rank, both chart conditions hold,
  and two controls each fail exactly one condition. Details: `~/scratch/adr65/c5c3/h2/` and the review note's
  resolutions.

**Re-estimate of C5c-3.** Built so far: 1,185 lines. Remaining, S1–S10: 1,610–2,850. **Total: 2,800–4,000**, inside
§19.12's 2,000–4,000 estimate and under the 5,200 stop rule. If the fallback replaces S3–S5, the total is about
2,900–4,000.

### 19.25 C5c-3 progress: L3 proved; S9 is a decision (2026-12-16, for the lead)

**Built on `adr65-c5c2`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`; full `lake build` green.**

| id | Lean | file |
|---|---|---|
| S5 | `deg_redPlace_le`: `deg redPlace P ≤ deg P` for every place; parts (c) `red_mem_LSpace` (both charts), (d) elements of `redIdeal`/`redIdealInf` from polynomials, (e) `tight_le` (tightness below `div g + d·x_∞`), witness `exists_witness` | `RedS5c`, `RedS5d`, `RedTight`, `RedS5thm` |
| S6 | `redDiv_xInf`: `redDiv x_∞ = x̄_∞`; `redDiv` additive (`redDivHom`), `deg_redDiv_le` | `RedS6` |
| S7 | `redDiv_divOf_LamF`: `redDiv(div a) = div ā` for `a = Σ uⱼwⱼ`, `p`-integral, `ā ≠ 0` | `RedS7` |
| S8 | **L3 `redDiv_principal`**: `PrincipalRel C D 0 φ → ∃ φ̄, PrincipalRel C̄ (redDiv D) 0 φ̄` (`exists_primitive_scale`, `exists_LamF`) | `RedS8` |
| flatness | `deg_redPlace_eq`: `deg redPlace P = deg P` (S7's corollary, via S5 termwise) | `RedS10` |
| S10 | `redPlace_eq_single` (degree 1 ⇒ one place); `redPlace_rational`: a degree-1 finite `A` with `x_A ∈ ℤ_(p)` reduces to one finite place `w̄` with `x̄ − x̄_A ∈ w̄` | `RedS10` |

S10 is proved by degrees (flatness), not by the generators `m̄_A` of review L-2; identifying `w̄` by the `w̄ᵢ − w̄ᵢ(A)` as
well can be added when L4 fixes how it reads `Ā`.

**Size.** C5c-3 is 4,271 lines (`Red*.lean`, `ZqPID.lean`), against §19.24's 2,800–4,000 and the 5,200 stop rule.

**S9 (review M-1) is the open item, and costs more than its 150–300 estimate.** Per place `P` of `E`, L5 needs
(a) `p ∤ lc(μ̃_P)` and (b) every root of `μ̄_P` is `x̄_A`. Flatness and S10 give `redPlace P = deg P · Ā` for `P` in
`E`'s support, but not (a)/(b): the degree identities (S7 on `μ̃_P`) are sums over **all** places over `μ_P`, and
`P`'s conjugates in the fibre need not be in `E`. So the per-place lying-over argument is needed after all, and it
needs: `M = Λ/(Λ ∩ P)` as a ring integral over `ℤ_(p)[x]/(μ̃_P)` (and the chart-at-infinity copy); a descent from
`𝔽̄_p` to `𝔽_p` (`1 ∈ redIdeal P + (π̄)` over `𝔽̄_p` ⇒ a relation over `𝔽_p`, by independence of the `w̄ᵢ`, as S3's
`linearIndependent_extend`); and `Ideal.exists_ideal_over_prime_of_isIntegral`. For (b), each irreducible factor `π̄`
of `μ̄_P` over `𝔽_p` gives a place `w̄ ⊇ redIdeal P + (π̄)`, which must be `Ā`, so `π̄ = X − x̄_A` (`x̄_A ∈ 𝔽_p`).
Re-estimate: **450–800 lines**, total 4,700–5,100, close to the stop rule.

**Options.**
- (i) Build S9 now, in C5c-3.
- (ii) **Recommended:** close C5c-3 at L3 + flatness + S10, and move S9 to C5c-5, next to L5. §19.12 lists C5c-3 as
  "`redDiv` and its bridge lemma, L3", and (a)/(b) are best stated against L5's `normCoord`/`CheckI` once those are
  fixed. C5c-3's budget then ends at about 4,300 lines, and C5c-5's estimate grows by S9's 450–800.

**Decision (the lead, 2026-12-16): option (ii).** C5c-3 closes at L3, flatness and S10. S9 moves next to L5, because
(a)/(b) are per-place facts whose exact form depends on L5's `normCoord`/`CheckI`, and the lying-over argument they
need (above) was costed at 450–800 lines, which would bring C5c-3 close to its stop rule. **Correction:** the
recommendation above said "C5c-5", but §19.12's table puts L5 in **C5c-4** (C5c-5 is L8). S9 therefore joins
**C5c-4**: its estimate grows from 1,200–2,500 to **1,650–3,300**, with stop rule 3,250 → **4,290** (1.3× the upper
end, as for the other rows). C5c-2 and C5c-3 are gated together now.

### 19.26 C5c-4 design v1 (L4–L7 and S9; 2026-12-16, for the lead's sign-off)

**Scope.** L4, L5 with S9, L6 and L7's assembly, as §19.12 now lists. The headline `torsion_iff_red_C` is unchanged
(pinned at C5c-1, frozen sha256 `77974a1d…`). Every statement below is internal and unpinned. The draft
`~/scratch/adr65/c5c4/draft-v1-frozen/Draft.lean` (sha256 `efe4b382…`) compiles against `main` (`bab31e20` plus the
C5c-3 build) with `sorry` in the 8 proofs only, never in a statement.

#### 19.26.1 The statements and their routes

**L4 `eq_dA_of_rank` (F-S1 at `p`), stated over any perfect field `F` for an accepted curve `D`.**
- **Hypotheses.**
  - `TubeAt D B mc wA ξ a ε`: an internal Prop structure. `ε = Σ εᵢ(s)·wᵢ` is an idempotent of `O ⊗ F⟦s⟧` (the
    table at `ξ + s`), with `ε(0) ≠ 0` and `wᵢ·ε(0) = aᵢ·ε(0)`, and `x − ξ`, `wᵢ − aᵢ ∈ wA`.
  - The rank condition: `M_{(i,a),k} = [sᵏ] (ξ + s)ᵃ·εᵢ` (`(i, a) ∈ holoIdxC`, `k < d`) has trivial kernel.
  - `E ≥ 0` and `E ∼ d·wA` (`PrincipalRel D E (d·wA) φ`).
- **Conclusion.** `E = d·wA`.
- **Route.** A coordinate argument. It uses no residue theorem and no separable fibre:
  1. `f = φ⁻¹`-side, with `div f = E − d·wA`. `W = (x − ξ)ᵈ·f` lies in `O` and in `L(d·x_∞)`, so its coordinates
     `bᵢ` have `deg bᵢ ≤ d − δᵢ` (C5c-2's `LSpace_xInf_coords`). Hence `deg(xᵃbᵢ) ≤ d − 2`, and
     `[s^{d−1}] (xᵃbᵢ)(ξ + s) = 0`.
  2. `wA` is unramified, with residue field `F`. This follows from the rank-one fibre idempotent, which forces a
     one-dimensional local factor.
  3. CRT in `O/(x − ξ)ᵈ`, with idempotent `e_d` (1 at `wA^d`, 0 at the other `P^{d·e_P}`). Then
     `W ≡ ι(W)·e_d (mod (x − ξ)ᵈ)`. The reason: `W ∈ P^{d·e_P}` at the other places over `ξ`, where `f` is regular.
     This step replaces both Euler's identity (class P) and C5b's `J^{Nd}`.
  4. `ε mod sᵈ = e_d`. Both are idempotents with the same constant term, and idempotents lift uniquely along the
     nilpotent `(s)/(sᵈ)`.
  5. So `bᵢ(ξ + s) ≡ ι(W)·εᵢ (mod sᵈ)`, and `Σ_k M_{(i,a),k}·[s^{d−1−k}] ι(W) = 0`. The rank condition gives
     `ι(W) ≡ 0 (mod sᵈ)`, so `f` is regular at `wA`, hence constant, hence `E = d·wA`.
- **Size.** 700–1,200 lines.

**L4-C `eq_dA_red`: L4 on `C̄` at `Ā`.**
- **The tube.** `ε` is C5b's tube idempotent `ε₀` (`exists_tube_idem`, from `checkTube` and `checkSep`) mapped to
  `K̄⟦s⟧`.
- **The matrix.** `M` is `taylorC`'s reduction, by C5b's `map_taylorSer` (`σ(taylorC row) = (x_A + s)ᵃ·ε₀ᵢ`), which
  is where `hD` is used.
- **The rank condition** comes from `leftInvPK … d` (the class-C analogue of `hrank_of_leftInv`).
- `Ā` comes from S10.
- **Size.** 250–450 lines.

**S9a `lc_unit_of_affine` (review M-1 (a)).**
- **Statement.** If a finite place `P` has no part of `redPlace P` at infinity, the primitive generator `f` of
  `P ∩ ℚ[x]` has `p ∤ lc f`.
- **Route.** Lying-over at infinity.
  - `Λ∞/(Λ∞ ∩ Q)` is integral over `ℤ_(p)[t]/(f^rev)`. Gauss gives the contraction.
  - If `p ∣ lc f = f^rev(0)`, the prime `(p, t)` has a prime above it (`Ideal.exists_ideal_over_prime_of_isIntegral`).
  - Its residue field is algebraic over `𝔽_p`, so it embeds in `K̄`. This gives a ring hom `Ō∞ → K̄`, defined through
    the reduced table (`red_cert_inf`), that kills `redIdealInf P` and `t̄`.
  - Its kernel is a place at infinity in `factorsInf (redIdealInf P)`, so `P` has a part at infinity.
- **Size.** 300–500 lines.

**S9b `checkI_charpolyAt` (review M-1 (a) and (b), for every coordinate at once).**
- **Statement.** If `redPlace P = deg P · Ā` and `c ∈ O_(p)` has `c̄ − γ̄ ∈ Ā`, then
  `CheckI R (charpolyAt C P c) γ (deg P)`.
- **Route.**
  - By S9a, `M = Λ/(Λ ∩ P)` is finite over `ℤ_(p)[x]/(f)`, and that ring is free over `ℤ_(p)`. So `M` is free of
    rank `deg P`, and `c`'s characteristic polynomial on `M` is `charpolyAt` and is `p`-integral.
  - Every maximal ideal of `M/pM` gives a hom `Ō → K̄` that kills `redIdeal P`. Its kernel is in
    `supp redPlace P = {Ā}`, so `c̄ − γ̄` lies in every maximal ideal. It is therefore nilpotent, and the reduced
    characteristic polynomial is `(T − γ̄)^{deg P}`.
  - This replaces the review's per-factor argument for (b). One lemma serves `x` (γ = `x_A`) and `θ` (γ = `θ(A)`).
- **Size.** 400–700 lines.

**L5 `checkI_of_redDiv`.**
- **Statement.** From `redDiv E = d·Ā` with `E ≥ 0`: `E` is affine, and `CheckI R (normCoord C E c) γ d`.
- **Route.**
  - `E` affine: `redPlace w` at infinity is nonzero (flatness) and supported at infinity.
  - `redPlace P = deg P · Ā` for every `P` in `E`, by flatness and `redPlace ≥ 0`.
  - Then S9b, and a product over `E`.
- **Size.** 80–150 lines.

**L6 `leftInv_take`.**
- **Statement.** `leftInvPK R Lg (taylorC … g) g` gives `leftInvPK R (Lg.take d) (taylorC … d) d` for `d ≤ g`.
- **Why it holds.** `taylorC … d`'s rows are the first `d` entries of `taylorC … g`'s.
- The left inverse at `d` is computed from the witness `Lg` in the proof (rule 9c, §19.9). This is much cheaper than
  §19.7's B5-style route.
- **Size.** 50–100 lines.

**L7's steps and the assembly.**
- `red_mem_wA`: a `p`-integral `c` with `c − γ ∈ A` reduces into `Ā` shifted by `γ̄`. Instances: `x − x_A`,
  `wᵢ − aᵢ`, `θ − θ(A)`.
- `redDiv_rel`: `Ē ∼ d·Ā`, from L3, `hred` and S10.
- The assembly follows TorsionP's five steps with C5c-2's `exists_reducedC_deg`, which already gives `d ≤ g`, and
  ends with `ckPrime`.
- **Size.** 320–590 lines.

**Total.** 2,100–3,700 lines. The upper end is **above** §19.25's 1,650–3,300 (S9b's base change and `M`'s freeness
weigh more than the M-1 estimate assumed). It is under the stop rule of 4,290.

#### 19.26.2 Rule 9c table

| statement | witnesses (checked) | computed / problem data |
|---|---|---|
| L4 | `wA`, `ξ`, `a`, `ε` (checked by `TubeAt`); `φ` (by `PrincipalRel`) | `E`, `d` (from L7) |
| L4-C | `xA`, `a`, `ε`, `θ`, `η`, `L` (C5b's checks, `leftInvPK`); `wA` (by `hwA` against the computed `redPlace`) | the tube idempotent, the reduced matrix (in the proof) |
| S9a | `f` (by `hf`: it generates the computed contraction) | `redPlace P` (computed) |
| S9b, L5 | `u`, `c`, `γ` (by `hc`, `hcγ`); `wA` (by `hP`/`hred`) | `charpolyAt`, `normCoord`, `redDiv E` (computed) |
| L6 | `Lg` (by `leftInvPK` at `g`) | `Lg.take d` (computed) |
| L7 steps | as the headline (§19.9) | `E`, `d`, `a` from L2; `Ā` from S10 |

No sub-problem is supplied: `redPlace`, `redDiv`, `taylorC`, `charpolyAt` and `normCoord` are all computed from the
data and the witnesses.

#### 19.26.3 Adversarial instances, one or more per statement (machine-checked where marked)

Each row is an instance built to satisfy as many hypotheses as possible while the conclusion fails. It shows the
missing hypothesis is needed. The positive controls show that the hypotheses are not vacuous.

| statement | instance | hypothesis it violates | result | checked by |
|---|---|---|---|---|
| L6 | `Lg.take 3` with `g = 2` | `d ≤ g` | `leftInvPK` = false | `#guard` (AdvL6) |
| L6 | empty `L`; zero `L`; `L = [[5, −2]]` (≡ 0 mod 5); a non-integral entry | none (degenerate witnesses) | all rejected | `#guard` |
| L6 | `M = [[5],[5]]` (rank 0 mod 5) with a rational inverse `[[1/5, 0]]` | — (rank drops only mod `p`) | rejected | `#guard` |
| L6 | `L2.take 1` at `d = 1`; `L2` at `g = 2`; `[[1,0]]` for `[[1],[5]]` | positive controls | accepted | `#guard` |
| L4 | `y² = x³ + x + 1`/`𝔽_5`, `A = (0,1)`, `d = 2`, `E = (0,4) + (2,1) ∼ 2A`, `E ≠ 2A` | `hrank` (a `1 × 2` matrix) | conclusion false | PARI (`adv.gp`) |
| L4 | same curve, `d = 1`: `M = (ι_A(w₁*)(0)) = (1/(2y_A))`, a unit | positive control | `E ∼ A ⇒ E = A` (Abel) | PARI |
| L4 | `ε = 0`; `ε = 1` (both idempotent) | `TubeAt.ne_zero`; `TubeAt.rank_one` (`w₁·1 ≠ a₁·1` for `n ≥ 2`) | excluded | by inspection of the fields |
| L4 | `ε` the tube of another place `A'` over `ξ` | `TubeAt.w_mem` ties `a` to `wA` | excluded | by inspection |
| S9a | `μ = 5x² + x + 1` on `y² = x³ + x + 1`, `p = 5` (H-2's mixed place) | `haff` (one root has valuation `−1`) | `lc = 5 ≡ 0` | PARI |
| S9a | `μ = x² + x + 1`, `p = 5` | positive control | `lc` a unit, roots integral | PARI |
| S9b | `y² = x`, `A = (1,1)`, `p = 5`, `P₋ ∋ (6 + 2√5, −1 − √5)`, `c = y`, `γ = 1` | `hP` (`P₋` reduces to `(1, −1)`) | `charpoly(y) ≢ (T − 1)²` | PARI |
| S9b | the same `P₋`, `c = x` | `hP` | `charpoly(x) ≡ (T − 1)²` anyway: `hP` concerns the place, not one coordinate, so the lemma must hold for every `c` | PARI |
| S9b | `P₊ ∋ (6 + 2√5, 1 + √5)` | positive control (`hP` holds) | `charpoly(x) ≡ charpoly(y) ≡ (T − 1)²` | PARI |
| S9b | `x² − 2` at `p = 7` | `hP` (splits as `(T − 3)(T − 4)`) | no `γ` works | PARI |

`~/scratch/adr65/c5c4/adv/adv.gp` counts the checks it ran and passes only if all 12 ran and passed. Its first
version printed "ALL PASS" with 6 checks unparsed: gp skips a multi-line call. That is why the count is now part of
the check. Negative controls:
- a false `#guard` fails at its line;
- expecting 14 checks reports "12 of 14 ran";
- flipping one PARI check gives "1 FAILED".

#### 19.26.4 Degenerate settings (checklist item 2)

| setting | outcome |
|---|---|
| `p = 2` | excluded by `hp2` (as `ckPrime`) |
| `g = 0` | `holoIdxC = []`. L2's `1 ≤ d ≤ g` is empty, so L2 returns the principal branch. L4 and L6 are not reached |
| `d = g` | L6 with `take g` gives `Lg` itself. Test on `Cell` (`g = 1`) at the build |
| `D = 0`, `N = 1` | the principal branch of L2 |
| a place of `E` at infinity | L5 excludes it by flatness |
| a mixed place in `E` | excluded: `redPlace P ≤ Ē = d·Ā` is affine, then S9a |
| other points over `x̄_A` singular mod `p` | allowed. L4's CRT step needs only `f` regular there, not a separable fibre |
| `x_A = 0` | the amended `redPlace` omits the chart at infinity. S10 and `red_mem_wA` are unaffected |
| `Ā` ramified over `x` | excluded by `TubeAt` (a rank-one tube forces `e = 1`) |
| `ε`, `L` degenerate | §19.26.3 |

#### 19.26.5 Path coverage (checklist item 5)

L7's flow:
1. L2 gives either the principal branch, or `(E, d, a)`.
2. S10 and `red_mem_wA` give `Ā`.
3. `redDiv_rel` gives `Ē ∼ d·Ā`.
4. L6 gives `L_d`.
5. L4-C gives `Ē = d·Ā`.
6. L5 gives `E` affine and check (i) for `x` and `θ`.
7. `E ≠ d·A`, by reducedness.
8. `ckPrime`, with `k` (TorsionP's step 5).

Every branch lands in a lemma above. The end-to-end test remains C6's. At the build, the path test on `Cell`
(`D = (P) − (∞)` torsion) has `hred` supplied by hand, recorded as a stand-in (item 6, as §19.10).

#### 19.26.6 Failure sites (checklist item 7)

| failure site | excluded by |
|---|---|
| `Ē ≠ d·Ā` although `Ē ∼ d·Ā` | `eq_dA_of_rank`, `eq_dA_red` |
| no left inverse at `d < g` | `leftInv_take` |
| a point of `E` reducing to `x̄ = ∞` | `lc_unit_of_affine`, `checkI_of_redDiv` |
| check (i) fails for `x` or `θ` | `checkI_charpolyAt`, `checkI_of_redDiv` |
| `Ā` is not where `x̄ − x̄_A`, `θ̄ − θ̄(A)` vanish | `red_mem_wA` |
| `Ē ≁ d·Ā` | `redDiv_rel` |

`python3 scripts/check_failure_sites.py notes/decisions/0065-class-c.md --section "19.26 C5c-4 design v1" --draft
~/scratch/adr65/c5c4/draft-v1-frozen/Draft.lean`: `failure-site check passed (6 rows …)`, exit 0. Negative control:
renaming one cited lemma to `red_mem_wA_nosuch` gives `FAIL row … undeclared: red_mem_wA_nosuch`.

#### 19.26.7 Mutation table (checklist item 8)

C5c-4 adds no executable definition. `shiftPS` and `TubeAt` are noncomputable or Props, and L6's `Lg.take d` is used
inside a proof. The only executable check exercised is the existing `leftInvPK`, which §19.26.3's `#guard`s cover,
with their negative control. The shared harness therefore has nothing to mutate.
`scripts/mutate_common.py` has not been run. If the lead wants a table, the candidate spec mutates `leftInvPK`'s
copy in the draft against AdvL6's guards.

#### 19.26.8 Decisions for the lead

- **D-C5c4-1.** L4 by the coordinate/CRT argument, stated generically over a perfect field with the internal
  `TubeAt`. It needs no residue theorem and no separable fibre over `x̄_A`.
- **D-C5c4-2.** S9 as S9a (lying-over at infinity) plus S9b (`M` free, maximal ideals of `M/pM` are `Ā`). One lemma
  covers `x` and `θ`.
- **D-C5c4-3.** L6 by `take`. B5's determinant route is not needed.
- **D-C5c4-4.** The re-estimate is 2,100–3,700, against the recorded 1,650–3,300. The stop rule stays at 4,290.
- Nothing new is pinned. The headline and its body pins are unchanged.

### 19.27 C5c-4 design signed off (the lead, 2026-12-16); the mutation table

> C5c-4 design signed off: D-C5c4-1 (L4 coordinate route), D-C5c4-2 (S9a + S9b), D-C5c4-3 (L6 by first d rows),
> D-C5c4-4 (re-estimate 2,100–3,700, stop rule 4,290). Also run the proposed mutation spec (copy of leftInvPK vs the
> L6 guards). Merge §19.26 docs-only and build C5c-4.

**The mutation table (§19.26.7's proposed spec).**
- **Spec:** `~/scratch/adr65/c5c4/mut/mutants.json`.
- **Draft:** `MutDraft.lean`, a copy of `leftInvPK` as `leftInvPKc`, with `example : @leftInvPKc = @leftInvPK := rfl`
  so that the copy cannot drift from the library.
- **Tests:** `MutTests.lean`.
- **Command:** `python3 scripts/mutate_common.py mutants.json --root <worktree>`, under `heavy_run.sh --light`.

**First run:** 4 caught, 7 unexplained survivors (M1, M2, M4, M7, M8, M9, M11), exit 1.
- The 9 guards of §19.26.3 did not test any of the following:
  - extra or short rows;
  - a non-integral `M` with `L·M = 1`;
  - the second column or the second row.
- M7's first text (`== 0` on `K`) did not compile (no `BEq K`), so it was replaced by `pZeroK → pIntK`.
- **Seven rule-9b forgeries were added**, one per gap.

**Second run** (exit 0):

    BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.2 s, peak 4873 MB)
    M1 drop the row-count test: 1 #guard failures, 1 other errors -> caught
    M2 drop the row-length test: 1 #guard failures, 1 other errors -> caught
    M3 drop L's integrality: 1 #guard failures, 1 other errors -> caught
    M4 drop M's integrality: 1 #guard failures, 1 other errors -> caught
    M5 drop the identity's diagonal: 6 #guard failures, 1 other errors -> caught
    M6 identity off the diagonal: 6 #guard failures, 1 other errors -> caught
    M7 pZero to pInt (integral instead of zero mod p): 5 #guard failures, 1 other errors -> caught
    M8 only the first column: 2 #guard failures, 1 other errors -> caught
    M9 only the first row: 1 #guard failures, 1 other errors -> caught
    M10 transposed entry: 1 #guard failures, 1 other errors -> caught
    M11 row count at least N: 1 #guard failures, 1 other errors -> caught
    summary: 11 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], …

The "1 other error" in each mutant is the `rfl` check against the library's `leftInvPK`, which fails as intended
under mutation. The harness counts only `#guard` failures. The 16 guards become permanent tests of C5c-4
(`Test/Adr65C5c4.lean`), on `leftInvPK` itself.

### 19.28 C5c-4 built (2026-12-16): L4–L7, S9 and the headline proved

**Status.** Every C5c-4 statement of §19.26 is proved, and so is the headline `torsion_iff_red_C`. Its text is
byte-identical to the frozen C5c-1 copy (sha256 `77974a1d…`). The branch is `adr65-c5c4`. It is not gated: §19.12
gates C5c-2 to C5c-5 together, and the lead decides.

**What was built** (all under `Risch/GC/C5c/`, all imported from `Risch.lean`):

| statement | files | main declarations |
|---|---|---|
| L6 | `LeftInv` | `leftInv_take`, `leftInvPK_take`, `taylorC_take` |
| L7 steps | `RedA`, `RedL7` | `red_mem_wA`, `redDiv_rel`, `placeDeg_eq_one_of_surj` |
| S9a | `RedLat`, `RedHomK`, `RedS9a` | `lc_unit_of_affine` (Gauss at infinity, lying-over through the lattice ring) |
| S9b | `RedS9b`, `RedS9c` | `checkI_charpolyAt` |
| L5 | `RedL5` | `checkI_of_redDiv` |
| L4 | `RedL4a`–`RedL4f` | `TubeAt`, `exists_lambda`, `W_one_sub_epsO`, `taylor_identity`, `eq_dA_of_rank` |
| L4-C | `RedL4C`, `RedL4C2`, `RedL4C3` | `ker_of_leftInvPK_Kbar`, `tube_red`, `rank_red`, `eq_dA_red` |
| assembly | `RedTors`, `Torsion` | `torsion_of_L4` (L7 given L4 on `C̄`), `torsion_iff_red_C` |

**Departures from the frozen draft** (`draft-v1-frozen/Draft.lean`, sha256 `efe4b382…`). All of them are internal,
and every one weakens a hypothesis or splits a step:
- `eq_dA_red` drops the draft's unused `hn`, `hl` and `hp2`.
- `checkI_of_redDiv` takes `placeDeg C̄ Ā = 1` as a hypothesis (`hwA1`). The assembly discharges it with
  `placeDeg_eq_one_of_surj`.
- `checkI_charpolyAt` states `c̄ − γ̄ ∈ Ā` through `redK`, which is the same as the draft's reduction on `ℤ_(p)`.
- L7 is split in two. `torsion_of_L4` takes L4 on `C̄` as a hypothesis (`hL4`), and `torsion_iff_red_C` discharges
  it with `eq_dA_red`.
- L4's route is §19.26.1's. In the build, the CRT idempotent is `LamG (epsT ξ d ε)`, the truncated tube idempotent
  recentred at `ξ`, and its idempotence modulo `(x − ξ)ᵈ` is `epsO_idem`.

**The headline's pin** (trust base, **for the lead's sign-off before the gate**):
- `Test/Adr65Statements.lean` has a new section C5c4. It holds the frozen statement, checked against the library's
  proved `Risch.GC.C5c.torsion_iff_red_C` with `type_of% … = type_of% …` by `rfl` and with `#same_binders`.
- `scripts/test_adr65_statements.py` has 8 new PERTURB controls on that statement: `N = 0`, `k = 0`, `hred` at
  `D̄`, no `goodRedC`, no left inverse, the left inverse at `g + 1`, no discriminant condition, and no `p ≠ 2`.
- A scratch check outside the test file was also run (`~/scratch/adr65/c5c4/pin/PinCheck.lean`). It compiled the
  frozen file and the library and compared them with the same `rfl`, and it passed. Its perturbed copy (`2 ≤ N`)
  failed.

**Checks as run** (Lean runs under `heavy_run.sh --light scripts/capped.sh 16384`, with time limits):

| check | result |
|---|---|
| `lake build Risch` | green, 6344 jobs |
| `scripts/check_axioms.sh` | passed: 47,242 declarations, only `propext`, `Classical.choice`, `Quot.sound` |
| `#print axioms` on `torsion_iff_red_C`, `eq_dA_red`, `tube_red`, `rank_red`, `eq_dA_of_rank`, `ker_of_leftInvPK_Kbar` | `propext`, `Classical.choice`, `Quot.sound` |
| `sorry` in `Risch/GC/C5c/` | none |
| `check_imports.py` | passed |
| `check_lemma_map.py --text-only` | passed (rows RISCH-0065-48 to -52 added) |
| `Test/Adr65C5c4.lean` (L6's 16 guards, §19.27) | passes, 2.3 s, 4.40 GB peak |
| `Test/Adr65Statements.lean` with the new section | compiles |
| `scripts/test_adr65_statements.py` | passed: 2 positive, 118 negative controls (8 new) |
| `check_lemma_map.py` (full) | passed: 470 proved rows, 0 warnings |

**Size.** 3,178 library lines in 21 files (`RedS9a` 399, `RedS9c` 342, `RedS9b` 308, L4 and L4-C together 1,178).
There are 33 test lines, and about 70 trust-base lines are proposed. The estimate was 2,100–3,700 with a stop
rule of 4,290 (D-C5c4-4), so the build is within the estimate.

**Not yet done:**
- the lead's sign-off on the pin commit;
- the gate. §19.12 gates C5c-2 to C5c-5 together, but C5c-2 and C5c-3 are already on `main` (`688225cb`), so
  whether C5c-4 gates now or with C5c-5 is the lead's call;
- C5c-5 (L8, the Wronskian lemma).

There is still no end-to-end instance of the headline; it remains C6's (§19.11).

### 19.29 C5c-4 pin signed off (the lead, 2026-12-16)

> Pin commit 7da9fa98 approved. Gate C5c-4 now (C5c-2/3 already on main); C5c-5 gates on its own. Then design C5c-5
> (L8, the Wronskian lemma) for sign-off, with the adversarial-instance check.

### 19.30 C5c-5 design v1 (L8 and its application; 2026-12-16, for the lead's sign-off)

**Scope.** §19.8 narrowed completeness (a) to L4 plus a Wronskian lemma L8. C5c-5 is meant to supply what C6's
completeness consumes from L8: at a suitable rational `A`, `det M_g ≠ 0`, and so a left inverse mod `p` for all but
finitely many `p`. The draft is `~/scratch/adr65/c5c5/draft-v1-frozen/Draft.lean` (sha256 `7bd1a0cc…`). It
elaborates against the C5c-4 build, with `sorry` in the four proofs only. Nothing here is pinned.

#### 19.30.1 L8 is already in the library

§19.8 said that L8 is new. It is not: `Risch.AlgC.M2.wronskianD_ne_zero` (ADR 0058 part A, S3;
`Risch/AlgC/M2/Wronskian.lean`) is exactly the statement wanted, in any differential field of characteristic 0:

    wronskianD_ne_zero : (∀ c : L, c′ = 0 → c ∈ Set.range (algebraMap k L)) → (∀ c : k, (algebraMap k L c)′ = 0) →
      ∀ {g} (h : Fin g → L), LinearIndependent k h → wronskianD h ≠ 0

Its companion `det_taylorPS` turns a Wronskian into a Taylor determinant (column `k` scaled by `1/k!`). Both have axioms
`propext`, `Classical.choice`, `Quot.sound` (`#print axioms`, run today). There is also a power-series form,
`Risch.AlgC.M4.P7.det_wmat_ne_zero`. **D-C5c5-1:** L8 is cited, not rebuilt.

#### 19.30.2 The statements and their routes

**S11 `exists_branchC`.** At a rational `A` passing `checkPtA` with `D(x_A) ≠ 0`, `A`'s branch exists:
`∃ W, BranchSpec xA a W`.
- **Why it is needed.** C5b's `map_taylorSer` takes the branch as the hypothesis `hex`. Without the branch, `branchC`
  is 0 and `taylorC` is the zero matrix, so `det M_g = 0`.
- **Route.** Newton over `ℚ⟦s⟧` in the table algebra. The fibre algebra at `x_A` is étale (its trace form has
  determinant `D(x_A) ≠ 0`, as in C5b's B-J). So the character `wᵢ ↦ aᵢ` lifts uniquely, order by order.
- **Reuse.** C5b's `exists_tube_idem` lifts an idempotent over `ℤ_p⟦t⟧` (`hensel_zpt`). Over `ℚ⟦s⟧` the same lifting
  is the `s`-adic case.
- **Size.** 200–400 lines.

**S12 `const_of_deriv_eq_zero`.** On an accepted curve, `c′ = 0` implies `c ∈ ℚ`. This is `wronskianD_ne_zero`'s
first hypothesis.
- **Route.** A constant has order 0 at every place, by C3's `order_eps_deriv` (Trager's Lemma [2]). So `c` lies in
  `L(0)`. By C5c-2's `LSpace_xInf_coords` at `m = 0`, and `checkAccept`'s `δ₀ = 0`, `δᵢ ≥ 1` (`R2Accept.lean:45`),
  `L(0) = ℚ·w₀ = ℚ`.
- **Size.** 150–300 lines. C3 works on the `ℚ`-specific `Curve`, with GI-D6's local `Fact Monic` instance; the
  draft uses the same instance.

**L8-C `exists_nonWeierC`.** There is a nonzero `R ∈ ℚ[x]` such that every rational `A` passing `checkPtA` with
`R(x_A) ≠ 0` has `D(x_A) ≠ 0` and `detK (taylorC … (genusC δ)) ≠ 0`.
- **Route.**
  1. The `g` functions `f_{i,a} = xᵃ·wᵢ*` (`(i, a) ∈ holoIdxC`) are linearly independent over `ℚ`. The `wᵢ*` form a
     `ℚ(x)`-basis (the dual basis), and the `xᵃ` are distinct powers. So `W := Wr(f) ≠ 0` in `FF C`, by S12 and L8.
  2. A's branch gives an expansion `ε_A : FF C → ℚ((s))` with `x ↦ x_A + s` (S11). C3's chain rule `eps_deriv`, with
     `Xs′ = 1`, makes `ε_A` commute with the derivations. Row `(i, a)` of `taylorC` is `ε_A(f_{i,a})`, by the
     dual-basis formula `wᵢ* = Σ adj(T)ᵢⱼ wⱼ / D` that `taylorSer` already uses. So, by `det_taylorPS`,
     `det M_g = (∏ 1/k!) · [s⁰] ε_A(W)`.
  3. `[s⁰] ε_A(W) ≠ 0` off finitely many `x_A`. Write `W = P/q` and `W⁻¹ = P′/q′`, with `P, P′ ∈ O` and
     `q, q′ ∈ ℚ[x]`. If `q(x_A)·q′(x_A) ≠ 0`, both images are power series and their constant terms multiply to 1.
  4. Take `R := q·q′·D`. No norms and no resultants are needed, unlike class P's `exists_nonWeierP`.
- **Size.** 350–700 lines.

**L8-P `exists_leftInv_of_det`.** If `det M_g ≠ 0` over `ℚ`, there is an `N ≥ 1` such that every degree-one prime
`R` with `p ∤ N` has a left inverse: `∃ L, leftInvPK R L (taylorC …) g = true`.
- **Route.** `L := adj(M)/det M`. `N` is the numerator of `det M` times every denominator of `M`'s entries.
  `leftInvPK`'s checks are then identities over `ℤ_(p)`.
- **Size.** 150–300 lines. It is computable, but C6 has its own producer (`taylorC` computable, C6-8). This statement
  is the termination argument.

**Total: 850–1,700 lines** (§19.12 had 400–800, stop rule 1,040). The increase comes from S11, which §19.8 did not
see (C5b took the branch as a hypothesis), and from S12. **D-C5c5-4:** re-estimate to 850–1,700, stop rule 2,210.

#### 19.30.3 A finding for C6: a rational base point need not exist

L8-C says that non-Weierstrass rational points are generic **among rational points**. It does not say that there
are any, and there may be none:
- **The Fermat quartic `x⁴ + y⁴ = 1`.** Its rational points are `(±1, 0)` and `(0, ±1)` (Fermat, `n = 4`; cited,
  not machine-checked).
  - `(±1, 0)` are ramified over `x` (`F_y = 0`).
  - `(0, ±1)` are unramified but are hyperflexes, hence Weierstrass points: `det M_3 = 0` (checks A1, A2).
  - So no rational `A` passes HC9, in this model, at any prime.
- **`x⁴ + y⁴ + 1 = 0`** has no rational points at all (no real points; check A6).

Class P met the same problem with points over `NF(φ)` (`xAP`, `extTestP`). Class C is over `ℚ` only (D-C5-4), with
CK′ over the `Kᵢ` deferred as C6-7. This finding makes C6-7 necessary for class C's completeness, no longer optional
("if C6's R-B path needs it", §15.9).

**D-C5c5-2 (for the lead).** One of:
- **(i) Recommended:** C5c-5 is built over `ℚ` as drafted. C6's design either does C6-7 (`A` over a number field,
  2,000–5,000 lines in §15.9) or answers `unknown` when no rational base point is found, and states completeness only
  for curves that have one. That choice belongs to C6.
- **(ii)** State L8-C and S11 now over a number field `K ⊇ ℚ`, as `exists_nonWeierP` does. This is premature,
  because `taylorC`, `checkPtA` and C5b are `ℚ`-only, so the statements would have nothing to apply to until C6-7.

**D-C5c5-3:** L8-C's form is "`R ≠ 0` with `R(x_A) ≠ 0` ⇒ `det ≠ 0`", class P's form, not "every unramified `A`".
Check A1 shows that the stronger form is false.

#### 19.30.4 Rule 9c table

| statement | witnesses (checked) | computed / problem data |
|---|---|---|
| S11 | `xA`, `a` (by `checkPtA`) | the branch `W` (existence) |
| S12 | none | `c` (any element) |
| L8-C | `xA`, `a` (by `checkPtA`); `B`, `mc`, `δ` (by `checkAccept`) | `R` (existence), `taylorC` (computed) |
| L8-P | none | `N` (existence), `L` (existence; `adj/det` in the proof) |

No sub-problem is supplied. `taylorC`, `discB` and `genusC` are pinned definitions computed from the witnesses.

#### 19.30.5 Adversarial instances (machine-checked: `~/scratch/adr65/c5c5/adv/adv.gp`, sha256 `6d0b1405…`)

| # | statement | instance | what it shows | result |
|---|---|---|---|---|
| A1 | L8-C | Fermat quartic at `(0, 1)`: unramified, `det M_3 = 0` | "every unramified `A`" is false; `R(x_A) ≠ 0` is needed | ok |
| A2 | L8-C | same at `(0, −1)` | as A1 | ok |
| A3 | §19.30.3 | Fermat at `(1, 0)`: `F_y = 0` | its other rational points are ramified | ok |
| A4 | §19.30.3 | `y⁴ − 15/16` irreducible over `ℚ` | a fibre with no rational point (the number-field case) | ok |
| A5 | L8-C (positive control) | `y⁴ + x³ + xy − 1` at `(0, 1)`: unramified, `det M_3 ≠ 0` | the hypotheses are satisfiable | ok (3 checks) |
| A6 | §19.30.3 | `x⁴ + y⁴ + 1 > 0` on `ℝ²` | a curve with no rational point | ok |
| A7 | L8 | `W(1, x⁵) = 0` over `𝔽₅` | characteristic 0 is needed (L8 is applied over `ℚ` only) | ok |
| A8 | S11 | `s` is not a square in `ℚ⟦s⟧` (`y² = x` at `(0, 0)`) | `D(x_A) ≠ 0` is needed | ok |
| A9 | S11 (positive control) | `y² = x` at `(1, 1)`: branch with constant term 1 | the hypothesis is satisfiable | ok |

The run is guarded by a run count (12/12). Its negative controls both fire: flipping A1's expectation gives one FAIL,
and `NEXPECT = 11` gives `RUN COUNT WRONG`. The Taylor matrices use the canonical basis `h·dx/F_y`, `h ∈ {1, x, y}`.
HC9's rank does not depend on the basis of the holomorphic differentials, so the `wᵢ*` basis gives the same answer.

#### 19.30.6 Decisions for sign-off

- **D-C5c5-1.** L8 = `wronskianD_ne_zero`, cited, not rebuilt.
- **D-C5c5-2.** Over `ℚ` now (option (i)). The base-point gap goes to C6's design, with C6-7 now required (or an
  `unknown` exit).
- **D-C5c5-3.** L8-C in "generic `x_A`" form.
- **D-C5c5-4.** Re-estimate 850–1,700, stop rule 2,210.
- **Mutation spec.** None proposed: C5c-5 adds no executable definition. L8-P's witness `L` is the existing,
  mutation-tested `leftInvPK` (§19.27).

### 19.31 C5c-5 design signed off (the lead, 2026-12-16)

> C5c-5 design signed off: D-C5c5-1 (cite wronskianD_ne_zero), D-C5c5-3 (L8-C in R(x_A) ≠ 0 form), D-C5c5-4
> (850–1,700, stop rule 2,210). D-C5c5-2: build C5c-5 over ℚ as drafted; record in §19.30 and C6's deferred list that
> completeness for class C requires C6-7 (number-field base points), with the Fermat quartic examples as the reason,
> and that the intended plan is to build C6-7 rather than return "unknown" (final choice at C6's design with its
> cost). Merge §19.30 docs-only after C5c-4's gate, then build.

**Recorded:**
- **§15.9's C6-7 row** now says that C6-7 is required for class C's completeness. It gives the Fermat quartic examples
  (§19.30.3) as the reason, and records that the intended plan is to build C6-7, not to return `unknown`. The final
  choice is made at C6's design, with its cost.
- **D-C5c5-2** is decided as option (i): C5c-5 is built over `ℚ` as drafted.
- **§19.12's C5c-5 row** is now 850–1,700 lines, with a stop rule of 2,210 (D-C5c5-4).

### 19.32 C5c-5 built (2026-12-16): L8-C, L8-P, S11′, S12

**Status.** C5c-5 is built on branch `adr65-c5c5` (based on `adr65-c5c5-design`). It is not gated: per §19.29,
C5c-5 gates on its own, after C5c-4's gate. L8-C's statement is byte-identical (up to whitespace) to the signed-off
draft. Nothing is pinned.

**What was built** (under `Risch/GC/C5c/`, all imported from `Risch.lean`):

| statement | files | main declarations |
|---|---|---|
| L8 | none: cited (D-C5c5-1) | `Risch.AlgC.M2.wronskianD_ne_zero` |
| L8-P | `NonWeierP` | `exists_leftInv_of_det`, `exists_leftInv_of_detK`, `length_holoIdxC` |
| S11′ | `BranchA`, `BranchB`, `BranchC` | `chiA` (A's character on `O`), `epsA` (the expansion at `A`), `exists_branchC'` |
| S12 | `Consts` | `ratFunc_const`, `const_of_deriv_eq_zero` |
| L8-C | `NonWeierD`, `NonWeierI`, `NonWeierT`, `NonWeierW`, `NonWeierC` | `epsA_deriv`, `discB_ne_zero`, `linIndep_fHolo`, `branchC_eq_WA`, `detK_taylorC_mul`, `exists_nonWeierC` |

**L8-C's route as built.**
- `Wr := Wr(xᵃwᵢ*) ≠ 0` in `FF C`. This uses L8, S12, and `linIndep_fHolo`, which rests on `adj(T)` being invertible
  and on `holoIdxC` having no duplicates.
- `R := D·∏ⱼdⱼ·q₁·q₂`, where `q₁·Wr⁻¹ = Q₁(x, y)` and `q₂·F_y⁻¹ = Q₂(x, y)` (C3's `exists_biv`).
- At `A` with `R(x_A) ≠ 0`:
  1. `F_y(A) ≠ 0`, read through `χ_A`.
  2. Hensel gives `ε_A`.
  3. Every branch at `A` is `ε_A`'s (`branchC_eq_WA`, by `branchA_unique`). So `taylorC`'s rows are `ε_A(xᵃwᵢ*)`.
  4. `det M_g·∏k! = [s⁰]ε_A(Wr)`, which is nonzero because `ε_A(Wr⁻¹)` is a power series.

**Departures from the frozen draft** (`draft-v1-frozen/Draft.lean`, sha256 `7bd1a0cc…`). The first two correct
statements that were **false as drafted**. The checklist's degenerate-input row (item 2) missed both at design time.

- **L8-P gains `δ.length = n`.**
  - Without it the statement is false. For `n = 1` and `δ = [0, 2]`, `taylorC` has no rows (`detK [] = 1`) but
    `genusC δ = 1`.
  - `checkAccept` supplies the hypothesis, so L8-C's use is unaffected.
  - Permanent test: `Test/Adr65C5c5.lean`.
- **L8-P gains `R.Realizes σ`.**
  - A `DegOnePrime`'s `isInt` and `res` mean nothing without it. A prime whose `isInt` rejects everything admits no
    left inverse even of `[[1]]`.
  - Permanent test: `Test/Adr65C5c5.lean`. This matches every other use of `DegOnePrime` in the library.
- **S11 is built as S11′.**
  - Its hypotheses are "every basis denominator nonzero at `x_A`, and `F_y(A) ≠ 0`" instead of `D(x_A) ≠ 0`.
  - The route goes through the plane model's y-branch (`branchA_spec`) and the expansion `ε_A` on all of `FF C`,
    rather than Newton in the table algebra. L8-C needs `ε_A` anyway, for C3's chain rule.
  - S11′ proves less than §19.30's S11. Its only consumer is L8-C, whose `R` absorbs the extra conditions (`∏dⱼ`, `q₂`).
  - §19.30's form (étale fibre ⇒ branch, at a singular point of the plane model) is not built. Nothing consumes it.
- **S12's route changed; its statement did not.**
  - Instead of place orders (C3's Lemma [2]), the minimal polynomial over `ℚ(x)` has constant coefficients, so `c` is
    integral over `ℚ`.
  - C1's `const_of_integral`, with `accept_sound`, then puts `c` in `ℚ`.
  - It uses no places, and it needed a new lemma: the constants of `ℚ(x)` are `ℚ` (`ratFunc_const`).

**Checks as run** (Lean runs under `heavy_run.sh --light scripts/capped.sh 16384`, with time limits):

| check | result |
|---|---|
| `lake build Risch.GC.C5c.NonWeierC` | green |
| `#print axioms` on `exists_nonWeierC`, `exists_leftInv_of_det`, `exists_branchC'`, `const_of_deriv_eq_zero`, `branchC_eq_WA` | `propext`, `Classical.choice`, `Quot.sound` |
| `sorry` in the ten new files | none |
| L8-C's text against the frozen draft | identical (whitespace-normalized) |
| `Test/Adr65C5c5.lean` | passes, 2.3 s, 4.5 GB peak. Negative control: a flipped `#guard` and a flipped `example` both fail (2 errors) |
| `check_lemma_map.py --text-only` | passed (rows RISCH-0065-53 to -56) |
| `lake build Risch` | green, 6354 jobs |
| `check_imports.py` | passed (2293 files) |
| `scripts/check_axioms.sh` | passed: 47,330 declarations, only `propext`, `Classical.choice`, `Quot.sound` |
| `check_lemma_map.py` (full) | passed: 474 proved rows, 0 warnings |

**Size.** 1,103 library lines in 10 files, plus 37 test lines. The estimate was 850–1,700 with a stop rule of 2,210
(D-C5c5-4).

**Not yet done:**
- the gate itself, after C5c-4's;
- §19.30.3's finding, which stands for C6: C6-7 is required, and the intended plan is to build it.

### 19.33 C5c-5 departures approved (the lead, 2026-12-16)

> C5c-5 departures approved (L8-P's δ.length = n and R.Realizes σ, with their counterexamples as tests; S11's
> hypotheses; S12's proof). Gate C5c-5 after the docs merge. Add to the statement checklist's adversarial-instance item
> two standing probes: degenerate sizes (n = 1, empty lists, d > g, zero rows) and trivial witnesses (a
> checker/prime/certificate that rejects or accepts everything). Then the CG (genus 0) design.

The probes are added to CLAUDE.md's pre-sign-off checklist, item 2, on branch `checklist-probes` (docs only).

## 20. CG: genus 0, route R (design v1, 2026-12-16, for the lead's sign-off)

**Scope.** D-C2-G (§13.3) chose route R: no parametrization; genus 0 is handled by the general algorithm, and the
headline-level claim is that on genus-0 inputs the run never answers `notElementary` (nor refuses, nor `unknown`).
This design covers three things:
- what CG can prove before C6 exists;
- the §13.3 obligation (an audit of C5's and C6's hypotheses for silent `genus ≥ 1`);
- a gap the audit found.

The draft is `~/scratch/adr65/cg/draft-v1-frozen/Draft.lean` (sha256 `55b25ec9…`). It elaborates against
`adr65-c5c5` with `sorry` in the proofs only. The genus checks are in `Genus.lean` there (sha256 `d3e9d75b…`).

### 20.1 Survey

| what | genus 0 today | relevance to CG |
|---|---|---|
| C5c-2's `riemannC` (`Risch/GC/C5c/RiemannIneq.lean`) | `deg D + 1 − g ≤ ℓ(D)` on any accepted curve over any perfect field | at `g = 0`, every degree-0 `D` has `ℓ(D) ≥ 1`: the core of CG-2 |
| C5c-2's `exists_reducedC_deg` | at `g = 0` its second branch (`1 ≤ d ≤ g`) is empty | gives CG-2 too, but needs a degree-1 place; `riemannC` does not |
| C1's `checkAccept_map` (`R2Accept.lean:582`) | base change keeps `δ`, so it keeps `genusC δ` | CG-2 holds over every `Kᵢ` that C6-2's residue divisors live on |
| G0-Q, G0K, G0-F (ADRs 0009, 0012, 0031; `Risch/G0*`, about 5,900 lines) | checkers for explicit parametrization certificates | not used by route R; untouched |
| README, "Not covered" | "algebraic integrands on curves of genus 0" | changes only when C6 lands (D-CG-4) |

**Genus on the test curves of §13.4**, computed by C1's producer and checked by `checkAccept` (`Genus.lean`, `#guard`,
4.4 s):

| curve | `genusC δ` |
|---|---|
| `y² = x² + 1` (with ℚ-points) | 0 |
| `y² = −x² − 1` (no real points) | 0 |
| nodal cubic `y² = x³ + x²` | 0 |
| cuspidal cubic `y² = x³` | 0 |
| `y² = x³ + 1` (control) | 1 |

A forged `δ` claiming genus 0 for the control (every `δᵢ := 1`) is rejected by `checkAccept`. Negative control:
flipping either guard makes the file fail (2 errors). Lines (`n = 1`) are not class-C inputs (`Curve.Valid` needs
`2 ≤ n`); they go to the rational integrator.

### 20.2 The §13.3 obligation: where C5 and C6 assume `genus ≥ 1`

`grep -rn -i genus` over `Risch/GC/C5`, `Risch/GC/C5b` and `Risch/GC/C5c` finds no `1 ≤ genus` hypothesis. Row by row:

| statement | at `g = 0` | verdict |
|---|---|---|
| CK′ `ckPrime` (C5b), `torsion_iff_red_C` (C5c-4) | `hLg` is `leftInvPK R [] (taylorC … 0) 0`. `taylorC` is `[]` (CG-3) and the empty left inverse passes, so the hypotheses are satisfiable. The conclusion is then trivially true, because every `D` is principal | vacuous, not false (§10.6) |
| `exists_reducedC_deg` (C5c-2) | the second branch is empty | fine |
| `exists_nonWeierC`, `exists_leftInv_of_det` (C5c-5) | `detK [] = 1 ≠ 0`; the empty left inverse | fine |
| **C5b's data at all**: `checkPtA`, `checkTube`, `checkSep` need a **rational point `A`** | `y² = −x² − 1` has none | **the general path cannot run on it**, whatever the genus (§19.30.3). D-CG-2 avoids it |
| C6 (not designed) | C6's order search must not demand a prime or a base point at `g = 0` | D-CG-2 |
| C4b's residue-free exit (`notElementary` through C6-6) | needs "a residue-free `r` on a genus-0 curve has an algebraic antiderivative" | **the gap, §20.4** |

### 20.3 Statements (draft, internal, not pinned)

- **CG-1 `principal_of_mem_LSub`** (any genus, any perfect `F`, accepted curve).
  - **Statement.** If `deg E = 0`, `f ∈ L(E)` and `f ≠ 0`, then `PrincipalRel D E 0 f⁻¹`.
  - **Why.** `div f + E ≥ 0` has degree 0 (`deg_divOf`), so it is 0 (`eq_zero_of_deg_eq_zero`).
  - **Use.** Any nonzero vector of `L(E)` is an answer. C6's search for the logarithm's function is then plain
    linear algebra over the residues' field, with no completeness question beyond `ℓ(E) ≥ 1`.
- **CG-2 `principal_of_genus0`.**
  - **Statement.** If `genusC δ = 0` and `deg E = 0`, then `L(E) ≠ 0` and `E` is principal.
  - **Proof.** `riemannC` gives `ℓ(E) ≥ 1`; then CG-1.
  - **Scope.** No degree-1 place and no prime are needed. Over the `Kᵢ`, `checkAccept_map` keeps `δ`.
- **CG-3 `taylorC_genus0`, `leftInvPK_nil`.** The audit's vacuity facts above, as lemmas.
- **Not in CG: the corollary `integral_of_genus0`.**
  - Its text needs C6's run (`integrateMC`), which does not exist. Its shape stays as in §13.3.
  - It is to be drafted and pinned with C6's design, with this proof: on genus 0, C6 takes D-CG-2's path, and CG-2 makes
    the logarithmic part always succeed at `N = 1`.

### 20.4 The gap: residue-free integrands at genus 0

"Never `notElementary` at genus 0" must cover every `notElementary` exit, and C4b has one.
- **The exit.** If every residue of the Hermite remainder `r` is zero (C4a) and C4b's bounded system is inconsistent,
  the run answers `notElementary`.
- **Soundness is fine.** It is C6-6 (Liouville with zero residues), and needs no genus.
- **Completeness at genus 0 needs a new lemma:**
  - **CG-5.** On an accepted curve of genus 0, if every residue of `r dx` is zero, then some `w ∈ FF C` has `w′ = r`.
  - With C4b-S3, CG-5 shows that the system is always solvable there.
  - Mathematically, CG-5 says that differentials of the second kind on a genus-0 curve are exact (their space modulo
    exact ones has dimension `2g`).
- **What CG-5 needs.** None of the built machinery proves it:
  - Riemann's inequality gives only `ℓ(D) ≥ deg D + 1 − g`.
  - The dimension count needs `deg div(dx) = 2g − 2`, that is, the different (C2′ item 3, which D-C5c-4 left unbuilt
    because nothing consumed it).
  - Alternatively it needs a parametrization over `K̄`, where `ℓ(P) = 2` gives `t` of degree 1, but `[FF : K̄(t)] = 1`
    needs the degree formula for a general `t`, not just `x`.
- **A probe that supports the gap.** On `y² = x³ + 1` (genus 1), `dx/y` is holomorphic and not exact (§16.6, row 4).
  So CG-5 is false without `genusC δ = 0`, and the genus enters through the canonical degree.

**D-CG-3 (for the lead).** One of:
- **(i)** Build CG-5 through the different: holomorphic at the finite places means `r ∈ span_{ℚ[x]} wᵢ*` (Stichtenoth
  4.37), plus `deg div(dx) = 2g − 2`, then a dimension count at genus 0. **2,000–4,000 lines** (rough). This also gives
  the basis statement of §10.7 (a), which D-C5c-4 dropped.
- **(ii)** Build CG-5 through a parametrization over a finite extension: `t` from `L(P)`, the degree formula for `t`,
  partial fractions over `K̄(t)`, and a Galois trace back down. **1,500–3,000 lines** (rough). This is half of route P.
- **(iii) Recommended for now.**
  - **The corollary.** State `integral_of_genus0` (at C6) for genus-0 inputs **with a nonzero residue, or with C4b's
    system consistent**, and record CG-5 as an open obligation with a known-debt row. **[Correction, 2026-12-17, §28.8–§28.9: a nonzero residue alone does not avoid CG-5. Once the logs are subtracted, the second-kind remainder goes through C4b again, and at genus 0 that system is solvable only by CG-5. So the corollary takes CG-5 for the curve as a hypothesis (`CG5C`) until C6-9 discharges it.]**
  - **The run.** It is unchanged and sound (C6-6). On residue-free genus-0 inputs it answers `integral` whenever the
    system is solvable, and CG-5 says it always is, though unproved.
  - **The README** says exactly this.
  - **Follow-up.** Choose (i) or (ii) later, by cost, with C6's needs known.

### 20.5 Decisions for sign-off

- **D-CG-1.** CG builds CG-1, CG-2 and CG-3 over any perfect field: route R's mathematics, with no prime and no
  base point.
- **D-CG-2.** C6's run takes a genus-0 path. When `genusC δ = 0`, skip the order and torsion test (no prime search, no
  `A`). Compute `L(E)` for the residue divisor `E` and use any nonzero vector (CG-1). This is what makes genus 0
  complete on curves without rational points (`y² = −x² − 1`), which the general path (C5b's data) cannot handle.
  C6's design is to adopt it.
- **D-CG-3.** Option (iii) of §20.4, with CG-5 recorded as open, or (i) or (ii) if the lead prefers to close it now.
- **D-CG-4.** The README's genus-0 line changes when C6 lands, to the corollary's exact scope.
- **Estimate.** CG-1 to CG-3, 150–350 lines, plus the `Genus.lean` checks as permanent tests (about 60 lines). Stop
  rule 455. §13.4's 800–2,000 for route R included the corollary through C6, which moves to C6. Under (i) or (ii)
  add §20.4's figure.

### 20.6 Rule 9c and the standing probes (CLAUDE.md item 2, as added today)

| statement | witnesses (checked) | computed / problem data |
|---|---|---|
| CG-1 | `f` (by `f ∈ L(E)`, `f ≠ 0`) | `E` (C6's residue divisor) |
| CG-2 | none | `E`; `δ` by `checkAccept` |
| CG-3 | none | `taylorC`, `genusC` (pinned definitions) |

**Degenerate sizes.**
- `n = 1` is excluded by `Curve.Valid`.
- `E = 0`: CG-1 holds with `f` a nonzero constant.
- `deg E ≠ 0`: CG-1 is false without `hE` (`E` a single degree-1 place, `f = 1`), so `hE` stays.
- Empty `holoIdxC`: CG-3.

**Trivial witnesses.**
- A forged genus-0 `δ` is rejected by `checkAccept` (`Genus.lean`).
- `f = 0` is excluded by `hf0`.
- CG-2 has no witness.

**Positive controls.** The genus-0 curves of §20.1, including one with no rational point.

### 20.7 CG design signed off (the lead, 2026-12-16)

> CG design (§20) signed off as v1: CG-1–CG-3 as drafted; D-CG-2 (C6 takes a separate genus-0 path: skip torsion,
> compute L(E)); D-CG-3 (iii): state the genus-0 corollary for integrands with a nonzero residue or a solvable C4b
> system, and record CG-5 as known debt, noting that (i) (the different / canonical divisor, toward Riemann–Roch) is
> the preferred route, to be decided at C6's design. Build CG-1–CG-3 after C5c-5's gate.

**Recorded:**
- **CG-5** is known debt 51, with route (i) noted as preferred.
- **D-CG-2** joins C6's inputs. C6's design takes the genus-0 path.

### 20.8 CG built (2026-12-16): CG-1 to CG-3

**Status.** CG-1 to CG-3 are proved on branch `adr65-cg` (`Risch/GC/C5c/Genus0.lean`, imported from `Risch.lean`).
Their texts are identical to the signed-off draft (whitespace-normalized). There are no departures. CG-5 stays open as
known debt 51 (D-CG-3 (iii)). The genus-0 corollary and D-CG-2's path are C6's.

**Proofs.**
- **CG-1.** `div f + E ≥ 0` has degree 0 (`deg_divOf`), so it is zero (`eq_zero_of_deg_eq_zero`). Then
  `val_P f⁻¹ = exp(−E P)`.
- **CG-2.** `riemannC` gives `1 ≤ ℓ(E)`, so `L(E) ≠ ⊥`, and CG-1 applies.
- **CG-3.** From `length_holoIdxC` (C5c-5) and `leftInvPK`'s definition.

**Checks as run** (Lean runs under `heavy_run.sh --light scripts/capped.sh 16384`, with time limits):

| check | result |
|---|---|
| `lake env lean Risch/GC/C5c/Genus0.lean` | rc 0, no error, no `sorry` |
| `#print axioms` on the four statements | `propext`, `Classical.choice`, `Quot.sound` |
| texts against `draft-v1-frozen/Draft.lean` | identical |
| `Test/Adr65CG.lean` (§20.1's genus checks, the forged `δ`, CG-3 on `δ = [0, 1]`) | passes, 3.6 s, 4.4 GB peak. Negative control: a flipped guard fails |
| `lake build Risch` | green, 6362 jobs |
| `check_imports.py` | passed (2301 files) |
| `scripts/check_axioms.sh` | passed: 47,651 declarations |
| `check_lemma_map.py` (full) | passed: 479 proved rows, 0 warnings (rows RISCH-0065-57, -58) |

**Size.** 72 library lines and 36 test lines, against an estimate of 150–350 with a stop rule of 455.

**Not yet done:** the gate (the lead decides when). C6's design takes D-CG-2 and the corollary's text.

## 21. C6: the plan, C6-7 first (plan v1, 2026-12-16, for the lead's sign-off; no build)

**Scope of this section.** The lead asked for a plan for C6-7 (number-field base points) first, with three things
folded in:
- CG's corollary;
- D-CG-2's genus-0 path;
- known debt 51 (CG-5), by route (i), the different.

This is a plan. Each stage below gets its own design, with Lean texts, before it is built.

### 21.1 C6-7 is needed twice, and one port serves both

1. **Base points** (§19.30.3). A usable rational `A` need not exist. The Fermat quartic has only ramified or Weierstrass
   rational points, and `x⁴ + y⁴ + 1 = 0` has no rational point at all. A base point over a number field `K′` always
   exists: take a factor of the fibre at a generic `x_A` (L8-C's `R(x_A) ≠ 0`). So CK′ is needed over `K′`.
2. **Residue fields.** C6-2's residue divisors live on the curve base-changed to the residues' field `Kᵢ` (§15.9). Their
   torsion question is a question over `Kᵢ`, so CK′ is needed over `Kᵢ` whenever a residue is irrational, whatever
   the base point.

So C6-7 is **CK′ over a number field `K`** (`K = NF P`, as in ADR 0057), with the base point in an extension
`K′ = K(α)`. It is one port of C5's reduction chain. The torsion question moves from `K` to `K′` by base change and back
by norms:
- if `N·D` is principal over `K′`, then `[K′ : K]·N·D` is principal over `K`;
- conversely, principal over `K` stays principal over `K′`.

### 21.2 What is already generic, and what is ℚ-specific (measured)

| layer | over | evidence |
|---|---|---|
| GC/K (places, divisors, `L(D)`, `PrincipalRel`), C1's `checkAccept` and `checkAccept_map`, `AbsIrr` | any field `K` | ADR 0057 K0, D-C5c-1 |
| C5c-2 (Riemann, `exists_reducedC_deg`), L4 `eq_dA_of_rank`, CG-1/CG-2, C5c-4's `TubeAt`, `LamG` | any perfect field | C5c-2, C5c-4, CG |
| degree-one primes of a number field: `DegOnePrimeSystem (NF P)`, `degOnePrimeNF` (`find`, `realizes`, `cofinite`) | `NF P` | `Risch/NumField/ServiceNF.lean` |
| base change of curves and its irreducibility | `K → L` | ADR 0057 A.10 |
| **C5a** (`goodRedC`, the reduced certificate) | **ℚ** (`ZMod p` by `Rat` casts) | 1,158 of 1,579 lines in files naming ℚ-specific types |
| **C5b** (CK′ `ckPrime`: tubes over `ℤ_p⟦t⟧`, `σ : ℚ →+* ℚ_p`) | **ℚ** | 4,060 of 4,793 |
| **C5c** (`redCurve`, `redDiv`, lattices over `ℤ[x]`, S9, L4-C, L5, L7, C5c-5) | **ℚ** | 6,989 of 10,151 |

These figures are line counts of the whole files that name `Curve ℚ`, `MaxCert ℚ`, `DegOnePrime ℚ` or `ℚ_[p]`. They
are upper bounds on what the port touches. Many such files mix generic and ℚ-specific lemmas.

**The port's pattern** follows K0 (ADR 0057).
- Each ℚ definition gets its `K`-version over a degree-one prime `R : DegOnePrime K` with `R.Realizes σ`, `σ : K →+* ℚ_p`.
  The pieces map as follows:
  - `ℤ_(p)` becomes `{x | R.isInt x}`;
  - the `Rat` cast to `ZMod p` becomes `R.res`;
  - `σ_eq_cast` (any `ℚ →+* ℚ_p` is the cast) is replaced by `Realizes`.
- The ℚ statements become instances through `degOnePrimeQ`.
- **The pinned statements (`ckPrime`, `torsion_iff_red_C`) keep their ℚ texts.** They are re-proved as instances, so
  their pins do not change.

### 21.3 C6-7's sub-stages and estimates

| sub-stage | content | raw lines |
|---|---|---|
| C6-7a | C5a over `K`: `goodRedC_K`, the reduced certificate over `𝔽_p = ZMod p` via `R.res`, the reduced curve's instances | 800–1,600 |
| C6-7b | C5b over `K`: `ckPrime_K` (tubes over `ℤ_p⟦t⟧` through `σ : K →+* ℚ_p`; most of the tube algebra is already generic in the ring) | 2,000–4,500 |
| C6-7c | C5c over `K`: `redCurve_K`, `redDiv_K` (lattices over the `p`-integral subring of `K`), S5–S10, S9's lying-over at the local ring of `K` at `p`, L4-C, L5, L7: `torsion_iff_red_C_K` | 3,500–7,000 |
| C6-7d | base change of divisors and places to `K′ ⊇ K`, the norm descent (`N·D` principal over `K′` gives `[K′:K]·N·D` principal over `K`), and the torsion equivalence | 600–1,500 |
| C6-7e | the base point over `K′`: C5c-5 over `K` (L8-C, L8-P, S11′, S12), the fibre factor at a generic `x_A`, and the prime search's termination over `K′` (`degOnePrimeNF`'s `cofinite`, with `goodRedC_K`, the tube and separator checks, and L8-P) | 1,000–2,200 |
| **C6-7 total** | | **7,900–16,800** |

**This is far above §15.9's rough 2,000–5,000.** That figure predates C5c, which came in at about 10,000 lines. Stop
rule: +30% per sub-stage, as for every stage.

**Alternatives considered:**
- **(α) Tubes at `k` conjugate points over ℚ.**
  - Keep the curve over ℚ, take a base place `A` of degree `k` whose residue field `K′` has a split prime, and work with
    the `k` points `σⱼ(A)` over `ℚ_p`.
  - This is new mathematics: L2 along a degree-`k` place, and L4 with a `dk`-column Taylor matrix.
  - It does not cover irrational residues (item 2 of §21.1), so the port would still be needed. **Rejected.**
- **(β) The Witt-vector `ℚ_q`** (ADR 0057's recorded fallback). Not needed, because `degOnePrimeNF` already gives
  degree-one primes. **Rejected.**
- **(γ) Answer `unknown`** when no rational base point exists. This was rejected at D-C5c5-2's sign-off (the intended
  plan is to build C6-7), and it would leave irrational residues open anyway. **Rejected.**

### 21.4 Folded in: CG's corollary, D-CG-2's path, known debt 51

- **D-CG-2 (the genus-0 path), in C6's run.**
  - When `genusC δ = 0`, skip the order search and the torsion test.
  - For each residue divisor `Eⱼ` over `Kᵢ`, compute `L(Eⱼ)` and take any nonzero vector (CG-1).
  - CG-2 makes this complete over any `Kᵢ` (`checkAccept_map` keeps `δ`).
  - No prime, no base point, and no C6-7 is needed on genus 0.
- **CG's corollary `integral_of_genus0`**, drafted with C6's run.
  - **Statement shape.** `SC inp`, `genusMC inp = 0`, and (a nonzero residue, or C4b's system consistent) give
    `∃ a, integrateMC inp = .integral a ∧ a checks`.
  - **Proof.** D-CG-2's path with CG-2, and C4b-S3. Narrowed per D-CG-3 (iii).
- **Known debt 51 (CG-5), route (i), the different.** This becomes stage **C6-9**:
  - holomorphic at the finite places ⇔ `r ∈ span_{ℚ[x]} wᵢ*` (Stichtenoth 4.37);
  - `deg div(dx) = 2g − 2`;
  - CG-5 by a dimension count at genus 0.
  
  2,000–4,000 lines (rough). It also gives §10.7 (a)'s basis statement, and a step toward Riemann–Roch.
  - Nothing else in C6 consumes it. C6's soundness and its completeness for `g ≥ 1` do not need it (C4b-S3 is an iff).
  - If C6-9 is built before C6's headline is pinned, the corollary drops D-CG-3 (iii)'s narrowing.
  - **[Correction, 2026-12-17, §28.8–§28.9:]** the narrowed form itself also needs CG-5 (its nonzero-residue case
    reaches C4b's system on the remainder). C6c-1+2 states it with the hypothesis `CG5C`, which C6-9 discharges before
    C6c-7's pin.

### 21.5 C6 as a whole: order and sizes (§15.9's list, redone)

| stage | content (§15.9 item) | lines (rough) |
|---|---|---|
| C6a | number-field places and residue divisors (C6-1, C6-2), the computable `taylorC` (C6-8), generic over `K` | 2,900–6,500 |
| **C6b** | **C6-7** (§21.3) | **7,900–16,800** |
| C6c | the run `integrateMC`: Hermite (C3), residues (C4), residue-free (C4b), the log part (D-CG-2's path at genus 0; otherwise the order search over `𝔽_q` with §19.15's L9, then `N·D` principal by `L(N·D)` and CG-1, or not torsion by CK′ over `Kᵢ`/`K′`); the semantic links (C6-3, C6-4, C6-6); `completeOn_MC`; the genus-0 corollary | 4,000–8,000 |
| C6-9 (optional) | known debt 51 by route (i) | 2,000–4,000 |
| **total** | without C6-9 | **14,800–31,300** |

§7's row for C6 was 12,000–22,000. The increase is C6-7, measured against the built C5.

**Order.**
1. C6a and C6-7a can start in parallel: C6-7a needs no places.
2. Then C6-7b, C6-7c, C6-7d and C6-7e.
3. Then C6c.
4. C6-9 when the lead decides: before C6c's headline pin, to get the unnarrowed genus-0 corollary, or after it.

### 21.6 Decisions for sign-off

- **D-C6-1.** C6-7 by porting C5's reduction chain to a number field `K` (§21.2's pattern, K0's). The ℚ pins stay
  unchanged as instances. Alternatives (α), (β) and (γ) are rejected.
- **D-C6-2.** Base points over `K′ = K(α)`, from a fibre factor at a generic `x_A` (L8-C over `K`). The torsion question
  moves by base change and norm descent (C6-7d).
- **D-C6-3.** C6's re-sized estimate and the split C6a, C6b (= C6-7), C6c, C6-9, with stop rules at +30% per sub-stage.
  Each sub-stage gets its own design with Lean texts and the pre-sign-off checklist, including the two standing
  probes.
- **D-C6-4.** C6-9's timing (known debt 51): before C6c's headline pin, or after. **Recommended: after C6b, before C6c's
  pin**, because the different also serves §10.7 (a) and Riemann–Roch. That is the lead's call.
- **First design after sign-off:** C6-7a (C5a over `K`), the smallest and least coupled piece, to calibrate the port
  factor before C6-7b and C6-7c are re-estimated.

### 21.7 C6 plan signed off (the lead, 2026-12-16)

> Signed off: ADR 0065 §21 (dfb57421), D-C6-1, D-C6-2 and D-C6-3 as written. D-C6-4: agreed in principle (build C6-9
> after C6b, before C6c's headline is pinned); re-confirm once C6-7a has calibrated the port factor.
>
> Pin the descent step as its own statement in the C6b design: if n·D is principal over K' then [K':K]·n·D is
> principal over K. And pin the special-case reproofs of ckPrime and torsion_iff_red_C, so the ℚ pins are visibly
> unchanged.
>
> Next: merge the design docs (docs-only), let the CG gate run after the CG docs merge, then send the C6-7a design for
> sign-off.

**Recorded for C6b's design:**
- **The descent lemma is a pinned statement of its own:** if `n·D` is principal over `K′`, then `[K′:K]·n·D` is
  principal over `K`.
- **The ℚ reproofs are pinned:** `ckPrime` and `torsion_iff_red_C` as instances of their `K`-versions, with their
  existing pins unchanged, and a statement check that the instance and the pin agree.
- **D-C6-4** is to be re-confirmed after C6-7a.

## 22. C6-7a: C5a over a number field (design v1, 2026-12-16, for the lead's sign-off)

**Scope.** C5a's D1–D4 and S1–S3 (§17) with `ℚ` and the prime `p` replaced by a field `K` and a degree-one prime
`R : DegOnePrime K` (K0's interface, ADR 0057):
- integrality is `R.isInt` and the reduction is `R.res`;
- their meaning comes from `R.Realizes σ` (`σ : K →+* ℚ_p`);
- the prime search runs over a `DegOnePrimeSystem K`.

C5a's ℚ definitions and statements are unchanged. A new statement, S4, shows that the `K`-definition at K0's `Rp q`
*is* C5a's `goodRedC q`, so the C5a pins stand. C6-7a is also the calibration stage of D-C6-4: its measured size
against C5a's 1,579 lines gives the port factor for C6-7b and C6-7c.

**Draft.** `~/scratch/adr65/c67a/draft-v1-frozen/Draft.lean` (sha256 `429fbbcb…`). It elaborates against
`adr65-c6-design` with `sorry` in the four proofs only. The checks are in `Checks.lean` there (sha256 `065dd304…`).

### 22.1 Definitions (new; for sign-off, to be body-pinned at the build)

- **C6-7a-D1** `redRatK R r := if R.isInt r then some (R.res r) else none`. From it, `redPK`, `redLK`, `redMK`,
  `redM3K`, `redCK`, `redBK` and `redMCK` take C5a's shapes verbatim, with `redRat q` replaced by `redRatK R`.
- **C6-7a-D2** `goodRedCK R C B mc Bi mci δ`: the reduced data exist and pass `checkAccept` over `ZMod R.p` (C5a-D2's
  shape).
- **C6-7a-D3** `goodAt D m … b`: at the service's `b`-th prime `D.find b m`, `p ≠ 2` and `goodRedCK`. This replaces
  C5a-D3 `badBound`, which has no `K`-analogue: over `K` there is no `num`/`den` bound, and `cofinite` gives only
  existence.
- **C6-7a-D4** `primeSearchCK D m … fuel`: the least index `b < fuel` with `goodAt` (C5a's `searchFrom`).

### 22.2 Statements (internal; not pinned)

- **C6-7a-S1** (C5a-S1 over `K`).
  - **Statement.** Given `R.Realizes σ` and `checkAccept` over `K`, if every datum is `R`-integral (`AllInt`) and
    G1's nonvanishing list has unit leading coefficients at `R`, then `goodRedCK R … = true`.
  - G1's list is the denominators, `det(num)`, `lc(c.p)`, `w` for both certificates, and the nonzero `lowᵢ`'s
    leading coefficients.
  - **Route.** C5a's `checkAccept_red`, with `rc` replaced by the ring hom `R.res` on the `R`-integral subring
    (`Realizes`). The units' inverses are integral (`‖σ a‖ = 1`).
- **C6-7a-S2** (C5a-S2 over `K`).
  - **Statement.** `∃ b₀, ∀ b ≥ b₀, goodAt D m … b`.
  - **Route.** `cofinite` on the finitely many nonzero data and units, together with S1 and the service's `gt`
    (`p > 2` eventually).
- **C6-7a-S3** (C5a-S3 over `K`).
  - **Statement.** The search is sound (a returned `b` has `goodAt`), and it is total for enough fuel: `∃ fuel b, … = some b`.
  - **Route.** S2 and `searchFrom_spec`.
- **C6-7a-S4** (the ℚ instance).
  - **Statement.** `goodRedCK (Rp q) … = goodRedC q …`.
  - **Route.** `redRatK (Rp q) = redRat q`, since `Rp q`'s `isInt` is `den % q ≠ 0` and its `res` is `ratRes q`.
    Then pointwise through the shapes.

### 22.3 Checks run on the design (machine-checked, `Checks.lean`, 5.7 s)

The checks run on C1's certificate for `Ce1` (§11's test curve).

| # | check | what it shows | result |
|---|---|---|---|
| 1 | `goodRedCK (Rp q)` = `goodRedC q` at `q` = 3, 5, 7, 11 | S4 on real data | pass |
| 2 | `goodRedC` true at some of these `q` | S4's comparison is not vacuous (good case) | pass |
| 3 | `goodRedC` false at some of these `q` | the same (bad case) | pass |
| 4 | a junk prime (`isInt` accepts everything, `res ≡ 1`): `goodRedCK` is false | **standing probe, trivial witness.** S1's integrality and unit hypotheses hold for it, but its reduction fails. S1 needs `Realizes` | pass |

Negative control: flipping check 4 makes the file fail.

### 22.4 Pre-sign-off checklist

- **Item 1, rule 9c.**
  - `C`, `B`, `mc`, `Bi`, `mci` and `δ` are C1's checked witnesses.
  - `R` and the service `D` are checked through `Realizes` and the service's fields.
  - `b` and `fuel` are search indices.
  - The reduced data are computed. Nothing is supplied.
- **Item 2, degenerate settings, with the two standing probes.**
  - **Sizes.**
    - `n < 2` is rejected by `checkAccept`.
    - `fuel = 0` gives `none`; S3 is stated with `∃ fuel`.
    - `m = 0` is allowed: the service's `cong` asks nothing at `n = 0`.
    - Empty `δ` is rejected by `checkAccept`.
  - **Trivial witnesses.**
    - A junk prime is check 4.
    - A prime whose `isInt` rejects everything makes `redRatK` `none`, so `goodRedCK` is false. S1's hypothesis
      `AllInt` fails, so S1 is not falsified.
  - **Characteristic.** `K` has characteristic 0 in S1–S3 (`[CharZero K]`); `ZMod p` has characteristic `p`, as C5a's.
- **Item 3, honest inputs.** Checks 1–2: on good primes the `K`-definition accepts.
- **Item 5, path coverage.** C6-7a's consumers are C6-7b and C6-7c (the good prime for CK′ over `K`) and C6c (the
  search). Over ℚ, S4 hands C5a's existing path over unchanged.
- **Item 8, mutation table.** Not proposed: `goodRedCK` is a shape copy, and S4's equality check on real data (check 1)
  catches a mutated copy at the primes tried. A shared-harness spec can be added if the lead wants one.

### 22.5 Decisions for sign-off

- **D-C67a-1.** `K`-generic definitions beside C5a's, not replacing them. C5a's bodies and pins are unchanged; S4
  ties them together.
- **D-C67a-2.** No `badBound` over `K`. The search runs over the service's index with fuel, total by `cofinite` (S2/S3).
  How C6c's run supplies fuel (a bound from the existence proof, or the entry point's fuel argument) is decided in
  C6c's design.
- **D-C67a-3.** The estimate stays at 800–1,600 lines, stop rule 2,080. The measured size calibrates C6-7b and C6-7c's
  estimates before their designs (D-C6-4's re-confirmation).

### 22.6 C6-7a design signed off (the lead, 2026-12-16), with D-C67a-2 amended

> Signed off: ADR 0065 §22 (04e0168d). D-C67a-1 and D-C67a-3 as written.
>
> D-C67a-2, amended: no fuel. S2 plus the infinitude of degree-one primes gives ∃ a good index, and goodAt is
> decidable, so define the search with Nat.find on that existence proof. It is total by construction, and C6c has
> nothing to supply. Restate S3 as: the search's result is good (soundness) and is the least good index. Record in §22,
> as an unbuilt option, that a computable bound exists via norms of the denominators and of the nonvanishing list.
>
> Process: add a worktree-creation helper (or extend sync_build.sh) that links the shared .lake/packages
> automatically, and have CLAUDE.md point to it, so the Mathlib clone can't happen again.
>
> Build C6-7a after the CG gate, in the queue order you gave.

**D-C67a-2 as amended (replaces §22.1's D4 and §22.2's S3):**
- **C6-7a-D4** `primeSearchCK D m … hA := Nat.find (exists_goodAt D m hA)`.
  - `exists_goodAt` comes from S2: `∃ b, goodAt D m … b = true`.
  - The search takes the acceptance proof `hA`. It has no fuel and returns an index, not an `Option`.
- **C6-7a-S3.** `goodAt D m … (primeSearchCK …) = true` (soundness), and for every `b < primeSearchCK …`,
  `goodAt … b = false` (it is the least good index): `Nat.find_spec` and `Nat.find_min`.
- **Recorded unbuilt option.** A computable bound exists: past the largest prime dividing the norms `N_{K/ℚ}` of the
  data's denominators and of the nonvanishing list's elements, every degree-one prime is good. That is C5a's
  `badBound` with norms in place of numerators and denominators. It is not built, because `Nat.find` needs no bound.

### 22.7 C6-7a built (2026-12-16): D1–D4 and S1–S4; the port factor

**Status.** Built on branch `adr65-c67a`, together with the worktree helper (`scripts/new_worktree.sh`, its self-test,
and CLAUDE.md rule 13), which is in the same gate per the lead's instruction. Not gated yet.

**How it is built.**
- **A generic core.** C5a's reduction chain (`Risch/GC/C5/Red{Hom,Ops,Struct,Mod,Chain,Check,Accept}` and
  `checkAccept_red`) is ported once, over a **`RedData K Fk`**. A `RedData` is:
  - a subring `S` of `K` (the integral elements);
  - a ring hom `φ : S →+* Fk`;
  - a total map `ρ` that agrees with `φ` on `S`;
  - the local-ring property (an element of `S` with nonzero reduction has its inverse in `S`);
  - a computable membership test `isIn`.

  The result is `Risch/GC/C6/Red*.lean`. Most files ported by type substitution alone. The ℚ-specific points were few:
  - the leading-coefficient "unit" hypotheses (C5a used the numerator's cast; here `ρ (lc) ≠ 0`);
  - the inverse in `rc_mod_zero` (from `inv_mem`);
  - the `Rat` casts (now `ρ`).
- **The prime as a datum.** `RedData.ofPrime R hR` takes `S = σ⁻¹(ℤ_p)`, `φ = toZMod ∘ σ` and `ρ = R.res`.
- **The definitions.** D1–D2 are as signed off. `goodRedCK R = goodRedCG (ofPrime R hR)`, proved by case analysis
  on the five reductions, since two `match`es with the same text compile to different matchers.
- **C5a's files are unchanged**, and so are its pins (S4).

**Statements** (`Risch/GC/C6/Prime.lean`, `Search.lean`):
- **S1** `goodRedCK_of_units`;
- **S2** `goodAt_cofinite` (`cofinite_listK` on the data's coefficients and the units' leading coefficients; `p > 2`
  from `D.gt`);
- **D4** `primeSearchCK := Nat.find (exists_goodAt …)`, computable (D-C67a-2 as amended);
- **S3** `primeSearchCK_spec` (good and least);
- **S4** `goodRedCK_Rp`.

**Departure (internal, unpinned).** S1's `AllInt` is stated through the generic integrality predicates
(`IC ∧ IB ∧ IMC ∧ IB ∧ IMC` at `ofPrime R hR`), not as "every reduction is `some`".
- The two say the same thing. At the lead's request this is now proved: `allInt_iff` (`Risch/GC/C6/AllInt.lean`)
  states that `AllInt R hR C B mc Bi mci` holds iff every reduction `redCK`, `redBK`, `redMCK` is `some` (§22.2's
  draft text). So the departure changes the form, not the meaning.
- The predicate form is what S2 produces from coefficient lists.

**Checks as run** (Lean runs under `heavy_run.sh --light scripts/capped.sh 16384`, with time limits):

| check | result |
|---|---|
| `lake build Risch.GC.C6.Search` | green |
| `sorry` in `Risch/GC/C6/` | none |
| `#print axioms` on S1–S4 and `checkAccept_red` | `propext`, `Classical.choice`, `Quot.sound` |
| `Test/Adr65C67a.lean` (S4 on `Ce1` at 3, 5, 7, 11 with both outcomes; the junk-prime probe; `goodAt` over `degOnePrimeQ` against C5a at indices 1, 4, 10) | passes, 7.2 s, 4.4 GB peak. Negative control: the flipped junk guard fails |
| `scripts/test_new_worktree.sh` | passed: 1 positive, 4 negative controls. A helper that skips the link fails it |
| `check_lemma_map.py --text-only` | passed (row RISCH-0065-59) |
| `lake build Risch` | green, 6374 jobs |
| `check_imports.py` | passed (2313 files) |
| `scripts/check_axioms.sh` | passed: 47,924 declarations |
| `check_lemma_map.py` (full) | passed: 481 proved rows, 0 warnings |
| `scripts/ci_local/preflight.sh` | passed |

**Size and the port factor (D-C6-4's calibration).**
- **Size.** 1,597 library lines against an estimate of 800–1,600 (stop rule 2,080), plus 63 test lines.
- **Factor.** About 1.0× C5a's 1,579 lines: a direct port, with no bridge overhead.
- **Projection.** At about 1.0×, C6-7b lands near 4,000 lines (C5b's ℚ-specific 4,060) and C6-7c near 7,000 (C5c's
  6,989). Both are inside their estimated ranges (2,000–4,500; 3,500–7,000), at the upper ends.
- **Caveat.** C5b and C5c use `σ : ℚ →+* ℚ_p` more deeply than C5a uses `ℚ`, so the factor may rise there.
- **Optional follow-up (not debt).** The generic chain duplicates C5a's ℚ chain (about 1,210 lines). C5a's ℚ lemmas
  could become instances at a `RedData.ofQ q`, removing the duplication. That would rewrite C5a's proofs, not its
  statements.

**D-C6-4 (C6-9's timing) for re-confirmation:** the calibration supports the plan, with C6-9 after C6b and before
C6c's headline pin.

## 23. C6b (= C6-7): the pinned statements, and C6-7b's design (v1, 2026-12-16, for the lead's sign-off)

**Scope.** The lead's sign-off of §21 (§21.7) and of C6-7a (§22.7, note 2) asks for three things:
- the C6b design, with the descent step pinned as a statement of its own;
- the ℚ special-case reproofs of `ckPrime` and `torsion_iff_red_C`, pinned so that the ℚ pins are visibly unchanged;
- a check of whether C5b and C5c's `p`-adic arguments can be reused through the embedding `K ↪ ℚ_p` at a degree-one
  prime.

This section answers all three and designs C6-7b (C5b over `K`). C6-7c (C5c over `K`) and C6-7e (base points) get
their own designs.

### 23.1 Note 2: degree-one primes with `Realizes` are unramified, and C5b's arguments reuse through `σ`

- **Unramified for free.** A `DegOnePrime K` with `R.Realizes σ` has `σ : K →+* ℚ_[p]` with `R.isInt x ↔ ‖σ x‖ ≤ 1`.
  So the place is the pullback of `ℚ_p`'s valuation, and its completion embeds in `ℚ_p`. That completion contains
  `ℚ_p` (it is complete and contains `ℚ`), so it **is** `ℚ_p`: `e = f = 1`.
  - Every prime the service gives (`DegOnePrimeSystem K`, `realizes`, `cofinite`) is therefore an unramified
    degree-one prime.
  - **No restriction of the search is needed**, and C6-7a's `primeSearchCK` already ranges over exactly these primes.
- **C5b's `p`-adic arguments reuse through `σ`.**
  - C5b works in `ℚ_p`, `ℤ_p⟦t⟧` and `ℂ_p`. Its ℚ-dependence is in the inputs (`Curve ℚ`, `MaxCert ℚ`, `xA`, `a`, `θ`)
    and in `σ : ℚ →+* ℚ_p`.
  - The `M4` helpers it calls (`resPoly`, `embC`, `toZp`, `redPS`, `CheckI`, `charpolyAt`, `normCoord`, `orderAt`) are
    already generic over `K` (ADR 0057).
  - **Measured.** In C5b's 4,793 lines, `Rat`-specific arithmetic (`num`/`den`, casts, `Zq`) appears on about 23
    lines, in `BZ`, `Step1`, `RedInt`, `CTab`, `ZpTab` and `BJ2`. Everything else is the ℚ types, which a port
    replaces by `K`.
  - So C6-7b is a port by type substitution with `σ : K →+* ℚ_p`, plus those lines. **The expected port factor is
    about 1.0**, as C6-7a measured (§22.7).
- **C5c** (C6-7c) is more ℚ-bound: lattices over `ℤ[x]`, `Zq` and `σq`, `σ_eq_cast` in S9b, and lying-over at
  `ℤ_(p)`. C6-7a's `RedData` pattern applies (the `R`-integral subring in place of `Zq`). Its factor is estimated at
  1.0–1.3 (§23.5), to be confirmed in its design.

### 23.2 The descent step: already in the library, stronger than asked

- **The existing lemma.** `Risch.AlgC.M2.principal_of_baseChangeK` (ADR 0058 part B, M2-S7K, proved):
  - for number fields `K ⊆ K′` along `ι` (with `Algebra.IsAlgebraic ℚ K` and `FiniteDimensional ℚ K′`);
  - with `C′` the curve whose coefficients are mapped by `ι`, and `divBCK ι C C′` the divisor base change (M2-D12);
  - **a `K`-divisor whose base change is principal over `K′` is already principal over `K`**.
- **It is stronger than the lead's requested form.** The requested form needs `[K′:K]·n·D` principal over `K`; this
  lemma gives `n·D` itself.
- **The proposed pin, C6b-P1 `descent_nsmul`.**
  - **Statement.** If `n • divBCK ι C C′ D` is principal over `K′`, then `n • D` is principal over `K`.
  - **Proof.** `principal_of_baseChangeK`, plus the existing `divBCK_nsmul`
    (`Risch/AlgC/M2/RB/RBNotElemAux2.lean`: `divBCK (N • E) = N • divBCK E`). A corollary of about 20–50 lines.
  - The converse direction, used for the torsion equivalence, also exists: principal over `K` stays principal over `K′`
    (`divBC_principal`, `Risch/AlgC/M2/DivBCLin.lean`, for `ℚ → K`; its `K → K′` form is C6-7d's to check).
  - **Pins.** The statement is pinned in `Test/Adr65Statements.lean`, with a corollary pin of the lead's literal form,
    `[K′:K]·n·D` principal over `K`.
  - This replaces C6-7d's 600–1,500-line estimate with 50–400.

### 23.3 The ℚ special-case reproofs (pinned)

- **C6b-P2 `ckPrime_ofK`.**
  - **Statement.** Exactly `ckPrime`'s text (C5b-T1), name aside.
  - **Proof.** From `ckPrime_K` (C6-7b) at `K = ℚ`, through the ℚ-instances of the definitions:
    - C6-7a's `goodRedCK_Rp`;
    - `checkPtAK = checkPtA`, `checkTubeK = checkTube`, `checkSepK = checkSep`, `taylorCK = taylorC`, `discBK = discB`
      and `IsPlaceAK = IsPlaceA` at `K = ℚ`, each by `rfl` or by case analysis on a `match`, as `goodRedCK_eq_G`;
    - `σ` unchanged.
  - **Pin.** `type_of% @ckPrime_ofK = type_of% @ckPrime` by `rfl`, with `#same_binders`, in the statement check. So
    the ℚ pin is unchanged and visibly re-derived.
- **C6b-P3 `torsion_iff_red_C_ofK`.** The same for the headline (C5c-T1), at C6-7c's end. Its text is the frozen
  headline's (sha256 `77974a1d…`), checked by `rfl` against `torsion_iff_red_C`.

### 23.4 C6-7b: C5b over `K` (design)

**Definitions (new, for sign-off; body-pinned at the build).**
- `K`-copies of C5b-D1–D7, with names suffixed `K`, text-identical except `ℚ ↦ K`, at `R : DegOnePrime K`:
  `discBK`, `checkPtAK`, `IsPlaceAK`, `fibMulK`, `fibEK`, `checkTubeK`, `thetaAK`, `checkSepK`, `atAK`, `branchCK`,
  `taylorSerK`, `taylorCK`.
- `holoIdxC` and `genusC` do not mention the field and are reused.

**Statement.**
- **C6-7b-T1 `ckPrime_K`.** `ckPrime`'s text with `ℚ ↦ K`, `σ : K →+* ℚ_[R.p]`, `goodRedC R.p ↦ goodRedCK R`, and
  the `K`-definitions; plus `[CharZero K]`.
- Its proof is C5b's steps 1–6 (`ck_step1`, `ck_step234`, `ck_step56`, `disc_kernel5`), ported.

**D-C6b-1: how to port C5b's proof chain (for the lead).**
- **(a) Copies beside C5b** (C6-7a's pattern). C5b's files are untouched, and the `K`-copies live in
  `Risch/GC/C6/C5b/`. About **4,000–5,200 lines** (factor about 1.0 on C5b's 4,793), stop rule 6,760.
  - Lowest risk, because nothing signed off is edited.
  - The cost is a second copy of C5b's proofs.
- **(b) Generalize C5b in place.** C5b's lemmas take `K`. The ℚ definitions become wrappers (`def checkPtA … :=
  checkPtAK …`), whose body pins still pass by `rfl`. `ckPrime` becomes the instance.
  - About **1,500–2,800 lines of diff**, and no duplication.
  - But it edits signed-off C5b files (proof text, and the definitions' text though not their meaning), and C5c's uses
    of C5b lemmas may need small adjustments.
- **Recommended: (a).** It is consistent with C6-7a, keeps the ℚ pins visibly untouched (the lead's requirement), and
  its factor is already calibrated.
- **Optional follow-up for C5a and C5b together.** Deduplicate later by turning the ℚ chains into instances.

**Checklist preview (the full checklist goes with the Lean draft):**
- **Rule 9c.** C5b's table, with `K` for `ℚ`. Every witness is checked by the `K`-definitions; nothing is supplied.
- **Standing probes:**
  - degenerate sizes: `n = 1` is rejected by `checkAccept`; `d = 0` is excluded by `hd : 1 ≤ d`; an empty `ε` fails
    `checkTube`; and `L` versus `taylorCK` lengths (C5c-5's L8-P lesson) carry the hypotheses `ckPrime` already has;
  - trivial witnesses: the junk prime (C6-7a's probe) fails `goodRedCK`; a zero `ε`, a constant `θ` and an empty `L`
    are each rejected by their checks. These are to be machine-checked on `Ce1` over `K = ℚ` through the
    `ℚ`-instances, and over a quadratic field `NF P`.

### 23.5 C6b re-estimated (after C6-7a's calibration and §23.2)

| sub-stage | §21.3 | now | basis |
|---|---|---|---|
| C6-7a | 800–1,600 | built: 1,597 (+ `allInt_iff`) | §22.7 |
| C6-7b | 2,000–4,500 | **4,000–5,200** (option (a)); 1,500–2,800 (option (b)) | factor about 1.0 on C5b's 4,793 |
| C6-7c | 3,500–7,000 | **7,000–9,000** | factor 1.0–1.3 on C5c's 6,989 ℚ-typed lines; `RedData` for the lattices |
| C6-7d | 600–1,500 | **50–400** | descent and `divBCK_nsmul` already proved (§23.2) |
| C6-7e | 1,000–2,200 | 1,000–2,200 | unchanged |
| **C6-7 total** | 7,900–16,800 | **13,700–18,400** (option (a)) | |

The total stays near the upper end of §21.3 (the larger C6-7b and C6-7c, partly offset by C6-7d). Under (b),
C6-7b's figure drops by about 2,500.

### 23.6 Decisions for sign-off

- **D-C6b-1.** The porting option for C5b: (a) copies (recommended) or (b) in-place generalization.
- **D-C6b-2.** Pins:
  - C6b-P1 `descent_nsmul`, in the stronger form (`n·D` principal over `K`), plus the lead's literal `[K′:K]·n·D`
    form as a corollary pin;
  - C6b-P2 `ckPrime_ofK`, checked by `type_of%` `rfl` against `ckPrime`;
  - C6b-P3 `torsion_iff_red_C_ofK`, checked against the frozen headline, at C6-7c's end.
- **D-C6b-3.** No unramified restriction on the prime search (§23.1).
- **D-C6b-4.** Re-estimates per §23.5, with stop rules at +30% per sub-stage.
- **Next after sign-off:** the Lean draft of C6-7b's definitions and `ckPrime_K` (elaborated, `sorry` in the proof),
  with the full checklist, then the build.

### 23.7 C6b design signed off (the lead, 2026-12-16)

> Signed off: ADR 0065 §23 (C6b design). D-C6b-1: (a), copies beside C5b. Record the duplication as known debt: once C6
> is complete, consider redefining the ℚ versions as special cases of the K versions, with the existing pins checked
> by rfl. D-C6b-2: P1 in the stronger form (n·D principal over K, via principal_of_baseChangeK) plus the [K':K]·n·D
> corollary pin; P2 and P3 as written, with the type_of% rfl checks. D-C6b-3: agreed, no unramified restriction
> (Realizes into ℚ_p already forces e = f = 1). D-C6b-4: re-estimates accepted. C6-7c is the one to watch; report early
> if its factor goes past 1.3.
>
> The sign-off on C6-7b's definitions and ckPrime_K becomes final when the Lean draft elaborates after your gate, with
> the checklist and the probes over a quadratic field. Send me the results, then build.

**Recorded:**
- **Known debt 52:** the duplicated C5 chains (C5a in C6-7a, C5b in C6-7b, C5c in C6-7c).
- **C6-7c's port factor:** report early if it passes 1.3.

### 23.8 The C6-7b draft elaborates; checklist and probes over `ℚ(√2)` (2026-12-16)

**Draft.** `~/scratch/adr65/c67b/draft-v1-frozen/Draft.lean` (sha256 `c0b1f577…`, 178 lines). It is generated
mechanically from `Risch/GC/C5b/Defs.lean`, C5's `trM` and `ckPrime`'s text by `ℚ ↦ K`, with the suffix `K`. It
elaborates against `main` after C6-7a (`8c35af7c`), with `sorry` in the proofs only. It contains:
- the definitions `trMK`, `discBK`, `checkPtAK`, `IsPlaceAK`, `fibMulK`, `fibEK`, `checkTubeK`, `thetaAK`,
  `checkSepK`, `atAK`, `branchCK`, `taylorCK` and `InBK`;
- **C6-7b-T1 `ckPrime_K`**;
- **pin P2 `ckPrime_ofK`**, `ckPrime`'s text verbatim, with `example : type_of% @ckPrime_ofK = type_of% @ckPrime := rfl`
  **passing**;
- **pin P1 `descent_nsmul`** (the stronger form) and **`descent_nsmul_deg`** (the lead's `[K′:K]·n·D` form), stated
  against M2's `divBCK`.

**Probes over `ℚ(√2) = NF P₂`.** These are in `Probes.lean` (sha256 `674af974…`), machine-checked by `#guard`, 20 s
and 5.4 GB peak. They use the curves `Cc: y² = x² + 2` and `Ce: y³ + xy − x⁷ − 1` over `ℚ(√2)`, with C1's producer
over `K` and degree-one primes from `degOnePrimeNF P₂`.

| # | probe | kind | result |
|---|---|---|---|
| 1 | both curves have `K`-acceptance certificates that pass `checkAccept` | positive control | pass |
| 2 | `goodRedCK` holds at some of the service's primes (indices 10, 20, 30) for each curve | positive control | pass |
| 3 | a junk prime (`isInt` accepts everything, `res ≡ 1`) fails `goodRedCK` on both curves | **standing probe: trivial witness** | pass |
| 4 | `checkPtAK` accepts the point `(0, √2)` on `Cc`, which is **not rational** | positive control: a base point only over `K` | pass |
| 5 | `checkPtAK` rejects the perturbed `a = [1, √2 + 1]` | negative control | pass |
| 6 | `checkPtAK` rejects an empty `a` | **standing probe: degenerate size** | pass |
| 7 | the zero tube fails `checkTubeK` | **standing probe: trivial witness** | pass |

Negative control of the harness: flipping probe 4 and probe 3 makes the file fail (2 errors).

**Checklist (§23.4's preview, completed).**
- **Rule 9c.** C5b's table with `K` for `ℚ`. The witnesses (`xA`, `a`, `ε`, `θ`, `η`, `L`, `R`, `σ`) are checked by
  the `K`-definitions, `goodRedCK` and `Realizes`. `taylorCK`, `discBK` and `trMK` are computed. Nothing is supplied.
- **Degenerate sizes.** Probe 6; `n < 2` is rejected by `checkAccept`; `d = 0` is excluded by `ckPrime_K`'s `hd`;
  `L`'s shape is checked by `leftInvPK` (C5c-5's lesson).
- **Trivial witnesses.** Probes 3 and 7.
- **Path coverage.** `ckPrime_K` is consumed by C6-7c's `torsion_iff_red_C_K`, and through it by C6c. P2 hands
  `ckPrime`'s ℚ pin over unchanged.

**Build next** (the lead: "Send me the results, then build"): C6-7b by option (a), copies of C5b's proof chain in
`Risch/GC/C6/C5b/`, then `ckPrime_K`, then `ckPrime_ofK` (P2) with its statement-check pin, under the stop rule 6,760.

### 23.9 C6-7b built (2026-12-17): C5b over `K`, `ckPrime_K`, P1 and P2

**Status.** Built on branch `adr65-c67b`. Not gated yet. The trust-base diff (the statement check and its negative
control) awaits the lead's sign-off.

**How it is built (D-C6b-1 (a)).**
- **Mechanical port.** `Risch/GC/C6/C5b/` holds 23 copies of C5b's files that mention `ℚ`. They are generated by
  `ℚ ↦ K` in namespace `Risch.GC.C5b.OverK` (`~/scratch/adr65/c67b/portB.py`). The names get §23.4's suffix `K`
  (`renameK.py`), and the hand patches are recorded in `patches.py`. Three files were edited by hand after the port:
  `Defs`, `BZ2` and `Step5` (diffs in `manual-*.diff`). C5b's field-free files (`TabAlg`, `TabLin`, `FibSplit`,
  `TubeA`) are reused, not copied.
- **Audit of `ℚ`-only dependencies.** A Lean script lists every `Risch` constant used by C5b whose type mentions `ℚ`
  and has no `Risch.GC.K` twin. Outside C5b and C5 it finds only C4b's bound at infinity: `coord_bound`,
  `phiInf_eq`, `accept_facts`, `val_t_one`, `val_sig_le` and `bound_of_val`. These are copied as `InfBoundK.lean`
  (224 lines). C5's `goodRedC_sound` is not needed: `goodRedCK` is read directly. M4 is already generic over `K`.

**Departures from the ℚ copies.** No signed statement changes. The internal signatures do change.
1. **HC2 through `hR`.**
   - Over `ℚ`, integrality was "the denominator is a unit mod `p`", which holds under any `σ`. Over `K` it is
     `R.isInt`, read through `hR`.
   - `table_norm R hR` replaces `norm_le_of_den σ _ (table_den …)`.
   - So `tabZp`, `tabFp`, `psiHat`, `tabFib`, `ofL`, `chiHat` and the other definitions built on them take `hR`.
2. **Points `χ : O → ℂ_p` restricted to `K`.**
   - Over `ℚ`, `χ|_ℚ = embC σ` was automatic, because `ℚ →+* ℂ_p` is a subsingleton. Over `K` it is a hypothesis,
     `[Fact (χ.comp (algebraMap K O) = embC σ)]`, on each of the 7 binders of `χ`. It is used in `chi_algebraMap`,
     `charpolyAt_root_chi` and `chi_algebraMap_poly`.
   - The producer already gives it: BZ2's `exists_points` builds `χ` over `τ = embC σ`. So `points_data` returns it
     (`hPK`), and `le_orderAt_W` takes it.
3. **`exists_nat_mul_mem_intPoly`.**
   - Over `ℚ`, the product of the coefficients' denominators clears them. Over `K` there is no denominator.
   - `p^N` does it instead: `‖σ(p^N c_j)‖ = p^{−N}‖σ c_j‖ ≤ 1` once `Σ_j ‖σ c_j‖ ≤ p^N`. Same statement, new
     proof.
4. **Steps that used `ℚ`'s unique maps.** Six steps relied on `Subsingleton (ℚ →+* FF C)` or `eq_ratCast`:
   `xsub_eq`, `vInf_const_le`, `val_const`, Step1's `InB` coefficient, Step6's `hcoe`, and two steps in `BJ`. They
   become scalar-tower steps through `K → K[X] → O → FF C`, or `sigK_const`.
5. **Names.** §23.4's names are used, plus `trMK` and `InBK` as in the draft. `holoIdxC` is C5b's, as signed.
   - `taylorSerK` (§23.4's list) is C9's internal helper. Like `ℚ`'s `taylorSer` it is not pinned.
   - The definitions are text-identical to the frozen draft's (`c0b1f577…`) up to namespace qualifiers, checked by
     script.
   - So is `ckPrime_K`'s statement. The draft's `[CharZero K]` binder is the section's, in the same position.

**The pins.**
- **P2 `ckPrime_ofK`** (`OfQ.lean`). It is `ckPrime_K` at `K = ℚ`.
  - `goodRedCK_ofRealizes` (new): at `K = ℚ`, `goodRedCK R = goodRedC R.p` for every `R` that realizes an
    embedding. Here `σ = algebraMap`, `R.isInt` and `R.res` agree with K0's `Rp R.p`, and C6-7a's `redRatK_Rp`
    applies.
  - `IsPlaceA` is bridged to `IsPlaceAK` by `eq_ratCast`: `ℚ`'s two algebra instances on `FF C`, as C5b's own
    `xsub_eq` comment notes. The other definitions agree by unfolding.
  - `type_of% @ckPrime_ofK = type_of% @ckPrime` by `rfl`.
- **P1 `descent_nsmul`** (`Descent.lean`). It is `principal_of_baseChangeK` at `n • D` through `divBCK_nsmul`, with
  the field map and the cover built as in `TorsExtPK` (`exists_bcMapK`, `exists_place_overK`).
  - `descent_nsmul_deg` follows from it by `principalRel_nsmul`, so the lead's literal form is a direct corollary of
    the strong form.
  - Both statements are text-identical to the draft's.

**Checks run** (each under `scripts/heavy_run.sh --light scripts/capped.sh 16384`).

| check | result |
|---|---|
| `lake build` of each module, in dependency order | 26 modules ok |
| `lake build Risch` | 6,401 jobs ok |
| `check_imports.py` | passed |
| `sorry` scan of the new files | none |
| `#print axioms` on `ckPrime_K`, `ckPrime_ofK`, `descent_nsmul`, `descent_nsmul_deg` | `propext`, `Classical.choice`, `Quot.sound` |
| `Test/Adr65C67b.lean` (§23.8's 7 probes over `ℚ(√2)`, against the library) | pass, 21 s, 4.4 GB |
| its negative control (probes 3 and 4 flipped) | 2 errors |
| `Test/Adr65Statements.lean` with the new section | compiles, 8.6 s |
| the 10 new perturbations of `scripts/test_adr65_statements.py` | 10/10 caught; the binder-kind one by `#same_binders` only |

**Trust base, for sign-off** (lead, CLAUDE.md "Checker scripts").
- `Test/Adr65Statements.lean`, section `C6b`:
  - `ckPrime_K` and the 13 `K`-definition bodies (`rfl` against the draft's text);
  - `ckPrime_ofK`, checked against both the library and C5b's `ckPrime`;
  - `descent_nsmul` and `descent_nsmul_deg`.
- `scripts/test_adr65_statements.py`, 10 perturbations:
  - `ckPrime_K` without `p ≠ 2`, without `goodRedCK`, with `d = 0` allowed, with the left inverse at `d + 1`, and
    with `xA` implicit;
  - `checkTubeK` without the nonzero clause (the zero tube);
  - `checkPtAK` with `a₀ = 0`;
  - `ckPrime_ofK` with `n ≥ 1`;
  - `descent_nsmul` concluding `D`;
  - `descent_nsmul_deg` without `[K′:K]`.
- Commits `3e9816e5` and the follow-up below.
- **Follow-up (after the full negative-control run).** The first full run of `test_adr65_statements.py` failed:
  - the `ckPrime_ofK` copy repeated `ckPrime`'s text verbatim, so 9 of C5b's existing perturbation patterns occurred
    twice;
  - "ckPrime without HC8" also matched `ckPrime_K`'s identical `hDA` line, so it occurred 3 times.
- **Fix.** None of these weakens a check:
  - the P2 pin is now §23.3's form, `type_of%` `rfl` and `#same_binders` of the library's `ckPrime_ofK` against the
    pinned `ckPrime` copy, with no second copy of the text;
  - the HC8 entry gets one preceding line of context (`(thetaA C.n xA θ a) d)`), the same perturbation;
  - the "n ≥ 1" perturbation of the removed copy is replaced by "the P2 comparison against `ckPrime_K` at `ℚ`", which
    must fail.
- **Full run after the fix:** passed (2 positive, 128 negative controls).

**Mutation table** (checklist item 8). Not proposed, as for C6-7a. The 13 body pins (`rfl` against the signed text)
catch any change to a body, and the perturbations above show it for `checkTubeK` and `checkPtAK`.

**Size.**
- 4,609 library lines: 4,547 in `Risch/GC/C6/C5b/`, of which `InfBoundK` is 224 and `OfQ` 106, plus 62 in
  `Descent.lean`.
- Against the estimate of 4,000–5,200 (stop rule 6,760), that is a **factor of 0.96** on C5b's 4,793 lines. The 23
  copied sources were 4,150 lines.
- Plus 88 test lines and 187 trust-base lines.
- For C6-7c (the factor to watch is 1.3), C6-7b's ports measured about 1.0 again. The departures above were small:
  about 130 hand-edited lines.

**Next.** `preflight.sh`, the lead's sign-off on the trust-base diff, then the gate. After that, the C6-7c design with
its factor report.

## 24. C6-7c: C5c over a number field (design v1, 2026-12-17, for the lead's sign-off)

C6-7b is merged (`80e8a27e`, record `7d494242`). This section designs C6-7c: C5c over `K`, ending in
`torsion_iff_red_C_K` and the pin C6b-P3 `torsion_iff_red_C_ofK` (§23.3).

### 24.1 What C5c depends on, measured

- **Size.** C5c is 60 modules, 10,151 lines.
  - **17 modules (2,841 lines) are generic** and are reused unchanged:
    - `Riemann`, `RiemannCost`, `RiemannDiv`, `RiemannDivOf`, `RiemannIneq`, `RiemannRev` and `RiemannSpan`;
    - `Reduced`, `RedL4a`–`RedL4f`, `RedSandwich` and `RedTight`, which are over any perfect field `F`;
    - `RedCorr`, which is over Dedekind domains.

    A number field is perfect.
  - **The other 43 modules (7,310 lines) are ℚ-typed.** They are the port. §21.3 and §23.5 counted 6,989 by a
    coarser test; this section's factor is measured against the 7,310, module by module.
- **C5a's lemmas.** C5c uses 45 of C5a's declarations, chiefly `Zq` (235 uses), `goodRedC`, `σq`, `redMC`, `redB`,
  `redC`, `mem_Zq` and `PI`/`Lift`/`rPoly`. Each has a `RedData` counterpart from C6-7a (`goodRedCK_eq_G`, `redCG`,
  `rPoly q`, `PI q`, `Lift q`). The port uses `q = RedData.ofPrime R hR`, whose subring `S = σ⁻¹(ℤ_p)` takes the
  place of `Zq`, and whose `φ` takes the place of `σq`.
- **C5b's lemmas** come from C6-7b's `Risch.GC.C5b.OverK`.

**Where the ℚ-dependence is beyond type substitution.**

| C5c (ℚ) | where | over `K` |
|---|---|---|
| `Zq` is `ℤ` localized at `(p)`, hence a DVR (`ZqPID`: `isLocalization_Zq`, `isDiscreteValuationRing_Zq`) | `ZqPID`; the free-module step in `RedRank` (`Module.free_of_finite_type_torsion_free'`) | **new:** `S` is a DVR, by `IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization`: `p` is irreducible in `S` (`‖σ p‖ = 1/p`), and every `x ≠ 0` is `pᵏ·u` with `‖σ u‖ = 1`, so `u` is a unit of `S` (`RedData.ofPrime`'s `inv_mem`). Also `IsFractionRing S K`, `ker φ = (p)`, and `φ` onto `ZMod p` |
| `ringHom_Zq_eq`: every ring map `Zq → K̄` is `σq` (by the localization's universal property) | `RedHomK` | **new proof:** a ring map `S → K̄` kills `p`. Its kernel is a nonzero prime of the DVR `S`, so it is `𝔪 = ker φ`, and the map factors through `S/𝔪 = 𝔽_p`, whose maps to `K̄` are unique |
| `σ_eq_cast`, `norm_le_one_iff_Zq`, `zqToZp` (the `σ`-bridge) | `RedS9b` | **simpler:** `S` is defined through `σ`, so the bridge is `RedData.ofPrime`'s fields |
| `num`/`den` arithmetic (`Rat.den_mul_eq_num`, `Int.natAbs`, `Rat.divInt`) | `RedS9b`, `RedS9c`, `RedLattice`, `RedIneq`, `RedInf`, `BranchC`, `NonWeierC` (about 90 lines) | the `S`-valuation: clear denominators by `pᴺ` (as C6-7b's `exists_nat_mul_mem_intPoly`) |
| primitive generators over `ℤ` (`content`, `primPart`, `IsPrimitive`, Gauss's lemma) | `RedS9a`, `RedS9b`, `RedIneq` | the same over `S`, a UFD, with `NormalizedGCDMonoid S` from `UniqueFactorizationMonoid.toNormalizedGCDMonoid` (checked: the names exist at the pin) |
| **the `ℤ[x]`-lattice in C5c-D4** (`latQ`, `redIdeal`), reached from `Zq[x]` by clearing a denominator prime to `p` (`RedS5:175`, `RedA`, `RedS5c`, `RedS5d`, `RedS9a:346`, `RedIneq:107`) | the definition and 6 proofs | **the `S[x]`-lattice** (D-C67c-1). The clearing steps go away |

**Why the `ℤ[x]`-lattice cannot be kept (D-C67c-1).**
- Over ℚ, `Zq` is `ℤ` with denominators prime to `p` inverted. So a `Zq[x]`-lattice vector is `M⁻¹·c` with `c ∈ ℤ[x]ⁿ`
  and `p ∤ M`, and both lattices reduce to the same ideal.
- Over `K` this fails. An element of `S` such as `√2` (in `ℚ(√2)`) is not of the form integer/(integer prime to `p`).
  The basis `bᵢ` has coefficients in `K`, so `⊕ ℤ[x]·bᵢ` is not even closed under `S`.
- The lattice elements with `ℤ[x]` coefficients that vanish at a place over `x = √2` must vanish along the whole
  `ℚ`-conjugacy class of `x`. So `redIdeal` would reduce the norm of the place, not the place itself.
- So C6-7c-D4 uses coefficient vectors `c : Fin n → K[X]` all of whose coefficients are `R`-integral (`IntK`).

### 24.2 The definitions (new, for sign-off; body-pinned at the build)

These are in the draft `~/scratch/adr65/c67c/draft-v1-frozen/Draft.lean` (sha256 `6a62c70c…`, 142 lines). They are
C5c-D1/D4 with `ℚ ↦ K`, at `R : DegOnePrime K`. They use only `R.isInt` and `R.res`, never `σ`.
- **C6-7c-D1.** `redCurveK R C` and `redBasisK R B`. These are C6-7a's `redCK`/`redBK`, mapped to `K̄ = 𝔽̄_p` by
  `CM.mapC`/`CM.mapB`, with `default` on `none`, as `redCurve`/`redBasis`.
- **Helpers.**
  - `resKbar R r`, the coefficientwise `R.res`-reduction of `r ∈ K[x]` into `K̄[x]`, written as `C5.rPoly` is.
  - `IntK R c := ∀ i k, R.isInt ((c i).coeff k) = true`.
- **C6-7c-D4.**
  - `latQK`/`latKK` and `latQKi`/`latKKi`. These are `latQ`/`latK` with `c : Fin n → K[X]` and `resKbar` in place of
    the cast `ℤ[x] → K̄[x]`.
  - `redIdealK`, which is `redIdeal` with `IntK R c ∧` added to the spanning condition. `redIdealInfK` likewise.
  - `redPlaceK` and `redDivK`, which have the same text as `redPlace`/`redDiv`.
- `Kbar`, `factorsFin`, `factorsInf`, `placeDeg`, `Divisor.deg` and `genusC` are reused, since they are generic.
- `[CharZero K]` is a section variable, because `Place.val` needs `Algebra.IsSeparable (RatFunc K) (FF C)`.

### 24.3 The statements (for sign-off)

- **C6-7c-T1 `torsion_iff_red_C_K`.** `torsion_iff_red_C`'s text with `ℚ ↦ K` and `[CharZero K]`.
  - `goodRedC R.p` becomes C6-7a's `goodRedCK R`.
  - `checkPtA`, `discB`, `IsPlaceA`, `checkTube`, `checkSep` and `taylorC` become C6-7b's `K`-versions.
  - `redCurve`/`redDiv` become `redCurveK`/`redDivK`.
  - `σ : K →+* ℚ_[R.p]` with `hR : R.Realizes σ`, as in `ckPrime_K`.
  - It elaborates in the draft.
- **C6b-P3 `torsion_iff_red_C_ofK`.** `torsion_iff_red_C`'s text verbatim. In the draft,
  `example : type_of% @torsion_iff_red_C_ofK = type_of% @torsion_iff_red_C := rfl` **passes**.
  - **Proof plan.** `torsion_iff_red_C_K` at `K = ℚ`, plus these bridges:
    - `goodRedCK_ofRealizes` and the C6-7b `OfQ` equalities;
    - `redCurveK R C = redCurve R.p C` and `redBasisK`, from `redRatK_ofRealizes`;
    - **`redIdealK R = redIdeal R.p`** (and the same at infinity). `⊇`: `ℤ`-coefficients are `R`-integral, and
      `resKbar` agrees with the cast. `⊆`: C5c's clearing lemma (`RedS5:175`) writes an `IntK` vector as `M⁻¹·c`
      with `p ∤ M`; `M` is a constant, so it does not change `Place.val`, and it reduces to a unit;
    - the transport of the two instance binders along `redCurveK R C = redCurve R.p C`.

    This bridge is also the **semantic check of D-C67c-1**: at `K = ℚ` the `S[x]`-lattice gives exactly C5c's signed
    `ℤ[x]` reduction.
- **Pins** (trust base, for sign-off at the build, as at C6-7b):
  - `torsion_iff_red_C_K` verbatim, with `type_of%` `rfl` and `#same_binders`;
  - body pins on the 12 definitions of §24.2;
  - P3 as `type_of%` `rfl` and `#same_binders` against the pinned `torsion_iff_red_C` (no text copy, the lesson of
    `940b6027`);
  - perturbations: `redIdealK` without `IntK`; `redDivK` with `redPlace`'s chart condition dropped; the headline
    with `hred` at `N = 1`, without `goodRedCK`, and with `D`'s degree unrestricted; and P3 compared with
    `torsion_iff_red_C_K` at ℚ, which must fail.

### 24.4 Pre-sign-off checklist

- **Item 1, rule 9c.**

  | input | kind | how it is checked |
  |---|---|---|
  | `C`, `B`, `Bi`, `mc`, `mci`, `δ` | problem data | computed upstream (C1's producer over `K`); `checkAccept` |
  | `R`, `σ` | witnesses | `R.Realizes σ`; `goodRedCK` |
  | `xA`, `a`, `vA`, `ε`, `θ`, `θO`, `η`, `Lg` | witnesses | `checkPtAK`, `IsPlaceAK`, `checkTubeK`, `checkSepK`, `hθO`, `leftInvPK`, as in `ckPrime_K` |
  | `D`, `N` | sub-problem | `D` is C6c's (the divisor of the integrand's candidate); `hdeg`, `hN` |
  | `redCurveK`, `redDivK` | computed | from `C`, `B`, `Bi`, `D` and `R` (§24.2); nothing is supplied |

- **Item 2, degenerate settings.** These become machine-checked lemmas in `Test/`, at the build:
  - **`K = ℚ`:** P3 itself, and `redCurveK (Rp p) C = redCurve p C`.
  - **A junk prime** with `isInt ≡ false`: `redCurveK = default`, `redIdealK = ⊥` (no vector, not even `0`,
    passes `IntK`), and `goodRedCK = false` (C6-7a). It cannot `Realize` any `σ`, because `isInt 1` must hold.
  - **A junk prime** with `isInt ≡ true`: excluded by `hR`, since `‖σ (1/p)‖ = p > 1`.
  - **`IntK` rejects** the vector with coefficient `1/p` at `Rp p`.
  - **Degenerate sizes and trivial witnesses:** as `ckPrime_K` (C6-7b probes 3, 6 and 7, run against the same
    checks). `D = 0` makes both sides true (`k = 1`, `φ = 1`), which is honest. `N = 0` is excluded by `hN`.
- **Item 3, honest inputs.** C6-7b's probes 1, 2 and 4 (certificates over `ℚ(√2)` that pass) carry over. At the
  build, a `#guard` checks that `redCK R Cc` is `some` at the service primes used there.
- **Item 4.** Every stage below has a stated lemma. The definitions and statements are in the draft.
- **Item 5, path coverage.** `torsion_iff_red_C_K` is consumed by C6c, which discharges `hred` over `K̄` through C6-7d
  and C6-7e. The end-to-end test is C6c's, as at C5c.
- **Item 6.** No stand-ins.
- **Item 7.** There is no failure exit, since the headline is an iff. There is no failure-site table, as at
  C6-7a/b.
- **Item 8, mutation table.** Not proposed, as at C6-7a/b. The body pins catch any change of text. P3's bridge
  checks the meaning of the one definition that departs from a copy (D-C67c-1) against C5c's signed definition.

### 24.5 Build plan, estimate and checkpoints

The copies go in `Risch/GC/C6/C5c/`, namespace `Risch.GC.C5c.OverK`, beside C5c, as at C6-7b (known debt 52
extended). The 17 generic modules are imported, not copied.

| checkpoint | modules | ℚ-typed lines |
|---|---|---|
| **c-1** foundations | `S` is a DVR, plus the facts of §24.1's first rows (new, in place of `ZqPID`); `Defs`; `RedLattice`, `RedLat`, `RedRank`, `RedHomK`, `RedBasic`, `RedIntegral`, `RedInst`, `RedCompat`, `RedA` | 1,719 |
| **c-2** S5–S10 | `RedS5`, `RedS5c`, `RedS5d`, `RedS5thm`, `RedS6`–`RedS8`, `RedS9a`–`RedS9c`, `RedS10`, `RedIneq`, `RedInf` | 3,497 |
| **c-3** L4-C to L7 | `BranchA`–`BranchC`, `NonWeier*`, `Consts`, `Genus0`, `LeftInv`, `RedL4C`–`RedL4C3`, `RedL5`, `RedL7`, `RedTors`, `Torsion`; then P3 | 2,094 |

- **Estimate: 7,300–8,500 lines**, within §23.5's 7,000–9,000.
  - The base is 7,310 lines at factor about 1.0 (C6-7a 1.0, C6-7b 0.96).
  - Added: `S` is a DVR, plus the ring-map uniqueness, 200–400 lines; the `S`-content arguments, 0–150; P3's
    bridges, 250–450.
  - Removed: the ℚ-only bridge (`ZqPID`, `σ_eq_cast`, `zqToZp`), about 150; the clearing steps, 100–250.
- **Stop rule 11,700**, that is 1.3 × 9,000, the same rule as C6-7b's.
- **Factor reports.** At each checkpoint I report the ported lines ÷ the checkpoint's ℚ-typed lines, and **I report
  early if the factor at any checkpoint passes 1.3**, as the lead asked.
- **The main risk** is c-2's `RedS9a`–`RedS9c` (lying-over and Gauss's lemma, 1,049 lines, the densest `Zq` use: 144
  of the 235). If the factor goes past 1.3 anywhere, it will be there.

### 24.6 Decisions for sign-off

- **D-C67c-1.** The `S[x]`-lattice in `redIdealK`/`redIdealInfK` (`IntK`), in place of the `ℤ[x]`-lattice
  (§24.1). P3's bridge checks it against C5c-D4 at ℚ.
- **D-C67c-2.** Copies beside C5c in `Risch/GC/C6/C5c/`, with the 17 generic modules reused. Known debt 52 is
  extended to C5c.
- **D-C67c-3.** The proofs use `S` as `RedData.ofPrime R hR`'s subring. The definitions use only `R.isInt` and
  `R.res`.
- **D-C67c-4.** The estimate is 7,300–8,500, the stop rule 11,700, with checkpoints c-1, c-2 and c-3 and a factor
  report at each.
- **The statements and pins** of §24.2–§24.3.

### 24.7 Signed off (the lead, 2026-12-17)

> Signed off: ADR 0065 §24 (2f2367d7, 9ddddcf6; draft sha256 6a62c70c…): the 12 definitions, the headline
> torsion_iff_red_C_K, P3 with its rfl check, and D-C67c-1 to D-C67c-4. D-C67c-1 is a very good catch. Add a
> degenerate/adversarial test that makes the difference visible: a place over x = √2 (e.g. in ℚ(√2)) where the
> ℤ[x]-lattice reduction and redIdealK disagree, so a regression to the copied definition would fail a test. Merge §24
> to main as docs-only, then start checkpoint c-1. Report the factor at each checkpoint, and immediately if any passes
> 1.3.

**The adversarial test for D-C67c-1 (planned).**
- **Setting.** `K = ℚ(√2)`; the curve `Cc: y² = x² + 2` (defined over ℚ, so its basis is too); `P` the place at
  `(√2, 2)`; an odd service prime `p` at which `√2` is `R`-integral with `ξ = R.res √2 ≠ 0`.
- **The claim.**
  - `x − ξ ∈ redIdealK R Cc B (.inl P)`, from the `IntK` vector `(x − √2, 0)`.
  - `x − ξ` is **not** in the ideal spanned by the reductions of the `ℤ[x]`-vectors vanishing at `P` (the copied
    definition). Such a vector has rational coefficients, so it also vanishes at the conjugate place `P′` over
    `−√2`. Its reduction then vanishes at `P′`'s reduction over `x = −ξ ≠ ξ`, where `x − ξ` does not.
- **Phasing.**
  - The membership half goes in c-1. Under a regression to `ℤ[x]` coefficients it fails to elaborate.
  - The non-membership half needs the reduction machinery (`Place.val` under reduction, c-2), so it goes in c-3
    with P3, estimated at 150–300 lines.
- Both halves become permanent tests in `Test/`.

### 24.8 Checkpoint c-1 built (2026-12-17): factor 0.91

**Branch** `adr65-c67c`, commits `680ef2e4` and `628ba9ac`. The modules are in `Risch/GC/C6/C5c/`, namespace
`Risch.GC.C5c.OverK`.

**Two corrections to §24.5's plan.**
- **The checkpoints follow C5c's import order.** The import graph is not the grouping §24.5 assumed: `RedLat` imports
  `RedA`, which imports `RedS10`. The checkpoints are now prefixes of the import order:

  | checkpoint | ℚ modules | ℚ lines |
  |---|---|---|
  | c-1 | `ZqPID`, `Defs`, `LeftInv`, `RedInst`, `RedBasic`, `RedIntegral`, `RedLattice`, `RedIneq`, `RedInf`, `RedCompat`, `RedRank` | 2,174 |
  | c-2 | `RedS5`, `RedS5c`, `RedS5d`, `RedS5thm`, `RedS6`, `RedS7`, `RedS8`, `RedS10`, `RedA`, `RedLat`, `RedHomK` | 2,055 |
  | c-3 | `RedS9a`–`RedS9c`, `RedL5`, `RedL7`, `RedTors`, `RedL4C`–`RedL4C3`, `Torsion`; then P3 and the non-membership half of the §24.7 test | 1,906 |

- **The headline does not need `NonWeier*`, `Branch*`, `Consts` or `Genus0` (1,175 lines).** These are C5c-5's L8 (the
  Wronskian lemma). `Torsion` does not import them, and they are imported only by `Test/Adr65C5c5` and
  `Test/Adr65CG`. So the port base for `torsion_iff_red_C_K` is **6,135 lines**, not 7,310. Whether C6-7e (base
  points) needs L8 over `K` is C6-7e's question.

**c-1 as built: 1,979 lines against 2,174, a factor of 0.91.**

| module | lines | notes |
|---|---|---|
| `SDVR` | 175 | **new** (replaces `ZqPID`, 62 lines): `S = σ⁻¹ℤ_p` is a DVR (`ofHasUnitMulPowIrreducibleFactorization`, uniformizer `p`); `IsFractionRing S K`; `σS` onto, with kernel `p·S`; `ringHom_ZS_eq` (every ring map out of `S` into characteristic `p` factors through `σS`, shown by `x = n + p·y` without the DVR) |
| `Defs` | 86 | the signed definitions, **text-identical** to the frozen draft (`6a62c70c…`), checked |
| `LeftInv`, `RedInst`, `RedBasic`, `RedIntegral` | 366 | the generic sections stay in C5c's files; `RedIntegral` is written over any `RedData`, plus `redCK R = redCG (RedData.ofPrime R hR)` |
| `RedLattice` | 455 | `redK R := resKbar R`, which depends on `R` only, so `LamK`'s 170 call sites are unchanged; `resKbar_eq` gives the `rPoly` form; the `Div` section is new (`p`-divisibility through `σS`, `pᵏ·r ∈ S` through the valuation) |
| `RedIneq`, `RedInf` | 697 | **`exists_unit_content`** replaces ℤ's content/primitive part: scale by `p^(−v)` at the coefficient of largest `‖σ ·‖`. `redIdeal_ne_bot` and `exists_primitive_mem` use it, so no Gauss lemma over `S` is needed |
| `RedCompat`, `RedRank` | 200 | S3 (`exists_indep_reduction`) rewritten to clear denominators by `pᴺ` and lift residues through `σS` |

**The §24.7 adversarial test, membership half** (`Test/Adr65C67c.lean`).
- **The setting.** `K₂ = ℚ(√2)`, `Cc: y² = x² + 2`, any degree-one prime `R` with `R.Realizes σ`, and any finite place
  `v` over `x = √2`.
- **What it proves.**
  - The vector `(x − √2, 0)` is `IntK`. That `√2` is `R`-integral is proved, not computed: `‖σ √2‖² = ‖2‖ ≤ 1`.
  - The vector vanishes at `v`, and its reduction is `x − ξ` with `ξ = R.res √2` (`adv_mem`).
  - So `x − ξ ∈ redIdealK` (`adv_mem_ideal`).
- **Negative control.** `~/scratch/adr65/c67c/negctl/NegCtl.lean` restates C5c-D4's `ℤ[x]`-lattice over `K₂` and
  applies it to the test's vector. It fails to elaborate: "argument `cAdv` has type `Fin Cc.n → K₂[X]` but is
  expected to have type `Fin Cc.n → ℤ[X]`".

**Checks.**
- All 11 modules build.
- No `sorry`.
- `check_imports` passes.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for `isDiscreteValuationRing_ZS`,
  `ringHom_ZS_eq`, `exists_indep_reduction`, `redIdeal_ne_bot`, `redIdealInf_ne_bot`, `div_le_redDiv_aff` and
  `div_le_redDiv_inf`.

**Tooling.** `~/scratch/adr65/c67c/portC.py`, `patchesC.py` and `checkmarks.py`.

**The lead on c-1 (2026-12-17):**

> The c-1 negative control is a type error, which guards against regression but doesn't show the mathematical
> difference. The non-membership half at c-3 is the real demonstration: make sure it exhibits a concrete vector whose
> reductions differ between the ℤ[x]-lattice (norm) reading and redIdealK (place) reading. Excellent c-1: factor 0.91.

**Requirement for c-3.** The non-membership test must exhibit a concrete vector whose two readings differ:
- the ℤ[x]-lattice (norm) reading, where the vector vanishes at both `P` and `P′`;
- `redIdealK` (place), where it vanishes at `P` only.

`x − ξ` is the planned witness: it is in `redIdealK` at `P` (c-1), and it is not in the ℤ[x]-lattice's ideal, which
lies inside the ideal of `P′`'s reduction over `x = −ξ`.

### 24.9 Checkpoint c-2 built (2026-12-17): factor 1.00

- **Commit:** `9cdc220c`.
- **Modules:** `RedS5`, `RedS5c`, `RedS5d`, `RedS5thm`, `RedS6`, `RedS7`, `RedS8`, `RedS10`, `RedA`, `RedLat` and `RedHomK`.
- **Factor: 2,057 lines against 2,055.** `SDVR` grew by 8 lines (`res_zero`, `res_one`).
- **Cumulative after c-2: 4,044 lines against 4,229, a factor of 0.96.**

**Departures.**
- The `S[x]`-lattice removes C5c's integer-scaling steps (`exists_int_scale`: clear denominators by an integer `M`
  prime to `p`, then cancel `M`'s unit reduction):
  - in `RedS5c`, `RedS5d` and `RedA`, the `IntK` vector `u` itself is the lattice element;
  - the "unit constant" witnesses become `c = 1`.
- `exists_witness` (`RedS5thm`) takes c-1's `exists_primitive_mem` directly.
- `inv_q_not_mem` (`RedS8`) is `‖σ p⁻¹‖ = p > 1`.
- `ringHom_Zq_eq` (`RedHomK`) is c-1's `ringHom_ZS_eq`.

**Checks.**
- All 11 modules build.
- No `sorry`.
- `check_imports` passes.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for `deg_redPlace_le`, `ell_le_of_red`,
  `red_mem_LSpace`, `deg_redPlace_eq`, `redPlace_rational`, `red_mem_wA`, `redDiv_rel` and `ringHom_Zq_eq`.

**Tooling.**
- `portC.py` now classifies each declaration by `#check` (`sigs.py`): whether it takes `hR`, explicitly or
  implicitly. It adjusts call sites from that.
- It inserts `include hR in` where a proof uses `hR` but the statement does not.
- The script changed during the build, so re-porting an early module does not reproduce it byte for byte. The
  committed `.lean` files are authoritative, and each was compiled as committed.

### 24.10 Checkpoint c-3 built (2026-12-17): `torsion_iff_red_C_K` and P3 proved; factor 1.00

**Commits:** `d53648d5` (c-3 modules and the headline), then the P3 and test commit.

**c-3: 1,905 lines against 1,906, a factor of 1.00.** The modules are `RedS9a`–`RedS9c`, `RedL5`, `RedL7`, `RedTors`,
`RedL4C`–`RedL4C3` and `Torsion`.

**C6-7c in total: 6,232 library lines in 33 modules, a factor of 1.02 on the 6,135-line port base.** This includes the
new `SDVR` (183 lines) and the P3 bridge `OfQ` (283 lines). It is below §24.5's 7,300–8,500, because the L8 modules are
not needed (§24.8), and far below the stop rule of 11,700.

**The headline.**
- `Risch.GC.C5c.OverK.torsion_iff_red_C_K` is proved.
- Its type is the signed draft's: `example : type_of% @torsion_iff_red_C_K_draft = type_of% @torsion_iff_red_C_K :=
  rfl` passes, with the frozen draft's statement (`6a62c70c…`) compiled beside the library.
- It uses C6-7b's `ckPrime_K`.

**Departures in c-3 (the lying-over chain).**
- **Gauss's lemma over `S`, by reduction (`gauss_IntP`).** C5c used `ℤ`'s `IsPrimitive` and
  `dvd_of_fraction_map_dvd_fraction_map`. Over `S` it is shown directly:
  - if `f` is `R`-integral with nonzero reduction, `g = f·h` is `R`-integral and `h` is not;
  - then scaling by `p^(−v)` (`v` the valuation of `h`'s largest coefficient) makes both sides integral;
  - the left side then reduces to 0 and the right side to a product of nonzero polynomials over `K̄`.

  No GCD structure on `S` is needed.
- **"Primitive" is `IntP ∧ redK ≠ 0` throughout.** This holds for `exists_prim_gen` (c-1's `exists_unit_content`),
  `under_le_qX`, `isUnit_lc_of_X_mem` (now concluding `R.res lc ≠ 0`) and `lc_unit_of_affine`.
- **`RedS9c`'s monic generator** is `lc(f)⁻¹·f`, with `f` lifted to `S[x]` (`lift_of_IntP`); `inv_mem_Zq` is
  RedData's `inv_mem`.
- **The `σ`-bridges of `RedS9b`, `RedTors` and `RedL4C2`** (`σ_eq_cast`, `norm_le_one_iff_Zq`, `zqToZp`) become
  `SDVR`'s `mem_ZS` and `res_eq_σS`.

**P3 (`Risch.GC.C5c.torsion_iff_red_C_ofK`, `Risch/GC/C6/C5c/OfQ.lean`).**
- Its statement is `torsion_iff_red_C`'s text, and `type_of% … = type_of% torsion_iff_red_C` passes by `rfl`.
- The proof is `torsion_iff_red_C_K` at `K = ℚ`, through these steps:
  - `goodRedCK_ofRealizes` and `IsPlaceA → IsPlaceAK`, as in P2;
  - `redCurveK R C = redCurve R.p C` and `redBasisK R B = redBasis R.p B` (`redCK_ofRealizes`, from C6-7b's
    `redRatK_ofRealizes`);
  - **`redIdealK_eq_Z` and `redIdealInfK_eq_Z`.** At `K = ℚ`, on the same reduced curve, the `S[x]`-lattice ideals
    equal C5c's `ℤ[x]`-lattice ideals:
    - `⊇`: integer vectors are `R`-integral;
    - `⊆`: an `R`-integral vector times an integer `M` prime to `p` is an integer vector (C5c's `exists_int_scale`),
      `M` does not change `Place.val`, and it reduces to a unit.

    So `redDivK = redDivZ`, where `redDivZ` is C5c-D4 with the reduced curve and bases as parameters, and C5c's
    `redDiv` is `redDivZ` by `rfl`;
  - `hred_transport` moves `hred` along these equalities (every instance argument is a proposition).

**The §24.7 adversarial test** (`Test/Adr65C67c.lean`).
- **Membership half (c-1).** `x − ξ ∈ redIdealK` at a place over `x = √2`.
- **Non-membership half (c-3), the norm reading against the place reading.** The lead asked for a concrete vector
  whose two reductions differ:
  - `intPoly_vanish_dvd`: every `f ∈ ℤ[x]` vanishing at `√2` is a multiple of `x² − 2`.
  - `adv_norm_reading`: so every generator `(f, 0)` of the `ℤ[x]`-reading reduces to a polynomial vanishing at `x = −ξ`.
  - `adv_norm_vector`: the concrete vector `(x² − 2, 0)` lies in the `ℤ[x]`-lattice, vanishes at `x = √2`, and
    reduces to `(x − ξ)(x + ξ)`.
  - `adv_place_reading`: the place reading's `x − ξ` is nonzero at `−ξ` for `p ≠ 2`.
- **Limit, stated plainly.**
  - The non-membership is proved for the generators `(f, 0)`, for every accepted basis `B`.
  - The full statement `x − ξ ∉` the `ℤ[x]`-lattice's ideal needs `B` to be defined over `ℚ`, so that a vanishing
    integer vector is Galois-stable. That holds for the producer's certificate for `Cc`, but proving it would
    evaluate the producer in the kernel (ℚ arithmetic, so gcds).
- **Negative control.** `~/scratch/adr65/c67c/negctl/NegCtl2.lean` asserts the place reading at `ξ` in place of
  `−ξ`. It fails (1 error).

**Checks.**
- All modules build; no `sorry`; `check_imports` passes.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for `torsion_iff_red_C_K`,
  `torsion_iff_red_C_ofK`, `redIdealK_eq_Z`, `redIdealInfK_eq_Z`, `gauss_IntP`, `lc_unit_of_affine` and
  `torsion_of_L4`.
- Lemma-map rows RISCH-0065-62 (`torsion_iff_red_C_K`) and RISCH-0065-63 (P3) added; the text-only check passes.

**Trust base, for sign-off** (`Test/Adr65Statements.lean`, section `C6c`, and `scripts/test_adr65_statements.py`).
- **The pins**, as §24.3 specified:
  - `torsion_iff_red_C_K` in the signed draft's text, with `type_of%` `rfl` and `#same_binders`;
  - body pins on the 12 definitions of §24.2;
  - P3 as `type_of%` `rfl` and `#same_binders` against the pinned `torsion_iff_red_C`.
- **Six new perturbations:**
  - `redIdealK` without `IntK`;
  - `redPlaceK` with the chart condition dropped;
  - the headline with `hred` at `N = 1`;
  - the headline without `goodRedCK`;
  - the headline with `D`'s degree unrestricted;
  - P3 compared with `torsion_iff_red_C_K` at ℚ, which must fail.

**The lead's decision (2026-12-17):**

> Decision: gate C6-7c with the adversarial test as is. State in the test file and §24.10 exactly what it shows:
> generators (f, 0) for every basis, not the full ideal. Record full non-membership (option (a), B₀ = {1, y},
> ~400–700 lines) as known debt, low priority, taking the next free number from main at merge time. Trust-base diff
> signed off (C6c section pins, the 12 body pins, P3 by rfl, the six perturbations), conditional on the full
> negative-control script passing. When it does, gate adr65-c67c.

**Recorded.**
- **What is shown.** The adversarial test's non-membership half shows the difference on the generators `(f, 0)`,
  for every accepted basis. It does **not** show non-membership in the full `ℤ[x]`-lattice ideal. The test file's
  docstring says so.
- **Known debt 55** records the full non-membership: option (a), `B₀ = {1, y}`, about 400–700 lines, low priority.

## 25. C6-7d and C6-7e as one stage: descent's remainder and base points over `K′` (design v1, 2026-12-17, for the lead's sign-off)

C6-7c is merged (`c74d3294`, record `8fe7e678`). The lead asked for one design covering two sub-stages, as a single
stage if it stays small:
- **C6-7d:** what is left of the descent, given that `descent_nsmul` is already proved;
- **C6-7e:** base points over `K′` from a fibre factor at a generic `x_A` (D-C6-2), and whether L8 is needed over
  `K`.

It stays small enough for one stage, **C6-7de**, with one decision on scope (D-C67de-2). The Lean draft follows
sign-off of the scope, as at C6-7b.

### 25.1 What already exists (surveyed on `main`, `8fe7e678`)

- **Base change keeps principal divisors principal, for a general `ι : K →+* K′`.**
  - `principal_divBCK` (`Risch/AlgC/M2/RB/RBNotElemAux2.lean`), with `divBCK_nsmul` in the same section.
  - Its inputs come from `exists_bcMapK` (`RB/BCK.lean`) and `exists_place_overK` (`RB/PlaceOverK.lean`, which needs
    `Algebra.IsAlgebraic ℚ K′`).
  - `Risch/GC/C6/Descent.lean` already assembles this pattern.
- **Descent: `descent_nsmul` (C6b-P1).** If `n·divBCK ι C C′ D` is principal over `K′`, then `n·D` is principal
  over `K`.
- **Principal divisors have degree 0**, on any accepted curve over a perfect field (`deg_divOf`,
  `Risch/GC/C5c/Reduced.lean`).
  - So no lemma "base change preserves degree" is needed (none exists): if `k·D′` is principal, then `deg D′ = 0`.
- **An accepted curve stays accepted under any `φ : K →+* L`** (`AC.checkAccept_map`, `R2Accept.lean`), with
  irreducibility over `L`, through `accept_sound_any` and `irreducible_toPolyK_of_absIrr`.
- **The prime service exists only for absolute fields `NF P` over ℚ** (`degOnePrimeNF`, `ServiceNF.lean`).
  - A tower `K(α)` over `K = NF P` has a presentation as an absolute `NF P′` only existentially (`exists_params_poly`,
    `exists_compositumP`).
  - Class P's `torsion_iff_red_extK` (`M4/P8/TorsExtPK.lean`) takes `K′`'s `DegOnePrimeSystem` as a parameter. C6-7de
    does the same.
- **Base points from fibre factors exist only over ℚ** (class P: `baseFactorP`, `extTestP`, `xAP`; `NF φ` over ℚ).
  There is nothing for a curve over `K`.
- **C5c-5's L8 chain** (`NonWeier*`, `Branch*`, `Consts`, `Genus0`; 1,175 lines) is mostly type substitution onto
  C6-7b's `K`-definitions (`atAK`, `branchCK`, `taylorCK`, `taylorSerK`, `checkPtAK`, `discBK`, `trMK`):
  - **ℚ-only upstream, about 160 lines:**
    - C3's `FF` section of `C3/Chain.lean` (`eps_deriv`, `deriv_biv`, `eps_yprime`, …);
    - `C3/Order.lean`'s `exists_biv` and `eps_deriv_cleared`;
    - three lemmas from `GCInt/Herm.lean` (`monic_toPolyK`, which has a general replacement `toPolyK_monicK`,
      `deriv_alg` and `deriv_ιA`);
    - a zero `Differential K` instance with its `Fact (∀ c, c′ = 0)` (about 5 lines; only ℚ has one).
  - **Non-mechanical, about 50 lines:**
    - L8-P's "all but finitely many primes" (it clears rational denominators; over `K` it uses the service's
      `cofinite`);
    - `deriv_ratFF`;
    - two `RingHom.ext_rat` uses.
  - `wronskianD_ne_zero` and `det_taylorPS` already hold in any characteristic-0 differential field.

### 25.2 C6-7d's remainder: the torsion transfer

**C6-7de-T1 `torsion_iff_red_C_ext`.** The torsion question for `D` over `K`, from `torsion_iff_red_C_K` at a base
point over `K′`.
- **Hypotheses:**
  - `ι : K →+* K′`, with `Algebra.IsAlgebraic ℚ K` and `FiniteDimensional ℚ K′` (`descent_nsmul`'s);
  - `C` accepted over `K` (`hA`);
  - `C′ := CM.mapC ι C`, with the mapped certificate (`mapB`, `mapMC`);
  - the base-point data over `K′`, as in `torsion_iff_red_C_K` for `C′`: `xA a vA ε θ θO η Lg`, a degree-one prime
    `R′` of `K′` with `R′.Realizes σ′`, `hp2`, and `goodRedCK R′` of the mapped certificate;
  - `hred′ : N·redDivK R′ C′ B′ Bi′ (divBCK ι C C′ D)` is principal on `C̄′`.
- **Conclusion:** `torsion_iff_red_C`'s: `N·D` is principal over `K` ⇔ some `k·D` (`k ≥ 1`) is principal over `K`.
- **No `deg D = 0` hypothesis is needed.** `hdeg′` is derived (below).
- **Proof:**
  - `⇒` is immediate.
  - `⇐`:
    1. `k·D` principal over `K` gives `k·D′` principal over `K′` (`principal_divBCK`, `divBCK_nsmul`).
    2. So `deg D′ = 0` (`deg_divOf`).
    3. `torsion_iff_red_C_K` at `K′` gives `N·D′` principal.
    4. `descent_nsmul` gives `N·D` principal.
- **Size:** 100–200 lines.

### 25.3 C6-7e: base points over `K′`, and L8 over `K` (yes, it is needed)

**L8 is needed over `K`.** `torsion_iff_red_C_K` needs a left inverse `Lg` of `taylorCK … (genusC δ)` modulo `p`.
- Its existence for almost all primes is L8-P, given `det taylorCK ≠ 0` at the base point.
- `det ≠ 0` at a generic base point is L8-C.
- Without them there is no termination argument for the prime search over `K′`, and the run's completeness for
  `g ≥ 1` fails (§19.30).

**The generic point belongs to `K`, the base point to `K′`.** L8-C's `R` must not depend on `K′`, because `K′` is
chosen after `x_A`. So L8-C is stated over `K` for points in **any** extension:
- the Wronskian `W` lives in `FF C` over `K`;
- the expansion at a `K′`-point maps `FF C → K′((s))`;
- `R := q·q′·D ∈ K[x]`, as over ℚ;
- class P's `exists_nonWeierP` has the same shape ("x₀ ∈ ℚ, any `K ⊇ ℚ`").

**The statements** (Lean texts in the draft, after the scope is signed off):

- **C6-7de-E1 `exists_nonWeierCK`, L8-C for points in extensions.** For `C` accepted over `K` there is
  `R ∈ K[x], R ≠ 0` such that for every `ι : K →+* K′`, every `x₀ : K` with `R(x₀) ≠ 0`, and every
  `a : List K′` with `checkPtAK C.n (mapMC ι mc) (ι x₀) a`:
  - `(discBK C.n (mapMC ι mc)).eval (ι x₀) ≠ 0`, and
  - `detK (taylorCK C.n (mapMC ι mc) (ι x₀) a δ (genusC δ)) ≠ 0`.

  It is the port of L8-C, S11′ and S12, with the point valued in `K′`.
- **C6-7de-E2 `exists_basePointK`, the base point.** For every `x₀ ∈ K` with `D(x₀) ≠ 0` there are:
  - a field `K′`, finite over `K` (`ι`), and
  - `a : List K′` with `checkPtAK C.n (mapMC ι mc) (ι x₀) a`.
  - **Route.** The fibre algebra at `x₀` (C6-7b's table algebra `tabQ`-style over `K`) is finite of dimension `n`.
    Take a maximal ideal `m`, `K′ := A/m`, and `aᵢ := wᵢ mod m`. Then `a` is a character, so `checkPtAK` holds (the
    table identity).
  - This is "a factor of the fibre at a generic `x_A`" (D-C6-2) in algebraic form. No factorisation over `K` is
    needed for the statement; the run's computation of `K′` is a C6c/C6a matter (D-C67de-3).
  - Generic `x₀` exist because `R ≠ 0` has finitely many roots and `K` is infinite.
- **C6-7de-E3 `exists_placeAK`, the place at the point.** `checkPtAK` gives `vA` with `IsPlaceAK C′ B′ vA (ι x₀) a`,
  namely the kernel of the character `chiA : OC C′ →+* K′` (S11′'s `chiA`, ported). That is what
  `torsion_iff_red_C_K`'s `vA hvA` asks for.
- **C6-7de-E4 `exists_leftInv_cofinite`, L8-P over `K′`.** If `detK M ≠ 0` over `K′` (`M = taylorCK …`), then for any
  `DegOnePrimeSystem K′` there is `B₀` such that every service prime past `B₀` has `L` with
  `leftInvPK R′ L M (genusC δ)`.
  - It replaces L8-P's "`p ∤ N`" with the service's `cofinite` (`cofinite_listK`), the natural form over `K′`.
  - At `K = ℚ` the ℚ L8-P stays as it is.

### 25.4 Decisions for sign-off

- **D-C67de-1.** C6-7d's remainder and C6-7e as **one stage**, C6-7de: T1, E1–E4.
- **D-C67de-2: the prime search's termination over `K′`.** Besides the left inverse (E4), a terminating search needs
  witnesses that pass `checkTubeK` (`ε`) and `checkSepK` (`θ`, `η`) at all but finitely many service primes. No such
  existence lemma exists over ℚ or over `K` (C5b took the witnesses as checked inputs). Options:
  - **(a) Include it as E5.** At a good prime with `p ∤ D(x_A)`, the reduced fibre algebra is étale. So `A`'s idempotent
    `ε` exists, and so does a separator (`θ` separating `A`'s residue from the other points, which exists off finitely
    many primes). This would be new mathematics, an estimated 400–900 lines.
  - **(b) Defer it to C6c**, with the run's completeness claim for `g ≥ 1`. That is where termination is consumed. It
    is recorded as an assigned obligation there.
  - **Recommended: (b).** C6-7de then stays near its estimate; termination is a property of the run, which C6c
    designs anyway (fuel, D-C67a-3).
- **D-C67de-3: how `K′` is presented.**
  - The statements are generic in `K′` and its `DegOnePrimeSystem`, as class P's `torsion_iff_red_extK`.
  - Building `K′` computably as an absolute `NF P′` is left to the run:
    - for a curve over ℚ, class P's `NF φ` route exists;
    - for a tower over `K = NF P`, only existential compositum lemmas exist.

    So this is a C6c (or C6a) item, recorded there.
- **D-C67de-4: placement and copies.**
  - The L8 chain is copied to `Risch/GC/C6/C5c5/`, namespace `Risch.GC.C5c.OverK`, as at C6-7b and C6-7c. It is
    generalised to points in `K′` (E1, E3).
  - The ℚ files stay; known debt 52 extends to C5c-5's copy.
  - C3's ℚ-only `FF` sections are copied likewise (about 160 lines).
- **D-C67de-5: the estimate.**

  | part | lines |
  |---|---|
  | T1 | 100–200 |
  | E1 (L8 chain: 1,175 at about 1.05, plus 160–250 upstream, plus the `K′`-generalisation) | 1,400–1,800 |
  | E2 | 150–300 |
  | E3 | 60–150 |
  | E4 | 100–200 |
  | **C6-7de without E5** | **1,800–2,650** |

  - §23.5 had C6-7d 50–400 plus C6-7e 1,000–2,200, so 1,050–2,600. The upper ends agree.
  - The stop rule is **3,450** (1.3 × 2,650).
  - Under D-C67de-2 (a) the estimate is 2,200–3,550, with stop rule 4,600.

### 25.5 Pre-sign-off checklist (preview; completed with the draft)

- **Item 1, rule 9c.**
  - Witnesses: `x₀` (checked by `R(x₀) ≠ 0`, computed with `R` from the certificate), `a` (by `checkPtAK`), `K′` with
    `ι`, `R′` with `σ′` (by `Realizes`, `goodRedCK`), `ε θ η Lg` (by C6-7b's checks), and `N`, `φ` (C6c's).
  - Problem data: `C`, `B`, `mc`, `δ` (upstream), `D` (C6c's).
  - Nothing is supplied.
- **Item 2, degenerate settings, as tests in the draft:**
  - `K′ = K` with `ι = id`, where T1 must reduce to `torsion_iff_red_C_K`;
  - `D = 0`;
  - a point with `D(x₀) = 0`, excluded by `R(x₀) ≠ 0`;
  - `x₀` a root of `R`: the Fermat quartic's `(0, 1)`, as C5c-5's check A1, must be excluded;
  - `n = 1`, rejected by `checkAccept`;
  - an empty `a`.
- **Item 3, honest inputs.**
  - A curve with **no rational point**, `x⁴ + y⁴ + 1 = 0` (C5c-5's check A6): E2 must give a base point over a
    quadratic or quartic `K′`.
  - The Fermat quartic, at a generic `x₀`.
- **Item 5, path coverage.** T1 is what C6c calls, whenever no usable rational base point is found and for irrational
  residues. E1–E4 supply its hypotheses except `hred′`, which C6c discharges over the reduced curve, and the
  witnesses `ε θ η` (C6c, under D-C67de-2 (b)).

### 25.6 The lead's points: presenting `K′`, and degree under base change (v1.1)

> For the C6-7d/e design: K′ = K(α) is only available existentially as an absolute field. Since C6c's run must
> compute over K′ (prime service, reductions), say concretely how the run obtains an absolute presentation: e.g. a
> primitive element of K(α) over ℚ with its minimal polynomial computed as a norm/resultant (Trager-style), plus the
> embedding of K, then the prime service on that field, following class P's torsion_iff_red_extK template. If that's
> C6a's or C6c's job rather than C6-7e's, say which, so it isn't lost between stages. Also note the
> degree-0-under-base-change lemma you'll need (constant field extension preserves degree).

**How the run obtains `K′` as an absolute field (replaces D-C67de-3).**
- **Setting.** `K = NF P = ℚ(β)` with `P` irreducible. `α` is a root of an irreducible factor `q(y) ∈ K[y]` of the
  fibre at `x₀`, or of the fibre algebra's factor (E2).
- **Step 1, the norm.** For `k = 0, 1, 2, …`, compute `N_k(y) := Res_z(P(z), q(y − k·z)) ∈ ℚ[y]` until it is
  squarefree. Trager's argument gives that all but finitely many `k` work, and then `γ := α + k·β` is a primitive
  element of `K(α)` over ℚ.
  - `N_k` is then the minimal polynomial of `γ` over ℚ, since `q` is irreducible over `K` and `N_k` is squarefree.
  - The pure-resultant form needs no factorisation over `K`. If `q` is only known to divide the fibre, factor `N_k`
    over ℚ (the verified `factorQ`) and take the factor with `gcd_K(q(y − k·β), ·) ≠ 1`.
- **Step 2, the embedding `ι : K →+* K′ := NF (nfParams M)`** (`M` the minimal polynomial of `γ`).
  - `β ↦` the root of `gcd(P(z), q(γ − k·z))` in `K′[z]`, which is linear when `N_k` is squarefree (Trager).
  - `α ↦ γ − k·ι(β)`.
  - The embedding is checked: `P(ι β) = 0` and `q^ι(ι α) = 0` are computable `#guard`-style checks, so the
    construction is a witness (rule 9c). Only its checks need proofs, not Trager's existence argument.
- **Step 3, the prime service.** `degOnePrimeNF M` on `K′`, plugged into T1 as class P's `torsion_iff_red_extK` does.
- **Which stage: C6a.** Residue fields need the same "flatten a tower `K(α)` to an absolute `NF`" operation:
  C6-2's residue divisors live over `Kᵢ = K(ρ)` for roots `ρ` of the Rothstein–Trager resultant's factors over `K`.
  - So C6a builds it once: `flattenNF` (computable, Steps 1–2), with soundness `ι` a ring hom and `α ∈` its image's
    extension, from the checks.
  - C6c's run calls it for base points and for residues.
  - Recorded as a **C6a requirement**, and as an assigned obligation in C6c's design (D-C67de-3 resolved this way).
  - **Existing pieces to check in C6a's design:** class P's `nfParams φ` (over ℚ only), Q4's `exists_params_poly` and
    `exists_compositum` (existential only), ADR 0033/0058's resultant code.

**Degree under base change (new item C6-7de-E5′, `deg_divBCK`).**
- **T1 does not need it.** In the `⇐` direction, `k·D′` is principal, so `deg D′ = 0` by `deg_divOf`.
- **C6c does need it.** To discharge `hred′` (some `N` with `N·redDivK(D′)` principal on the reduced curve, via the
  finite group `Pic⁰`), C6c needs `deg redDivK(D′) = 0` before anything is principal. That chain is:
  - `deg redDivK(D′) = deg D′`, from C6-7c's `deg_redPlace_eq` (S5–S6);
  - `deg D′ = deg D`, which is this item;
  - `deg D = 0`, from C6c's construction of `D`.
- **Statement.** For a constant-field extension `ι : K →+* K′` (finite, separable, as number fields are), and `C`
  geometrically irreducible (accepted): `Divisor.deg C′ (divBCK ι C C′ D) = Divisor.deg C D`. Degrees are over each
  curve's constant field (`placeDeg`'s `finrank`).
- **Route.** For a place `P` of `C`, the places `Q | P` of `C′` are unramified (`e = 1`, a separable constant
  extension), and `κ(P) ⊗_K K′ ≅ ∏_{Q|P} κ(Q)`. So `Σ_{Q|P} [κ(Q) : K′] = [κ(P) : K]`.
  - Pieces in the library: `exists_place_overK` (places above), and `divBCK`'s definition through the valuations.
  - New: the étale tensor-product count. There is no existing lemma (the C6-7de survey found none).
- **Estimate: 250–500 lines.** It is the one genuinely new piece of C6-7d.

**Revised estimate for C6-7de** (D-C67de-5): T1 100–200, E1 1,400–1,800, E2 150–300, E3 60–150, E4 100–200,
E5′ 250–500, so **2,050–3,150 lines**, **stop rule 4,100**. Under D-C67de-2 (a), add E5 (termination witnesses):
2,450–4,050, stop rule 5,250.

### 25.7 Signed off (the lead, 2026-12-17)

> Signed off: ADR 0065 §25, D-C67de-1 to D-C67de-5: one stage C6-7de (T1, E1–E4, E5′), flattenNF assigned to C6a, L8
> and C3's ℚ-only sections copied beside the ℚ files (extending known debt 52), estimate 2,050–3,150 with stop rule
> 4,100. D-C67de-2: (b), defer, with one condition: record the existence of tube and separator witnesses (ε, θ, η) at
> almost all primes as an explicit C6c requirement, like flattenNF for C6a, with its 400–900 lines in C6c's estimate.
> Note that it covers the ℚ case too (no lemma exists there either), since the run's termination over ℚ rests on it as
> well. Write and elaborate the Lean draft of T1, E1–E4 and E5′, with the checklist probes, and send the results before
> building.

**Requirements recorded for later stages.**
- **C6a requirement R-C6a-1, `flattenNF`.** An absolute presentation of a tower `K(α)`, `K = NF P`, as `NF M` with a
  checked embedding (§25.6, Steps 1–2). It is used by C6c for base points and for residue fields.
- **C6c requirement R-C6c-1, termination witnesses.**
  - **Statement.** At all but finitely many service primes, witnesses `ε` (`checkTubeK`) and `θ, η` (`checkSepK`)
    exist at a base point with `D(x_A) ≠ 0`.
  - **Scope.** Over `K′` in general, **and over ℚ**: no such lemma exists there either, and the run's termination
    over ℚ rests on it too.
  - **Size.** 400–900 lines, in C6c's estimate.
  - **Route** (§25.4, D-C67de-2 (a)): the reduced fibre algebra is étale off `p | D(x_A)`, so `A`'s idempotent exists,
    and a separator exists off finitely many primes.
- **Known debt 52** extends to C5c-5's and C3's copies.

### 25.8 The C6-7de draft elaborates; checklist and probes (2026-12-17)

**The draft.**
- **Files.** `~/scratch/adr65/c67de/draft-v1-frozen/Draft.lean` (sha256 `a64cde01…`) and `Probes.lean`
  (`75680610…`).
- **Elaboration.** All six statements elaborate against `main` (`c74d3294`'s tree plus `adr69-sq`), with `sorry` in
  the proofs only:
  - **T1 `torsion_iff_red_C_ext`.** `C′ = CM.mapC ι C` with `mapB`/`mapMC`. It takes `hK : Algebra.IsAlgebraic ℚ K`
    and `[FiniteDimensional ℚ K′]` (`descent_nsmul`'s), `torsion_iff_red_C_K`'s hypotheses at `K′`, and `hred′` on
    `redDivK R′ C′ … (divBCK ι C C′ D)`. It has no `deg D = 0` hypothesis.
  - **E1 `exists_nonWeierCK`.** `∃ R ∈ K[x], R ≠ 0 ∧ ∀ K′ ι x₀ a, R(x₀) ≠ 0 → checkPtAK … (ι x₀) a → discBK(ι x₀) ≠ 0 ∧
    detK (taylorCK …) ≠ 0`. `K′` is quantified inside, so `R` cannot depend on it.
  - **E2 `exists_basePointK`.** `∀ x₀, ∃ K′ (field, char 0) ι, Module.Finite K K′ ∧ ∃ a, checkPtAK … (ι x₀) a`.
  - **E3 `exists_placeAK`.** Stated over any characteristic-0 field. It is applied at `K′` to `C′`.
  - **E4 `exists_leftInv_cofinite`.** `∃ B₀, ∀ b ≥ B₀, ∃ L, leftInvPK (Dsys.find b m) L (taylorCK …) g`.
  - **E5′ `deg_divBCK`.** `Divisor.deg C′ (divBCK ι C C′ D) = Divisor.deg C D`.

**The probes** (`Probes.lean`, `#guard` plus one `example`). They use `Cq : x² + y² + 1 = 0`, which has **no rational
point**, with its ℚ certificate mapped to `ℚ(i) = NF (X² + 1)` by `Rat.castHom`.

| # | probe | kind | result |
|---|---|---|---|
| 1 | `Cq` is accepted over ℚ | honest input | pass |
| 2 | the base point `(0, i)` over `ℚ(i)` passes `checkPtAK` (E2's shape at `K = ℚ`) | **honest input: no rational point, a base point over `K′`** | pass |
| 3 | the mapped discriminant is nonzero at `x_A = 0` (E1's first conclusion there) | honest input | pass |
| 4 | the perturbed point `(0, i + 1)` fails `checkPtAK` | negative control | pass |
| 5 | an empty `a` fails | **standing probe: degenerate size** | pass |
| 6 | `(0, 1)`, which is not on the curve, fails | negative control | pass |
| 7 | `CM.mapC (RingHom.id K) C = C`, so T1 at `K′ = K` is `torsion_iff_red_C_K` | degenerate setting (`ι = id`) | proved |

The harness's own negative control: flipping probes 2 and 4 gives 2 errors.

**Checklist.**
- **Item 1, rule 9c.** As §25.5:
  - witnesses `x₀`, `a`, `K′` with `ι`, `R′` with `σ′`, `ε θ η Lg`, `N`, `φ`, all checked or C6c's;
  - problem data `C B mc δ D`.
- **Item 2, degenerate settings:**
  - `ι = id` (probe 7);
  - an empty `a` (probe 5);
  - `n < 2` is excluded by `hn`/`checkAccept`;
  - `x₀` a root of `R`: excluded by E1's hypothesis. C5c-5's check A1 (the Fermat quartic at `(0, 1)`, `det = 0`)
    shows that it is needed;
  - `D = 0`: both sides are true (`k = 1`), which is honest;
  - `N = 0` is excluded by `hN`.
- **Item 3, honest inputs.** Probes 1–3: a curve with no rational point gets a base point over a quadratic field.
- **Item 4.** Every item is a stated lemma in the draft.
- **Item 5, path coverage.**
  - C6c calls T1. E1–E4 supply its hypotheses except `hred′`, which C6c discharges using E5′ and C6-7c's S5–S6.
  - `ε θ η` come under R-C6c-1, and `K′`'s presentation under R-C6a-1.
- **Item 7.** No failure exits, so no failure-site table.
- **Item 8, mutation table.** Not proposed: C6-7de adds no executable definition. E2's `a` and E4's `L` are witnesses
  checked by existing definitions.

**Next.** Build C6-7de per §25.4 and §25.6, under the stop rule of 4,100.

**The lead's E2 check (2026-12-17).**

> Before sign-off, check E2 (exists_basePointK). As summarized ("for every x₀ there is a K′ and a point over x₀") it
> would be false: on x·y − 1 = 0 there is no affine point over x₀ = 0 in any extension (the y-leading coefficient
> vanishes). Quote E2's exact hypotheses. If it doesn't already exclude such x₀ (e.g. lc_y(x₀) ≠ 0, or genericity as
> used downstream), add the hypothesis, re-freeze the draft, and add a probe: for x·y − 1 at x₀ = 0, show the
> hypothesis fails (and, if cheap, that no point exists).

**E2's exact hypotheses:** `C : Curve K` with `[Fact (Irreducible C.toPolyK)]`, `hA : checkAccept C B mc Bi mci δ =
true`, and `x₀ : K`, with nothing on `x₀`.

**Why no hypothesis on `x₀` is needed.**
- A `Curve` is **monic in `y`** by construction. `Curve.toPoly = Y^n + Σ_{i<n} lowᵢ(x)·Yⁱ`
  (`Risch/GC/Defs.lean`), and `Risch.GC.K.toPoly_monic` gives `C.toPoly.Monic`.
- So the `y`-leading coefficient is identically 1, and `x·y − 1` is not a `Curve`. Probe 8 proves this: for every
  `C : Curve ℚ`, `C.toPoly ≠ x·Y − 1`, because the latter's leading coefficient is `x ≠ 1`.
- With `lc_y ≡ 1`, E2 holds at every `x₀`. A point (in `checkPtAK`'s sense) is a character of the fibre algebra at
  `x₀`: the integral basis's table evaluated at `x₀`, unital, commutative, of dimension `n ≥ 2`, hence nonzero. It
  therefore has a maximal ideal `𝔪`, and `K′ = A/𝔪` is finite over `K`.
- Equivalently, a monic fibre `Y^n + …` always has a root in a finite extension.
- Downstream genericity (E1's `R(x₀) ≠ 0`, which includes `D(x₀) ≠ 0`) is needed for `det ≠ 0`, not for the point's
  existence. So E2 is unchanged.

**Re-frozen.** `Probes.lean` with probe 8: sha256 `672c73f6…`, 8/8 pass. `Draft.lean` is unchanged (`a64cde01…`).

### 25.9 C6-7de draft signed off (the lead, 2026-12-17)

> Signed off: C6-7de draft a64cde01… (T1, E1–E4, E5′, E2 unchanged) and probes 672c73f6… (8 probes, including probe 8
> on the monic boundary). Thanks for checking E2 against the definitions; right answer. Build C6-7de under the
> 4,100-line stop rule.

### 25.10 C6-7de built (2026-12-17): T1, E1–E4, E5′

**Branch** `adr65-c67de`, worktree `~/scratch/wt-adr65c67de`. The modules are in `Risch/GC/C6/C5c5/`, namespace
`Risch.GC.C5c.OverK`. All six statements are text-identical to the signed draft (`a64cde01…`): checked by script,
and pinned below.

| item | modules | lines | notes |
|---|---|---|---|
| T1 `torsion_iff_red_C_ext` | `Transfer` | 78 | `principal_divBCK`, `deg_divOf`, `torsion_iff_red_C_K` at `K′`, `descent_nsmul` |
| E1 `exists_nonWeierCK` | `C3FF`, `BranchA–C`, `Consts`, `NonWeierD/I/T/W/C` (the L8 chain over `K`: 1,202), `NonWeierBC` (the bridge: 191), `NonWeierExt` (76) | 1,469 | see below |
| E2 `exists_basePointK` | `BasePoint` | 130 | a maximal ideal of the fibre algebra `TabAlg ((tab1 hA).map (eval x₀))` |
| E3 `exists_placeAK` | `PlaceA` | 44 | the kernel of `chiA` |
| E4 `exists_leftInv_cofinite` | `LeftInvK` | 119 | `cofinite_listK` in place of ℚ's `p ∤ N` |
| E5′ `deg_divBCK` | `DegBC` | 550 | Mathlib's `Ideal.sum_ramification_inertia_eq_finrank` |
| **total** | | **2,390** | estimate 2,050–3,150, stop rule 4,100 |

**E1's route.**
- The L8 chain is ported to any characteristic-0 field. The zero derivation on `K` is a local instance
  (`zeroDiffK`, switched on per file), so no global `Differential` instance is created. C3's `FF` section,
  `exists_biv`, `eps_deriv_cleared`, and Herm's `deriv_alg`/`deriv_ιA` are copied in `C3FF`.
- `R` is built from `C`'s own data over `K` (`R = D·∏dⱼ·q₁·q₂`).
- **The bridge** (`NonWeierBC`). `map_deriv`: the base-change map `ιF = bcMapK` commutes with the derivations.
  - On polynomials, by `deriv_ιA`.
  - On `y`, by differentiating `F(x, y) = 0` and cancelling `F_y ≠ 0`.
  - On any `z`, by writing `q·z = Q(x, y)` (`exists_biv`).
  - Then `map_fHolo` and `map_wronskian_fHolo` (`map_det`), with `map_FyF`, `map_biv` and `discBK_map`.
- The `K′` statements are the K-version lemmas applied to `C′ = mapC ι C`.

**E5′'s route.**
- `[K′[X] : K[X]] = [K′ : K]` (`finrank_polyBC`), so `[FF C′ : FF C] = [K′ : K]` (`finrank_FF_bc`).
- The fundamental identity, with `f(q|P)·[κ(P):K] = [κ(q):K′]·[K′:K]`, gives
  `Σ_{q|P} e·[κ(q):K′] = [κ(P):K]` (`sum_ram_finrank`).
- Mathlib's primes over `P`, and their indices, match `divBCK`'s `LiesOverK` (`val_ramIdx`, `mem_primesOver_of_val`).
- Finite and infinite places are handled separately (`bcMapK`, `bcMapInfK`), then summed over the divisor.
- **Two notes for the lead:**
  - the proof does not use the signed hypotheses `hK` and `hA`, so the statement holds more generally. It is kept as
    signed, with the unused-variable linter silenced on it;
  - `sum_ram_finrank` needs `set_option maxHeartbeats 400000`.

**How it was built.**
- T1, E2, E3 and E4 were done in this session.
- The L8 port, E1 and E5′ were done by three sub-agents in their own worktrees (branches `adr65-c67de-l8`,
  `adr65-c67de-e1`, `adr65-c67de-deg`) and merged here.
- **Build rules.** The lead's check (2026-12-17) found that the briefs allowed `lake build <Module>` under `--light`.
  That was corrected mid-build. Before the correction, three single-module `lake build`s ran under `--light`, with
  everything else cached. After it, only capped single-file compiles ran, plus one `lake build` of one module in heavy
  mode after waiting for the lock.

**Tests.** `Test/Adr65C67de.lean` holds the signed probes (`672c73f6…`, 8/8).

**Lemma map.** Rows RISCH-0065-64 (T1), 65 (E1–E4) and 66 (E5′) added; the text-only check passes.

**Trust base, for sign-off** (`Test/Adr65Statements.lean`, section `C6de`; `scripts/test_adr65_statements.py`).
- **The pins.** The six statements in the signed draft's text, each with `type_of%` `rfl` and `#same_binders`.
- **Six new perturbations:**
  - T1 without `goodRedCK`;
  - T1 with `hred` at `N = 1`;
  - E1 without `Rp ≠ 0`;
  - E2 without `K′` finite;
  - E4 at every prime;
  - E5′ with the degree doubled.
- All 140 patterns match exactly once.

**Checks (2026-12-17).**
- `lake build Risch` (heavy mode, after waiting for the gate lock): 6,452 jobs, ok.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for `torsion_iff_red_C_ext`,
  `exists_nonWeierCK`, `exists_basePointK`, `exists_placeAK`, `exists_leftInv_cofinite` and `deg_divBCK`.
- No `sorry`; `check_imports` passes.
- `Test/Adr65Statements.lean`: 0 errors.
- The six new perturbations are all caught.
- The full `test_adr65_statements.py` (heavy mode) passes: 2 positive, 140 negative controls.
- `preflight.sh` passes.
## 26. C6a: number-field places, residue divisors, the computable `taylorC`, and `flattenNF` (design v1, 2026-12-17, for the lead's sign-off)

**Scope** (§21's C6a row; §15.9's C6-1, C6-2, C6-8; §25.7's R-C6a-1). Everything is generic over a number field
`K = NF P`, and the curve stays over `ℚ` (class C's input). The surveys behind this design are in
`~/scratch/adr65/c6a/survey_{places,resdiv,taylor}.md`.

### 26.1 What exists

| need | exists | where | gap |
|---|---|---|---|
| place data and checks over any `K` | `PlaceWK`, `FibreWK`, `WSuppK`, `checkFibreK`, `checkSuppK` | `Risch/GC/Generic.lean` | none |
| C2's support over ℚ | `supportC2`, `supportC2_total`, `fibreC2`, `checkFibre_fibreC2` | `Risch/GC/C2/` | ℚ only (known debt 47) |
| base change of a ℚ-support to `K` | `b2_G`, `b2_H`, `sepFK`, `PlaceWK.bcAt`; `suppFacts_b2_P` (no smoothness hypothesis) | `M2/B2.lean`, `M2/RB/ResDivK.lean`, `M4/P8/SepP.lean` | the per-place lemmas (`b2_local_P`, `place_complete_P`, `place_distinct_P`) use class P's smooth point model |
| factorisation and irreducibility certificates over `NF P` | `factorNF`, `factorNF_spec`, `factorSystemNF`, `irrCertNF` (Trager) | `Risch/AlgC/F2/` | none |
| ℚ-residues and their divisor | `resFinC`, `resInfC`, `readFinC`, `readInfC`, `resDivC` (rational residues only), `resDivC_spec` | `Risch/GC/C4/` | no divisor over `Kᵢ` |
| class P's divisor over `Kᵢ` | `resFactorsP`, `resFieldP`, `resDivPK`, `resDivPK_spec`, the executable `resDivPKC` | `M4/P8/ResDivPK*.lean` | class P inputs (`AlgInput`, P4's residues) |
| computable Taylor matrix | `branchK`, `branchK_eq`, `taylorPK`, `taylorPK_eq`, series ops `s*K` with `ag_*` | `M4/P2/Taylor.lean` (generic `K`) | class C's matrix `taylorCK` is noncomputable (`branchCK` by choice) |
| the branch's uniqueness | `branchC_eq_WA` (`branchCK = WA(branchA)` under `hden`, `hfy`) | `C6/C5c5/NonWeierT.lean` (C6-7de) | `yA` is noncomputable |
| tower presentation | `resNF` (ℚ-level, inside the place producer); `exists_compositum*` (existential) | `M1/FibreDefs.lean`, `M2/RB/Compositum.lean` | no computable `flattenNF` |

**A correction to §25.6.** §25.6 said that residue fields need `flattenNF`. They don't: class C's curve is over `ℚ`,
so its residue polynomial `R = resFinC·resInfC` is in `ℚ[z]`, and each `Kᵢ = ℚ(ρᵢ) = NF (nfParams Rᵢ)` is already
absolute, as in class P (`resFieldP`). `flattenNF` is needed only for **base points** `K′ = Kᵢ(α)` (C6-7de,
R-C6a-1).

### 26.2 Items

**C6a-1, `flattenNF`** (R-C6a-1; §25.6 Steps 1–2).
- Input: `P`, and `q ∈ (NF P)[z]` monic (in use, an irreducible factor from `factorNF`).
- Output: a shift `k`, `M := normQ (shiftNF k q)` (F2's `normQ`, `shiftNF`, `findShift`), and the images `β′ ∈ NF M`
  (of `NF.gen` of `P`) and `α′ ∈ NF M` (a root of `q`).
- Checks (computable, rule 9c: the output is a witness):
  - `checkIrrZ M (zcertOf M)`;
  - `P.poly(β′) = 0`;
  - `q^ι(α′) = 0`, where `ι := AdjoinRoot.lift` along `β′`.
- Soundness (`flattenNF_sound`): `ι : NF P →+* NF M` is a ring hom with `ι NF.gen = β′`, `q.map ι` has the root
  `α′`, and `[NF M : NF P] = deg q` when `q` is irreducible over `NF P`.
- Completeness (`flattenNF_total`): for squarefree `q` some `k ≤ shiftBound` passes. This is Trager's lemma, and F2
  has `findShift`'s pieces. Without it the run could answer `unknown` here; with it, it can't.
- **Size 300–700.**

**C6a-2, `taylorCKc`: the computable Taylor matrix** (C6-8). The computation follows class P's `taylorPK`:
- `y_A := Σᵢ cᵢ(x_A)·aᵢ`, where `y = Σ cᵢ bᵢ` and `c = e₁·adj(T)/det T` are polynomials, read off B's matrix;
- `Y := branchK d (csC C) x_A y_A fy`;
- `Wᵢ := (Σ_r num_ir(x_A+s)·Y^r)·den_i(x_A+s)⁻¹` (the `s*K` ops);
- the rows of `taylorCK` from `adj(T)`, `(x_A+s)^k` and `D(x_A+s)⁻¹`.

Run checks, under which the equation below holds:
- `den_i(x_A) ≠ 0`;
- `fy := F_y(x_A, y_A) ≠ 0`;
- `D(x_A) ≠ 0`;
- `checkPtAK`.

The equation, `taylorCKc_eq`: under `checkAccept`, `checkPtAK` and the run checks, `taylorCKc … = taylorCK …`. The
proof goes through `yA_eq` (`y_A = chiA(y)`), `branchK_eq`, the `ag_*` lemmas, `branchC_eq_WA` and `taylorC_eq`.
- Generic over `K` with `DecidableEq`, so it serves ℚ and every `NF`. The run checks are the same as L8-C's `R(x_A) ≠ 0`
  factors (C6-7de E1), so a base point that passes L8 passes these.
- **Size 400–900** (§15.9: 600–1,500; P2's `Taylor.lean` is 336 lines and is reused).

**C6a-3, the support over `Kᵢ`** (C6-1). This is class P's decision 1 (ADR 0062 §2.29.4), applied to C2:
`supportCK F P S₀ C B mc Bi mci` base-changes C2's ℚ-support (or C4's `resSuppC`) to `NF P` with `b2_G`, `b2_H`
and `sepFK`.
- Its `SuppFacts` over `mapC ι C` comes from `suppFacts_b2_P` (generic), the basis facts over `K` (C6-7c:
  `checkAccept_map`, `accept_sound_any`) and the per-fibre `checkFibreK` (`hsepF`).
- **The new part is the per-place lemmas without smoothness.** Class P proves them through points (`OverPlσP`,
  `ncard_ptsP_fin`), which needs a smooth curve; class C's curves are singular. The class C route is algebraic:
  - `OC_K = OC ⊗ K`. Both are spanned by `B` (by `checkMax` over ℚ and over `K`).
  - So `OC_K / P·OC_K ≅ κ(P) ⊗_ℚ K ≅ ∏ₖ K[t]/μₖ`, where `μ_w = ∏ μₖ` over `K` (`factorNF`) and `μ_w` is separable
    (characteristic 0).
  - Hence `P·OC_K` is radical, `e = 1`, and the primes over `P` correspond one to one with the factors `μₖ`. The
    place `bcAt w μₖ` is the kernel of `OC_K → K[t]/μₖ`.
  - This gives `b2_local`'s three conjuncts (each factor names one place with index 1, completeness,
    distinctness), and `sepFK`'s separators then pass as in `sepFK_fibre_ok_of`.
  - E5′'s `sum_ram_finrank` gives the count as a cross-check (`Σ_{q|P} e·f = deg μ_w`). It is not needed for the proof.
- This replaces known debt 47's suggested fix (a native producer over `Kᵢ` through `fibreNFP` over a number-field
  base). Its cost would be porting M4's P6 producer (`fibreP`, `checkFibre_fibreP_loc`) to a number-field base,
  plus towers of residue fields at the places, i.e. `flattenNF` inside the producer. **D-C6a-1** chooses between
  them.
- **Size 1,000–2,000** (§15.9's 1,500–3,500 was for the native route). P8's `B2P`, `SepP`, `LocalP`, `SupportPK`
  and `BasesK` total 901 lines on class P, with points; the algebraic local lemmas replace `LocalP` (233) and
  B2P's point uses.

**C6a-4, the residue divisor over `Kᵢ`** (C6-2), in P8's shape:
- `resPolyC := resFinC·resInfC`;
- `resFactorsC` (`factorQ`, monic irreducible);
- `resFieldC i := nfParams Rᵢ` (degree ≥ 2; linear factors stay with C4's `resDivC`);
- `resDivCK F S₀ C B mc Bi mci R i N : ℕ × WSuppK (NF (resFieldC i)) Unit × List Mults`. Its support is
  `supportCK` at `Kᵢ`, and its multiplicities are one `Mults` per coordinate `k < deg Rᵢ`: the residue at each place,
  written in `Kᵢ`'s basis (`crdK`), averaged (`avgInfK`) and scaled by the common denominator `m`.

The residue at a base-changed place is the image of C4's reading at `w` under `ℚ[t]/μ_w → K[t]/μₖ`. This holds
because `e = 1` (C6a-3), with C4's `readFin_eq_res` and `readInf_eq_res`.

`resDivCK_spec` has P8's conjuncts:
- `1 ≤ m`;
- `SuppFacts` over `mapC ι C`;
- length `= deg Rᵢ`;
- for each `k`: `checkMults`, and `m·crdK (res_q) k = e·wdivFun …` at each listed place.

There is no degree conjunct (as P8's decision 5). The run checks `degWK = 0` (P's `degGateP`), and the gate's
justification (torsion gives degree 0 at a good prime, P's `rb_notPrinP`) belongs to C6c.

An executable version comes with a `@[csimp]` equality, as P8's `ShareP`.

- **Size 800–1,500** (unchanged; P8's `ResDivPK*` and `ResRes*PK` total 729 lines).

### 26.3 Decisions for sign-off

- **D-C6a-1. C6-1's route.**
  - (a) A native producer over `Kᵢ` (known debt 47's suggested fix), about 1,500–3,500 lines.
  - **(b) Base-change C2's ℚ-support, as class P's P8 does, with algebraic per-place lemmas (recommended),**
    1,000–2,000 lines. It reuses `b2_G`, `b2_H`, `sepFK` and `suppFacts_b2_P`. It needs no towers inside the
    producer. Its places are exactly those of the `Kᵢ`-curve over C2's fibres, which is all that C6-2 and C6c use.
  - Under (b), known debt 47's entry is updated: its "suggested fix" becomes (b). It closes when C6a lands, since
    `supportCK` with `suppFacts_supportCK` covers every `Kᵢ` that C6c uses.
- **D-C6a-2. Degree 0 of `resDivCK` is a runtime gate, not a conjunct** (as P8's decision 5). Its justification goes
  to C6c, with R-C6c-1.
- **D-C6a-3. `flattenNF`'s completeness (Trager's shift lemma) is in C6a** (included in the 300–700 lines), so that
  the run's `unknown` set doesn't grow at this step. The alternative is to defer it to C6c, where a missing shift
  answers `unknown`.
- **D-C6a-4. Stages and order:** C6a-1 + C6a-2 (independent, small), then C6a-3, then C6a-4. Each sub-stage gets a
  Lean draft of its statements with checklist probes for sign-off before it is built, as for C6-7de. Merges follow the
  milestone rule: C6a-1+2 together, then C6a-3+4.

### 26.4 Estimate and stop rule

| item | §15.9 | this design |
|---|---|---|
| C6a-1 `flattenNF` | (new) | 300–700 |
| C6a-2 `taylorCKc` (C6-8) | 600–1,500 | 400–900 |
| C6a-3 support over `Kᵢ` (C6-1) | 1,500–3,500 | 1,000–2,000 |
| C6a-4 residue divisor (C6-2) | 800–1,500 | 800–1,500 |
| **total** | 2,900–6,500 (§21's row) | **2,500–5,100** |

**Stop rule 6,600** (1.3 × the upper bound, as for C6-7de). Checkpoints report the factor at the end of each
sub-stage.

### 26.5 Checklist notes (for the drafts)

- **Rule 9c.**
  - `flattenNF`'s output is a witness, and its checks recompute `P(β′)` and `q^ι(α′)`.
  - `taylorCKc`'s inputs (`x_A`, `a`) are the base point: a witness checked by `checkPtAK`.
  - `supportCK` and `resDivCK` compute everything from `C`, `R` and `i`; `i` indexes `resFactorsC`, which is
    computed.
- **Degenerate probes to include:**
  - `flattenNF`: `q` linear (`k = 0`, `M = P.poly`); `q` reducible over `NF P` (the check must fail, or
    `[NF M : NF P] ≠ deg q` must be shown impossible); `P = nfParams (X²+1)` with `q = z² + 1` (reducible: `z = ±i`).
  - `taylorCKc`: `d = 0`; a point with `fy = 0` (must be rejected by the run check); a curve with `n = 2`.
  - `supportCK`: `K = ℚ(i)` with a ℚ-place whose `μ_w = t² + 1` splits (two places), and one whose `μ_w` stays
    irreducible.
  - `resDivCK`: a factor `Rᵢ` of degree 2 with conjugate residues on a singular curve; linear `Rᵢ` (excluded, as P8).
- **Adversarial forgeries (rule 9b):**
  - for `flattenNF`, a `β′` that satisfies `P(β′) = 0` while `α′` is not a root of `q^ι` (the second check catches
    it);
  - a non-canonical `M` (trailing zeros);
  - for `taylorCKc`, a point `a` whose `y_A` is right but `fy = 0`.

### 26.6 Sign-off (the lead, 2026-12-17)

> Signed off: ADR 0065 §26 (ae5bd1c0): D-C6a-1 (b), base change, closing known debt 47 when C6a lands; D-C6a-3,
> flattenNF's completeness in C6a; D-C6a-4, the order and merge grouping. The correction to §25.6 (Kᵢ already
> absolute) is accepted.
>
> D-C6a-2 accepted with a condition: record "the residue divisor always has degree 0 (residue theorem), so the
> runtime gate never fails" as an explicit C6c requirement, R-C6c-2, alongside R-C6c-1, so completeness can't rest
> on an unproved check.
>
> Merge §26 as docs-only after the C6-7de gate lands, then draft C6a-1 and C6a-2 with probes for sign-off.

**Requirement recorded for C6c.**
- **C6c requirement R-C6c-2, degree 0 of the residue divisor.**
  - **Statement.** For every residue factor `Rᵢ` and every coordinate `k`, the divisor `resDivCK … i` has
    `degWK = 0` (the residue theorem: the residues of `r dx` sum to zero over each conjugate class). So the run's
    degree gate (D-C6a-2) never fails.
  - **Why.** C6c's completeness may not rest on an unproved check.
  - **Precedent.** On Kummer curves, M3's `degWK_resDivNFU3` and `inf_sum_zero3` prove this.
  - **Ordering.** It is recorded beside R-C6c-1, and C6c's design includes it in its estimate.

### 26.7 C6a-1 and C6a-2: statement draft v1 (2026-12-17, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6a/d12/frozen-v1/`:
- `Draft.lean`, sha256 `64b5cfcf7106…`;
- `Probes.lean`, sha256 `58d0906d205a…` (the draft plus the probes).

Both elaborate against `adr65-c67de` (capped single-file compiles). The only `sorry`s are the five theorem
statements.

**C6a-1, `flattenNF`.**
- **Definitions:**
  - `evalQ`;
  - `embNF` (the embedding, computed: `Σ xᵢαⁱ ↦ Σ xᵢβⁱ`);
  - `mapNF`;
  - the witness `Flat` (`M`, `β`, `α` as polynomials mod `M`);
  - `flatField` (`nfParams M`, with a dummy `ℚ(i)` when `deg M < 2`, as `resFieldP`);
  - `checkFlat`: `deg M ≥ 2`, `M` monic, `checkIrrZ M (zcertOf M)`, `P(β) = 0`, and `q^ι(α) = 0`;
  - the producer `flattenNF`, which is untrusted: Trager's shift, `M = Norm(q(z − sα))`, `β` from the linear gcd,
    and `α = γ − sβ`.
- **`checkFlat_sound`:** `Fact (Irreducible (flatField f).poly)`, and there is `ι : NF P →+* NF M` with
  `ι = embNF β` pointwise, `ι gen = β`, and `(q.map ι).eval α = 0`.
- **`checkFlat_flattenNF` (completeness, D-C6a-3):** for `q` monic and irreducible over `NF P`, the producer's
  witness passes.
- **No degree claim.** Probe 5 passes `M = X² + 1` for the reducible `z² + 1` over `ℚ(i)`. That is sound, since
  the root `i` is in `ℚ(i)`, but it shows `checkFlat` can't certify `[NF M : NF P] = deg q`. No consumer needs it:
  T1 takes any finite `K′` with `ι`.

**C6a-2, `taylorCKc`.**
- **Definitions:**
  - `madjK`: the adjugate's cofactor, by `detAux` on the index lists with one row and one column removed;
  - `checkYA`: `y_A` is a witness, with `F(x_A, y_A) = 0` and `dᵢ(x_A)·aᵢ = Σᵣ nᵢᵣ(x_A)·y_Aʳ`;
  - `genericA`: `dⱼ(x_A) ≠ 0`, `D(x_A) ≠ 0` and `F_y(A) ≠ 0`;
  - `taylorCKc`, from P2's series operations (`branchK`, `sMulK`, `sInvK`, `sPolyK`).
- **Theorems:**
  - `yA_eq_of_check`: a checked, generic `y_A` equals `χ_A(y)`. Uniqueness holds because `D(x_A) ≠ 0` makes the
    basis matrix at `x_A` invertible.
  - `taylorCKc_eq`: `taylorCKc … = taylorCK …` under `checkAccept`, `checkPtAK`, `checkYA` and `genericA`.
  - `genericA_of_nonWeier`: there is `Rg ≠ 0` such that every `x_A` with `Rg(x_A) ≠ 0` passes `genericA` and
    `checkYA` at `χ_A(y)`. So the run's checks cost no completeness.
- **Departure from §26.2.** `y_A` is a checked witness (rule 9c), not computed through `adj(T)/det T`. The checks
  only multiply, and the producer can find `y_A` by any means.

**Rule 9c table.**

| stage | input | kind |
|---|---|---|
| `checkFlat` | `P`, `q` | problem data: `q` comes from `factorNF` in the run |
| `checkFlat` | `M`, `β`, `α` | witness, checked |
| `taylorCKc`, `checkYA`, `genericA` | `C`, `B`, `mc`, `δ` | computed from `f` (C1) |
| `taylorCKc`, `checkYA`, `genericA` | `x_A`, `a`, `y_A` | the base point: a witness, checked by `checkPtAK` and `checkYA` |
| `taylorCKc`, `checkYA`, `genericA` | `d` | computed (`genusC δ`) |

**Probes**, run in `Probes.lean`: 22 `#guard`s, all passing.

| # | probe | result |
|---|---|---|
| 1 | `q = z − i` (linear) | passes, `deg M = 2` |
| 2 | `q = z² − 2` over `ℚ(i)` | passes, `deg M = 4` |
| 3 | `q = z² + 1` (reducible over `ℚ(i)`) | the producer's witness fails |
| 4 | forgeries: `β = 0`; `α = 0`; `M` scaled by 2 (not monic); `M = (X²+1)(X²−2)` (reducible); `deg M = 1` | all rejected |
| 5 | `M = X² + 1`, `β = α = X` for the reducible `z² + 1` | passes: sound, and the reason there is no degree claim |
| 6 | `Ce : y² = x³ + 1` at `A = (2, 3)`: `checkYA` at `3`, `−3` and `1` | `3` passes; `−3` (also on the curve) and `1` fail |
| 7 | `genericA` at `(2, 3)` and at `(−1, 0)` (`F_y = 0`; that point passes `checkPtAK`) | passes, and fails |
| 8 | `d = 0` | every row empty; one row (genus 1) |
| 9 | `branchK` | `F(2 + s, Y) ≡ 0` to 5 terms |
| 10 | `taylorCKc … 2` at `(2, 3)` | `[[1/6, −1/9]]`: `1/(2Y)` and its derivative `−Y′/(2Y²)` with `Y′ = 2`, computed by hand |

**Harness negative control.** `ProbesNeg.lean` flips two guards: probe 10's value becomes `1/9`, and probe 3 is
asserted instead of negated. Both errors are reported (2 errors).

### 26.8 The lead's question: is `checkIrrZ` complete? (2026-12-17)

**The question.** `checkFlat_flattenNF` needs `checkIrrZ` to be complete, not sufficient-only. For example,
`ℚ(√2)(√3)` flattens to `M = x⁴ − 10x² + 1`, which is irreducible over ℚ but reducible mod every prime.

**Answer: it is complete.** `checkIrrZ` (ADR 0033 D6, `Risch/NumField/Defs.lean`) checks a `ZCert`:
- a scale `D` making `m` integral;
- factorization patterns mod primes, with Berlekamp/Rabin witnesses (`checkModFac`);
- the degrees `allowed` by every pattern;
- if any are allowed, `checkLift`: multi-factor Hensel lifts to `p^k` above Mignotte's bound
  (`4c²‖f‖² < N²`), then Zassenhaus recombination over **every** subset of the lifts with an allowed degree
  `≤ n/2` (`sublists.all`: no candidate divides `f`).

So it never relies on irreducibility mod a prime. Its completeness is `Risch.AlgC.zcertOf_complete`
(`Risch/Fac/ZCertComplete.lean`, ADR 0052 F-S4): every monic irreducible `m ∈ ℚ[z]` gets a passing certificate from
`zcertOf`. Its soundness is `Risch.NumField.irreducible_of_checkIrrZ`. `#print axioms` gives `propext`,
`Classical.choice` and `Quot.sound` for both.

**Probe 11** (added; draft v2). `P2 = ℚ(√2)` and `q = z² − 3`.
- The producer's witness passes `checkFlat`.
- `M = x⁴ − 10x² + 1` exactly.
- `checkIrrZ M (zcertOf M)` holds.
- The certificate has at least two lifted factors, so `M` splits mod the chosen prime and irreducibility is shown
  by recombination.
- Negative control `ProbesNeg2.lean`: `M`'s constant term changed to `2`, and `≥ 5` lifts. Both are caught (2 errors).

**Draft v2.** The files are in `~/scratch/adr65/c6a/d12/frozen-v2/`. `Draft.lean` is unchanged (`64b5cfcf7106…`).
`Probes.lean` is `8db5be610260…`, with 27 `#guard`s, all passing.

### 26.9 C6a-1/C6a-2 draft signed off (the lead, 2026-12-17)

> Signed off: C6a-1/C6a-2 draft (Draft.lean 64b5cfcf…) with probes v2 (Probes.lean 8db5be61…), including probe 11
> (x⁴ − 10x² + 1 via recombination). Good catch on the vacuous guard. Build once the C6-7de gate lands; merge C6a-1+2
> together as planned.

### 26.10 C6a-1 and C6a-2 built (2026-12-17)

**Branch** `adr65-c6a12`, worktree `~/scratch/wt-adr65c6a12`. The modules are in `Risch/GC/C6a/`, namespace
`Risch.GC.C6a`. All 16 signed declarations (C6a-1's 7 definitions and 2 theorems, C6a-2's 4 definitions and 3
theorems) are text-identical to the signed draft (`64b5cfcf…`): checked by script, and the theorems are pinned below.

| item | modules | lines | estimate |
|---|---|---|---|
| C6a-1 `flattenNF` | `Flatten` (123), `FlattenComplete` (294) | 417 | 300–700 |
| C6a-2 `taylorCKc` | `Taylor` (112), `TaylorEq` (228) | 340 | 400–900 |
| **total** | | **757** | 700–1,600 |

The factor is 0.47–1.08 of the estimate, below its middle. Two sub-agents built the items in their own worktrees
(branches `adr65-c6a1`, `adr65-c6a2`), and they were merged here. They ran only capped single-file compiles and no
`lake build`.

**C6a-1's route.**
- **Soundness.** Unpack the checks. `fact_irreducible_of_checkIrrZ` gives the field. `ι` is `AdjoinRoot.lift` at
  `β` through `NF.equivAdjoinRoot`, and `evalQ_eq` and `toPoly_mapNF` translate the computed checks.
- **Completeness.**
  - F2's `findShift_spec`, `irreducible_normQ` and `monic_normQ`, plus `natDegree_normQ_shift` (`deg M = P.d·deg q`),
    then `zcertOf_complete`.
  - `gcd_linear`: over an algebraic closure of `NF M`, F2's `normQ_map_eq_prod` and `M` squarefree make `γ` a root of
    exactly one conjugate factor. So the gcd's roots are one root of the separable `P`, and the gcd is linear.
- The producer's body is unchanged.

**C6a-2's route.**
- **The adjugate.** `toPoly_madjK` shows `madjK` is Mathlib's `adjugate` (`Matrix.adjugate_fin_succ_eq_det_submatrix`,
  `toPoly_detAux`).
- **`taylorCKc_eq`** follows class P's `taylorPK_eq` (the `ag_*` lemmas, `branchK_eq`, and a new `ag_foldl`), then
  C6-7de's `branchC_eq_WA` and `taylorC_eq`.
- **`yA_eq_of_check` is proved without determinants.**
  - Write `y = Σ cᵢwᵢ`. Then `H(x, Y) := Σᵢ cᵢ·(∏_{j≠i} dⱼ)·Σᵣ nᵢᵣYʳ − (∏ dⱼ)·Y` vanishes at `y`, so the monic `F`
    divides it.
  - At a checked `y_A′`, `0 = H(x_A, y_A′) = ∏dⱼ(x_A)·(Σ cᵢ(x_A)aᵢ − y_A′)`.
  - So only `dⱼ(x_A) ≠ 0` and `checkYA` are used. The statement keeps the signed hypotheses: it uses fewer than it
    has, as E5′ did.
- **`genericA_of_nonWeier`** takes `Rg = D·∏dⱼ·q₂`, from C6-7de's `R_ne_zero`, `R_eval_ne_zero` and
  `fy_ne_zero_of_q2`.

**Tests.**
- `Test/Adr65C6a1.lean`: probes 1–5 and 11, 16 `#guard`s.
- `Test/Adr65C6a2.lean`: probes 6–10, including the hand-checked `[[1/6, −1/9]]`.
- Each sub-agent ran a negative control on its test file (2 flipped guards, 2 errors each).

**Lemma map.** Rows RISCH-0065-67 (C6a-1) and 68 (C6a-2). Trager's lemma is cited as F2 cites it (GCL
Theorems 8.17–8.18), marked unverified here.

**Trust base, for sign-off** (`Test/Adr65Statements.lean`, sections `C6a` and `C6aT`; `scripts/test_adr65_statements.py`).
- **The pins.** The five theorems in the signed draft's text, each with `type_of%` `rfl` and `#same_binders`.
- **Six new perturbations:**
  - `checkFlat_sound` without the root of `q`;
  - `checkFlat_sound` with the degree claim (false: probe 5);
  - `checkFlat_flattenNF` without irreducibility (false: probe 3);
  - `yA_eq_of_check` without `checkYA` (false: probe 6);
  - `taylorCKc_eq` without `genericA`;
  - `genericA_of_nonWeier` without `Rg ≠ 0`.
- All 146 patterns match exactly once.
- **Body pins** (the body-pinning rule, §18.17; my first version of this note wrongly said the file pins only
  statements, and the lead corrected it). Section `C6aBody` has 17 body pins: `rfl` against verbatim copies.
  - C6a's ten definitions: `evalQ`, `embNF`, `mapNF`, `flatField`, `checkFlat`, `flattenNF`, `madjK`, `checkYA`,
    `genericA`, `taylorCKc`.
  - The K-level class C definitions the five statements name: `trMK`, `discBK`, `checkPtAK`, `atAK`, `branchCK`,
    `taylorCK`, `yA`.
  - Four body perturbations: `checkFlat` without the root check; `embNF` at `β²`; `checkYA` without
    `F(x_A, y_A) = 0`; `genericA` without `F_y ≠ 0`. That makes 150 patterns, each matching exactly once.
  - **Helpers not body-pinned (the lead's decision, 2026-12-17).** The 17 pins and four body perturbations are the
    set. The helpers stay unpinned, for these reasons:
    - `checkIrrZ` and `zcertOf` have proved soundness and completeness (`irreducible_of_checkIrrZ`,
      `zcertOf_complete`).
    - F2's `normQ`, `shiftNF`, `findShift` and `shiftBound` only feed the producer's output, which the pinned
      `checkFlat` checks.
    - The series operations, `detAux` and the matrix helpers are covered by `taylorCKc_eq`, which equates the
      computed matrix with the spec-level `taylorCK`.

**Checks (2026-12-17).**
- `lake build Risch` (heavy mode, after waiting for the gate lock): 6,456 jobs, ok.
- `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for `checkFlat_sound`,
  `checkFlat_flattenNF`, `yA_eq_of_check`, `taylorCKc_eq` and `genericA_of_nonWeier`.
- No `sorry`; `check_imports` passes.
- `Test/Adr65Statements.lean`: 0 errors. The 5 statement pins and 17 body pins hold.
- `Test/Adr65C6a1.lean` and `Test/Adr65C6a2.lean`: 0 errors.
- The ten new perturbations (`~/scratch/adr65/c6a/run_new_perturb.py`, which compiles the honest file first and
  flags wrong-reason catches) are all caught for the right reason.
  - **The statement perturbations** fail at the pin's `exact` line and at its `type_of%`/`#same_binders` lines.
  - **The body perturbations** fail at their `rfl` line.
- The full `test_adr65_statements.py` (heavy mode) passes: 2 positive, 150 negative controls.
- `preflight.sh` passes.

**Corrections made during the checks.**
- The first run found the pin sections lacking the local `tp` notation. The honest file did not elaborate, so 9 of
  10 perturbations were "caught" for the wrong reason. The notation is now added, and the helper compiles the honest
  file first.
- Three hypothesis removals failed with "unknown identifier", because the removed name was still in the pin's
  `exact` line. Each now replaces the name with `sorry` there, so the perturbed copy elaborates and fails only on the
  comparison.
- The `checkYA` body perturbation is re-bracketed. It had failed with a parse error.
- 54 earlier perturbations have the same unknown-identifier pattern
  (`~/scratch/adr65/c6a/wrong_reason_survey.txt`). They will be fixed right after C6a-1+2 lands, as their own small
  trust-base change (the lead, 2026-12-17).

**Trust base signed off (the lead, 2026-12-17).**

> Signed off: the C6a trust-base diff on adr65-c6a12 (b4708cfd, bbbb3492, 4ffd0e3d, c4d9aae0): sections C6a, C6aT
> and C6aBody (5 statement pins, 17 body pins) and the 10 perturbations, all caught for the right reason. Run
> pre-flight and gate it. Then the 54 wrong-reason perturbations as their own small trust-base change, then
> C6a-3+4's design.

## 27. C6a-3 and C6a-4: the support and the residue divisor over `Kᵢ` (design v1, 2026-12-17, for the lead's sign-off)

**Scope.** §26.2's C6a-3 (C6-1) and C6a-4 (C6-2), under D-C6a-1 (b), base change, and D-C6a-2, degree 0 as a
runtime gate with R-C6c-2. The survey is in `~/scratch/adr65/c6a/survey_c6a34.md`. The search agent read the stale
shared checkout, so its "not on main" claims about `supportC2` and `accept_sound_any` were wrong; both are on main.

### 27.1 What class P's route needs, and what class C must replace

P8 base-changes a ℚ-support with M2's `b2_G`, `b2_H`, `b2_facs`, `sepFK` and `PlaceWK.bcAt`, whose data is the ℚ
data mapped by `mapP`. It proves `SuppFacts` over `K` with `suppFacts_b2_P`, which has no smoothness hypothesis. That
lemma needs:
- `hmaxK` (basis facts over `K`);
- `hspK` (span = integral closure over `K`);
- each base-changed fibre's `checkFibreK` (`hsepF`).

| piece | class P | smooth? | class C |
|---|---|---|---|
| `hmaxK` | `cb_basisFacts_transfer` (`M2/Bases.lean:108`) | no: any ℚ-basis | reused |
| `hspK` | `span_bcP` (through `span_powP`) | **yes** | `span_eq_integralClosure` (`GC/K/Maximal.lean`) from `checkMax` over `K` (`checkMax_map`) |
| uniqueness of each `bcAt` place | `placeIs_eq_of_check_of` | no | reused |
| existence, index 1 | `lb_exists_place_bc` (`M2/LocalBC.lean:30`) | no | reused |
| completeness: every place over `P` is some `bcAt w μₖ` | `place_complete_P` (`LocalP.lean:110`) | **yes** (point model) | **new, algebraic** |
| distinctness: distinct `μₖ` give distinct places | `place_distinct_P` (`LocalP.lean:167`) | **yes** | **new, algebraic** |
| the fibre and separator checks | `b2_fibre_ok_P`, `sepFK_fibre_ok_P` | only through the two above | generic copies |
| residue at a base-changed place | `res_at_bc` (`ResAtBC.lean:42`) | **yes** (`OverPlσP`) | **new**: C4's `res_fin_alg`/`res_inf_alg` over `K`, plus the reading's base change |
| the average into `Kᵢ` | `avg_step` (`ResAtBC.lean:118`) | no | reused |

### 27.2 Items

**C6a-3, the support over `K`** (C6-1). Sub-items, sizes and routes:
- **(a) Bridges, 100–200 lines.**
  - `mapC`, `mapB`, `mapMC` at `Rat.castHom K` agree with `Curve.baseChange`, `OrderBasis.bc` and `MaxCert.bc`
    (expected `rfl`; to be checked in the draft).
  - `hmaxK` comes from `cb_basisFacts_transfer`.
  - `hspK` comes from `span_eq_integralClosure` and `checkMax_map`.
- **(b) The algebraic local lemmas `place_complete_C` and `place_distinct_C`, 400–800 lines.**
  - Their statements are class P's, with `hsm`/`hsmK` replaced by `hmaxK`/`hspK`.
  - The route is §26.2's. `OC_K` is spanned by `B`, as `OC` is, so `OC_K / P·OC_K ≅ κ(P) ⊗_ℚ K ≅ ∏ₖ K[t]/(μₖ)`.
  - Here `μ_w = ∏ μₖ` over `K` is separable, so `P·OC_K` is radical.
  - So the primes over `P` are exactly the kernels of `OC_K → K[t]/(μₖ)`, which are pairwise distinct. Each is the
    place named by `bcAt w μₖ` (by `lb_exists_place_bc`'s identification).
- **(c) Generic `b2` lemmas, 400–600 lines.** `b2_local_gen`, `b2_local_w_gen`, `b2_fibre_ok_gen` and
  `sepFK_fibre_ok_gen` take completeness and distinctness as hypotheses.
  - They are class P's proofs with the two smooth calls replaced by those hypotheses (from `B2P.lean` and
    `SepP.lean`, 518 lines).
  - P8 itself is not touched (D-C6a34-1).
- **(d) `bcSupp` and `suppFacts_bcSupp`, 150–300 lines.**
  - `bcSupp F P S₀ C B mc Bi mci s : WSuppK (NF P) Unit` base-changes a checked ℚ-support. It is P8's `supportPK`
    body over an arbitrary `s`.
  - `suppFacts_bcSupp`: `SuppFacts S₀ C B mc Bi mci s → SuppFacts (F P).toIrrCert (mapC ι C) (mapB ι B)
    (mapMC ι mc) (mapB ι Bi) (mapMC ι mci) (bcSupp … s)`, under `checkAccept`.
  - The run applies it to C4's `resSuppC` (fibres over the factors of `R.d`, and infinity), which is computed from
    `f` (rule 9c).
- **Total 1,050–1,900** (§26: 1,000–2,000).

**C6a-4, the residue divisor over `Kᵢ`** (C6-2). Sub-items, sizes and routes:
- **(a) Definitions, 100–200 lines** (P8-D3's shape):
  - `resPolyC C B mc R := resFinC … * resInfC …`;
  - `resFactorsC` (`factorQ`, monic irreducible);
  - `resFieldC i := nfParams Rᵢ` (degree ≥ 2; linear factors stay with C4's `resDivC`);
  - `factResFieldC` (from `checkIrrZ`);
  - `resDivCK F S₀ C B mc Bi mci R i : Option (ℕ × WSuppK (NF (resFieldC i)) Unit × List Mults)`. Its support is
    `bcSupp` of `resSuppC`. Its values come from C4's readings (`readFinC`, `readInfC`: polynomials mod `μ_w`),
    averaged by M3's `avgInfK`, written in coordinates by `crdK`, and scaled by the lcm `m`. There is one `Mults`
    per coordinate `k < deg Rᵢ`.
- **(b) The residue at a base-changed place, 300–600 lines.**
  - `res_fin_alg` and `res_inf_alg` (C4-S3, ℚ, `ReadRes.lean`) are ported to curves over `K` with `PlaceWK K W`, on
    K0's generic `IsExpansion` (`GC/K/Defs.lean`). They say that the reading at a checked place is the residue of
    `ε(r)·dX` for **every** expansion `ε`, so no expansion uniqueness is needed.
  - `readFin_bcAt` then shows that the reading at `bcAt w μₖ` is C4's reading at `w`, mapped and reduced mod `μₖ`.
    This is computation on mapped data.
  - Together they replace `res_at_bc`'s smooth step.
- **(c) `resDivCK_spec`, 300–600 lines,** in P8's shape but algebraic. Its conjuncts:
  - `1 ≤ m`;
  - `SuppFacts` over `mapC ι C`;
  - length `= deg Rᵢ`;
  - for each `k`, `checkMults`;
  - at each listed place `Q`, with any expansion `ε_Q`: `m·crdK a_Q k = e_Q·wdivFun … Q`, where
    `a_Q = Tr(res_Q)/deg μₖ` and `res_Q` is the residue of `ε_Q(r)·dX` (with `avg_step`).

  Unlisted places carry 0 (`mem_of_root_K`, generic). The semantic form (realizations, `DPlace`: P8's last
  conjunct) is left to C6-4, the semantic link (§15.9), as C4 is algebraic only (D-C6a34-2).
- **(d)** The executable version (`@[csimp]`) only if the run needs it. Sized in C6c.
- **Total 700–1,400** (§26: 800–1,500).

### 27.3 Decisions for sign-off

- **D-C6a34-1. Generic copies of P8's `b2` lemmas (recommended).** New `_gen` lemmas take completeness and
  distinctness as hypotheses, and P8 is left unchanged.
  - This duplicates about 500 lines of proof with P8. They will be recorded as a known-debt entry (dated ID), with
    the fix: re-derive P8's lemmas from the `_gen` ones.
  - The alternative is to refactor P8 now. That touches class P's proofs (not its statements) and its pinned files'
    imports, and needs class P's gate.
- **D-C6a34-2. `resDivCK_spec` is algebraic** (residues through expansions, as C4). The `DPlace` form moves to C6-4.
  - The alternative is to include `DPlace` now. That needs C6-4's semantic link for class C first.
- **D-C6a34-3. Support by `bcSupp` of any checked ℚ-support**, used on `resSuppC`, rather than a fixed
  `supportCK` from `supportC2`. One lemma serves the residue divisor, and also C6c's torsion supports.
- **D-C6a34-4. Order and merges.** First C6a-3 (a)–(d), with a Lean draft and probes for sign-off; then C6a-4 the
  same way. One merge at the end of C6a, which closes known debt 47 (D-C6a-1).

### 27.4 Estimate and stop rule

| item | §26 | this design |
|---|---|---|
| C6a-3 | 1,000–2,000 | 1,050–1,900 |
| C6a-4 | 800–1,500 | 700–1,400 |
| **total** | 1,800–3,500 | **1,750–3,300** |

C6a as a whole: 757 lines built so far plus this design gives 2,507–4,057, against §26's 2,500–5,100 and stop rule
6,600. That rule stands. C6a-3+4 gets its own checkpoint stop at **4,300** (1.3 × 3,300).

### 27.5 Checklist notes (for the drafts)

- **Degenerate probes.**
  - `K = ℚ(i)`, with a ℚ-place whose `μ_w = t² + 1` splits into two places, and one whose `μ_w = t² + 2` stays
    irreducible (one place, residue degree 2).
  - A place at infinity.
  - A **singular** curve's place: a node over `x = 0` (two ℚ-places), and a cusp (`e = 2`), so that the
    non-smooth route is exercised.
  - A residue factor `Rᵢ` of degree 2 whose residues sit at conjugate places.
- **Forgeries (rule 9b).**
  - A `bcSupp` input `s` that passes `checkSuppK` over ℚ but misses a fibre: `SuppFacts`' completeness must fail.
  - A `bcAt` with `μₖ` not dividing `μ_w`: `checkPlaceK` rejects it.
  - Multiplicities moved to an unlisted place.

### 27.6 Sign-off (the lead, 2026-12-17)

> Signed off: ADR 0065 §27 (486d32b3), D-C6a34-1 to D-C6a34-4 as written: _gen versions of P8's b2 lemmas with the
> ~500 duplicated lines recorded as known debt (dated ID), the algebraic resDivCK_spec with the semantic form in
> C6-4, one bcSupp over any checked ℚ-support, and drafts with probes for C6a-3 then C6a-4, merged together at the
> end of C6a (closing known debt 47). Checkpoint stop at 4,300. Draft C6a-3's statements and probes.

### 27.7 C6a-3: statement draft v1 (2026-12-17, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6a/d3/frozen-v1/`:
- `Draft.lean`, sha256 `e8af16c08cf6…`;
- `Probes.lean`, sha256 `e9f3008bbd55…` (the draft plus the probes).

Both elaborate against main (`ed989f53`). The only `sorry`s are the theorem statements.

**Statements** (namespace `Risch.GC.C6a`):
- **(a) Bridges.**
  - `mapC_rat`, `mapB_rat`, `mapMC_rat`: class C's maps at `Rat.castHom K` are P8's `baseChange`/`bc`. All three
    hold by `rfl` (probe 1).
  - `basisFacts_bcC`: `BasisFacts` over `K`, finite and at infinity, from `checkAccept`.
  - `span_bcC`: the span over `K` is the integral closure, from `checkAccept`. This is P8's `span_bcP` without
    smoothness.
- **(b) The local facts.**
  - **Definitions** `CompleteBC` and `DistinctBC`: the conclusions of class P's `place_complete_P` and
    `place_distinct_P`, quantified over every witnessed ℚ-place, with the same binders.
  - **Theorems** `place_complete_C` and `place_distinct_C`: they prove the two from `BasisFacts` and the spans over
    ℚ and over `K`, for any curve, by the algebraic route of §27.2.
- **(c) The `_gen` lemmas.** `b2_local_gen`, `b2_local_w_gen`, `b2_fibre_ok_gen` and `sepFK_fibre_ok_gen` are
  generated from P8's text. The binders `hsm` and `hsmK` are removed, and `(hc : CompleteBC S₀ S C B)
  (hd : DistinctBC S₀ S C B)` is inserted after the basis facts over `K`. The conclusions are unchanged.
- **(d)** `bcSupp` (P8's `supportPK` body over any `s`) and `suppFacts_bcSupp`: `SuppFacts` over ℚ and
  `checkAccept` give `SuppFacts` over `NF P`.

**Rule 9c.**
- `bcSupp`'s inputs are `C`, `mc`, `mci` (from C1) and `s`, the ℚ-support. In the run, `s` is computed from `f`
  (C4's `resSuppC` or C2's `supportC2`).
- `suppFacts_bcSupp` holds for any `s` with `SuppFacts`, so `s` is never trusted.

**Probes.** 12 checks, all passing (9 `#guard`s and 3 `rfl` examples). The curves are over ℚ, and `K = ℚ(i)`.

| # | probe | result |
|---|---|---|
| 1 | `mapC`, `mapB`, `mapMC` at `Rat.castHom` versus `baseChange`/`bc` | `rfl` |
| 2 | **a node with conjugate tangents**, `y² + x²(1 + x) = 0` (tangents `y = ±ix`) | over `x = 0`: **one** ℚ-place (`[1]`), **two** ℚ(i)-places (`[1, 1]`); both supports pass `checkSuppK` |
| 3 | a node with rational tangents, `y² = x²(1 + x)` | two places over ℚ and over ℚ(i); `checkSuppK` passes |
| 4 | a cusp, `y² = x³` | one place with `e = 2`, over ℚ and over ℚ(i); `checkSuppK` passes |
| 5 | `y² + x² + 2 = 0` (the discriminant's factor `x² + 2` stays irreducible over ℚ(i)) | `checkSuppK` passes, finite and at infinity |
| 6 | **forgery**: a ℚ-support with one fibre removed | passes `checkSuppK` over ℚ, and its base change passes over ℚ(i). So `suppFacts_bcSupp` must take `SuppFacts` (which includes completeness), not `checkSuppK` |
| 7 | **forgery**: `bcAt w (t − 1)` with `t − 1 ∤ μ_w` | `checkPlaceK` rejects it |

Probes 2–4 exercise the non-smooth cases: a node whose places split under base change, and a ramified cusp.
`#guard` can't check the completeness and distinctness theorems themselves, which are Props. The probes check the
computed supports those theorems are about.

**Harness negative control.** `ProbesNeg.lean` flips two guards: probe 2's count becomes `[1]`, and probe 7 becomes
`true`. Both errors are reported (2 errors).

### 27.8 Where `SuppFacts` over ℚ comes from (the lead's question), and draft v2 (2026-12-17)

**The question.** Is there a proved theorem giving `SuppFacts` over ℚ for the support C6c will use (C4's `resSuppC`,
D-C6a34-3), or for `supportC2`?

**Answer: yes, and probe 6 was misread.** `SuppFacts` (`Risch/GC/K/G3a.lean`) is exactly `checkSuppK`'s semantic
content. `Risch.GC.K.checkSupp_facts` turns `checkSuppK = true` into `SuppFacts`, whose fields are:
- the basis facts;
- the span;
- each listed fibre's `checkFibreK`;
- the fibre at infinity;
- distinct `π`s.

It does **not** say which fibres are listed. So the ℚ side is proved:
- **`resSuppC`:** `checkSupp_facts` of `Risch.GC.C4.checkSupp_resSupp` (`Risch/GC/C4/ResDiv.lean:64`), under
  `checkMax C B mc`, `2 ≤ C.n`, `C.low.length = C.n` and `R.d ≠ 0`, with `(Bi, mci) = R2.finite C.atInf`;
- **`supportC2`:** `checkSupp_facts` of `Risch.GC.C2.supportC2_total`.

**Probe 6 corrected.** A support missing a whole fibre passes `checkSuppK`, so it **has** `SuppFacts`. Its lesson is
that coverage (which fibres are listed) is a separate fact. Over ℚ, C4 proves it for `resSuppC`
(`Risch.GC.C4.listed_of_mem`: every place containing `R.d` is named). Draft v1 had no coverage statement over `K`.

**Draft v2: three changes.** The files are in `~/scratch/adr65/c6a/d3/frozen-v2/`: `Draft.lean` `4f4df0828b43…`,
`Probes.lean` `19216c0edd22…`.
1. **New `listed_bcSupp` (C6a-3-S7), coverage over `K`.** If every finite place of `C` containing `g` is named in `s`
   (over ℚ, `listed_of_mem` for `g = R.d`), then every finite place of `C_K` containing `g` is named in `bcSupp s`.
   The proof: `Q′` lies over a ℚ-place `v ∋ g`, which is named by some `w`; `CompleteBC` makes `Q′` a `bcAt w μₖ`;
   and `b2_G` lists every `bcAt w μₖ`. C6a-4's "unlisted places carry 0" uses it.
2. **`basisFacts_bcC`, `span_bcC`, `suppFacts_bcSupp` and `listed_bcSupp` take `checkMax C B mc` and
   `checkMaxAt C.atInf Bi mci`, not `checkAccept`.** `resSuppC`'s bases at infinity come from `R2.finite C.atInf`,
   but the accepted certificate's come from `absIrrDecide` (`round2`/`decideFrom`), and they need not be equal. With
   the ℚ checks as hypotheses, the statements apply to both supports. `checkAccept` contains both checks, so nothing
   is lost.
3. **Probe 6's comment** now states the corrected lesson.

**No R-C6c-3 is needed for `SuppFacts`.** It is proved (`checkSupp_facts`, `checkSupp_resSupp`, `supportC2_total`),
and coverage is proved over ℚ (`listed_of_mem`) and stated over `K` (`listed_bcSupp`).
- **One wiring note for C6c:** when the run uses `resSuppC` with the accepted `B, mc`, it must pass `resSuppC`'s own
  `Bi, mci` (from `R2.finite`) to `suppFacts_bcSupp`, not the accepted ones. The v2 statements allow that.

**Checks.** The probes (12 checks) pass unchanged, and the harness negative control reports 2 errors for 2 flips.

### 27.9 C6a-3 draft v2 signed off (the lead, 2026-12-17)

> Signed off: C6a-3 draft v2 (Draft.lean 4f4df082…, Probes.lean 19216c0e…), including listed_bcSupp (coverage over
> K) and the checkMax/checkMaxAt hypotheses in place of checkAccept, plus the C6c wiring note about resSuppC's bases
> at infinity. Good work turning the question into two real fixes. Build C6a-3 and draft C6a-4.

### 27.10 C6a-4: statement draft v1 (2026-12-17, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6a/d4/frozen-v1/`:
- `Draft.lean`, sha256 `a29b966bf4e7…`;
- `Probes.lean`, sha256 `86873115654f…`.

Both elaborate against `adr65-c6a34`, which has C6a-3's signed `bcSupp`. The only `sorry`s are the theorem statements.

**Definitions** (namespace `Risch.GC.C6a`), in P8-D3's shape on C4's readings:
- `resPolyC = resFinC · resInfC` (`none` when `resInfC` is);
- `resFactorsC` (`factorQ`, made monic);
- `resFieldC i` (`nfParams Rᵢ`; a default field when the degree is below 2, as P8);
- `avgFinC` and `avgInfC` (M3's `avgInfK` on C4's `readFinC`/`readInfC`);
- `resDivCK C B mc R i`:
  - its support is `bcSupp` of `resSuppC`, with `resSuppC`'s `mci` from `R2.finite` (§27.8);
  - its scale is `m = denLcmL` of the `crdK` coordinates;
  - it has one `Mults` per coordinate `k < deg Rᵢ`, with entries `(m·crdK a k).num`.

**Theorems.**
- **`readFin_bcAt` and `readInf_bcAt`** (C6a-4-S1, S2). These are C4's `readFin_eq_res` and `readInf_eq_res` at
  `bcAt w μₖ`. For **any** expansion `ε` of `C_K` at the base-changed place, the residue of `r·dx` is C4's ℚ-reading
  at `w`, mapped and reduced mod `μₖ`. The left sides are C4's, with `bcMap`. At infinity the statement is on
  `C.atInf.baseChange K`, where `bcMap` lands; `atInf_baseChange` holds only propositionally, and the build transports
  across it. These two replace P8's smooth `res_at_bc`.
- **`resDivCK_spec`** (C6a-4-S3, algebraic, D-C6a34-2). It assumes C4's hypotheses (`checkMax`, a valid curve, `R.d`
  squarefree and monic) and factor `i` of degree ≥ 2. Its conjuncts:
  - `resDivCK = some (m, s, mDs)`, with `R2.finite C.atInf = some (Bi, mci)`;
  - `1 ≤ m`;
  - `SuppFacts` over `Kᵢ` with those bases;
  - `mDs.length = deg Rᵢ`;
  - `checkMults` for each coordinate;
  - at each listed `bcAt w μₖ` place, the divisor's coordinate `k` equals `m·crdK(Tr(r_w mod μₖ)/deg μₖ)_k`, where
    `r_w` is C4's reading;
  - coverage: every place of `C_K` containing `R.d` is listed.

  The realization (`DPlace`) form goes to C6-4. Degree 0 is not a conjunct (D-C6a-2, R-C6c-2).

**Rule 9c.** `resDivCK`'s inputs are `C`, `B`, `mc` (C1), `R` (C3's Hermite remainder) and `i`, which indexes the
computed `resFactorsC`. Nothing is supplied.

**Probes.** 10 `#guard`s, all passing.

| # | probe | result |
|---|---|---|
| 1 | `y² = x`, `dx/(x² + 1)` | factors `z` (from `∞`) and `z² + 1/4` (residues `∓i/2`) |
| 2 | its divisor at `z² + 1/4` (`Kᵢ = ℚ(ρ)`, `ρ² = −1/4`) | `m = 1`. Coordinate 0 is all 0. Coordinate 1 is `−1`, `+1` at the two places over `x² + 1` (they split over `Kᵢ` into two fibres): the residues `∓ρ`. `∞` carries 0. **Computed by hand to the same values.** Each coordinate sums to 0 |
| 3 | the linear factor `z` | no `Kᵢ` divisor (C4's `resDivC` covers it) |
| 4 | **singular**: the node `y² + x²(1 + x) = 0` (C1's basis `{1, y/x}`), `r = y/x²·dx` | factors `z`, `z² + 1`. Over ℚ(i), one fibre over `x` with **two** places (the node's branches split). Coordinate 1 is `−1`, `+1`: the residues `±i` in the basis `{1, i}`. Each coordinate sums to 0 |
| 5 | **forgery**: one extra multiplicity on an unlisted place, both examples | `checkMults` rejects it |
| 6 | precondition `hR`: `d = x²` (not squarefree) | only `z`: the residue machinery needs the squarefree Hermite remainder, so the spec assumes `hR` |

Probes 2 and 4 also check, on these examples, the degree-0 claim R-C6c-2 asks C6c to prove.

**Harness negative control.** Two flipped guards (probe 2's values, probe 5) give 2 errors.

### 27.11 C6a-4 draft signed off (the lead, 2026-12-17)

> Signed off: C6a-4 draft (Draft.lean a29b966b…, Probes.lean 86873115…): resPolyC, resFactorsC, resFieldC, avgFinC,
> avgInfC, resDivCK, readFin_bcAt, readInf_bcAt and the algebraic resDivCK_spec (degree 0 left to R-C6c-2, the
> realization form to C6-4), with the 10 probes. Build C6a-4 once C6a-3 is in; merge C6a-3+4 together and close known
> debt 47.

### 27.12 C6a-3 and C6a-4 built (2026-12-17)

**Branch** `adr65-c6a34`. The modules are in `Risch/GC/C6a/`. All 18 signed theorems (C6a-3's 13 and C6a-4's 3, plus
the two assembled C6a-3 theorems) are text-identical to the signed drafts (C6a-3 v2 `4f4df082…`, C6a-4 v1
`a29b966b…`), checked by script.

| item | modules | lines |
|---|---|---|
| C6a-3 | `BCDefs`, `BCBridge`, `B2Gen`, `BCSupp`, `LocalC`, `BCSigned` | 1,064 |
| C6a-4 | `ResDivDefs`, `ReadBC`, `ResDivSpec` | 864 |
| **total** | | **1,928** |

This is against the 1,750–3,300 estimate and the 4,300 checkpoint (§27.4). Six sub-agents built the parts in their
own worktrees; I assembled them. Only single-file compiles were used until the full build.

**Routes.**
- **The local facts (`LocalC`).** Every element of `OC_K` is `g(s)` modulo each prime over `P`, for one generator `s`.
  So two such primes both containing `μₖ(s)` are equal, which gives completeness. Distinctness follows from
  coprimality.
- **The residue at a base-changed place (`ReadBC`).** The expansion over `K` is pulled back along `bcMap`, and C4's
  `res_fin_alg`/`res_inf_alg` are restated for any ring hom into a field. No uniqueness is needed.
- **`resDivCK_spec`** follows P8's bookkeeping. No reading is `none` under its hypotheses.

**Known debt.** `2026-12-17-b2gen-dup`: about 420 lines duplicated from P8 (D-C6a34-1). Debt 47 is closed.

**Checks.**
- `lake build Risch`, through `build_run.sh`: 6,466 jobs, ok.
- `#print axioms` gives only the three standard axioms for all 16 C6a-3 and C6a-4 theorems.
- No `sorry`; `check_imports` passes; `preflight.sh` passes.
- `Test/Adr65Statements.lean`, `Test/Adr65C6a3.lean` and `Test/Adr65C6a4.lean`: 0 errors.
- The full `test_adr65_statements.py` passes: 2 positive, 160 negative controls.

**Trust base, for sign-off** (commit `11574bcf`).
- **Sections `C6a3`, `C6a3Body`, `C6a4`, `C6a4Body`:**
  - 16 statement pins;
  - 14 body pins: `CompleteBC`, `DistinctBC`, `bcSupp`; C6a-4's six definitions; and C4's `readFinC`, `readInfC`,
    `resFinC`, `resInfC`, `resSuppC`, which had no body pins (C4 predates §18.17).
- **Ten new perturbations** (6 statement, 4 body).
- **Two C4 perturbations given a context line,** because C6a-4's pins repeat their text.
- **The right-reason run** (`run_subset.py`: the honest file first, CPU-time limits, WRONG REASON flagged), 12
  perturbations. The honest file compiles with no errors, and 11 of 12 are caught for the right reason. The twelfth,
  `readInf_eq_res` without `hBi`, is one of the 54 old wrong-reason perturbations, fixed on `adr65-perturb-fix`. Its
  line numbers and errors are in `~/scratch/adr65/c6a/pins34/perturb.log`.
- **`readFin_eq_res with dX/dt off by t`** is caught by deterministic heartbeat timeouts on its comparison lines. With
  100× the heartbeats it ends in two clean type mismatches (`~/scratch/adr65/c6a/hb/RESULT.md`): **caught; the
  comparison is merely slow** (accepted, §28.6–§28.7).

**Trust base signed off (the lead, 2026-12-17).**

> Signed off: C6a-3+4 trust-base diff 11574bcf (16 statement pins, 14 body pins including C4's five, 10 perturbations,
> 2 context lines). The readInf_eq_res wrong-reason case is covered by adr65-perturb-fix; make sure that branch merges
> soon after so no known wrong-reason control remains on main. Gate adr65-c6a34 and close known debt 47.

## 28. C6c: the run `integrateMC` and `completeOn_MC` (design v1, 2026-12-17, for the lead's sign-off)

**Scope** (§21.5's C6c row, with the requirements assigned to C6c since):
- the run, assembling C3, C4, C4b, CG and the log part, with C6a and C6-7 over `Kᵢ`/`K′`;
- the headline `completeOn_MC : CompleteOn2 SC integrateMC`, and the genus-0 corollary `integral_of_genus0`;
- the semantic links C6-3, C6-4 and C6-6;
- R-C6c-1 (tube and separator witnesses at almost all primes, over ℚ and over `K`);
- R-C6c-2 (the residue divisor has degree 0);
- §27.8's wiring note;
- C6-9's place.

The surveys are in `~/scratch/adr65/c6c/survey_run.md`. This is a design only: there are no Lean drafts yet (D-C6c-1).

### 28.1 What the run must do, and what is missing

`AlgResult2` has three answers: `integral`, `notElementary` and `refused why`. **There is no `unknown`.**
`CompleteOn2.total` requires that the run never refuses an input in scope. So **every search the run makes on an `SC`
input must be total**: the prime and witness search, the base-point search, and the order search. Class P maps "no
order found" to `.refused .outOfScope`, which is sound only because its order search is proved total (`ordFuelP`).
Class C must do the same. This is the main cost driver below.

| run step | exists | missing |
|---|---|---|
| scope, certificates | `absIrrDecide`, `absIrrDecide_complete` | `SC` (ADR text only) |
| integrand on the basis `B` | class P's `gP` (power basis) | a converter for class C's `B` |
| Hermite | `hermC`, `checkHerm_hermC` | none |
| residue routing | `resZeroC`, `resRatC`, `resFactorsC` | none |
| residue-free path (C4b) | `sysC`, `sysC_iff` (C4b-S3), `sysC_sound` | a computable antiderivative (`algPartC` is noncomputable; build it as P5's `antiP`) |
| genus 0 (D-CG-2) | CG-1 `principal_of_mem_LSub`, CG-2 `principal_of_genus0` | a computable vector of `L(E)` (`LSub` is noncomputable) |
| divisors over `Kᵢ` | `resDivCK`, `resDivCK_spec` (C6a) | the degree-0 proof (R-C6c-2) |
| prime and witnesses | `primeSearchCK` (`Nat.find` on good reduction), `checkTubeK`, `checkSepK` | existence of the full witness set at almost all primes (R-C6c-1), and a search over it |
| base point over `K′` | `exists_basePointK`, `exists_nonWeierCK`, `flattenNF`, `taylorCKc` (existential or checks) | a computable producer: an `x_A` with `R(x_A) ≠ 0`, a factor of the fibre, `flattenNF`, then `a` and `y_A` |
| the order over `𝔽_q` | `torsion_iff_red_C_K`, `torsion_iff_red_C_ext` (they take `hred`) | a computable order search on the reduced curve, L9 `principal_baseChange` (§19.15), and termination (`Pic⁰(𝔽_q)` finite) |
| `N·D` principal over `Kᵢ` | `PrincipalRel` | a computable witness `φ` (the same `L(E)` machinery as genus 0) |
| the log part as an answer | `AlgAntider2.blocks`: root sums over ℚ-factors with `AElt` coefficients, which fit `Kᵢ = ℚ(ρᵢ)` as for class P | class C's `logBlocks`, the remainder and the residue-free tail |
| soundness of `notElementary` | GCInt's generic `DPlace`, `residueFree_of_family`, `res_fin_read`/`res_inf_read` | C6-3 (`deg` of a realization), C6-4 (every `DPlace` is a C2 place), C6-6 (Liouville with zero residues: `hcomplete` for class C) |

### 28.2 The requirements, settled

- **R-C6c-1, extended.** `ckPrime_K` consumes more than `ε` (`checkTubeK`) and `θ, η` (`checkSepK`): also `CheckI` on
  `θ`, the `p`-integrality of `x_A` and `a`, and the left inverse `leftInvPK` (L8-P). So the statement becomes:
  **at all but finitely many service primes, the whole `ckPrime_K` witness set exists at a base point with
  `R(x_A) ≠ 0`.**
  - The route is §25.4's: off `p ∣ D(x_A)`, the reduced fibre algebra is étale, so `A`'s idempotent and a separator
    exist; L8-P is C6-7de's `exists_leftInv_cofinite`.
  - The prime search becomes `Nat.find` on this existence (as D-C67a-2 amended), over ℚ and over `K′`.
  - **Size 600–1,300** (400–900 in §25.7, plus `CheckI` and the left inverse).
- **R-C6c-2, the route.** There is no curve-generic residue theorem in the library. The route:
  - trace each residue reading down to `Kᵢ(x)`, using C4's value lemma `e·A(P)/V′(α)` (`GC/C4/Value.lean`);
  - apply the residue theorem on `ℙ¹` (`residue_sum_abstract`, `Risch/JacK/ResidueAll.lean`, by partial fractions);
  - conclude `degWK (resDivCK … i)ₖ = 0` for every `k`.

  Then the run's degree gate is proved never to fire, so it is no exit. **Size 600–1,200.**
- **§27.8's wiring note.** The run calls `resSuppC` with the accepted `B, mc`, and passes `resSuppC`'s own `Bi, mci`
  (from `R2.finite`) to `suppFacts_bcSupp`. `resDivCK_spec` already does this (C6a-4).
- **C6-3, C6-4, C6-6.**
  - **C6-3** is `deg` of a realization, by §15.9's scoped route (`absIrrDecide_complete`, `checkAccept_map`,
    `irreducible_of_checkAccept`, Gauss): 150–400.
  - **C6-4** shows that every `DPlace` corresponds to one of C2's places, with `res` equal to the reading. It uses
    GCInt's generic `res_fin_read`/`res_inf_read`; class P's `GReal.complete` needs smoothness, so C6-4 goes through C2's
    fibre completeness instead: 600–1,200.
  - **C6-6** gives `hcomplete` for class C from C6-4, then GCInt's generic `residueFree_of_family`: 300–700.

### 28.3 Sub-stages

| stage | content | lines |
|---|---|---|
| C6c-1 | `SC`; the converter to `B`; the computable C4b antiderivative; residue routing; refusal outside `SC` (fall through to `integrateM4`/`integrateM3`) | 400–900 |
| C6c-2 | **computable Riemann–Roch spaces**: a vector of `L(E)` by linear algebra in `B`'s coordinates with order conditions at the support's places, generic over `K` (so over `Kᵢ`, `K′` and `𝔽_q`), as a checked witness (rule 9c), with completeness (`L(E) ≠ 0` ⇒ found); the genus-0 path D-CG-2 | 900–1,900 |
| C6c-3 | the order over `𝔽_q`: reduce `D`, `N` by `L(N·D̄)` tests, L9 `principal_baseChange`; **termination** from `Pic⁰(𝔽_q)` finite (via Riemann's inequality, which CG uses: each degree-0 class contains `D′ − g·P₀` with `D′` effective of degree `g`, finitely many over `𝔽_q`) | 1,500–3,000 |
| C6c-4 | R-C6c-1 (extended) and the prime and witness search; the base-point producer (`x_A` by `Nat.find` off `Rp`'s roots, the fibre factored by `factorNF`, `flattenNF`, `a` and `y_A` checked by `checkPtAK`/`checkYA`) | 900–1,900 |
| C6c-5 | the log part over `Kᵢ`: the degree gate with R-C6c-2's proof; torsion through `torsion_iff_red_C_ext` (`hred′` from C6c-3); `φ` for `N·D` (C6c-2); log blocks into `AlgAntider2`, the remainder, the residue-free tail | 1,600–3,200 |
| C6c-6 | the semantic links C6-3, C6-4, C6-6 | 1,050–2,300 |
| C6c-7 | `integrateMC`, `completeOn_MC` (sound, total, refusals), `integral_of_genus0` | 500–1,200 |
| **total** | | **6,850–14,400** |

**Against §21.5's 4,000–8,000.** The increase comes from three things:
- requirements assigned since: R-C6c-1, R-C6c-2 and the base-point producer, together 2,100–4,400;
- the `L(E)` machinery, which is noncomputable today;
- **the order search over `𝔽_q`.** §21.5 assumed it, but class P's `ordRedP` is shaped for class P, and class C has
  neither a search nor its termination.

C6-9 (debt 51, 2,000–4,000) is separate.

### 28.4 Decisions for sign-off

- **D-C6c-1. Split C6c into C6c-1 to C6c-7**, each with its own Lean draft and probes for sign-off and a +30% stop
  rule, merged at milestones:
  - C6c-1+2, which gives **a complete genus-0 run**, end to end;
  - C6c-3+4+5, which gives `g ≥ 1`;
  - C6c-6+7.
- **D-C6c-2. Every search is total, and the run has no `unknown`.** Each search is `Nat.find` on a proved existence
  (as D-C67a-2 amended): primes and witnesses (R-C6c-1), `x_A` (`Rp ≠ 0`), and the order `N` (`Pic⁰(𝔽_q)` finite).
  - The alternative, a computable Hasse–Weil fuel bound, is rejected: it needs Weil's theorem.
- **D-C6c-3. `L(E)` vectors are checked witnesses** (rule 9c). The run finds `φ` by linear algebra, and a checker
  verifies the order conditions on `E`'s support, which C6a's `bcSupp` lists. The same machinery serves the genus-0
  path, `N·D` principal over `Kᵢ`, and the order tests over `𝔽_q`.
- **D-C6c-4. R-C6c-1 is restated** as above (the whole `ckPrime_K` witness set), and **R-C6c-2's route** is the trace
  to `Kᵢ(x)` with the residue theorem on `ℙ¹`.
- **D-C6c-5. Order of work, and C6-9.**
  - C6c-1+2 first (genus 0 end to end), then C6c-6 (the semantic links, needed by `notElementary`'s soundness at every
    genus), then C6c-3, C6c-4 and C6c-5.
  - **C6-9 before C6c-7** (the headline pin), per D-C6-4 (agreed in principle at §21.7, re-confirmed in §22). So the
    genus-0 corollary is pinned without D-CG-3 (iii)'s narrowing. **For re-confirmation now, with the new total:**
    C6-9's 2,000–4,000 comes on top of 6,850–14,400.
  - The alternative is to pin C6c-7 with the narrowed corollary, and build C6-9 after it.

### 28.5 Checklist notes (for the drafts)

- **Rule 9c.** The run's searches produce witnesses (`φ`, `N`, `ε θ η L`, `x_A`, `a`, `y_A`, `Flat`), each checked.
  Problem data (`C`, `B`, `mc`, `R`, `Rᵢ`, `D`) is computed from `f`.
- **End-to-end path tests** (checklist item 5), at each milestone:
  - **genus 0**: `y² = x`, `dx/(x²+1)` (C6a-4's probe 1). Expected: `integral`, two logs over `ℚ(i)`.
  - **genus 1, torsion**: an elliptic curve with a torsion residue divisor. Expected: `integral`.
  - **genus 1, non-torsion**: expected `notElementary`, with `N` found over `𝔽_q` and descent over `K′`.
  - **singular**: the conjugate-tangent node of C6a-3/4.
  - **no rational base point**: the Fermat quartic (§19.30.3), through `K′`.
- **Degenerate probes:** `R = 0`; a linear residue factor only (C4's `resDivC` path); `deg E < 0` (`L(E) = 0`); a
  prime that divides `D(x_A)` (the witness search must skip it).

### 28.6 Sign-off (the lead, 2026-12-17)

> Signed off: ADR 0065 §28 (c907ea6e), D-C6c-1 to D-C6c-5, including the restated R-C6c-1 (whole witness set at
> almost all primes) and R-C6c-2's trace route. C6-9 before C6c-7's headline pin: re-confirmed, given the new total.
> Each sub-stage gets its own draft, probes and +30% stop rule. Start drafting C6c-1+2 (the genus-0 run end to end).

### 28.7 Scope adjustment: the log-part assembly moves to C6c-2 (the lead, 2026-12-17)

A complete genus-0 run needs, besides the principal certificate, the log-part assembly: the log blocks into
`AlgAntider2`, the remainder and the residue-free tail. §28.3 had placed it in C6c-5.

> Confirmed: move the log-part assembly (log blocks into AlgAntider2, the remainder, the residue-free tail) from C6c-5
> into C6c-2, so the genus-0 run is complete end to end; C6c-5 keeps only the torsion decision. Re-estimate C6c-2's
> size and its +30% stop rule accordingly in the draft. The heartbeat result is accepted: caught by type mismatch,
> comparison slow; note it in the package.

**Re-estimate.** The total is unchanged, 6,850–14,400.

| stage | §28.3 | now | stop rule (+30%) |
|---|---|---|---|
| C6c-2 | 900–1,900 | **1,900–3,900** | **5,070** |
| C6c-5 | 1,600–3,200 | **600–1,200** | 1,560 |

### 28.8 C6c-1+2: statement draft v1, and three decisions (2026-12-17, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6c/d12/frozen-v1/`:
- `Draft.lean`, sha256 `38506f784e7c…`, 498 lines;
- `Probes.lean`, sha256 `15fe5ee132ae…`, with 27 `#guard`s, all passing;
- `ProbesNeg.lean`: two flipped guards give 2 errors;
- `NOTES.md`: the statement list, the rule 9c table and the departures.

Both elaborate against `adr65-c6a34`. The only `sorry`s are the theorem statements; `prinOfC_check` and `prinOfC_sound`
are already proved. A sub-agent drafted it, and I reviewed it and recompiled the probes.

**Statements** (namespace `Risch.GC.C6c`). `prinOfC` and the lift are generic over `K` (no `CharZero` on the
definitions), so they serve `𝔽_q` later.
- **S1 `gC_val`:** the integrand on `B` (`yCoordsC` by Cramer, then C2's `toB`) has the right value in `FF C`.
- **S2 `residueFreeC_deriv` and S3 `residueFreeC_complete`:** the computable C4b branch (as P5's `antiP`). Its answer
  differentiates to the integrand, and it answers `integral` exactly when C4b-S3 holds.
- **S4 `prinOfC_check`, S5 `prinOfC_sound`, S6 `prinOfC_complete`:** class C's principal certificate on `B`, with
  conditions at infinity through the acceptance relation. S6 holds under the precision condition `precC`.
- **S7 `liftSuppC_spec` and S8 `precC_liftSuppC`:** a new generic Newton lift of the place witnesses. It keeps
  `SuppFacts` and the named places and adds precision; the run meets `precC` with it. C2's `fibreC2` has no precision
  parameter.
- **S9 `degWK_resDiv_eq_zero`:** R-C6c-2.
- **S10 `integrateMC0_holds`:** an `integral` answer satisfies `Holds R` in every realization.
- **S11 `integrateMC0_refused`:** the partial run refuses only with `outOfScope`, only off `SC ∧ genus = 0`. It is
  temporary until C6c-7.
- **S12 `integral_of_genus0_MC0`:** `SC`, genus 0 and **`CG5C`** give an `integral` answer.

**Probes** (27 guards):
- **`y² = x`, `dx/(x² + 1)`:** `integral`, with one block over `z² + 1/4`, giving `(i/2)·log((x+i)/(x−i))`.
- **Residue-free `y/(2x)`:** `v = y`, through C4b.
- **The singular node, `y/x²·dx`:** genus 0; `v = 2y/x` plus a block over `z² + 1`, checked numerically to `1e-9`.
- **A conic with no rational point, `y² = −x² − 1`:** `integral`.
- **Genus 1:** refused, `outOfScope`, temporarily.
- **Degenerate inputs:**
  - `R = 0` gives `v = 0`;
  - `den = 1` gives `∫1 = x` and `∫y = (2/3)xy`;
  - a linear residue only gives `2·log y`;
  - `den = 0` and an invalid curve are refused.
- **`prinOfC` on a genus-1 divisor `P − P′` of order 3:** `none`, `none`, then `some` at `3(P − P′)`.
- **Precision:** `prinOfC` fails before the lift and succeeds after it.
- **Degree ±1 divisors:** `none`.
- **Forgeries:** a wrong `a`, a wrong divisor, a zero `u` and a wrong `δ` are all rejected by the checker.

**Finding 1: D-CG-3 (iii)'s narrowed corollary cannot be proved as worded.**
- Its "nonzero residue" disjunct still needs CG-5. Once the logs are subtracted, the remainder (of the second kind)
  goes through C4b again, and at genus 0 that system is solvable only by CG-5 (debt 51).
- So S12 takes CG-5 for the curve as a hypothesis (`CG5C`). C6-9 discharges it, and C6-9 comes before C6c-7's pin
  (§28.6), so the final corollary is unnarrowed.
- The texts of D-CG-3 (iii) (§20.5) and §21.4 overstate what residues alone give. They will be corrected when this is
  signed off.

**Decisions for sign-off.**
- **D-C6c12-1.** S12 is stated with the `CG5C` hypothesis in C6c-1+2. C6-9 removes it before the headline. D-CG-3
  (iii)'s text is corrected as above.
- **D-C6c12-2. R-C6c-2 moves into C6c-1+2** (S9, 600–1,200 lines, by the trace route of D-C6c-4). Genus-0 completeness
  needs degree 0, and §28 had it in C6c-5.
- **D-C6c12-3. C6-3 moves into C6c-1+2** (`deg` of a realization, 150–400 lines). S10's semantic `Holds` needs it, and
  §28 had it in C6c-6. The alternative is to prove S10 after C6c-6, and only the `FF`-level S1, S2 and S5 now.
- **D-C6c12-4. The partial run refuses invalid inputs with their specific reasons** (`invalidCurve`,
  `zeroDenominator`), as the final run must for `refused_of_invalid`; `outOfScope` stays only for not accepted or
  genus `> 0`. This is a small change to S11, recommended. `precC` may be tightened when S6 is proved; that is not a
  statement change.

**Re-estimate of C6c-1+2.** C6c-1 is 400–900, C6c-2 (with the assembly, §28.7) 1,900–3,900, the lift 200–400, R-C6c-2
600–1,200 and C6-3 150–400. That gives **3,250–6,800**, with a **stop rule of 8,840** (+30%). C6c-5 and C6c-6 shrink
by the moved items, so C6c's total is unchanged apart from the new lift.

### 28.9 C6c-1+2 draft signed off (the lead, 2026-12-17)

> Signed off: C6c-1+2 draft (Draft.lean 38506f78…, Probes.lean 15fe5ee1…), D-C6c12-1 to D-C6c12-4: the genus-0
> corollary with the CG5C hypothesis until C6-9 (correct D-CG-3 (iii)'s and §21.4's text, recording this finding),
> R-C6c-2 and C6-3 moved into C6c-1+2, invalid inputs refused with specific reasons. Re-estimate 3,250–6,800 lines,
> stop rule 8,840, accepted. Build it. A complete genus-0 run end to end is a great milestone.

**Recorded.**
- The finding is noted inline at D-CG-3 (iii) (§20.5) and at §21.4, as corrections; the signed texts are kept.
- **D-C6c12-4's texts.** These are in draft v2, `~/scratch/adr65/c6c/d12/frozen-v2/Draft.lean`, sha256
  `450d21d4cd3e…`. It differs from v1 only in these two places:
  - `integrateMC0` checks `inp.C.Valid = false` (giving `.invalidCurve`) and `inp.den = 0` (giving
    `.zeroDenominator`) before the scope test;
  - S11 is `integrateMC0_refused : integrateMC0 inp = .refused why → why.Meaning (fun inp => SC inp ∧ genusMC inp = 0)
    inp`, in A-D3's `AlgRefuse.Meaning` form.
- **Build branch** `adr65-c6c12` (from `adr65-c6a34`). The definitions are committed (`e7a9ae12`).

### 28.10 S9 (R-C6c-2): one statement is false, and the residue theorem for curves is missing (2026-12-17, for the lead's decision)

The S9 builder stopped under its blocker clause. Nothing was committed. Its probes are in `~/scratch/adr65/c6c/bC/`,
and I re-ran `ProbeS9.lean` myself: plain `#eval`, no `sorry`, no `#eval!`.

**1. S9's ℚ conjunct is false as stated.**
- The conjunct reads `resDivC … (hermC …).r = some (m, s, Δ) → degWK s Δ = 0`, with no rational-residue hypothesis.
- `resDivC` keeps `.coeff 0` of each reading, which is the residue only when the residue is rational.
- **Counterexample:** `y² = x`, `g = 1/(x² + x − 1)`.
  - The curve is accepted, and `g.d ≠ 0`.
  - The degree-4 place over `x² + x − 1` reads `1/5 + (2/5)θ²`.
  - `resDivC = some (5, …)` has `degWK = 4`, and `resRatC = false`.
  - A rational-residue control gives `degWK = 0`.
- The run is unaffected: `integrateMC0` takes the ℚ branch only when `resRatC` holds.
- **Fix:** add `C4.resRatC C B mc (C3.hermC C B g).r = true →` to the conjunct.

**2. The residue theorem for general curves is missing.** The `Kᵢ` conjunct (`resDivCK`) looks true: the same example
has degree 0 in every coordinate (evidence only; that probe uses a `sorry`'d `Fact`).
- **What its proof needs**, at every point `β` of `ℙ¹`: `Σ_{w|β} Tr_{κ(w)/ℚ} res_w(r·dx) = res_β(Tr(r)·dx)`.
- The library has this only for Kummer curves (M1/M2/M3), where the sums vanish fibre by fibre; that fails on general
  curves.
  - **Finite fibres** need `Σ_P e_P·Tr A(P) = tr M_A(α)`, from `O/(x − α) ≅ ∏ O/P^{e_P}`. Mathlib's
    `Algebra.trace_quotient_eq_of_isDedekindDomain` covers part of this.
  - **Infinity** has poles of any order, so C4's value lemma does not apply there. It needs full trace/residue
    compatibility.
- The builder estimates **2,500–5,000 lines**. §28's R-C6c-2 estimate was 600–1,200.

**Soundness does not need it.** The degree gate is sound without the residue theorem. If `∫r` is elementary, `N·D` is
principal (torsion), and a principal divisor has degree 0 (`deg_divOf`). So `degWK ≠ 0` correctly gives
`notElementary`. **Completeness needs it:** genus-0 completeness (S12), and `total` at every genus, must exclude a
nonzero degree.

**Decisions for the lead.**
- **D-C6c12-5.** Add `resRatC = true` to S9's ℚ conjunct (a statement fix).
- **D-C6c12-6, the residue theorem for curves.**
  - **(i) Recommended:** a stage of its own, **C6-RT**: `Σ res = 0` for `r·dx` on an accepted curve, by the trace to
    `ℙ¹` and `residue_sum_abstract`, 2,500–5,000 lines. It is built before C6c-7's headline pin, as C6-9 is. Until
    then, S9's `Kᵢ` conjunct and S12 carry an explicit hypothesis, `ResThmC C` (as `CG5C`), which C6-RT discharges.
    This keeps the lead's §26.6 condition (completeness does not rest on an unproved check) at the headline.
  - **(ii)** Known debt: the gate stays an unproved check (class P's `degGateP`), and the headline's completeness keeps
    a hypothesis. This contradicts §26.6's condition.
- **Re-estimate under (i).** C6c-1+2 loses S9's 600–1,200, which moves to C6-RT. C6-RT adds 2,500–5,000 on top of C6c
  and C6-9.

### 28.11 D-C6c12-5 and D-C6c12-6 decided (the lead, 2026-12-17); draft v3

> D-C6c12-5 approved: add resRatC = true to S9's ℚ conjunct, with the y² = x, 1/(x² + x − 1) case as a permanent
> counterexample test for the unamended statement.
> D-C6c12-6: option (i). A separate stage C6-RT (the residue theorem for accepted curves, via the trace to ℙ¹),
> 2,500–5,000 lines, designed and signed off like the others, built before C6c-7's headline pin alongside C6-9. Until
> then S9's Kᵢ conjunct and the genus-0 corollary take an explicit ResThmC hypothesis, like CG5C. Record both in §28 and
> continue the C6c-1+2 build.

**Draft v3** (`~/scratch/adr65/c6c/d12/frozen-v3/`):
- `Draft.lean`, sha256 `8d72fe19d1a0…`;
- `Probes.lean`, sha256 `00c9619dafc3…`, with 32 `#guard`s, all passing;
- `ProbesNeg.lean`: 2 flips give 2 errors.

The changes from v2:
- **`ResThmC C`** (a new definition, for confirmation). It is the residue theorem in C4's readings: for every accepted
  certificate and integrand, over the run's residue support `resSuppC`, the traces `Tr_{κ(w)/ℚ}` of the residue readings
  (M2's `trK`), at the finite places and at the places over `∞`, sum to 0.
  - This is the ℚ-level identity S9 reduces to (by M2's trace regrouping), and the statement C6-RT proves.
  - It is a real hypothesis, not S9's conclusion restated. Probe v3-2 shows its sum is 0 on three inputs, with the
    finite part nonzero on its own (checked on `1/x`).
- **S9:** the ℚ conjunct takes `resRatC = true`, and both conjuncts take `(hRT : ResThmC C Fact.out)`.
- **S12:** takes `(hRT : ResThmC inp.C hS.1.2.1)` beside `CG5C`.
- **The probes:**
  - v3-1 is the **permanent counterexample** to the unamended ℚ conjunct: `ratDeg Cyx (1/(x² + x − 1)) = some (false,
    4)`, with the rational control at degree 0;
  - v3-2 checks `ResThmC`'s sums;
  - two v1 guards now expect D-C6c12-4's specific refusal reasons.

**Build status.**
- `ResThmC` is added to the branch's definitions (`eec4524e`).
- Builder A is merged: S1 `gC_val`, S2, S3 and S11, 457 lines, statements text-identical, axioms clean. S11 holds as
  signed: on an `SC` genus-0 input, no branch refuses with `outOfScope`.
- Builder B (S6–S8) is still running.
- S9 restarts on v3. S10, S12 and C6-3 follow.
- **C6-RT** gets its own design after C6c-1+2.

### 28.12 C6-9 and C6-RT optional; `completeOn_MC` pinned alone (the lead, 2026-12-17)

**The check (§28.10's shortcut).** `CompleteOn2` requires `sound` (the answer `Holds` in every realization), `total`
(no refusal on `SC`) and the two refusal fields. It does not require any answer to be `integral`.
- **The run already answers `notElementary` on a failed gate:** `ratBranchC0` (`degWK ≠ 0`) and `rbFactorC0`'s
  `notPrin`, mapped by `rbBranchC0`.
- **Soundness there:** an elementary integral makes some multiple `N·D` principal (C6c-6's structure argument), and a
  principal divisor has degree 0 (`deg_divOf`). No residue theorem is needed.
- **C4b's inconsistent system:** it answers `notElementary`, through C4b-S3 (an iff) and C6-6. No CG-5 is needed.

So `completeOn_MC` needs neither C6-RT nor C6-9. Only the strong genus-0 corollary ("always `integral` at genus 0")
does.

**[Correction, 2026-12-18, §28.17 F1 and §28.19:]** this missed two `notElementary` exits (E4, E6): C4b inconsistent on
the remainder after the log blocks. Their soundness needs that remainder to be residue-free at every `DPlace` (C6c-6's
S11, S12), which is part of the residue calculus. So `completeOn_MC` needs that part (on its critical path). C6-RT and
C6-9 remain off it.

> Approved: C6-9 and C6-RT both optional, off the headline's critical path; known debt 51 updated (C6-9 optional, only
> the strong genus-0 corollary depends on it); C6-RT recorded as known debt 2026-12-17-curve-residue-thm. One change:
> don't pin the hypothesised genus-0 corollary at C6c-7. Keep it as an unpinned lemma with CG5C and ResThmC, and pin
> it only when both are discharged. C6c-7 pins completeOn_MC alone, unconditional. Record in §28 and continue C6c-1+2.

**Consequences.**
- **The degree gate's stated justification** is soundness (`deg_divOf` with C6c-6), replacing R-C6c-2 on the
  headline's path. S9 stays, with its `ResThmC` hypothesis, as a lemma for the corollary only.
- **S12 `integral_of_genus0_MC0` is built in C6c-1+2 as an unpinned lemma** (with `CG5C` and `ResThmC`). It is pinned
  only when C6-9 and C6-RT have discharged both.
- **C6c-7 pins `completeOn_MC` alone,** unconditional.
- **C6c's critical path** loses C6-9's 2,000–4,000 and C6-RT's 2,500–5,000.
- **Known debt:** entry 51 is updated, and `2026-12-17-curve-residue-thm` is added.

**C6c-7's closing item** (the lead, 2026-12-17): "After completeOn_MC is pinned, review known debts 51 and
2026-12-17-curve-residue-thm with Carl: whether to build C6-9 and C6-RT now to make the genus-0 corollary
unconditional."

**C6c-7, closing item** (added 2026-12-17). After `completeOn_MC` is pinned, review known debts 51 and
2026-12-17-curve-residue-thm with the project lead: whether to build C6-9 and C6-RT now to make the genus-0 corollary
unconditional.

### 28.13 S6 `prinOfC_complete` is false as signed: `mc.one`'s length (2026-12-17, for the lead's decision)

Builder B proved S7 `liftSuppC_spec` and S8 `precC_liftSuppC` (text-identical to the draft, axioms clean), and
S6's building blocks (`kernelC_ne`, `genC`, `ordFin_exactC`, `ordInf_exactC`, `invOfC_some`, …). It stopped on S6
itself. These are merged on `adr65-c6c12`: C6c's modules are 3,243 lines so far, against the 3,250–6,800 estimate
(stop rule 8,840).

**The counterexample** (`~/scratch/adr65/c6c/bB/S6_counterexample.lean`; no `sorry`, re-run by me). On `y² = x`, take
the accepted certificate and append a trailing zero to `mc.one`.
- `checkAccept` still holds, because `checkMax`/`checkMaxAt` read `mc.one` only through `lget … j` for `j < n`.
- `precC` holds.
- `prinOfC` with the honest `mc` returns `some` for the zero divisor; with the padded `mc` it returns `none`. Its
  self-check `checkPrinRest` uses `leqN`, which requires `(lscale (δ·δ′) mc.one).length ≤ n`.

So S6's hypotheses hold while its conclusion fails.

**Precedent.** The generic checker's own completeness theorem already carries the hypothesis:
`checkPrin_complete … (hone : mc.one.length ≤ C.n)` (`Risch/GC/K/PrinComplete.lean`).

**Options.**
- **(a) Recommended:** add `(hone : mc.one.length ≤ C.n)` to S6. The run then needs a small lemma, that
  `absIrrDecide`'s certificate has `mc.one.length ≤ C.n`. Its `mc` is built by `tables C B` (`R2Bridge`,
  `R2EnlargeMain`), whose `one` is a linear solve of length `n`. That is roughly 30–80 lines, used by S12 and C6c-7's
  totality. S6's own assembly is then about 150 lines from the proved blocks.
- **(b)** Add a length check to `checkAccept`. That changes a signed checker (C1's trust base) and every pin built on
  it.
- **(c)** Relax `prinOfC`'s comparison. That changes the self-check, which is the generic G4a checker
  (`checkPrinRest`, trust base).

A permanent test of the counterexample (the padded certificate passes `checkAccept`, and `prinOfC` answers `none`) goes
into `Test/Adr65C6c12.lean` with the fix.

**Decided (the lead, 2026-12-17).**

> Approved: option (a). Add hone : mc.one.length ≤ C.n to S6, plus the run lemma that absIrrDecide's certificate
> satisfies it (the linear solve from tables C B has length n). The padded-certificate counterexample becomes a
> permanent test. Record the amendment and this sign-off in §28.13. Also record as low-priority known debt (dated ID):
> checkAccept doesn't bound certificate lengths (normal form), so completeness theorems need side conditions like hone;
> consider a normalization or length check after the headline.

**Draft v4** (`~/scratch/adr65/c6c/d12/frozen-v4/`):
- `Draft.lean`, sha256 `82afb0e41961…`;
- `Probes.lean`, sha256 `0e37ae5248c4…`, with 33 `#guard`s, all passing;
- `ProbesNeg.lean`: 2 flips give 2 errors.

The changes from v3:
- S6 `prinOfC_complete` takes `(hone : mc.one.length ≤ C.n)`.
- A new statement, **S6b `absIrrDecide_one_length`:** `R2.absIrrDecide C = .accept B mc Bi mci δ →
  mc.one.length ≤ C.n`.
- The permanent test v4-1: the padded certificate gives `(checkAccept, precC, honest some, padded none, 2, 2)`.

The debt is recorded as `2026-12-17-cert-normal-form`.

### 28.14 S10: the run never checks its certificate (2026-12-17, for the lead's decision)

The soundness builder stopped before writing any Lean.
- **The gap.** `integrateMC0` takes `absIrrDecide`'s `.accept B mc Bi mci δ` without running `checkAccept`. The
  library has only completeness lemmas (`absIrrDecide_complete` and its variants: `AbsIrr` gives an accept that
  checks). Nothing says an `accept` gives `checkAccept = true` or `AbsIrr`. `acceptStep` answers `.accept` from two
  `round2` runs, which do not check themselves.
- **Why S10 needs it.** S10's hypothesis (`integrateMC0 inp = .integral a`) gives a valid curve, `den ≠ 0` and an
  accept at genus 0, but not irreducibility. Every route to `Holds R` needs it:
  - over `ℚ(x)`, for `FF C` to be a field;
  - over each `Kᵢ(x)`, for the realization map to be injective;
  - in C6-3, whose scoped route starts from `AbsIrr`.
- **Scope of the problem.** `CompleteOn2.sound` quantifies over **all** inputs, so the final run `integrateMC` has the
  same gap, not just S10.
- **No counterexample was found.** `absIrrDecide` answers `constants` on all 11 curves probed that are not absolutely
  irreducible (`y² = x², 2x², −x², 1, −1, 2, (x+1)²`, `y⁴ = ±x²`, `y³ = x³`). So S10 is probably true, but not
  provable from what exists.

**Options.**
- **(a)** Add `SC inp` to S10. This does not fix the final run's `sound`, which covers all inputs.
- **(b) Recommended: the run checks its certificate.** `integrateMC0`, and later `integrateMC`, refuse with
  `.outOfScope` unless `AC.checkAccept inp.C B mc Bi mci δ = true`, as class P guards its scope with `classPB`.
  - This is a definition change. S10's and S11's texts stay as signed.
  - S11 stays true: on `SC` inputs, `absIrrDecide_complete` supplies the check.
  - Soundness then has `checkAccept`, which gives irreducibility (`irreducible_of_checkAccept`, `checkAccept_map`,
    Gauss) and C6-3 by its scoped route.
  - Cost: one run of `checkAccept` per input, to be measured on the probes before sign-off of the build.
  - This matches C1's certificate design (§11: `accept_sound` reads the certificate, not the producer).
- **(c)** Prove accept-soundness of `absIrrDecide` as its own stage: Trager's facts and the `h⁰ = 1` argument without
  `AbsIrr`. Roughly 1,000–2,500 lines, not scoped.

**Unaffected meanwhile.** C6-3 and S10's core (the `integral` answers hold given `checkAccept`) can be built under any
option, and the completeness builder (S6b, S6, S9, S12) continues. Under (b), S12's and S11's proofs gain one
`checkAccept` case, supplied by `absIrrDecide_complete`.

**Decided (the lead, 2026-12-17): D-C6c12-8 = option (b).**

> Approved: option (b). integrateMC0 (and later integrateMC) runs checkAccept on absIrrDecide's certificate and refuses
> with outOfScope unless it passes; S10's and S11's statements unchanged; S11/S12 gain the easy case. Measure the cost
> per run on the probes and record it. Record this in §28.14. Excellent catch: the run had been trusting an unchecked
> certificate. Also check for the same pattern elsewhere in class C's run: any producer output used without its
> checker.

**Done** (`adr65-c6c12`, commit `bc88bd6a`).
- `integrateMC0`'s accept branch reads `if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then …`.
- S11's proof (`RunARef.lean`) gains the case: `absIrrDecide_complete` supplies the check under `SC`.
- The completeness builder was told, as a fact, to take the same case in S12.

**Cost** (`~/scratch/adr65/c6c/cost/Cost.lean`; interpreted `#eval`, so the ratio is the meaningful figure):

| curve | `absIrrDecide` | `checkAccept` | ratio |
|---|---|---|---|
| `y² = x` | 19.3 ms | 2.3 ms | 12% |
| node `y² + x²(1+x) = 0` | 21.5 ms | 2.4 ms | 11% |
| conic `y² = −x² − 1` | 16.2 ms | 2.0 ms | 13% |
| `y² = x³ + 1` (genus 1) | 19.1 ms | 2.5 ms | 13% |
| `y³ = x²(x − 1)` | 63.9 ms | 7.3 ms | 11% |

So the check adds about 11–13% of the certificate's production time, and a smaller share of a whole run.

**The audit** for the same pattern (a producer's output used without its checker) is running; its results go in
§28.15.

### 28.15 The audit: producers in `integrateMC0` used without their checker (2026-12-17)

A read-only agent traced every producer in `integrateMC0`'s call graph and put each in one of three classes:
- **(i)** re-checked by the run;
- **(ii)** covered by a proved lemma, noting whether that lemma's hypotheses rest on a check;
- **(iii)** neither.

**Result: `absIrrDecide`'s accept was the only (iii), and D-C6c12-8 has fixed it.** Before that fix, almost every (ii)
row's hypotheses came only from that unchecked accept: `checkMax C B mc` (`checkMax_of_accept`) and
`Fact (Irreducible C.toPolyK)` (`accept_sound`, `irreducible_toPolyK_of_absIrr`). These rows are:
- `hermC` (`checkHerm_hermC`, `herm_sound`), `gC` (`gC_val`), `sysC` (`sysC_sound`);
- `R2.finite C.atInf` (`round2_total`);
- `fibreC2` and `resSuppC` (`checkFibre_fibreC2`, `checkSupp_resSupp`);
- `resDivC` (`resDivC_spec_hermC`), `resDivCK` and `bcSupp` (`resDivCK_spec`, `suppFacts_bcSupp`);
- `liftSuppC` and `precNC` (`liftSuppC_spec`, `precC_liftSuppC`);
- the genus `genusC δ`, and the accepted `Bi`, `δ`.

They now rest on `checkAccept`.

The rest need no further check:
- `factorQ`, `psiOf` and `factorSystemNF` are (ii) with no hypothesis from the certificate (`factorQ_spec`,
  `psiOf_spec`, `factorNF_spec`).
- `checkIrrZ` and `prinOfC` (self-check `checkPrinRest`) are (i).

**The audit's flags, and how each is resolved.**
1. **Irreducibility over `Kᵢ`** (`Fact (Irreducible (C.baseChange (NF P)).toPolyK)`, needed by `resDivCK_spec`,
   `suppFacts_bcSupp` and `prinOfC_sound` over `C_K`). The audit found no lemma. The route exists, as C6-7de's E1 uses
   it: `checkAccept_map`, then `accept_sound_any`, then `irreducible_toPolyK_of_absIrr`, with C6a-3's `mapC_rat`
   (`rfl`). It is about 10 lines, from the run's `checkAccept` (now available by D-C6c12-8). It goes into C6c-1+2's
   soundness part.
2. **Two `Bi`s.** The support's places at infinity come from `R2.finite C.atInf`'s `Bi`, while `prinOfC`'s conditions
   and `precNC` use the accepted `Bi`.
   - The self-check does not depend on them.
   - S6's statement already separates them: the accepted `Bi`/`mci` under `hA`, and the support's `Bs`/`mcs` under
     `SuppFacts`. This is §27.8's wiring note.
3. **`notElementary` from `prinOfC = none`** (`ratBranchC0`). Its soundness rests on S6 `prinOfC_complete`, now with
   `hone`, which the run meets by S6b. Both are being proved.
   - The degree gate's `notElementary` rests on `deg_divOf` and C6c-6's structure argument (§28.12), not on S9.
   - `notElementary`'s soundness is C6c-6's, not S10's: S10 covers `integral` answers only.
4. **S10 needs a class-C version of `gVal_remBlocksP`.** The P8 version is stated under `ClassP`. This goes into S10's
   build.

**No other unchecked producer.** The soundness builder restarts with flags 1 and 4 in its brief.

### 28.16 C6c-1+2 build: S6, S6b and S10 proved; S9 needs a hypothesis; S12 is blocked (2026-12-17, for the lead's decision)

**Proved** (merged on `adr65-c6c12`; statements text-identical to draft v4; axioms clean):
- **S6b `absIrrDecide_one_length`:** `tables`' `one` is `Solver.solve`, of length `n`, and `constantsStep` never
  accepts.
- **S6 `prinOfC_complete`:** from the S6 blocks; `hone` closes `leqN`'s length check.
- **S10 `integrateMC0_holds`:** from the run's `checkAccept` (D-C6c12-8), with C6-3 as a helper (`deg_C`, `toGC`). It
  copies class P's block-remainder lemmas (known debt `2026-12-17-remblocks-dup`).
- **Earlier:** S1–S3, S7, S8 and S11.

C6c's modules are 5,016 lines, against the 3,250–6,800 estimate (stop rule 8,840).

**S9: `ResThmC` cannot be applied to S9's own certificate.**
- S9 quantifies over any certificate passing `checkAccept`, but `ResThmC` quantifies only over `absIrrDecide`'s own
  accepts.
- S9 is not false: the residue theorem holds on any basis. But moving the trace sums between two accepted bases needs
  readings to equal residues at the value level, which is C6-RT's development.
- What is proved instead:
  - `degWK_resDivC_zero_of` and `degWK_resDivCK_zero_of`: both conjuncts on any `checkAccept` certificate, given the
    residue-theorem sum for that certificate;
  - `degWK_resDiv_eq_zero_run`: S9's conclusion with an extra `hD : R2.absIrrDecide C = .accept B mc Bi mci δ`.
- **Options:**
  - **(a) Recommended:** add `hD` to S9. S9 serves only the unpinned corollary, which uses the run's own certificate.
  - **(b)** Make `ResThmC` quantify over `checkAccept`. That is a change to a definition.

**S12 (the unpinned genus-0 corollary) is blocked beyond its zero-residue case.**
- **Proved:** `integral_of_genus0_MC0_resZero`, from S3 and `CG5C`.
- **Missing:** the ℚ and `Kᵢ` branches end with `residueFreeC` on the remainder after the log blocks are subtracted.
  `CG5C` applies there only if that remainder has zero residues in C4's readings. That needs a residue calculus for
  class C that does not exist:
  - readings equal value-level residues, at the finite places and at `∞`;
  - the residue of `c·du/u` is `c·ord(u)`;
  - residues are invariant under Hermite reduction.

  Class P proves its analogue in realization terms (`logBlocks_resP`), which does not carry over. Smaller gaps remain
  too (`degWK` against `Divisor.deg`, CG-2 through the base change to `Kᵢ`, the branch facts). The builder estimates
  well over 1,000 lines for the residue calculus alone.
- **It does not block the headline.** `completeOn_MC` needs soundness (S10, plus C6c-6 for `notElementary`) and
  totality (S11's no-refusal, extended at C6c-7), not S12 (§28.12).
- **Options:**
  - **(i) Recommended:** move S12, beyond its zero-residue case, to the optional track with C6-9 and C6-RT. Record the
    residue calculus as known debt `2026-12-17-residue-calculus-c` (it also serves C6-RT). C6c-1+2 then closes with
    S1–S3, S6, S6b, S7, S8, S10, S11, the zero-residue S12 case, and S9 under option (a). The genus-0 run is then
    sound and refuses only out of scope; its completeness in `CompleteOn2`'s sense comes with C6c-6.
  - **(ii)** Build the residue calculus now, as its own stage of 1,000+ lines.

**Decided (the lead, 2026-12-17): D-C6c12-9 = (a) and (i).**

> Approved: (a) add hD : absIrrDecide C = .accept … to S9; (i) move S12's remaining cases to the optional genus-0
> corollary track with C6-9 and C6-RT, recording the residue calculus as known debt 2026-12-17-residue-calculus-c.
> Close C6c-1+2 with S1–S3, S6, S6b, S7, S8, S9 (with hD), S10, S11 and S12's zero-residue case. Record in §28.16;
> then the trust-base package and the gate. C6c-6 next.

**Draft v5** (`~/scratch/adr65/c6c/d12/frozen-v5/Draft.lean`, sha256 `8b65a3aebd23…`):
- S9 `degWK_resDiv_eq_zero` takes `(hD : R2.absIrrDecide C = .accept B mc Bi mci δ)`. It is the proved theorem, renamed
  from `degWK_resDiv_eq_zero_run`.
- New: S12a `integral_of_genus0_MC0_resZero`, S12's zero-residue case.
- S12 itself stays in the draft, marked deferred.

The debt is recorded as `2026-12-17-residue-calculus-c` (commit `a91345c4` on `adr65-c6c12`).

### 28.17 C6c-6: statement draft v1, and a correction to §28.12 (2026-12-17, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6c/d6/frozen-v1/`:
- `Draft.lean`, sha256 `109d51c1…`, 269 lines, 13 statements;
- `Probes.lean`, sha256 `8d551403…`, with 24 `#guard`s, all passing;
- `ProbesNeg.lean`: 2 flips give 2 errors;
- `NOTES.md`.

A sub-agent drafted it; it elaborates against `adr65-c6c12`.

**A new definition, for confirmation:** D1 `DOverC`, M1's `DOver` on the generic places `Risch.GC.K.Place` (the ℚ
counterpart of `DOverK`).

**Statements** (namespace `Risch.GC.C6c`):
- **C6-4:**
  - S1 `resDivC_res`, S2 `resDivCK_res`: at a `DPlace` over `Q` with index `e`, `m·res_p(g) = e·Δ(Q)`, over ℚ and over
    `Kᵢ`;
  - S3 `residueFree_of_resZeroC`;
  - S4 `dplace_listedC`.
- **C6-6:** S5 `const_of_order_zeroC` (`hcomplete` for class C), S6 `elementary_iff_of_residueFree_C`, S7
  `antideriv_descentC`.
- **The structure argument:** S8 `deg_wdiv_eq_degWK`, S9 `torsion_of_elementary_CQ`, S10 `torsion_of_elementary_CK`.
- **The tails:** S11 `ratTail_residueFree`, S12 `rbTail_residueFree`.
- **The headline piece:** S13 `integrateMC0_sound`, `(integrateMC0 inp).Holds R` for every answer.

**How each `notElementary` exit is covered:**
- **E1, C4b inconsistent on the input:** S3, S6, S7 and C6c-1's S3.
- **E2, the ℚ degree gate:** S9, `deg_divOf` and S8.
- **E3, ℚ `prinOfC = none`:** S9, `deg_divOf`, CG-2 and C6c-2's S6 (with S6b and S8).
- **E5, the `Kᵢ` gate and `notPrin`:** S10 and the same chain over `Kᵢ`.
- **E4 and E6, C4b inconsistent on the remainder after the log blocks:** S11 or S12, then S6, S7 and S3.

**F1, a correction to §28.12.** §28.12 said `completeOn_MC` needs no residue calculus. It missed E4 and E6. Their
soundness needs the remainder after the log blocks to be residue-free at every `DPlace` (S11, S12). That is the core of
known debt `2026-12-17-residue-calculus-c`: the residues of `c·du/u` and the readings as value-level residues. Class P
has the same step (`logBlocks_resP`, `rb_hu_coreP`). The run cannot avoid it: it has no `unknown`, and refusing would
break `total`. So **S11 and S12 are on the headline's critical path.** The debt narrows to what remains for the strong
genus-0 corollary.

**Other departures.**
- **F2:** C6-4 is stated in the place-relation form, as class P's patterns need it. S13 does not use S4, which can be
  dropped (100–200 lines).
- **F3:** S7 is new (C6c-1's S3 lives in `FF C`; C6-6 gives an antiderivative in `L`).
- **F4:** S8 is new: `degWK` against `Divisor.deg`.
- **F5:** S9 and S10 need class P's principal descent rebuilt on C2's fibres. §28 did not size it.

There is no hidden genus restriction. Only E3 and E5 use genus 0 (through CG-2), because the run tests `N = 1` only.

**Probes** (24 guards):
- **Coverage:** on `y² = x` and the node, the listed fibres and their `(e, deg μ)` match C2's, and the fibre sums are
  `n·deg π` and `n`.
- **Readings against hand residues:** `1/(2α)`, `θ` with `θ² = −1`, `±2`.
- **A C4b-inconsistent input:** `dx/y` on `y² = x³ + 1` (genus 1; none exists at genus 0, by CG-5).
- **The degree-gate case:** D-C6c12-5's input is routed to `Kᵢ`, where both divisors have degree 0, and answers
  `integral`.
- **Tails:** after the blocks are subtracted, the remainder is `resZeroC` on 5 inputs.
- **Forgeries:** `checkSuppK` rejects all 7 forged supports.

**Size.** The estimate is **3,170–6,330**, against the 900–1,900 left of §28.3's C6c-6 row once C6-3 is subtracted.
About 1,550–3,050 of the excess is F1, F3 and F5. The proposed stop rule is **8,230** (+30%). For comparison, class P's
analogous files total about 4,000 lines.

**For the lead.**
- **(1)** Accept F1: S11 and S12 move onto the critical path, and debt `2026-12-17-residue-calculus-c` narrows to the
  genus-0 corollary's remaining needs.
- **(2)** Accept the place-relation form, and drop S4.
- **(3)** Confirm `DOverC`.
- **(4)** Accept the re-estimate (3,170–6,330, stop rule 8,230).

### 28.18 C6c-1+2 built (2026-12-18): the genus-0 run

**Branch** `adr65-c6c12`, modules in `Risch/GC/C6c/`, 5,016 lines (estimate 3,250–6,800, stop rule 8,840). The signed
statements are text-identical to draft v5 (`8b65a3ae…`), checked by script.

**Proved:**
- S1 `gC_val`;
- S2 `residueFreeC_deriv` and S3 `residueFreeC_complete`;
- `prinOfC_check` and `prinOfC_sound`;
- S6 `prinOfC_complete` (with `hone`) and S6b `absIrrDecide_one_length`;
- S7 `liftSuppC_spec` and S8 `precC_liftSuppC`;
- S9 `degWK_resDiv_eq_zero` (with `hD` and `ResThmC`);
- S10 `integrateMC0_holds` (with C6-3 as the helper `deg_C`/`toGC`);
- S11 `integrateMC0_refused`;
- the unpinned S12a `integral_of_genus0_MC0_resZero`.

S12's other cases are deferred (§28.16).

**Decisions along the way:**
- D-C6c12-4: specific refusal reasons;
- D-C6c12-5: S9's ℚ conjunct takes `resRatC`;
- D-C6c12-6 and §28.12: `ResThmC`; C6-RT and C6-9 optional;
- D-C6c12-7: `hone` with the run lemma;
- D-C6c12-8: **the run checks its certificate**;
- D-C6c12-9: S9 takes `hD`, and S12 is deferred.

**Known debt added:** `2026-12-17-curve-residue-thm`, `2026-12-17-cert-normal-form`, `2026-12-17-remblocks-dup`,
`2026-12-17-residue-calculus-c`. Debt 51 is updated. The last ID is lowercased to the checker's format (`[a-z0-9-]`).

**Checks.**
- `lake build Risch` (`build_run.sh`): 6,484 jobs, ok.
- `#print axioms` gives only the three standard axioms for all 13 theorems above.
- No `sorry`; `check_imports` passes; `preflight.sh` passes.
- `Test/Adr65C6c12.lean`: 33 `#guard`s, including the permanent tests v3-1 (D-C6c12-5's counterexample) and v4-1 (the
  padded certificate). Its negative control, 2 flips, gives 2 errors.
- The full `test_adr65_statements.py` passes: 2 positive, 175 negative controls.
- Lemma map row RISCH-0065-71.

**Trust base, for sign-off** (commit `09da7ba5`).
- **Section `C6c12`, 12 statement pins:** S1–S3, S6, S6b, S7–S11, `prinOfC_check`, `prinOfC_sound`. S12 and S12a are
  unpinned.
- **Section `C6c12Body`, 35 body pins** (the C6c definitions, including `integrateMC0` with the certificate check,
  `ResThmC` and `CG5C`). `liftWN` is pinned by its two equations, since it is structurally recursive.
- **15 perturbations,** 10 statement and 5 body. They are run by the helper (`~/scratch/adr65/c6c/tb/subset.log`):
  the honest file first, and **15 of 15 are caught for the right reason** (type mismatches at the `exact`, `type_of%`
  and `rfl` lines, and `binders differ`). None is caught by an unknown identifier or a parse error.

**Trust base signed off (the lead, 2026-12-18).**

> Signed off: C6c-1+2 trust-base diff 09da7ba5 (12 statement pins, 35 body pins including integrateMC0's certificate
> check, ResThmC and CG5C, liftWN by its two equations, 15 perturbations all right-reason) and the lowercase debt ID
> 2026-12-17-residue-calculus-c. Gate adr65-c6c12.
### The 54 wrong-reason perturbations fixed (2026-12-18, trust base, for sign-off; branch `adr65-perturb-fix`)

**The change** (`scripts/test_adr65_statements.py` only, 108 lines; commits `e26e1698`, `02fd9553`, and the main merge
`d6461e60`). In 54 perturbations that remove a binder, the removed names in the pin's proof (`exact …`) are now
replaced by `sorry`, so the perturbed copy elaborates and fails only on its comparison with the library. These
include the data binder `Lg` in `torsion_iff_red_C` without the left inverse. On the merge, the `readInf_eq_res`
without `hBi` entry takes this branch's form (through the `exact` line), which supersedes main's context-line form.

**Results** (`~/scratch/adr65/pfix/`; the helper `run_subset.py`: the honest file first, CPU-time limits, WRONG REASON
flagged):
- **Before** (the old patterns, on the C6a-1+2 worktree): the honest file compiles cleanly, and 53 of 54 are
  **WRONG REASON** (unknown identifier: the removed name was still in the pin's `exact` line). The one exception,
  `dvd_of_trager_C without k ≥ 1`, was already caught on the comparison.
- **After** (this branch, on main with C6a-3+4): the honest file compiles cleanly, and **54 of 54 are caught for the
  right reason** (`after2.log`).
- The full `test_adr65_statements.py` (under the lock) passes: 2 positive, 160 negative controls.
- `preflight.sh` passes.

**Signed off (the lead, 2026-12-18).**

> Signed off: the 54-perturbation fix on adr65-perturb-fix (scripts/test_adr65_statements.py; 53→0 wrong-reason, 54/54
> right-reason, full script passes). Gate it, bundled with your next gate if convenient.

### 28.19 C6c-6 draft v1 signed off, with F1 (the lead, 2026-12-18)

> C6c-6 (§28.17): (1) yes: S11 and S12 move onto the headline's critical path; narrow known debt
> 2026-12-17-residue-calculus-c to what only the strong genus-0 corollary needs, and correct §28.12's claim, recording
> F1. (2) yes: C6-4 in the place-relation form, drop S4. (3) DOverC confirmed. (4) re-estimate 3,170–6,330 lines, stop
> rule 8,230, accepted. Draft v1 (Draft.lean 109d51c1…, Probes.lean 8d551403…) signed off on that basis; build C6c-6.

**Recorded.**
- §28.12 carries an inline correction for F1.
- **Draft v2** (`~/scratch/adr65/c6c/d6/frozen-v2/`) is v1 without S4 `dplace_listedC`. No other change.
- Known debt `2026-12-17-residue-calculus-c` is narrowed when C6c-6's build branch picks up main (after C6c-1+2's
  merge). What leaves it, onto the critical path, is the residues of the log blocks and the readings as value-level
  residues, which S1, S2, S11 and S12 need. What stays is only what the strong genus-0 corollary needs beyond that: its
  other cases (S12's remaining branches).
- **The build branch** is `adr65-c6c6`, from `adr65-c6c12`.

### 28.20 C6c-6: S9, S10 and S11 proved; S12 is false as signed (2026-12-18, for the lead's decision)

**Merged on `adr65-c6c6`:**
- S1–S3 and the helper `res_isAlgebraic_C`;
- S5–S8;
- S9 `torsion_of_elementary_CQ` and S10 `torsion_of_elementary_CK`, in signed form, from the `_of` lemmas with S1/S2
  and `res_isAlgebraic_C`;
- S11 `ratTail_residueFree`. A block `(g/m)·du/u` has residue `(g/m)·ord_p(u)` (`DPlace.res_logDeriv`), and
  `ord = e·m₁(Q)` by `prinOfC_sound`/`liftSuppC_spec`, which matches S1.

All have statements text-identical to draft v2 and clean axioms. C6c-6 is at about 4,540 lines (estimate 3,170–6,330,
stop rule 8,230).

**A process slip, fixed.** Merging the parallel branches brought in two pairs of declarations with the same name
(`embRK_xF` in `SemTorsK`/`SemRes4`, `embR_eq_phiC` in `SemLiouDesc`/`SemRes2`). `Risch.lean` could not be imported.
My per-statement checks missed it, because none imported every module at once. The final builder renamed one copy of
each (`embRK_xF_K`, `embR_eq_phiC_D`). A file importing all 39 C6c modules now compiles cleanly. **From now on, after
every merge of parallel branches, I compile an import of all the stage's modules.**

**S12 `rbTail_residueFree` is false as signed.**
- Its hypotheses allow every residue factor to be linear. Then `psiOf` answers, `rbAtC0` is `.ok 1 1 [] []` for every
  factor, and `logBlocksC0 = []`, so S12 claims every residue is 0.
- **Counterexample:** `g = 1/x` on `y² = x`, whose residue at the place over `x = 0` is 2.
- The builder proved this reduction (`~/scratch/adr65/c6c/b6D/S12Gap.lean`, `s12_gap`).
- The run is unaffected: it reaches `rbBranchC0` only when `resRatC = false`.

**The fix, for the lead.**
- **(a) Recommended:** add `(hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)` to S12, as
  class P does (`rbBranchP`'s soundness and `logBlocks_resP` take `hnl`). S13 derives it from the run's
  `resRatC = false`: `resInfC` is `some` under `checkAccept`, and an irreducible factor of `resFin·resInf` divides one
  of the two. S13's statement is unchanged.
- **(b)** Add `(hrr : C4.resRatC … = false)` instead, which matches the run's branch condition literally.

A permanent counterexample test (`1/x` on `y² = x`: all factors linear, the blocks empty, a nonzero residue) goes into
C6c-6's test file.

**Remaining after the fix:** S12, about 300–600 lines (class P's pattern, plus a class C version of `res_root_P'`: the
residue lies in the ℚ-span of the roots of `resFactorsC`), and S13 `integrateMC0_sound`, about 600–1,000 lines. That
gives a total of about 5,440–6,140, inside the estimate.

**Decided (the lead, 2026-12-18): S12 fix (a).**

> Approved: fix (a), add hnl : ∃ Rᵢ ∈ resFactorsC …, 2 ≤ Rᵢ.natDegree to S12, derived in S13 from resRatC = false (S13's
> statement unchanged). Add the 1/x on y² = x counterexample (residue 2) as a permanent test. Record in §28.20, then
> finish S12 and integrateMC0_sound.

**Draft v3** (`~/scratch/adr65/c6c/d6/frozen-v3/Draft.lean`): S12 `rbTail_residueFree` takes
`(hnl : ∃ Ri ∈ C6a.resFactorsC inp.C B mc (remC inp B mc), 2 ≤ Ri.natDegree)` before `hcs`. Nothing else changes. The
permanent test (`1/x` on `y² = x`: all factors linear, the blocks empty, residue 2 at `x = 0`) goes into
`Test/Adr65C6c6.lean`.

### 28.21 S13: the genus-0 run on main answers `notElementary` on an elementary input (2026-12-18, for the lead's decision)

**Built this round** (branch `adr65-c6c6-d`; statements text-identical to v3; axioms clean):
- S12 `rbTail_residueFree`, in the v3 text with `hnl`. It uses `logBlocks_resC` and the class C `res_root_P'` (residues lie
  in the ℚ-span of the roots of `resFactorsC`).
- Lemmas for every `notElementary` exit except E6, whose pieces are proved.
- `Test/Adr65C6c6.lean`: 27 guards, including the permanent test P7 (`1/x` on `y² = x`: factors `[1, 1]`, no blocks,
  `e = 2`, residue 2). Its negative control: 2 flips give 2 errors.

C6c-6 is at about 5,500 lines (stop rule 8,230).

**The bug** (`~/scratch/adr65/c6c/b6D/S13Gap.lean`, 4 guards, no `sorry`; re-run by me). On `y² = x`, the integrand
`g = x³ + 1/x` is elementary (`x⁴/4 + log x`). `integrateMC0` answers **`notElementary`**, while the control `1/x` alone
answers `integral`. The input is accepted at genus 0, so it is in the run's domain. Higher powers (`x^20`) do the same.
1. **C4's readings at infinity fail on precision:** `readInfC` reads to `T := max (w.M+1) (N+1)` terms. C2's places at
   infinity carry too few `ys` for the higher-order pole of `r·dx` there. So `resInfC = none`.
2. **The routing:** `resZeroC = resRatC = false`, and `resFactorsC = []`. So the run takes the `Kᵢ` branch with no
   factors, and `psiOf C4.F [] = some []` gives no blocks.
3. **The wrong answer:** C4b runs on `g` itself, which is not residue-free. It finds no antiderivative in `FF C` and
   answers `notElementary`.

**Effect on main.** No theorem on main claims `integrateMC0`'s `notElementary` answers (S10 covers `integral`; S13 is
unproved), so main's theorems stay true. The partial run gives a wrong answer, though. It is internal: no caller outside
`Risch/GC/C6c` and its test. C4's own statements are unaffected: `resDivC_spec` assumes `resRatC = true`, which implies
`resInfC = some`.

**Options.**
- **(a) Recommended: make the readings at infinity total.** Before reading, the run lifts the precision of the places at
  infinity, as `liftSuppC` already does for `prinOfC` (S7/S8, generic over `K`). The amount is computed from the
  integrand's pole order at `∞`. Then `resInfC = some` on every accepted input. That is a lemma, and S13 then derives
  `hnl` from `resRatC = false`.
  - This changes the run (`integrateMC0` reads `resZeroC`/`resRatC`/`resFactorsC` on the lifted support at infinity),
    so it is a definition change for sign-off. S10's and S11's proofs need re-checking.
  - It is needed for the final run's totality in any case: a refusal on an in-scope input would break `total`.
  - Estimate: a lifted-reading definition and its `some` lemma, 300–700 lines, then S13's assembly, 300–400.
- **(b)** Refuse when `resInfC = none`. That breaks S11 ("refuses only off `SC ∧ genus 0`") and the final run's
  `total`, unless (a)'s lemma shows the case cannot arise. Not recommended.

**Immediately:** P8, a permanent test of this case (`x³ + 1/x` on `y² = x` answers `integral` after the fix), goes into
`Test/Adr65C6c6.lean` with the fix.

**Decided (the lead, 2026-12-18): fix (a), plus two checks.**

> Approved: fix (a). integrateMC0 lifts the precision of the places at infinity (liftSuppC) by an amount computed from
> the integrand's pole order, with a lemma that resInfC then always succeeds on accepted inputs; re-check S10 and S11;
> add the x³ + 1/x on y² = x test (answers integral). Also: (1) check whether finite places can have the same
> too-few-terms problem for high-order poles; lift likewise if so, and add a test with a high-order finite pole; (2)
> before proving S13, run a generated batch of genus-0 integrands with varied pole orders (finite and infinite) and flag
> every notElementary answer, since at genus 0 they should all be integral. Report what turns up.

**The genus-0 batch** (the lead's item (2); `~/scratch/adr65/c6c/batch/Batch.lean`, output `batch-2026-12-18.txt`). There
are 5 genus-0 curves (`y² = x`, the conic `y² = x² + 1`, the node `y² = x²(x+1)`, the cusp `y² = x³`, and `y³ = x`)
and 40 integrands each:
- polynomial parts `xᵐ` (m ≤ 6) and `xᵐ·y` (m ≤ 4), which have poles at infinity only;
- finite poles of order 1–4 at `x = 0`, `x = 1` and `x² + 1`, with and without `y`;
- the mixed cases `(x⁴ + 1)/x^k` and `(x³y + 1)/(x − 1)^k`.

**11 of 200 answer `notElementary`, all wrong** (each is elementary at genus 0). **Every one has a pole at infinity
beyond `readInfC`'s precision:**
- `(x⁴+1)/x` on `y² = x`, the node and the cusp;
- `(x³y+1)/(x−1)^k` for `k ≤ 2` (`k ≤ 3` on the cusp), where the pole at infinity is highest;
- `x⁴·y` on the conic.

All other 189 answer `integral`.

**Item (1), finite poles: no failures.** Every finite pole up to order 4 answers `integral`. This is by design:
Hermite reduction leaves a squarefree remainder denominator, so the remainder's finite poles are simple, and
`readFinC`'s precision `T = e·deg Qd + N + 1` covers the ramified places (`e > 1`). Infinity gets no such reduction,
and `readInfC`'s `T = max (M+1) (N+1)` does not depend on the integrand. A high-order finite-pole test is added anyway
(e.g. `y/x⁴` and `1/(x²+1)⁴` on `y² = x`, both `integral`).

**Where the lift goes: a choice for the lead.** C4's reading functions (`resInfC`, `resSuppC`, `resDivC`, and through
them `resZeroC`, `resRatC`, `resFactorsC`, `resDivCK`) fetch their places at infinity themselves (`fibreC2 … C.atInf`),
so the run cannot pass in lifted places.
- **(a1) Recommended: `readInfC` lifts its place before reading,** by an amount computed from `R` (the remainder's
  pole order at infinity: its numerator and denominator degrees and `C.infExp`), with the Newton lift `liftW1`
  (`liftWN`) of C6c-2's S7.
  - This is one fix point, covering every user.
  - C4's reading lemmas (`readInf_eq_res`, `res_inf_alg`'s use, and the readings at infinity in `resDivC_spec`) carry
    over through S7's place preservation (`placeIs_liftW1_iff`): the lifted witness names the same place.
  - It changes C4's signed definition `readInfC`, and its body pin (`C6a4Body`, trust base). So it needs sign-off, and
    C4's and C6a-4's proofs that unfold `readInfC` need re-checking.
- **(a2)** Copy C4's reading chain into C6c with lifted places. C4 is unchanged, but its readings at infinity and
  their lemmas are duplicated, which is a new known debt.

In either case: a lemma that `resInfC` (or its copy) is `some` on every accepted input; S10's and S11's proofs
re-checked; the permanent tests `x³ + 1/x` on `y² = x` and the batch's 11 inputs (all `integral`); and the batch
re-run.

**Decided (the lead, 2026-12-18): (a1).**

> Approved: (a1). readInfC lifts its own place at infinity before reading, by an amount computed from the integrand's
> pole order there (C6c-2's Newton lift), with the lemma that the lift names the same place and that readings at
> infinity then always succeed on accepted inputs. Update C4's body pin for readInfC as a recorded trust-base change
> (rule 14: old and new bodies in the record); keep every signed statement unchanged; re-check every proof that unfolds
> readInfC, plus S10 and S11. Permanent tests: x³ + 1/x and the batch's 11 inputs, all integral, plus a high-order
> finite-pole test. Re-run the 200-input batch and report.

**Fix (a1) built and merged on `adr65-c6c6`** (`f6d6f73a`, `5deae478`).
- **The lift amount:** `k = (e + e·S + 1 − |ys|)⁺`, where `S` is `infCoords`' pole-order quantity, the one `resInfAt`
  reads. The read index `e + e·S` then fits by construction, and `k = 0` wherever the old reading already worked.
- **Moved code:** `liftW1`/`liftWN` moved verbatim to `Risch/GC/C4/Lift.lean`, with the same names, to avoid an import
  cycle. Their body pins are unchanged.
- **Lemmas:** `placeIs_liftInfC_iff` (the lift names the same place), and `readInfC_isSome`, `readInfC_isSome_fibre`
  and `resInfC_isSome` (readings at infinity always succeed on accepted inputs).
- **Proofs repaired:** `readInfC_red`, `readInf_eq_res`, `readInf_bcAt`, `res_inf_core`, and SemRes6's reading. S10
  and S11 build unchanged.
- **Checks:** `lake build Risch` passes (6,519 jobs), the axioms are clean, and all test files and statement pins pass.
- **Permanent tests** P8 and P9: `x³ + 1/x`, the batch's 11 inputs, and `y/x⁴`, `1/(x²+1)⁴`, all `integral`.
- **The batch after the fix: 0 of 200 non-integral** (`batch-after-fix.txt`).
- **The body-pin record** (rule 14): `~/scratch/adr65/c6c/fixinf/BODYPIN.md`, with old and new bodies verbatim.
- The full statement script passes: 2 positive, 176 negative controls.

**The new body perturbation is caught only by a heartbeat timeout.**
- "readInfC body lifting 0 steps" ends in a `whnf` heartbeat timeout on the `rfl` pin. **At 100× the heartbeats
  (20,000,000) it still times out**, after 622 s (`~/scratch/adr65/c6c/hb2/`), so it is not merely slow, unlike "dX/dt".
- Two arithmetic-free variants (lift on `C` instead of `C.atInf`; don't take the lifted `ys`) also time out, in about
  15 s at the default (`~/scratch/adr65/c6c/hb3/`).
- The cause is the body's shape: `let`s around `resInfAt`, so Lean's defeq check evaluates symbolically. The honest pin
  passes only by syntactic match.

**Assessment.** For a body pin, a timeout is a conservative rejection: any change to `readInfC`'s body makes the pin
fail. Unlike a statement pin, there is no risk that the "perturbed" side is secretly provable. A body that defeq-matched
would mean no change in meaning.

**Options, for the lead.**
- **(i) Recommended:** accept the timeout catch for this body pin, with this rationale recorded. Keep the "lift 0"
  perturbation, which is the bug's own shape.
- **(ii)** Restructure the pin so comparisons fail fast, for example by pinning `readInfC` through an equation lemma
  per `let` stage. That is a pin-design change.

(A tooling note from the builder: the plain `scripts/build_run.sh 16384 -- lake build …` form was blocked by a
user-level hook; `scripts/build_run.sh 16384 -- scripts/capped.sh 16384 -- lake build …` ran.)

**Decided (the lead, 2026-12-18): (i).**

> Accepted: (i). The heartbeat-timeout catch for readInfC's body pin is a conservative, deterministic rejection
> (heartbeats aren't wall-clock), and for a body pin a definitionally equal perturbation would carry no change in
> meaning. Record that reasoning in §28.21 and keep the "lift 0" perturbation at the default heartbeat limit. Excellent
> fix: 11 → 0 wrong answers on the batch. Carry on with S13.

**The reasoning, recorded.**
- A `whnf` heartbeat timeout is deterministic: heartbeats count work, not wall-clock time.
- On a body pin it is a conservative rejection: any change to `readInfC`'s body fails the pin.
- A perturbation definitionally equal to the honest body would carry no change in meaning, so a pin that "should" pass
  there loses nothing.
- The "lift 0" perturbation stays, at the default heartbeat limit.

### 28.22 C6c-6 built (2026-12-18): the genus-0 run is proved sound

**Branch** `adr65-c6c6`. The modules are `Risch/GC/C6c/Sem*.lean`, plus the fix's `Risch/GC/C4/Lift.lean`: about 6,040
new lines (estimate 3,170–6,330, stop rule 8,230). All twelve signed statements (S1–S3, S5–S13; S4 dropped) are
text-identical to draft v3 (`d7b1a519…`), checked by script.

**Proved:**
- S1 `resDivC_res`, S2 `resDivCK_res`, S3 `residueFree_of_resZeroC`;
- S5 `const_of_order_zeroC`, S6 `elementary_iff_of_residueFree_C`, S7 `antideriv_descentC`, S8 `deg_wdiv_eq_degWK`;
- S9 `torsion_of_elementary_CQ`, S10 `torsion_of_elementary_CK`;
- S11 `ratTail_residueFree`, S12 `rbTail_residueFree` (with `hnl`, §28.20);
- **S13 `integrateMC0_sound`:** every answer of the genus-0 run holds in every realization. Its `hnl` comes from
  `resRatC = false` via `hnl_of_resRat` (with `resInfC_isSome` from the §28.21 fix), and each `notElementary` exit
  E1–E6 has its own lemma.

**Fix (a1)** (§28.21) is included: `readInfC` lifts its place at infinity; the batch has 0 of 200 wrong answers; the
`readInfC` body pin was updated with a rule-14 record (`~/scratch/adr65/c6c/fixinf/BODYPIN.md`).

**Checks.**
- `lake build Risch`: 6,520 jobs, ok. `#print axioms`: only the three standard axioms. No `sorry`; `check_imports`
  passes; the all-modules import passes; `preflight.sh` passes.
- `Test/Adr65C6c6.lean`: 41 `#guard`s, including P7 (`1/x` on `y² = x`), P8 (`x³ + 1/x` and the batch's 11 inputs)
  and P9 (high-order finite poles). Its negative controls give the expected errors.
- The full `test_adr65_statements.py` under the lock: 2 positive, 190 negative controls.
- Lemma map row RISCH-0065-72.

**Trust base** (commit `0567151a`): section `C6c6`, 12 statement pins; section `C6c6Body`, the `DOverC` body pin;
14 perturbations, all caught for the right reason by the helper (honest file first, none by a timeout).

**Trust base signed off (the lead, 2026-12-18).**

> Signed off: C6c-6's trust-base package (12 statement pins S1–S3 and S5–S13, the DOverC body pin, the readInfC pin
> unchanged, 14 perturbations all right-reason). Merge the design branch's ADR text into adr65-c6c6 first, then gate it
> to main. Then stop, per the hold; design work only until I confirm the direction. Congratulations: the genus-0 run is
> now fully proved sound.

### 28.23 C6c-3: statement draft v1, the order over `𝔽_p` (2026-12-18, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6c/d3/frozen-v1/`:
- `Draft.lean`, sha256 `b1673d6c5bba…`, 390 lines, 13 statements (3 already proved);
- `Probes.lean`, with 18 `#guard`s, all passing;
- `ProbesNeg.lean`: 2 flips give 2 errors;
- `NOTES.md`.

A sub-agent drafted it; it elaborates against `adr65-c6c6`.

**Definitions** (all computable):
- **D1 `irrZp p`:** Rabin's test as an `IrrCertSystem (ZMod p)`. Its `sound`/`complete` fields are proved.
- **D2 the reduced support `s̄`, `m̄`:** `bcSupp`'s analogue along reduction mod `p` (`facZp`, `redPlaceAt`, `redFibre`,
  `intSuppC`, `redSuppC`). Its certificates are produced untrusted and checked by the gate.
- **D3 `ordTestC`:** `prinOfC` over `ZMod p` on `s̄`, lifted to `precNC`.
- **D3 `redGateC`**, all `Bool`: `p ≠ 2`, `p ∤ n`, `goodRedCK`, `R`-integral witnesses, `mc0.one.length ≤ n`,
  `checkSuppK irrZp s̄`, `checkMults`, and `degWK s̄ m̄ = 0`.
- **D4 `ordC := Nat.find (exists_ordTestC …) + 1`**, with no fuel.
- **D5 `RelMap0`:** `RelMapK` without `CharZero`.

**Statements:**
- **S1 `redInst`:** the reduced curve is irreducible and separable over `𝔽_p` and `𝔽̄_p`.
- **S2 `finite_effective`:** finitely many effective divisors of each degree over a finite field.
- **S3 `torsion_of_finite`:** every degree-0 divisor has a principal multiple (`riemannC` plus a pigeonhole).
- **S4 `ordTestC_complete`, S7 `ordTestC_sound`:** behind the gate, the test is exact on the reduced curve.
- **S5 `exists_ordTestC`:** the termination fact.
- **S6 `ordC_spec`** (proved).
- **S8 `principal_baseChange`** (L9; proved).
- **S9 `exists_ffRed`:** `𝔽_p ⊂ 𝔽̄_p` is unramified.
- **S10 `redSuppC_pullback`:** `redDivK D` is the pullback of `wdiv s̄ m̄`.
- **S11 `hred_of_ordTestC`**, and S11c `ordC_hred` (proved): any `N` that passes the test gives
  `torsion_iff_red_C_K`'s `hred`.
- **S12 `redGate_cofinite`:** the gate passes at all but finitely many primes.

**Probes:**
- **Torsion:** `y² = x³ + 1`, `y/x·dx`, with `P = (0, 1)` of order 3. At `p = 5` and `7` the order is 3, and smaller or
  wrong `N` fail.
- **Non-torsion:** `y² = x³ − 2`, `y/(x−3)·dx`.
  - At `p = 5` the points `P̄`, `P̄′` collide, and the gate refuses.
  - The orders are 7, 6, 3 and 4 at `p = 7, 11, 19, 23`, each matching an independent Python computation of `2P̄`.
- **Degenerate:** the zero divisor has order 1, and a forged divisor of nonzero degree is refused.
- **`checkSuppK irrZp` rejects** a dropped place, a duplicated place, a reducible `μ` and an empty witness.
- **The lift is needed:** unlifted `prinOfC` fails, and the lifted one passes.
- **Forgery:** `N`'s certificate fails against `(N − 1)·m̄`.

**Departures from §28 and §19.15.**
1. **The run computes over `𝔽_p = ZMod R.p`,** not over `𝔽_q` with rational places. Higher-degree places carry
   Berlekamp factors and Rabin certificates.
2. **Termination uses `t·A∞`** (the divisor at infinity, degree `n`, with `t·n ≥ g`) instead of `g·P₀`. A rational
   point `P₀` over `𝔽_p` would need Weil, which D-C6c-2 rejects.
3. **"Reduce `D`" becomes a computed support plus a gate** (S10, S12). §28.3 had no line for it.
4. **The gate adds `p ∤ n`** (separability) and `hone` (§28.13).

**Questions for the lead.**
1. **Several lemmas carry `[CharZero K]`, although the layer under them needs only `PerfectField`:**
   - C6c-2's `prinOfC_complete`, `prinOfC_sound`, `liftSuppC_spec`, `precC_liftSuppC`;
   - C6c-6's `deg_wdiv_eq_degWK`;
   - M2's `RelMapK`, `LiesOverK`, `divBCK`.

   **Proposal:** relax those binders in place rather than copy them. That edits signed statements, but only by
   weakening hypotheses: each statement becomes strictly more general, and the pins change accordingly.
2. **Two bases at infinity.** S10 uses the accepted `Bi`, while C4's `resSuppC` uses `R2.finite`'s (§27.8). Either
   C6c-5 uses the same `Bi`, or a lemma shows the two give the same lattice at good primes.
3. **S12** could move to C6c-4, whose prime search must include the gate anyway.
4. **`ordC` is least over `𝔽_p` only.** Equality with the order over `𝔽̄_p` (Hilbert 90) is neither built nor needed.

**Size: 2,500–5,450** (2,000–4,450 if S12 moves to C6c-4), against §28.3's 1,500–3,000. The high end exceeds the +30%
stop rule (3,900). The overrun is S10 (600–1,300) and S12 (500–1,000), which §28.3 did not cost separately.

**Signed off as a design (the lead, 2026-12-18): C6c-3 draft v1 (`frozen-v1`), with the build held.**

> Signed off as a design: C6c-3 draft v1 (frozen-v1) with its four departures; Q1 approved (relax [CharZero K] to
> PerfectField in place in the named C6c-2, C6c-6 and M2 lemmas, pins updated, recorded under rule 14); Q3: move S12 to
> C6c-4, so C6c-3's estimate is 2,000–4,450 with a stop rule at the +30% line; Q2: decide in C6c-5's design, preferring
> one basis throughout; Q4 fine.
>
> But hold the build: I'm pausing new genus ≥ 1 stages until I've decided the project's direction (in the next few
> days). Finish C6c-6 (S13, its trust-base package and gate) and stop there. Design work is fine.

**Recorded:**
- **S12** (`redGate_cofinite`) moves to C6c-4.
- **C6c-3's estimate** is 2,000–4,450, with the stop at the +30% line.
- **Q2** (one basis at infinity) is decided in C6c-5's design.
- **The `CharZero` relaxation (Q1)** is part of C6c-3's build, so it is held with it.
- **No genus ≥ 1 build starts** until the lead decides the project's direction.

**Hold lifted (the lead, 2026-12-18).**

> Hold lifted: continue the genus ≥ 1 work as queued, starting with C6c-3 (first the CharZero → PerfectField
> relaxation, then the order search), under its signed design and stop rule. Same process as before.

C6c-3 is built on branch `adr65-c6c3`, from main `06a57dd2`. The estimate is 2,000–4,450 lines (S12 moved to C6c-4),
and the stop is at the +30% line, 5,785.

### 28.24 C6c-4: design and statement draft v1, the good prime and the witnesses (2026-12-18, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6c/d4/frozen-v1/`:
- `DESIGN.md`;
- `Draft.lean`, sha256 `e75550d4…`, 600 lines, 10 statements (3 already proved);
- `Probes.lean`, sha256 `842e43e4…`, with 23 `#guard`s, all passing;
- `ProbesNeg.lean`: 2 flips give 2 errors.

A sub-agent drafted it; it elaborates against `adr65-c6c3` (C6c-3's definitions are copied into a marked preamble).

**Design decisions:**
- **A new search that reuses `goodAt`.** `primeSearchCK`'s least good prime can fail C6c-3's gate (`y² = x³ − 2` at
  `p = 5`). `primeTestC` checks `goodAt`'s rows, then the gate, then the witness rows, and `primeTestC_goodAt`
  (proved) shows it extends `goodAt`.
- **The prime is over `K′`, the gate over `K`.** The search runs over primes of `K′`, where the base point lives. The
  gate is asked at the restricted prime `R′∘ι`, through `comapSys ι D′` (a full prime service on `K`, all fields
  proved), so C6c-3's S12 applies with its text unchanged.
- **Witnesses in closed form, checked by C5b's own checks:** `ε` solves `T̄ε = ā` over `𝔽_p` (completeness by a
  trace-form argument); `θ = −ε` lifted, `η = 1 − ε`; `Lg = M̄⁻¹` over `𝔽_p`, lifted.
- **The base point:** `x ∈ ℕ` by `Nat.find`, the first `factorNF` factor of the fibre, flattened (`checkFlat`), a
  computable embedding, then `baseCheckC`. ℚ residues use the same producer with `P = ℚ(i)`, keeping the divisor over
  ℚ.

**Statements:**
- S1 `primeTestAt_sound`: a passing prime gives `torsion_iff_red_C_ext`'s prime and witness hypotheses.
- S2 `epsC_tube`, S3 `sepC_of_tube`, S4 `leftInvC_spec`: the witnesses' specs.
- S5 `redGate_cofinite`: C6c-3's S12, moved here (§28.23), text unchanged.
- S6 `primeTestC_cofinite`: the whole test passes at all but finitely many primes (DESIGN §4 lists which fail and
  why).
- S7 `primeSearchC_spec` (proved): the search's answer passes and is least.
- S8 `comapF_realizes` (proved).
- S9 `exists_baseOKNF`: a base point exists.
- S10 `xASearch_spec` (proved).

**Probes:**
- **`y² = x³ + 1`, `y/x·dx`, `A = (0, 1)`:** the search answers `p = 5` (2 and 3 rejected). End to end, C6c-3's order
  test at that prime gives `N = 3`.
- **`y² = x³ − 2`, `y/(x−3)·dx`, `A = (3, 5)`:** `p = 5` is skipped (`5 ∣ D(3) = 100`: the gate and the witness rows
  both fail). The search answers 7, where the order is 7.
- **Rejected:** a forged prime record and `p = 3`; forged witnesses (`ε ∈ {0, w₀, [], too long}`, `η = 0`, `θ = 0`,
  `L ∈ {0, [], 2L}`); base points at a branch point, off the curve, or perturbed.
- **Accepted, correctly:** `η = 1` (`(1 − ε)·1 = 1 − ε`).
- **Degenerate:** the zero divisor leaves the answer at 5; a divisor of nonzero degree finds no prime up to 31; genus
  0's 0×0 left inverse passes.
- **Over `ℚ(i)`:** `K′ = ℚ(i, √2)` for the second curve gives `p = 17`; `K′ ≅ ℚ(i)` for the first gives `p = 5`.

**Departures from §28:**
1. The prime is over `K′`, and the gate is at its restriction to `K`.
2. L8-C is checked directly (`det taylorCKc ≠ 0`) instead of searching off `Rp`'s roots, since `Rp` is only
   existential.
3. "CheckI on `θ`" is dropped: neither torsion theorem takes it.
4. The witnesses are closed forms rather than searches.
5. ℚ residues get their base point through `ℚ(i)`.
6. `Lg` is lifted from `𝔽_p`.

**Questions for the lead:**
1. **A bridge for C6c-5.** C6c-3's S11 gives the reduced divisor of `D` over `K`; `torsion_iff_red_C_ext` wants that
   of `D` base-changed to `K′`. The proposed bridge is `redDivK_divBCK`, 300–700 lines, costed in C6c-5.
2. **A rational-point-first fast path** could be added later. It is a performance change, not a semantic one.
3. **The prime grows with `K′`:** at degree 4 the first prime is 17. Recorded only.
4. **`[CharZero]` stays on the producers,** which is fine for number fields.

**Size: 1,860–3,550,** against §28.3's 1,400–2,900 with S12 included. The high end is 22% over, inside the +30% line.
The proposed stop is 4,615.

**Signed off (the lead, 2026-12-18): C6c-4 draft v1, with one check on departure 3.**

> Signed off: C6c-4 draft v1 (frozen-v1) with departures 1, 2, 4, 5 and 6, stop rule 4,615; the bridge redDivK_divBCK
> costed in C6c-5; the rational-point fast path deferred; Q3/Q4 noted.
> One check before building: departure 3 says neither torsion theorem uses "CheckI on θ", but when R-C6c-1 was
> extended (§28) you reported that ckPrime_K consumes CheckI on θ. Quote ckPrime_K's and torsion_iff_red_C_ext's actual
> hypotheses and settle it. If CheckI is a hypothesis of either, keep it in the search and the witness set.

**The check: departure 3 stands.** Both earlier statements were right, about different theorems.
- **`ckPrime_K`** (`Risch/GC/C6/C5b/Steps.lean:94`, C5b's Theorem CK′) does take it. Its hypotheses include an
  effective divisor `E` and a degree `d`, given by the caller, and
  `(hix : CheckI R (normCoord C E (xOC C)) xA d) (hiθ : CheckI R (normCoord C E θO) (thetaAK C.n xA θ a) d)`.
- **`torsion_iff_red_C_K`** (`Risch/GC/C6/C5c/Torsion.lean:27`) and **`torsion_iff_red_C_ext`**
  (`Risch/GC/C6/C5c5/Transfer.lean:22`) do not. Their hypotheses are, in order: `hA`, the prime `R`, `σ`, `hR`, `hp2`,
  `hgood`, the two instances, `xA`, `a`, `hPA`, `hxA`, `ha`, `hD`, `vA`, `hvA`, `ε`, `hε`, `θ`, `θO`, `hθO`, `η`,
  `hsep`, `Lg`, `hLg`, `D` (with `hdeg` in `_K`), `N`, `hN`, `hred`. There is no `E`, `d`, `hix` or `hiθ`.
- **Inside them, the `E` passed to `ckPrime_K` comes from Riemann's inequality,** and both `CheckI` facts are proved
  there by C5c-4's L5 `checkI_of_redDiv` (`Risch/GC/C6/C5c/RedL5.lean:103`): from `redDivK E = d·Ā` with `E ≥ 0`,
  every place of `E` reduces to a multiple of `Ā`, and S9b applies to each factor of `normCoord E c`. This is why C5c
  internalized check (i).
- **C6c-4's consumer is `torsion_iff_red_C_ext`,** so the search and the witness set need no `CheckI`. Departure 3
  stands, and by the lead's own condition (keep it only if either theorem takes it) C6c-4 builds as drafted.

**C6c-4 build, first round (2026-12-18): 7 of 10 statements done; S5 is over its design estimate.**
- **Done** on `adr65-c6c4` (`9acaa793`; 1,259 lines plus `Test/Adr65C6c4.lean`, whose 23 guards pass with a negative
  control):
  - proved: S1 `primeTestAt_sound`, S2 `epsC_tube`, S3 `sepC_of_tube`, S4 `leftInvC_spec`, S9 `exists_baseOKNF`;
  - moved, already proved: S8, S10.
- **Checks:** text-identical (with a negative control), axioms clean, all-modules import passes. No statement was false,
  and none needed the `CharZero` relaxation. The builder's own reading confirms departure 3 (`torsion_of_L4` builds both
  `CheckI` facts with `checkI_of_redDiv`, then calls `ckPrime_K`).
- **Not built:**
  - **S5 `redGate_cofinite`** (C6c-3's S12, moved here). A sizing study
    (`~/scratch/adr65/c6c/b4/gate/SIZING.md`, 17 items) found no counterexample but estimates **2,835–4,060 lines**,
    against the design's 500–1,000.
  - **S6 `primeTestC_cofinite` and S7 `primeSearchC_spec`,** which follow it.
- **Why S5 is large:**
  1. No layer reduces the series operations (`sadd`, `smul'`, `sevalQ`, `G`, `elemSeries`, `sord`) mod `p`. It is a
     port of `checkPlaceK_bcAt` that must also carry integrality at `p` and integral Bézout inverses: 750–1,000 lines.
  2. **The fibre-sum condition** (`Σ e·deg μk / deg πj = n`) has no existing support: 450–650.
  3. **The same-place separator** needs a K-level value lemma that does not exist: 300–450.
  4. **The semantic route over `ZMod p`** (`polyAt_mem_iff`, `mem_iff_reading_of`, `exists_fibreW_of'`) carries
     `[CharZero K]`, is not on the relaxation list, and would still need completeness of the reduced places.
- **The effect:** with S5–S7, C6c-4 would come to 4,300–5,600 lines, against its stop rule of 4,615.

**Options, for the lead:**
- **(a) Recommended: split.** C6c-4 closes at its seven statements, and **C6c-4b** takes S5, S6 and S7, with its own
  estimate of 3,050–4,250 (S5's 2,835–4,060 plus about 200 for S6 and S7) and a stop at 5,525. The risky items are 7
  (the series layer) and 11 (the missing K-level lemma), so C6c-4b starts with those two.
- **(b)** A timeboxed spike (half a day) for a cheaper route to totality before committing to (a). For example,
  relax the three semantic lemmas as well, and prove completeness of the reduced places over `𝔽_p` instead of the
  syntactic port. The study judged this unlikely to be cheaper.

Either way, C6c-5 and C6c-7 need S6 and S7 only for totality (that a good prime exists), not for soundness.

**Decided (the lead, 2026-12-18): (a), split.**

> Approved: (a). Close C6c-4 at its seven statements (S1–S4, S8–S10), trust-base package and gate as usual. Open C6c-4b
> for S5–S7 with estimate 3,050–4,250 and stop 5,525, design first for sign-off, starting with the series-reduction
> layer and the missing value lemma over K. Record that S5–S7 are R-C6c-1 (totality) on the headline's critical path.
> Skip the spike.

**Recorded:**
- **C6c-4** is S1–S4 and S8–S10.
- **C6c-4b** is S5 `redGate_cofinite`, S6 `primeTestC_cofinite` and S7 `primeSearchC_spec`: estimate 3,050–4,250, stop
  5,525, design first.
- **S5–S7 are R-C6c-1 (totality) on the critical path of the headline `completeOn_MC`:** without them the search has
  no proof that a good prime exists, so the run's totality fails on genus ≥ 1. They are not needed for soundness.
- **C6c-4b's design starts with** the series-reduction layer (SIZING item 7) and the missing value lemma over `K`
  (item 11).

### 28.25 C6c-4b: design and statement draft v1, totality of the prime search (2026-12-18, for the lead's sign-off)

**Files.** `~/scratch/adr65/c6c/d4b/frozen-v1/`:
- `DESIGN.md`;
- `Draft.lean`, 629 lines: S5–S7 verbatim from C6c-4's draft (S7 already proved), plus the layer's lemmas, 42 `sorry`s;
- `Probes.lean`, with 17 `#guard`s, all passing;
- `ProbesNeg.lean`: 2 flips give 2 errors.

A sub-agent drafted it; it elaborates against `adr65-c6c4`.

**The series-reduction layer (SIZING item 7).**
- It is generic over C6's `RedData`/`PI`/`rc` and instantiated at `RedData.ofPrime`.
- **The relation** `SRp q μk u v`: every entry of `u` is integral, and `v` is entrywise congruent mod `μk` to `u`
  reduced. `ZRp` is the same for Z-polynomials. `ModRed` holds the modulus facts: `μ` monic and integral, `μk` monic,
  `μk ∣ μ̄`.
- **Integrality is cheap:** dividing by a monic integral `μ` keeps it (`nred_red`), and everything else is ring
  operations.
- **Order exactness is the real difference from the ℚ → K port.** `sord_le_red` says the reduced order is never smaller
  (free). `sord_red_eq` gives equality from `BezAt`, an integral `b` with `b·u_o ≡ 1 mod μ`. Over `K` such a `b` always
  exists (`exists_bez`); only its integrality depends on `p`.
- **Witnesses:** the denominator series does not depend on the coordinates (`elemSeries_snd`), so a place needs two
  exactness witnesses (`PlaceBez`), plus one per separator row.
- **Lemmas:** `rq_nred`, `nred_red`, `SRp_rcL`/`nil`/`sadd`/`smul'`, `SRp_sevalQ` (with a degree drop),
  `ZRp_zadd`/`zmul`, `nred_zero_red`/`one_red`, `polyAtCoords_red`, `ZRp_G`, `SRp_elemSeries`, `checkPlaceK_red` (the
  port of `checkPlaceK_bcAt`), `sepRow_red_diff` (item 10) and `sepRow_red_same` (item 11).

**The value lemma over `K` (SIZING item 11): `resgen_value_conv`.** If the element with coordinates `u` has value
`ev μ g` at the place and `o := sord(den) < N`, then `sord(num) ≥ o` and `nred μ (num_o − g·den_o) = 0`. The reason:
the coefficients of `σ(z)·ρ(D)` up to index `o` are just `σ₀·D_o`, because `D_k = 0` below `o`. The corollary
`polyAt_value_series` restates it for `g(resgen)` at any checked place, and item 11 uses it at `g = liftPZ μa`.

**The rest.**
- **S5** splits into `redGate_of_at` (any prime satisfying `GateAt`; deterministic) and `gateAt_cofinite`.
- **Fibre algebra:** `facZp_spec`, `squarefree_red`, `coprime_red`, `over_unique`, `deg_dvd_of_over`.
- **The fibre sum `fibreSum`** (item 9) bounds each part from above with spanning coefficients (`exists_span`,
  `span_red`), then sums to equality.
- **S6** as in C6c-4's plan, from the proved S2–S4.

**Probes** (three curves including a degree-2 place, and a genus-0 curve):
- **At good primes:** every reduced place relates to its `K`-place, its orders are exact, it passes the reduced
  `checkPlaceK`, and every fibre sum holds. The fibre at infinity is included.
- **At `p = 5`, `y² = x³ − 2`** is flagged non-integral (`dinv = ∓1/10`), and the gate refuses.
- **`z² − 2`** splits at 7 and stays irreducible at 5 and 11.
- **The value lemma** holds for 8 values of `g` at every place, and its `g + 1` control fails everywhere.
- **Forgeries rejected:** `α + 1`, `c + 1`, a non-factor `μk`, a residue-shifted prime, and a wrong-factor separator.
- **Exactness:** a synthetic case fails at `p = 3`.
- **Collision:** two `K`-fibres that collide mod 5 are refused, although everything else passes.

**Departures:**
1. Integrality is not tracked per operation.
2. **The internal hypothesis `GateAt.lcu`:** the curve's leading coefficients are units mod `p`. `goodRedCK` does not
   imply it, but the fibre at infinity needs it (`atInf_rc`). It holds at all but finitely many primes, so no S5–S7
   statement changes.
3. Two exactness witnesses per place instead of one per order.
4. The value lemma is stated for any `g`.
5. The layer is generic over `RedData`.
6. The cofinite statement does not quantify over `σ`.

**Questions for the lead:**
1. **Port `CheckBC.lean` separately, or refactor ADR 0058's merged code to share it?** Sharing saves about 150–250
   lines, but it edits another trust base's signed code. The recommendation, which the estimate assumes, is a separate
   port.
2. **The module layout** in `Risch/GC/C6c4/`: the layer, the place-level layer, the value lemma, the fibre algebra,
   `GateAt`, and totality, each a separate file.
3. **A semantic route** over the reduced curve stays unplanned until the `CharZero` relaxation lands.

**Size: 2,805–4,390** (`lcu` and S6 now counted), against 3,050–4,250. The high end is 3% over, inside the 5,525 stop.

`check_failure_sites.py` and the shared mutation harness have not been run yet. They come with the ADR text, as for
C6c-4.

**The `CharZero` relaxation (Q1) is built** (`adr65-c6c3-relax`, `cd1a32a0`; merged into `adr65-c6c3`, `1d374d39`; the
rule-14 record is `~/scratch/adr65/c6c/c3relax/RECORD.md`).
- **The named lemmas,** binder only, `[CharZero K]` → `[PerfectField K]`: `prinOfC_sound`, `prinOfC_complete`,
  `liftSuppC_spec`, `precC_liftSuppC`, and `deg_wdiv_eq_degWK` through its section's variable line. Dropping the
  binder entirely does not compile for any of them.
- **`RelMapK`** already had no `CharZero`, so the draft's NOTES were wrong there. C6c-3's D5 `RelMap0` stays as signed;
  it duplicates `RelMapK`.
- **`LiesOverK` and `divBCK` were not relaxed.** Their statements use `Place.val`, which needs
  `[Algebra.IsSeparable (RatFunc K) (FF C)]`, and today that comes from `CharZero` (`sep_of_charZero`). Relaxing them
  would add a separability binder to signed statements, which is not a pure binder swap. C6c-3's draft does not use
  them.
- **Dependencies:** 111 signatures changed across 26 modules, each checked to differ only in instance binders.
  - 23 drop `CharZero`.
  - 73 go from `CharZero` to `PerfectField`.
  - **15 unpinned helpers also gain `[Algebra.IsSeparable (RatFunc K) (FF C)]`**, which they used to get from
    `CharZero`. This goes beyond a pure binder swap, but they are helpers: none is pinned, and callers in
    characteristic 0 still get the instance from `sep_of_charZero`.
  - Every added binder was minimized (kept only where removing it breaks the compile).
  - One of the 15, `exists_resEquiv`, is listed in `Test/Adr57K03Binders.lean`, which still compiles, and its
    `pregate_t8.sh` passes.
- **Pins:** 5 lines changed in `Test/Adr65Statements.lean`; no perturbation pattern changed, and all 190 still occur
  once. The 4 perturbations on changed pins are caught for the right reason.
  - **Negative control:** the old pin file against the relaxed tree fails at exactly the five changed pins.
  - **Full script under the lock:** 2 positive, 190 negative controls.
- **Probe:** the five lemmas and `RelMapK` instantiate at `ZMod 7`. On the old tree they fail with "failed to
  synthesize CharZero (ZMod 7)".
- **Other checks:** `lake build Risch` passes (6,524 jobs on the merged branch), the axioms are clean, and
  `preflight.sh` passes.

**C6c-3 round 2 (2026-12-18; `adr65-c6c3-r2`, fast-forwarded into `adr65-c6c3`, `88f2be27`).**
- **Proved:** S4 `ordTestC_complete`, S7 `ordTestC_sound`, S5 `exists_ordTestC`.
- **Moved:** D4 `ordC` and S6 `ordC_spec`, from the draft.
- **Prepared:** `hred_of_ordTestC_of`, which is S11 with S10's conclusion as a hypothesis. Once S10 exists, S11 is one
  line.
- **The test** `Test/Adr65C6c3.lean`: **`ordC` now evaluates**, giving 3 at `p = 5` and 7 on the torsion probe, 6 at
  `p = 11` on the non-torsion probe, and `none` where the gate refuses. Its negative control (2 flips) gives 2 errors.
- **Checks:** the statements are text-identical (with a negative control), the axioms are clean, and `lake build` is
  green.
- The library side of C6c-3 is now about 1,300 lines.

**S10 `redSuppC_pullback` is over its costing: estimated 3,000–4,500 lines, against 600–1,300.** No statement is false.
- **The argument:** behind the gate, `π̄` is squarefree and equals `Π πⱼ`. At a place `Q′` over `Q̄`, the sum of
  `e_P · redPlaceK P (Q′)` equals `e`. Since every term is nonnegative, S10 follows from **inclusion**: the K-place a
  reduced witness came from actually reduces into `Q′`.
- **Route 1, through expansions:** the reduction of the K-expansion must equal the reduced expansion. The `y`-series
  is fine (Hensel in `S[z]/μ`). A general lattice element `f/d` needs integrality of its series coefficients.
- **Route 2, through the separators plus counting:** this needs `#{Q′ over Q̄} = deg Q̄` for `𝔽_p ⊂ 𝔽̄_p`, which is
  `deg_divBCK` over an infinite extension in characteristic `p`. It is not reachable by relaxing `CharZero`.
- **Both routes** must also be redone at infinity.
- **The effect:** the stage would come to about 4,400–5,900 lines, against the 5,785 stop.

**An observation:** route 1's missing piece is the series-reduction layer that C6c-4b's design (§28.25) proposes.
- `SRp` relates a K-series computation to its reduction, carrying integrality through every operation.
- `SRp_elemSeries` and `checkPlaceK_red` relate the K place's expansion of an element with integral coordinates to the
  reduced one.
- Its exactness witnesses (`BezAt`, `PlaceBez`) are the integrality that route 1 lacked.
- So S10 may cost far less **after** C6c-4b's layer exists. This is not yet verified.

**S10 and S11 are on the soundness path,** not only totality. `hred` is what lets the run call
`torsion_iff_red_C_K`/`_ext` with the computed `N`.

**Options, for the lead:**
- **(a) Recommended: move S10, S11 and S11c to after C6c-4b's series layer,** as a stage C6c-3b. It gets a short
  design check of route 1 through `SRp` first, then its own estimate. C6c-3 closes at S1–S9 (S12 is already in
  C6c-4b).
- **(b)** Authorize S10 now at 3,000–4,500, by the counting route, building the `𝔽̄_p` version of `DegBC`.
- **(c)** Amend the design: add gate checks that make the reduced places' degrees sum per K-place, so that S10 needs
  less theory. This changes the signed gate (`redGateC`), which C6c-4's package has just body-pinned.

**Decided (the lead, 2026-12-18): (a).**

> Approved: (a). Close C6c-3 at S1–S9; move S10, S11 and S11c to a new stage C6c-3b, after C6c-4b's series layer,
> starting with a short design check of route 1 through that layer, then its own estimate and stop rule. Record that
> S10/S11 are on the soundness path.
> Gate C6c-3 (S1–S9) together with C6c-4 (its seven statements) in one gate. Send me, in one message: C6c-3's and
> C6c-4's trust-base packages (pins, perturbations, right-reason results); C6c-4b's draft v1 and the place-check port;
> and what checklist items 7 and 8 are, with your recommendation.

**Recorded:**
- **C6c-3** is S1–S9 (S1–S5 and S7 proved, S6 and S8 proved in the draft, S9 proved), with D1–D5.
- **C6c-3b** is S10 `redSuppC_pullback`, S11 `hred_of_ordTestC` and S11c `ordC_hred`. **S10 and S11 are on the
  soundness path:** they supply the `hred` that lets the run call `torsion_iff_red_C_K`/`_ext` with the computed `N`,
  so the run's genus ≥ 1 torsion answers rest on them.
- **C6c-3b comes after C6c-4b's series layer.** It starts with a short design check of route 1 through `SRp`, then its
  own estimate and stop rule. `hred_of_ordTestC_of` (S11 from S10) is already proved.
- **C6c-3 and C6c-4 are gated together.**


#### 28.25 item 7: failure-site table (C6c-4b)

The claim: at all but finitely many service primes the gate `redGateC` passes, and there the reduced computations
agree with the `K`-level ones (`redGate_cofinite` = `redGate_of_at` + `gateAt_cofinite`). Each way it could fail, and
the draft lemma that excludes it.

| failure site | excluded by |
|---|---|
| the gate's integrality test `intP` is not membership in C6's `PI` at the prime, or `redP0` is not C6's `rc` on integral polynomials (the layer and the gate read different reductions) | `intP_iff`, `redP0_eq`, `bezR_iff` |
| `p = 2` or `p ∣ n` (finitely many primes) | `gateAt_cofinite`, `redGate_of_at` |
| bad reduction of `C`, `B`, `mc`, `Bi`, `mci` (`goodRedCK` false; `redAll = none`) | `gateAt_cofinite` (through `goodAt_cofinite`), `redGate_of_at` |
| a non-integral support witness (`intSuppC` false: a denominator divisible by `p`) | `cofinite_intP`, `gateAt_cofinite` |
| `nred μ` (division by `μ`) leaves the integral polynomials, or is visible mod `μk` | `nred_red`, `rq_nred` |
| a series operation does not commute with reduction: `sadd`, `smul'` | `SRp_sadd`, `SRp_smul'`, `SRp_nil`, `SRp_rcL` |
| Horner evaluation `sevalQ` does not commute with reduction, in particular when `deg ā < deg a` (`p ∣ lc a`) | `SRp_sevalQ` |
| the `Z`-polynomial operations `zadd`, `zmul` do not commute with reduction | `ZRp_zadd`, `ZRp_zmul` |
| the order `sord` changes under reduction: drops (impossible) or grows (a leading coefficient `u_o` becomes `≡ 0 mod μk`) | `sord_le_red`, `sord_red_eq` |
| the Bézout inverse of `u_o` mod `μ` is not `p`-integral (the exactness witness fails at `p`; it exists over `K`) | `exists_bez`, `bezR_iff`, `cofinite_intP`, `gateAt_cofinite` |
| a congruence `≡ 0` or `≡ 1 mod μ` over `K` does not survive reduction mod `μk` | `nred_zero_red`, `nred_one_red` |
| `polyAtCoords` (coordinates of `g(resgen)`) does not commute with reduction (a degree drop of `g`) | `polyAtCoords_red`, `liftPZ_spec` |
| the reduced place's Hensel polynomial `G` is not the reduction of the `K`-place's | `ZRp_G` |
| the element series (numerator, denominator) of the reduced place are not the reductions of the `K`-place's | `SRp_elemSeries`, `elemSeries_snd` |
| a reduced place fails `checkPlaceK irrZp` (port of `checkPlaceK_bcAt` along `R.res`) | `checkPlaceK_red` |
| `μ̄` not squarefree (two reduced places over one `K`-place coincide) | `squarefree_red`, `exists_bez_sep`, `facZp_spec`, `gateAt_cofinite` |
| collision of fibres: two finite fibres' `π̄` share a factor mod `p` | `coprime_red`, `exists_bez_coprime`, `gateAt_cofinite` |
| a reduced place `μk` lies over no `πj`, or over two (the root filter of `redFibre` is not divisibility) | `over_unique`, `sevalQ_one_head`, `facZp_spec` |
| `deg πj ∤ deg μk` | `deg_dvd_of_over` |
| the fibre sum is wrong: over some `πj` the `μk` do not add up to `f·deg πj` | `fibreSum`, `exists_span`, `span_red` |
| a separator row between reduced places over **different** `K`-places fails (its numerator's order grows mod `p`) | `sepRow_red_diff`, `checkFibreK_eq` |
| a separator row between reduced places over the **same** `K`-place (a split `μ̄`) fails, or has no candidate separator | `sepRow_red_same`, `polyAt_value_series`, `resgen_value_conv`, `liftPZ_spec` |
| the fibre at infinity with a non-unit leading coefficient: `(rcC C).atInf ≠ rcC C.atInf`, so the reduced fibre at infinity is checked against the wrong curve | `redGate_of_at` (from the lcu conjunct of `GateAt`, through `atInf_rc`), `gateAt_cofinite` |
| the reduced degree `degWK s̄ m̄ ≠ 0` (a `μ̄` not partitioned by its `μk`) | `over_unique`, `facZp_spec`, `redGate_of_at` |
| `mc0.one` longer than `n` | `redGate_of_at` |
| the finitely many exceptional sets do not combine into one bound `b₀` | `gateAt_cofinite`, `cofinite_intP`, `redGate_cofinite` |
| the prime search does not stop, or does not return the least passing index | `primeTestC_cofinite`, `exists_primeTestC`, `primeSearchC_spec` |

`python3 scripts/check_failure_sites.py notes/decisions/0065-class-c.md --section "28.25 item 7" --draft
~/scratch/adr65/c6c/d4b/frozen-v1/Draft.lean --root ~/scratch/wt-adr65c6c3`, re-run on this file: "failure-site check
passed (27 rows, …)", exit 0.

#### 28.25 item 8: mutation table (C6c-4b)

`python3 scripts/mutate_common.py ~/scratch/adr65/c6c/d4b/ck78/mutants.json --root ~/scratch/wt-adr65c6c3
--timeout 600 --strict-listings` (final run `ck78/run3.out`): **exit 0.**
- **10 `#guard`-mode mutants:** 9 caught, and 1 listed as `required` (M5).
- **26 proofs-on mutants:** 26 caught. A catch audit (`ck78/audit.py`) shows every error in the intended test, except
  P26, which fails at the draft's `checkFibreK_eq`.
- **No mutant is listed as equivalent.**
- **Helpers turned into `sorry`:** `elemSeries_snd`, `checkFibreK_eq`, `exists_primeTestC`, `primeSearchC_spec`.
- **The first run, with the existing probes only, exited 1.**
  - `sepRowK`'s M1–M5 and M7 survived.
  - 23 of 25 proofs-on mutants survived. Two others (P11, P13) were caught for the wrong reason (a parameter vanished),
    and were rewritten.
- **New probes, `ck78/ProbesExtra.lean`** (they become permanent tests at the build):
  - `sepForged`: two `#guard`s that falsify one `sepRowK` conjunct at a time on the two-place fibre over `x = 0`, with
    the honest row as positive control. They catch M1–M4 and M7.
  - 18 small theorems for the `Prop` definitions. Some are instances (`bezAt_int` at `p = 3`: the inverse `1/3` is not
    integral); some are consumer facts, which are weaker evidence than a `#guard` (rule 8).
- **M5 (`sepRowK` takes `Tj` from `wi`) is not caught by any `#guard`.** It is not equivalent, but `Tj` matters only
  when `o_j ≥ T_i ≥ o_i + 3`, which needs mixed ramification with a basis denominator in one fibre, and no probe place
  has one. Its proofs-on twin P26 breaks `checkFibreK_eq`'s `rfl`.
  **To do at the build:** add a probe place with a basis denominator in a mixed-ramification fibre, so that M5 is
  caught by a `#guard`.
- **A deviation:** the gate lock was held, so the agent ran the harness under `heavy_run.sh --light` (one compile at a
  time, at most 5.7 GB, under `capped.sh 16384`), not plain `heavy_run.sh`. The harness is a Lean-control batch, and
  those belong to `heavy_run.sh` proper. Recorded as a slip; the results stand.

**C6c-4b built, except one statement (2026-12-18; `adr65-c6c4b`, `e62bbeba`).**
- **Size:** 3,050 library lines in `Risch/GC/C6c4/`, plus the test: 3,625 against the 5,525 stop.
- **Proved, text-identical to the draft** (59 declarations checked with a negative control; axioms clean; all-modules
  import passes):
  - L0;
  - the series layer L1, except L1-18;
  - the value lemma L2;
  - the fibre algebra L3 (11 lemmas, including `fibreSum`);
  - L4 `redGate_of_at`, `cofinite_intP`, `gateAt_cofinite`;
  - **S5 `redGate_cofinite`, S6 `primeTestC_cofinite`**, with S7, `exists_primeTestC` and `primeSearchC` moved in.
- **The test** `Test/Adr65C6c4b.lean` holds the draft's 17 guards, `ProbesExtra.lean`, and **the M5 probe**: on
  `y³ − x⁴y² − x¹³` over `x = 0`, one place is unramified and shortened to `N = 15`, the other is ramified (`e = 2`), so
  `oⱼ ≥ Tᵢ ≥ oᵢ + 3`. `sepRowK wi wj x` is false, and the mutated definition makes it true. A negative control with 2
  flips gives 2 errors.

**L1-18 `checkPlaceK_red` is false as elaborated.**
- Its statement mentions neither `σ` nor `hR`, so Lean leaves out the section variable `hR : R.Realizes σ`, and `R`
  can be any `DegOnePrime K`.
- **The counterexample:** `R₀ = ⟨3, fun _ => true, fun _ => 0⟩` with `μk = πj = X`, at any checked place.
  - `redP0 R₀ = 0`, so `hdvd` is `X ∣ 0`. `PlaceBez` needs only `intP`, which always holds here, and a Bézout inverse
    over `K`.
  - The conclusion fails: `c̄ = c̄inv = 0`, so `nred X 0 ≠ 1`.
  - `~/scratch/adr65/c6c/b4b/A/CexCheckPlace.lean` checks `redP0 R₀ = 0`, `hdvd` and the failing conjunct; the rest is
    argued.
- **The proposed fix:** `include hR in` before the theorem. The source text stays the same, but the elaborated
  statement gains `hR`.
- **Already proved:** this version, as the helper `PlaceA.checkPlaceK_red_of`, which `redGate_of_at` uses. No other
  C6c-4b statement has the problem; each mentions `hR` or takes it explicitly.
- **A suggestion:** the same thing can happen to any signed statement whose hypothesis is a section variable the
  statement never mentions. A scan of the C6c-3 and C6c-4 pins for that pattern costs little. Their `#same_binders`
  checks compare pin with library, both elaborated the same way, so they cannot catch it.

**The scan for omitted section hypotheses** (`~/scratch/adr65/c6c/scan_omit.py`, a heuristic: for each signed theorem,
the `h…` binders of the enclosing sections' `variable` lines that its statement never mentions). Run on the signed
drafts of C6c-1+2 (v5), C6c-6 (v3), C6c-3, C6c-4 and C6c-4b:
- **It flags `checkPlaceK_red` (C6c-4b),** the known case, which serves as its positive control.
- **It flags two false positives in C6c-4** (`exists_baseOKNF`, `xASearch_spec`). The `h` is a binder of the `def`
  `embOf`, which the heuristic read as part of the section's `variable` block. Neither statement has a hypothesis
  section variable.
- **Nothing else is flagged.** No other signed C6c statement drops a section hypothesis.

**Decided (the lead, 2026-12-19): the L1-18 fix, made systematic.**

> Approved: L1-18 fix, `include hR in` so checkPlaceK_red's elaborated statement takes hR; move checkPlaceK_red_of's
> proof in under the signed name, and keep the fake-prime counterexample as a permanent test that the unamended
> statement is false. Record it in §28.25.
> Make it systematic: (1) from now on, signed statements in drafts must not rely on section hypotheses they don't
> mention (state hypotheses explicitly in the theorem, or use `include … in`); add that to the checklist; (2) extend
> your scan beyond the C6c drafts to all ADR 0065 signed statements, and report; (3) I'll ask the optimization session
> whether a CI check (e.g. Lean's unused-section-variables linter, or a binder check including section variables) can
> catch it everywhere.

**(2) The scan over all of ADR 0065: one case, `checkPlaceK_red`.**
- **The scanner** is `~/scratch/adr65/scan_omit.py`. For each `theorem`/`lemma`, it lists the explicit or implicit
  `h…` binders of the enclosing sections' `variable` lines that the statement does not mention, unless an
  `include … in` or a section-level `include` covers them.
  - **Instance binders are skipped.** Lean includes those automatically: `#check @Risch.GC.C3.checkDeriv_derivC`
    shows its section `[hC : Fact (Irreducible C.toPolyK)]`.
  - **Two earlier versions gave false positives,** which are now fixed: a `def`'s binders read as a `variable` block,
    and section-level `include` (C5b's `ck_step234`, `ck_step56`).
- **Its controls:**
  - flagged: a tiny file where a theorem omits an unmentioned `(hR : True)`, and `checkPlaceK_red`;
  - not flagged: a theorem after `include hR in`, or after a section-level `include hR`.
- **Inputs:**
  - all 26 signed ADR 0065 drafts in `~/scratch/adr65/`: C3, C4, C4b, C5, C5b, C5c-4, C5c-5, C6-7a, C6-7b, CG,
    C6a-1/2 (v1, v2), C6a-3 (v1, v2), C6a-4, C6c-1+2 (v1–v5), C6c-6 (v1–v3), C6c-3, C6c-4 and C6c-4b;
  - the pin file `Test/Adr65Statements.lean`, both on `origin/main` and on `adr65-c6c3`. It covers every pinned
    statement, including stages whose drafts are not kept as files (C1, C2, C5a, C5c-1..3, C6-7c, C6-7de).
- **Result:** only `checkPlaceK_red` (C6c-4b, not yet on main). Nothing on main is affected.

**(1) The checklist rule** is added to CLAUDE.md's pre-sign-off checklist (item 9), merged as documentation.

**The L1-18 fix is built** (`adr65-c6c4b`: `006a10e9`, `b104ea56`).
- **The signed `checkPlaceK_red`** is in `Place.lean` with the draft's text, preceded by `include hR in`, and proved.
  The helper `checkPlaceK_red_of` is gone, and `redGate_of_at` calls the signed name.
- **The permanent test `checkPlaceK_red_unamended_false`** (`Test/Adr65C6c4b.lean`) proves the negation of the
  statement as elaborated without `hR`. It uses the fake prime `R0 = ⟨3, fun _ => true, fun _ => 0⟩`, `μk = πj = X`,
  and the place over `x = 0` on `y = 0`.
  - Every hypothesis is proved, with nothing argued: `checkPlaceK` by `decide +kernel`; `hdvd` from `redP0 R0 = 0`;
    `hroot`; and `PlaceBez`.
  - The conclusion fails because `c̄·c̄inv = 0`.
  - Its axioms are clean.
- **Checks:**
  - 59 declarations are text-identical. The text check starts at `theorem`, so it does not see `include hR in`; the new
    test catches its removal.
  - The axioms of all 45 names are clean.
  - The 22 `C6c3`/`C6c4` modules import together.
  - The test file passes.

### 28.26 C6c-3 and C6c-4: the combined trust-base package; checklist items 7 and 8 (2026-12-18, for the lead's sign-off)

The branch is `adr65-c6c3` (`2c46f43e`): C6c-3 S1–S9, the `CharZero` relaxation, and C6c-4 with its package.
`lake build Risch` passes, as does the all-modules import of `Risch.GC.C6c3.*` and `Risch.GC.C6c4.*`.

**C6c-3** (commits `56993ac9`, `2c46f43e`):
- **Pins:** 9 statement pins (S1–S9), and 3 body pins (`ordTestC`, `ordC`, `RelMap0`). C6c-3's other 12 definitions
  were pinned with C6c-4.
- **12 perturbations, 12 of 12 caught for the right reason.** One is a body pin caught by a deterministic heartbeat
  timeout: `ordTestC` without the precision lift (allowed by §28.21 (i)).
- **The full script:** 2 positive, 216 negative controls.
- **Lemma map:** RISCH-0065-74.
- **The `CharZero` relaxation's 5 pin lines** are part of this package (record:
  `~/scratch/adr65/c6c/c3relax/RECORD.md`).

**C6c-4** (commits `69ea7202`, `bc53737f`):
- **Pins:** 7 statement pins (S1–S4, S8–S10), and 32 body pins: C6c-4's 20 definitions, plus 12 C6c-3 definitions
  reached through `redGateC`.
- **14 perturbations, 14 of 14 caught for the right reason,** with no timeouts.
- **Lemma map:** RISCH-0065-73.

**Checklist items 7 and 8 were not run from §26 on.** They were run, with their outputs, for C3–C5b (§14.5–§18.6) and
for C6–C6-7de (§19.26, §22.4, §24.4, §25.8). They were not run for C6a-1/2, C6a-3/4, C6c-1+2, C6c-6, C6c-3, C6c-4 or
C6c-4b: §26.5, §27.5 and §28.5 cover only items 1, 2 and 5. That is an omission, not a decision. The four stages
already on main were signed off without them.
- **Item 7, the failure-site table** (`scripts/check_failure_sites.py`): every row of a failure-site table names, in
  its "excluded by" cell, at least one lemma declared in the draft, and every Lean name it cites exists. It guards
  against rows signed off on prose (P10c review H-1).
- **Item 8, the mutation table** (`scripts/mutate_common.py`, from a spec `mutants.json` beside the draft): mutants of
  the draft's definitions, each on a fresh copy with proved helpers turned into `sorry`. A mutant counts as caught only
  if a `#guard` fails. Survivors need a reason, or a test that catches them. It guards against definitions that the
  tests do not pin down (ADR 0020's re-review M-1).

**Signed off (the lead, 2026-12-18).**

> Signed off: C6c-3's package (9 statement pins, 3 body pins, the CharZero relaxation's 5 pin lines under rule 14, 12
> perturbations incl. the deterministic heartbeat catch) and C6c-4's (7 statement pins, 32 body pins, 14
> perturbations). Approved (i): run checklist items 7 and 8 on C6c-3 and C6c-4 first, add catching tests for any
> survivors, record in §28.26, then gate adr65-c6c3 once. Use CI_LOCAL_COLD=1 for that gate (a known warm-build bug
> with Risch.lean changes is being fixed by the optimization session).
> C6c-4b: draft v1 signed off with the separate port of CheckBC.lean, pending items 7 and 8 on its draft (ii).
> Approved (iii) the retroactive audit of C6a-1/2, C6a-3/4, C6c-1+2 and C6c-6, and (iv) restoring items 7 and 8 to
> every checklist. Thanks for catching the omission yourself.

#### 28.26 item 7: C6c-3

Claim: behind `redGateC`, `ordC` returns the least `N ≥ 1` with `N·D̄` principal on the reduced curve `C₀`
(`D̄ = wdiv s̄ m̄`, `(s̄, m̄) = redSuppC` of the run's `s`, `m`), and that principality transfers to `𝔽̄_p`.

| failure site | excluded by |
|---|---|
| the gate passes at a bad prime (`p ∣ n`, bad reduction): `C₀` reducible or inseparable | `redInst`, `gate_parts` |
| a support witness not `R`-integral (`redP0` reduces it to `0`, so `s̄` is not the reduction of `s`) | `gate_parts`, `hred_of_ordTestC_of` |
| `redAll` refuses behind the gate (the test's `none` branch decides) | `redAll_isSome_of_gate`, `redAll_eq_some` |
| the reduced support `s̄` is wrong (a place dropped or duplicated, a reducible `μ`, a forged Rabin witness) | `gate_parts`, `ordTestC_sound`, `irrZp` |
| `m̄` (or `s̄`) chosen rather than reduced from the run's `m` (rule 9c) | `ordTestC_sound`, `ordTestC_complete` |
| `N·D̄` principal but the test fails (precision too low, `mc0.one` too long) | `ordTestC_complete`, `gate_parts` |
| the test passes although `N·D̄` is not principal (forged or mis-scaled certificate) | `ordTestC_sound`, `wdivFun_smul` |
| no `N` passes (`deg D̄ ≠ 0`, or `Pic⁰(C₀)` not torsion): the search diverges | `exists_ordTestC`, `torsion_of_finite`, `finite_effective` |
| `ordC` returns `0`, a non-passing `N`, or a passing but non-least `N` | `ordC_spec` |
| principal over `𝔽_p` but not over `𝔽̄_p` (the base change to `redCurveK`) | `principal_baseChange`, `exists_ffRed`, `hred_of_ordTestC_of` |

#### 28.26 item 7: C6c-4

Claim: `primeTestC` passing at the service's `b`-th prime gives the hypotheses of `torsion_iff_red_C_ext` that concern
the prime and the witnesses, and C6c-3's gate at `R′ ∘ ι`, realized.

| failure site | excluded by |
|---|---|
| the prime is `2` | `primeTestAt_sound` |
| bad reduction of the mapped certificate at `R′` | `primeTestAt_sound`, `primeTestC_goodAt` |
| C6c-3's gate run at an unrealized restriction of `R′` (a forged `DegOnePrime`) | `comapF_realizes`, `primeTestAt_sound` |
| the restricted service is not a prime service of `K` (S12's search over `K′`-primes) | `comapF_realizes`, `comapSys` |
| base point `x_A` or `a` not `R′`-integral | `primeTestAt_sound` |
| `D(x_A) = 0` (ramified fibre) or `a` not a character, `y_A` off the curve | `primeTestAt_sound`, `checkPtAK_aOfY`, `checkYA_aOfY`, `baseCheck_of_root` |
| the reduced trace matrix is not `T̄(x̄_A)` (`det ≠ D(x_A) mod p`) | `det_trRed`, `trMat_tabFib` |
| the tube `ε̄` forged, or not produced at a good prime | `check_of_tube`, `epsC_tube`, `primeTestAt_sound` |
| the separator `(θ, η)` forged, or not produced | `sepC_of_tube`, `primeTestAt_sound` |
| the left inverse `Lg` forged, or not produced | `leftInvC_spec`, `primeTestAt_sound` |
| `Lg` checked against `taylorCKc`, not the spec's `taylorCK` | `primeTestAt_sound` |
| `A` a Weierstrass-type point (`det taylorCKc = 0`) | `nonWeierCK'`, `exists_baseOKNF` |
| no base point over `K′` (the `x_A` search diverges) or a non-least `x_A` | `exists_baseOKNF`, `xASearch_spec` |

Both tables were checked with `check_failure_sites.py` against concatenations of the stages' library modules
(`~/scratch/adr65/c6c/ck78/c6c3-lib.lean`, `c6c4-lib.lean`). C6c-3: "failure-site check passed (10 rows)", exit 0.
C6c-4: "(13 rows)", exit 0. The negative control (one row citing an undeclared name, one citing a `def`) exits 1,
naming each row.

#### 28.26 item 8: mutation tables (C6c-3, C6c-4)

`scripts/heavy_run.sh scripts/capped.sh 16384 -- python3 scripts/mutate_common.py ~/scratch/adr65/c6c/ck78/c6cN.json
--root ~/scratch/wt-adr65c6c3 --timeout 600 --strict-listings` (outputs `ck78/c6c3-final.out`, `c6c4-final.out`).
- **C6c-3: exit 0.** 25 caught, 2 equivalent, 2 required, and no unexplained survivors.
  - **Equivalent:** M20, and M22 (`goodRedCK` checks the same five reductions as `redAll`, so the `none` branch is
    reached only when the conjunction is already false).
  - **Required** by `exists_ordTestC` and `hred_of_ordTestC_of`: M15, and M16 (`gate_parts` takes the reduced
    `checkAccept` from `goodRedCK`; at 7 bad curve/prime pairs, `redAll` refuses anyway; removing the conjunct breaks
    `gate_parts`).
- **C6c-4: exit 0.** 28 caught, 4 equivalent, and no unexplained survivors.
  - **Equivalent:** N22, N23; N5 (on accepted certificates the trace matrix is symmetric: `checkMax`'s (c1) and
    `det ≠ 0` force `c_ijk = c_jik`); N20 (`checkSepK` follows from integral `a` and `checkTubeK`, which is
    `sepC_of_tube`'s argument).
- **Caught only by a timeout:** M23, M24, M26, N29–N31. The harness recommends value-level guards for these; none was
  added. Listed as a follow-up.
- **Catching tests** (on `adr65-c6c3`: `39a88553` from the stopped run, reviewed and sound; `43685d1e`). Each forgery
  fails exactly one conjunct, beside an honest control:
  - C6c-3: M1, M13, M17, M19, M27;
  - C6c-4: N15, N17, N18, N19, N21, N25, N28.

**An observation, not from a mutant: a possible totality gap.** On genus-0 curves `y⁴ = x + 2` (with `dx/x` and
`y·dx/x`) and `y⁴ = x` (with `dx/(x−1)`), the honest reduced support fails `checkSuppK` at every prime tried (3 to
101 for the first, 5 for the second), although `goodRedCK` passes. The genus-3 curve `y⁴ = x³ + 2` passes
(`ck78/p/Probe.lean`). A refusing gate is never unsound. But C6c-4b's proved S5 says the gate passes at all but
finitely many primes **under its hypotheses** (`SuppFacts`, `checkMults`, `degWK = 0`, `hone`), so either these
inputs violate a hypothesis or the bound is large. Under investigation before C6c-4b is packaged. The run reaches the
gate only on genus ≥ 1, so this does not affect the C6c-3 + C6c-4 gate.

### 28.27 The two bases at infinity: §28.23 Q2 is real (2026-12-19, for the lead's decision)

**The investigation** (`~/scratch/adr65/c6c/g0gate/`: `G0.lean`, `G0b.lean`, outputs `out1.txt`, `out2.txt`).
**Conclusion (a): S5's hypotheses fail for these supports.** Neither S5 nor the gate is wrong on its own terms;
their interface uses one basis pair for two jobs.
- **The run's support** (`C4.resDivC` → `resSuppC`) builds its fibre at infinity on `R2.finite C.atInf`'s pair; call
  it `(Bs, mcs)`.
- **The gate `redGateC` and S5** use the accepted pair `(Bi, mci)` from `absIrrDecide`, which Trager's
  `decideFrom` has normalized, both for `checkAccept`/`goodRedCK` and for the support's fibre at infinity.
- **When `Bi ≠ Bs`,** the uniformizer's coordinates (relative to `Bs`) are read against `Bi`. `checkPlaceK`'s
  `sord nu == o + 1` then fails, over ℚ and at every prime alike. Everything else passes: the finite fibres, the
  separators, the fibre sums, `goodRedCK`, `intSuppC`, `checkMults`, `degWK`.

| input | genus | `checkAccept`, `checkSuppK … Bi mci s`, `checkMults`, `degWK = 0`, `hone` | `Bi = Bs`? | with `Bs` |
|---|---|---|---|---|
| `y⁴ = x + 2`, `dx/x` | 0 | T, **F**, T, T, T | no | the gate passes at 17, 101, 1009 |
| `y⁴ = x + 2`, `y·dx/x` | 0 | T, **F**, T, T, T | no | passes |
| `y⁴ = x`, `dx/(x − 1)` | 0 | T, **F**, T, T, T | no | passes at 13 |
| `y⁴ = x³ + 2`, `dx/x` | 3 | all T | yes | – |
| `y⁴ = x³ + x`, `dx/x` | 3 | all T | yes | the gate passes at 5, 13, 101 |
| **`y⁴ = x² + 1`, `dx/x` and `dx/(x² + 1)`** | **1** | `checkSuppK … Bi` **F** | no | **the gate fails at 13, 101; with `Bs` it passes** |

`y⁴ = x⁶ + 1` (genus 7) also has `Bi ≠ Bs`; `y³ = x² + 1` and `y² = x⁵ + x` do not.

**The consequence.**
- **Soundness is unaffected.** A refusing gate is never unsound, and the C6c-3/C6c-4 theorems are soundness
  statements. `integrateMC0` (genus 0) never calls the gate.
- **The genus ≥ 1 run is affected.** Calling `redGateC … Bi mci … s m` on `resDivC`'s support would refuse at every
  prime on curves like `y⁴ = x² + 1`, so `completeOn_MC`'s totality would fail there.
- **This is §28.23's Q2** ("S10 uses the accepted `Bi`, but C4's `resSuppC` builds its support on `R2.finite`'s basis
  at infinity"), which the lead deferred to C6c-5's design, preferring one basis throughout. It reaches C6c-3's gate
  and C6c-4b's S5 already.
- **The rest of C6c already keeps the pairs apart:** `SoundRun`/`SemSound3` give `SuppFacts C4.S C B mc Bi' mci' s`
  with the finite pair, and `PrinOrd`/`PrinLin`/`PrinRead` take `Bi mci` for `hA` and `Bs mcs` for `hs`.

**Options:**
- **(A) Recommended: two pairs in the gate,** as the rest of C6c does it.
  - `redGateC` takes `(Bs, mcs)` beside `(Bi, mci)`. `checkAccept` and `goodRedCK` stay on `Bi mci`; `redAll` reduces
    `Bs mcs` as well, and `checkSuppK irrZp` at infinity uses the reduced `Bs mcs`.
  - S5 takes `hs : SuppFacts … Bs mcs s` and a good-reduction conjunct for `Bs mcs` (cofinite, as for `goodRedCK`).
  - **Signed text that changes:** C6c-3's D3 (`redAll`, `redGateC`, and `redSuppC` if it reads the pair), the
    statements naming them (C6c-3 S4–S7 and S10/S11's drafts, C6c-4 S1, C6c-4b S5/S6 and `GateAt`), and their pins.
  - C4 is untouched.
- **(B) One basis: build the run's fibre at infinity on the accepted `Bi`.** This changes C4's `resSuppC` (C4's
  signed trust base) and everything downstream that reads C4's support at infinity: C4, C6a-4, C6c-1+2, C6c-6. It is
  larger, and it touches four merged stages.

**The gate running now** (C6c-3 + C6c-4, `adr65-c6c3`) carries the one-pair `redGateC`. It is sound as it stands.
Under (A), `redGateC` and the pins that name it change afterwards through the usual rule-14 record.

**Decided (the lead, 2026-12-19): (A).**

> Approved (A): redGateC and S5 take the run's basis pair for the support's fibre at infinity beside the accepted
> pair; checkAccept and goodRedCK stay on the accepted pair. Amend C6c-3 S4–S7, C6c-4 S1, C6c-4b S5/S6 and their pins
> under a rule-14 record; C4 untouched. Let the running gate finish.
> Also: (1) add y⁴ = x² + 1 (genus 1) and a genus-0 refusal case as regression tests that the gate passes, plus a
> control that the one-pair version refuses them; (2) count how many corpus curves have mismatched bases, so we know
> the reach; (3) send the amended statements as a frozen draft, with items 7/8, before building past them.

#### 28.27 (A): the amended statements, frozen draft v1 (2026-12-19, for the lead's sign-off)

Frozen in `~/scratch/adr65/c6c/d2p/frozen-v1/` (`SHA256SUMS`; `Draft.lean` 878 lines, sha256 `64cda8a5…`), namespace
`Risch.GC.C6c.D2P` (each text replaces its old one in place at the build). It elaborates against `adr65-c6c4b`
(exit 0). The one `sorry` is S10 `redSuppC_pullback` (C6c-3b; unproved in the signed draft too). `#print axioms`:
only `propext, Classical.choice, Quot.sound`, except S11 (through S10).

- **Changed texts (old and new verbatim in `DIFF.md`):** `redAll` (also reduces `Bs mcs`); `redGateC` (reduced
  support through `mcs0`, `checkSuppK irrZp … Bs0 mcs0`; `goodRedCK` on `Bi mci`); `ordTestC` (s̄ through `mcs0`;
  `prinOfC`, `precNC` on `Bi0`); new `goodInfCK`; C6c-3 S4–S7, D4 `ordC`, `hred_of_ordTestC_of` and the C6c-3b
  drafts S10/S11/S11c (`hs` on `Bs mcs`; `redDivK` on `Bi`); C6c-4 S1, `primeTestAt`, `primeTestC`; C6c-4b `GateAt`
  (field `goodS`, `inf` on `Bs`), `redGate_of_at`, `gateAt_cofinite`, S5, S6, S7, D6 (`hs` on `Bs mcs` and a new
  hypothesis `hBs : checkMaxAt C.atInf Bs mcs = true`, the good-reduction conjunct, supplied by the run through
  `resDivC_spec_hermC`; `SuppFacts` does not carry it). New lemma `goodInfAt_cofinite` (about 90 lines, proved).
- **Pins:** 5 statement pins (`primeTestAt_sound`, `exists_ordTestC`, `ordC_spec`, `ordTestC_complete`,
  `ordTestC_sound`), 6 body pins (`redAll`, `redGateC`, `primeTestAt`, `primeTestC`, `ordTestC`, `ordC`), 2 new
  (`goodInfCK`, `goodInfAt_cofinite`); 9 perturbations re-targeted. No test expectation changes (the gate's existing
  tests use curves with equal bases).
- **Regression tests and control (request 1):** `Probes.lean`, 36 `#guard`s pass: the two-pair gate passes
  `y⁴ = x² + 1` (genus 1; `dx/x`, `dx/(x²+1)`) and `y⁴ = x + 2` (genus 0) at 13 and 101, `y⁴ = 2x² + 1` at 7 and 17;
  on `y² = x³ + 1` (equal bases) both gates pass and the orders agree; forged pairs (accepted pair twice, mixed pairs,
  `1/p` in `mcs`, `mcs.p` perturbed, doubled denominators, empty basis) are refused. `ProbesNeg.lean`: the one-pair
  gate refuses the regression cases (2 flips, 2 errors).
- **Reach (request 2, `REACH.md`):** 12 of 283 accepted `yⁿ = T` curves have `Bi ≠ Bs`: Hyp 0/158, Sq 0/104, Sup
  11/27 (117 of 213 entries), G0-Q 1/9 (2 entries); genus 0 to 4. On all 12 the one-pair gate refuses `dx/x` at 13 and
  101 and the two-pair gate passes; on 48 equal-basis curves the gates agree. No class C corpus exists yet.
- **Item 7:** `check_failure_sites.py`, 15 rows, exit 0; control (2 rows broken) exit 1.
- **Item 8:** `mutate_common.py --strict-listings`, exit 0: 20 mutants, 18 caught; M11 (`ordTestC`'s s̄ through
  `mci0`) argued equivalent (separators are never read by `prinOfC`, `precNC`, `liftSuppC`); M12 (`prinOfC` reading
  `Bs0`) listed required by `ordTestC_complete`/`ordTestC_sound` (proofs on: both break); its text is unchanged by the
  amendment; no value-level probe reaches it (candidate inputs took over 15 min per test).
- **Item 17:** `scan_omit.py`: no omissions.
- **Rule 9c:** `(Bs, mcs)` is a witness computed by the run (`R2.finite C.atInf`). Soundness (S1, S4–S7) holds for
  any pair, so a forged pair can only refuse; totality needs the run's pair (`hs`, `hBs`). Which pair the run passes is
  fixed by C6c-5's run body: recommended, pin that call when C6c-5 is drafted.

#### 28.27 (A): the lead's three questions before sign-off (2026-12-19)

1. **`hBs` is discharged by the run.** `~/scratch/adr65/c6c/d2p/qa/HBs.lean` proves (exit 0; axioms `propext,
   Classical.choice, Quot.sound`) `checkMaxAt_of_checkSuppK` (`checkSuppK`'s second conjunct) and
   `hBs_of_run`: under `resDivC_spec_hermC`'s hypotheses (the run's residue-divisor step), `∃ Bs mcs,
   R2.finite C.atInf = some (Bs, mcs) ∧ checkMaxAt C.atInf Bs mcs = true`. Proposed: add it to the build as a library lemma
   beside the amendment. Concretely (`qa/QA.lean`, Draft + Probes + 5 guards, 0 errors): `checkMaxAt` holds on the
   run's pair of `y⁴ = x² + 1` (both integrands), `y⁴ = x + 2`, `y⁴ = 2x² + 1`; a forged `mcs` fails it. The
   `#eval` (samePair, hBs, two-pair at 13, 101, one-pair at 13, 101) gives `(false, true, true, true, false, false)` on
   `y⁴ = x² + 1` `dx/x` and `dx/(x²+1)` and on `y⁴ = x + 2` (genus 0). `ProbesNeg.lean` re-run: 2 errors (both
   flips). Corpus recount from `reach/curves_results.json`: 283 of 283 accepted, 12 with `Bi ≠ Bs` (Sup 11, G0-Q 1).
2. **M12** (in `ordTestC`, `prinOfC C0 B0 mc0 Bi0` → `Bs0`) is not shown equivalent: `δ` and `precNC` are
   computed on `Bi0`, so `prinOfC` reading `Bs0` mixes coordinates; whether the answer can differ is open. No probe
   distinguishes it (inputs needing a non-principal reduced divisor on a `Bi ≠ Bs` curve ran over 15 min). Caught at
   the statement level by `ordTestC`'s body pin (`Test/Adr65Statements.lean` l. 2820, `rfl`), and at the proof level
   (S4, S7 break). Its text is the signed one, unchanged by the amendment.
3. **Scope.** Beyond C6c-3 S4–S7, C6c-4 S1, C6c-4b S5–S7 and their pins, the amendment also changes: definitions
   D3 `redAll`, D3a `ordTestC`, D3b `redGateC`, D4 `ordC` (C6c-3), D5c `primeTestAt`, D5d `primeTestC` (C6c-4), all
   body-pinned; C6c-4b draft texts `GateAt`, L4-1 `redGate_of_at`, L4-3 `gateAt_cofinite`, `exists_primeTestC`, D6
   `primeSearchC` (not yet pinned); the C6c-3b drafts S10, S11, S11c; unpinned helpers `hred_of_ordTestC_of`,
   `primeTestC_goodAt`, `redAll_eq_some`, `gate_parts`, `redAll_isSome_of_gate`. New: `goodInfCK`,
   `goodInfAt_cofinite`, `goodInf_eq`. The 30 declarations of `Draft.lean` are exactly these. Unchanged: C4,
   `checkAccept`, `goodRedCK`, `prinOfC`, `precNC`, `redDivK`, `redSuppC`, C6c-3 S1–S3, S8, S9, `RelMap0`.

**Signed off (the lead, 2026-12-19):**

> Signed off: the two-pair amendment with the full scope in §28.27 (f4ed377c, ec53704f): the C6c-3/C6c-4 definitions
> (redAll, ordTestC, redGateC, ordC, primeTestAt, primeTestC), C6c-3 S4–S7, C6c-4 S1, the C6c-4b draft texts and S5–S7
> with hBs, the C6c-3b drafts S10/S11/S11c, the new goodInfCK/goodInfAt_cofinite/goodInf_eq, and hBs_of_run added to
> the library. Amend the library and pins under a rule-14 record, keep the three regression cases with the one-pair
> control as permanent tests, and gate it.
> Also add a known-debt entry for M12 (ordTestC's prinOfC basis argument: not shown equivalent, unreachable by current
> tests; caught only by the body pin), to revisit if a faster distinguishing input turns up.

**Plan.** Branch `adr65-2pair` (from main 6d311e7b): the C6c-3/C6c-4 texts on main, `hBs_of_run`, their pins and
perturbations, the permanent regression tests with the one-pair control (the old `redGateC` text kept in the test
file), gated. Then `adr65-c6c4b` merges it and takes C6c-4b's amended texts (`GateAt`, L4-1, L4-3,
`goodInfAt_cofinite`, `goodInf_eq`, S5–S7, D6), pinned in C6c-4b's package. The C6c-3b drafts S10/S11/S11c are the
texts in `d2p/frozen-v1/Draft.lean`. Known debt `2026-12-19-ordtestc-prinofc-basis` (M12), commit 5e79445c on
`adr65-2pair`.

#### 28.27 note: the gate of C6c-3 + C6c-4 (2026-12-19)

Gate 717b43d7 (warm, `Busy: yes`) FAILED at one step: `Test/Adr70Tty.lean`, "72 columns: the image shrinks to 8 rows".
Not this branch: on a clean detached main (8dcc49af) the test failed 3 of 3. Cause (main's own fix ee617092, gate
3cf023c8): `3.0.0-preview.1` made the banner's longest line 58 columns (was 52), so at 72 columns the banner
correctly stacks; preview-version's gate skipped the Lean lanes. Re-gated unchanged on the lead's instruction; both
records kept.

### 28.28 Checklist items 7 and 8, retroactive: C6c-6, C6c-1+2, C6a-3/4, C6a-1/2 (2026-12-19)

Approved by the lead (§28.26 (iii)). Worktree `wt-adr65audit` from main `eeaa0f3ca`; branch `adr65-audit78`, commits
`b757b1fb` (C6a-1/2), `ddd34e8b` (C6a-3/4), `9a613b7c` (C6c-1+2): test files only (5 files, 138 lines), the library
unchanged. Outputs in `~/scratch/adr65/audit78/{c6c6,c6c12,c6a34,c6a12}/` (`table7.md`, `check7.out`, `mutants.json`,
`mutants_prop.json`, `final.out`, `final_prop.out`, `neg/`, `probe/`). Executable and proofs-on mutants have separate
specs (one proofs-on draft of the whole chain would not be practical); executable drafts reach the tests' imports
(41 modules for C6c-6, 42 for C6c-1+2). Runs: plain `heavy_run.sh`, `--timeout 600 --strict-listings`, retried on 75.

| stage | item 7 rows (exit) | executable mutants | proofs-on mutants |
|---|---|---|---|
| C6c-6 | 21 (0) | 8: 6 caught, 2 equivalent (exit 0) | 15, all caught (exit 0) |
| C6c-1+2 | 22 (0) | 34: 28 caught, 4 equivalent, 2 required (exit 0) | 10, all caught (exit 0) |
| C6a-3/4 | 17 (0) | 19: 18 caught, 1 equivalent (exit 0) | 5, all caught (exit 0) |
| C6a-1/2 | 14 (0) | 25: 22 caught, 3 equivalent (exit 0) | none (no Prop definitions) |

- **Equivalent:** C6c-6 M5 (the lifted record's `z0` is never read), M7 (a stale `M` only lowers `T`, which stays
  above `K`; `lget_sinvAux_lt`); C6c-1+2 M13 (kernel vectors nonzero by construction), M16 (`o < T` follows when
  `e ≥ 1`), M21, M28 (`prinOfC` answers `none` when `degWK ≠ 0`: `prinOfC_sound`, `deg_eq_zero_of_principal`);
  C6a-3/4 A8 (factors already monic); C6a-1/2 F5 (`checkIrrZ` tests monic), T2, T12 (`table_comm`).
- **Required:** C6c-1+2 M17 (`precC_liftSuppC`), M31 (`integrateMC0_holds`); proofs-on P9, P10 break those proofs.
- **New guards (each with a negative control: flipping 1 or 2 gives that many `#guard` errors):** C6c-1+2 M26, M29
  (`Test/Adr65C6c12.lean`); C6a-3/4 A4 (`y⁴ + x⁴ + x² = 0`), A9, A12, A14, A15, A17 (`y² = x² + 1`,
  `(1 + y/2)/(x² + 1)·dx`, `R.d = 0`); C6a-1/2 F4, F6 (near-honest `checkFlat` forgeries), T1, T3, T5–T9, T11
  (single-conjunct `checkYA`/`genericA` forgeries; `y² = x²(x³+1)`, `taylorCKc = [[1/6, −1/9]]`;
  `y² + xy = x⁵ + 1`, rows `[[1/2, 0], [0, 1/2]]`, values computed by hand).
- **No mutant showed a definition bug.** Combination artifact only: `Risch.GCInt.order_lmap` and
  `Risch.GC.C6c.order_lmap` share a name; the concatenated draft resolved the wrong one until SemTors* came first.
- **The harness summary line** of `final_prop.out` reads 0 caught: it counts executable mutants only; each proofs-on
  row reads "caught (proofs on)".
- `adr65-audit78` is gated on its own after the C6c-3 + C6c-4 re-gate.

### 28.29 C6c-3b: design check of S10 by route 1 through C6c-4b's series layer (2026-12-19, for the lead's decision)

Read-only check, memo `~/scratch/adr65/c6c/d3b/DESIGN.md`; probe `Probe.lean` (461 lines, sha256 `784d482e…`; its
first 251 lines are the frozen (A) draft verbatim), exit 0, no errors, 11 `sorry` warnings (the planned lemmas);
`redSuppC_pullback_of` (S10's conclusion with an extra `hE`) proved from them. Every cited name `#check`ed.

- **Finite places: route 1 works, no new hypothesis.** No exactness witness and no squarefree `μ̄` needed. A power
  trick (`t^N ∣ σ(z^N)`, a generalized `sepI_of_mem`, the layer's `SRp_elemSeries`/`sord_le_red`, then `C₀`'s own
  `den_visible` and `sep_mem`, `Q` prime) gives inclusion; the proved C5c π-identity (`redDiv_divOf_poly`,
  `fibre_complete`, `X_pow_dvd_rho_pi`) with `redPlace_nonneg` gives `r_{P₀} = 1`, the rest 0. New mathematics:
  `facZp_prod` (Berlekamp's product without squarefreeness).
- **Infinity, gap G2 (the two pairs):** counting is free (S6 `redDiv_xInf`), but inclusion fails through the layer
  when `Bi ≠ Bs`: `redIdealInfK` reads `Bi`, the witness was checked on `Bs`, and `Bi0`'s denominator need not be
  visible at the producer's `N`. Recommended fix, no statement change: Hensel with integral data (`hensel_integral`,
  via `exists_isRoot_of_isAdicComplete` and `root_unique`), 700–1,300 lines. Rejected: comparing the `Bi`/`Bs`
  lattices (harder), a gate conjunct (signed text, not cofinite).
- **G1, `C₀.infExp = C.infExp`:** needed at infinity; `redGateC` does not check it (`GateAt.lcu` does). Sketched as
  derivable from `hA` and `goodRedCK` for `n ≥ 2` (S6 suffices for `n = 1`), unverified. Evaluation check
  (`d3b/g1/G1.lean`, exit 0): on 9 curves whose leading coefficient vanishes mod `p` (`n` = 2, 3, 4; `p` = 3, 5, 7),
  `goodRedCK` refuses every one (6 with `infExp` dropping, 3 without); controls `y² = x³ + 1` at 5 and `y⁴ = x² + 1` at
  7 pass with `infExp` unchanged. No counterexample to S10 found.
- **Estimate: 2,900–5,400 lines** (finite half 1,700–3,200; infinity 1,200–2,200 incl. Hensel), against the earlier
  3,000–4,500 without the layer: not cheaper. With `Bi = Bs` it would be 2,300–4,400. Risks: the bridge between C5c's
  `Fin`/`LamF` coordinates and the witness checks' list/`zOC` coordinates; the Hensel instantiation; G1's derivation;
  `phiInf` transport; list bookkeeping.

**Decided (the lead, 2026-12-19):**

> Approved: open C6c-3b at 2,900–5,400 lines, stop at 7,000. Order: G1 first, then the finite half, then
> hensel_integral at infinity. If G1's derivation fails in Lean, stop and report before building further: the extra
> hypothesis S10 would need, whether the run discharges it (so S10/S11 stay non-vacuous and totality is unaffected),
> and the exact signed text it would change. Before writing hensel_integral, check Mathlib for an existing
> integral-data Hensel statement you can use directly. Keep the 9-curve probe and its two controls as permanent tests.

**[Correction, 2026-12-19:]** the 9-curve check's split above was misread: `infExp` drops in 6 of the 9 and stays in 3
(`d3b/g1/G1.out`); `goodRedCK` refuses all 9 either way.

#### 28.29 G1 proved; the Mathlib check for `hensel_integral` (2026-12-19)

- **G1 holds with no extra hypothesis** (stop rule not triggered; S10's signed text unchanged; the design's `hE` not
  needed). `Risch.GC.C6c3b.infExp_red_eq` (`Risch/GC/C6c3b/InfExp.lean`, commit `a422d74e` on `adr65-c6c3b`):
  `hA : checkAccept C B mc Bi mci δ`, `hg : goodRedCK R C B mc Bi mci δ`, `redCK R C = some C0` ⊢
  `C0.infExp = C.infExp`. No `2 ≤ C.n` (`checkMaxAt`'s `Curve.Valid` forces it), no `CharZero`. Variants
  `infExp_redAll_eq`, `infExp_red_eq_of_gate`, `infExp_rcC_eq` (any `RedData`). Proof: `deltaRelJ_rc` puts the `K`
  identity on the reduced data beside the `𝔽_p` one; `det ≠ 0` gives a `j` with a nonzero `y¹` coefficient;
  `checkMaxAt` on `C0.atInf` gives `Bi0`'s denominators nonzero; so `δ_j − E = δ_j − E₀`. Axioms: the three;
  `check_axioms.sh` passed; `lake build` passed (12,643 jobs). 198 lines.
- **Permanent tests** (`Test/Adr65C6c3b.lean`, commit `14345948`): the 9-curve probe and its two controls, 11
  `#guard`s; 4.6 s, 5.0 GiB peak RSS; negative control (2 flips) gives exactly 2 errors.
- **Mathlib has Hensel with integral data:** `HenselianRing R I` (monic `f`, root mod `I` with unit derivative lifts),
  `IsAdicComplete.henselianRing` (so `HenselianRing (PowerSeries O) (span {X})` by `inferInstance`), local uniqueness
  `IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`; the project's `exists_isRoot_of_isAdicComplete` drops
  monicity. Checked by `d3b/hensel/Check.lean` (exit 0). So `hensel_integral` is a citation plus its instantiation
  (the subring `O`, the reduction `O → 𝔽_p[z]/μk`, uniqueness on both sides); the 700–1,300 estimate stands until that
  is drafted (`d3b/hensel/MATHLIB_HENSEL.md`).

#### 28.29 C6c-3b build, finite and infinite halves (2026-12-19, `adr65-c6c3b`)

All without `sorry`; axioms the three (`check_axioms.sh` passed, 50,666 declarations); each commit built green.
- **Finite half** (`d7acf636`..`c21a1af3`, 1,473 lines): `facZp_prod` (Berlekamp's product without squarefreeness),
  the power trick `incl_fin` (no exactness witness), transport `redIdealK_le_of_val`, the π-identity and counting
  (`sum_redPlace_le`, `redPlace_eq_one_of`, `ord_eq_fin`), the bookkeeping (`wdivFun_inl_of_mem`, `redSuppC`'s
  structure), and `redSuppC_pullback_fin'` (S10's finite case, the gate's facts as hypotheses). Cross-fibre uniqueness
  came from the reduced `SuppFacts`, not `pi_mem_of_placeIs`. 7 `facZp` `#guard`s (non-squarefree inputs over 𝔽₅, 𝔽₃).
- **Infinite half** (`19c9b886`..`4f06a351`, 1,331 lines): G2 closed by Hensel with integral data, instantiated in
  `exists_intY` (the whole `y`-series at a checked witness lies in `O⟦t⟧`, `O = (psiS q μ).range`, and reduces), via
  the project's `exists_isRoot_of_isAdicComplete` and `root_unique`: 688 lines against 700–1,300. No cheaper route:
  nothing on the branch relates the `Bi` and `Bs` lattices. `incl_two` (inclusion with the witness on any basis),
  `redIdealInfK_le_of_val`, characteristic-free `val_poly_inr`/`eInf_eq_e` (the existing ones need `CharZero`),
  `redSuppC_pullback_inf'`; G1 used inside.
- **Assembly** `redSuppC_pullback_of'`: S10's exact conclusion, with the gate-derived facts as hypotheses (`hg`,
  `hint`, `hintI`, the `redCK`/`redBK`/`redMCK` results, `hs0`, `hm0`, A3 `hirr`/`hcop`); the certificate at infinity
  generic (`mcs0` in S10).
- **Stage so far:** about 3,200 lines in `Risch/` (2,950 since the C6c-4b base, plus tests), against 2,900–5,400, stop
  7,000. **Left:** A2 (discharge those hypotheses from the amended `redGateC`/`redAll`, after `adr65-2pair` merges),
  then S10, S11, S11c in their signed texts, and the trust-base package.

#### 28.29 C6c-3b complete; C6c-4b amended (2026-12-19)

- **C6c-4b, §28.27 (A)'s half** (`adr65-c6c4b`, `bb540894`, after merging main with the amendment, `54acabb2`):
  `GateAt` (field `goodS`, `inf` on `Bs`), `goodInf_eq`, `redGate_of_at`, `goodInfAt_cofinite`, `gateAt_cofinite`,
  S5–S7, `exists_primeTestC`, `primeSearchC`, replaced verbatim (script: 10/10 equal to the frozen draft; 10/10 negative
  controls). Test call sites take the run's pair; no expected value changed. +226/−134.
- **C6c-3b A2/A3** (`Risch/GC/C6c3b/Gate.lean`, `a3130fc3`): the gate's facts for `redSuppC_pullback_of'`
  (`int_of_intSuppC`, `redSuppC_pis`, `redSuppC_irr`, `redSuppC_cop`; `fibre_pi'` without `CharZero`).
- **S10 `redSuppC_pullback`, S11 `hred_of_ordTestC`, S11c `ordC_hred` proved in their signed (amended) texts**
  (`Risch/GC/C6c3b/S10.lean`, `6376ec0e`; script: 3/3 equal). No hypothesis beyond the signed texts.
- Checks: no `sorry`; axioms the three (`check_axioms.sh` passed on both branches); `lake build` green; preflight
  passed; `scan_omit.py` clean on the new files.
- **C6c-3b's size: about 3,450 lines** (estimate 2,900–5,400, stop 7,000). Next: the combined trust-base package for
  C6c-4b and C6c-3b, for the lead's sign-off, then one gate.

### 28.30 C6c-4b and C6c-3b: the combined trust-base package (2026-12-19, for the lead's sign-off)

Branch `adr65-c6c3b` (contains C6c-4b), commits `5ce0602f` (pins), `3e53d2e4` (perturbations), `867b2eb4` (lemma-map rows
`RISCH-0065-76` for C6c-4b's 46 names and `-77` for C6c-3b's 3, reserved under the ID lock). No library file changed.
- **49 statement pins**, the signed texts from `d4b/frozen-v1` and, as amended by (A), `d2p/frozen-v1` (each: `exact`
  to the library, `type_of%` `rfl`, `#same_binders`): C6c-4b's L0 (3), L1 (21, including `checkPlaceK_red` with
  `include hR in`), L2 (2), L3 (11), L4 (5), S5–S7 (4: `redGate_cofinite`, `primeTestC_cofinite`, `exists_primeTestC`,
  `primeSearchC_spec`); C6c-3b's S10 `redSuppC_pullback`, S11 `hred_of_ordTestC`, S11c `ordC_hred`. C6c-4b's pins sit in
  `namespace Adr65Check.C6c4b` (C5's `primeSearchC_spec` pin already uses that name).
- **13 body pins** (`rfl`): `liftPZ`, `rq`, `SRp`, `ZRp`, `BezAt`, `BezR`, `PlaceBez`, `sepRowK`, `IsFac`, `FibreAt`,
  `primeSearchC`; and the two `Prop` structures `ModRed`, `GateAt` by their constructor's type (every field's type in
  order; field names not compared): **a new pin form**, no precedent in the file.
- **Not pinned:** the draft's two `rfl` helpers; `infExp_red_eq` (untrusted helper; S10 does not name it); untrusted
  definitions no pinned statement names (`plOf`, `IA`, `SqAt`, `CopAt`, `FibAt`, `suppPolys`); definitions pinned by
  other trust bases (C6c-3, C6c-4, C6/K).
- **62 perturbations**, one per new pin, each compiled alone: all fail only at the library comparison (`Type mismatch`
  at `exact`/`type_of%`/`rfl`, or `binders differ`); none on an unknown identifier or a parse error; no timeouts (I
  re-checked `results.json`: 62 of 62). Notes: `checkPlaceK_red`'s perturbation is the unamended (false) statement;
  dropping `include hR in` removes `σ` too, so its proof reads `checkPlaceK_red R (σ := sorry) sorry …`. Three first
  attempts that failed for the wrong reason were replaced (`polyAt_value_series`, `GateAt` on `Bi` (a timeout), and
  `deg_dvd_of_over` without `hk`, which is still true).
- **Checks:** statement script `Adr65Statements negative control passed (2 positive, 281 negative controls)`;
  `check_lemma_map.py --text-only` passed (515 proved rows), and fails without the new rows (control); `lake build`
  green; preflight passed on the tip. Commits 1 and 2 alone fail the lemma-map check (their rows come in commit 3).
- **Follow-up (not done):** `Test/Adr65C6c4b.lean`'s `allRows` builds its rows at infinity on `Bi`; `Bs` would be more
  faithful to the amended gate. Changing it may change probe values, so it waits for its own rule-14 check.

**Signed off (the lead, 2026-12-19):**

> Signed off: the C6c-4b + C6c-3b trust-base package (ADR §28.30, 96186a37): 49 statement pins, 13 body pins, 62
> perturbations. The constructor-type pin for Prop structures (ModRed, GateAt) is approved as the precedent; record the
> rule in the checklist. The σ := sorry extension is fine. Gate adr65-c6c3b. Track the Bs-vs-Bi probe follow-up
> separately, with its rule-14 check.

**Recorded:** the constructor-type pin rule goes into CLAUDE.md's checklist (docs-only commit on main). The
`allRows` probe follow-up (`Test/Adr65C6c4b.lean`, rows at infinity on `Bi`, to move to `Bs`) is tracked as its own
item, with a rule-14 record if any expected value changes.

### 28.31 C6c-5: design and statement draft v1 (2026-12-19, not yet for sign-off)

Draft `~/scratch/adr65/c6c/d5/` (`DESIGN.md`, `Draft.lean` 532 lines, probes 23 `#guard`s pass, negative control 2
errors; `SHA256SUMS`). A twin run `integrateMC1` (genus ≥ 1; `integrateMC0` untouched), `ordAtC` (one prime per
coordinate, `N` the lcm), the basis pair fixed to the run's `R2.finite C.atInf` pair (by the `SuppFacts` term's type on
the `Kᵢ` branch, by a `checkSuppK` re-check on the ℚ branch; probe: `y⁴ = x² + 1` gives `integral` with it, the
accepted pair refuses), the bridge S8 `redDivK_divBCK`, S1–S3 for `integrateMC1`. Item 7: 24 rows, exit 0 (control
exit 1). Item 17: clean. Item 8: not run while the gate held the lock; re-run by the lead session.
Estimate as drafted: C6c-5 proper 640–1,350; S8 600–1,500; S1–S3 750–1,350; the signed 2,470 stop no longer fits.

**The lead's conditions before sign-off (2026-12-19):**

> Agreed on all points. Before the C6c-5 sign-off: (1) do the half-day design check of S8 (which of the two fixes for
> conjugate places reducing to the same point actually works, verified with a probe file of statements), and bring a
> realistic estimate; (2) send a revised envelope and stop rule for C6c-5 including S8 and S1–S3, since the signed
> 2,470 no longer fits; (3) hbase_runK/hbase_runQ must appear as signed statements in this stage or C6c-7, since
> totality depends on them; (4) native_decide replaced by kernel proofs at the build; (5) find a non-torsion
> residue-field input reaching rbBranchC1's notElementary exit, before sign-off if possible.

#### 28.31 C6c-5 draft v2 (2026-12-19, for the lead's sign-off)

Frozen in `~/scratch/adr65/c6c/d5/v2/` (`SHA256SUMS`). Definition bodies byte-identical to v1 (script).
- **(1) S8, the design check** (`d5/s8/S8CHECK.md`; probe exit 0, 14 planned `sorry`s; S8′ and S6 proved from them):
  neither fix works as worded. (c1): the gate separates reductions of distinct `K`-places, but a collision is two
  `K′`-places over one `K`-place. (c2): S10's route over `K′` needs a `K′` support the run does not compute. **(c1′)**
  works: S8 restricted to the gate's supports, in S10's pullback form (`redSuppC_pullback_divBCK`), proved from S10 at
  `K` (black box), an inclusion (a) for places over `K′` (ideal theory), and the π-identity and the identity at
  infinity over `K′`; disjointness is a consequence. Collision instance (`Collision.lean`): `y² = x³ + x − 25`, `dx/x`,
  the degree-2 place over `x = 0` splits over ℚ(i) into `(0, ±5i)`, both reducing to `(0, 0)` at the prime over 5 with
  `i ↦ 2`; the gate refuses there (`intSuppC`), passes at 13. Avoiding S8 (order search over `K′`) costs more. S8′
  takes the support data and the gate, which the run holds; S7 and the draft's `hgood`s drop out. Estimate
  1,200–2,600.
- **Signed statements (v2):** S1–S3 `integrateMC1_holds/_sound/_refused`, S4 `ordAtC_spec`, S5 `ordAtC_isSome`, S6
  `hred_ext'` (restated), S8′ `redSuppC_pullback_divBCK` (new, replaces S8), S9 `torsion_step`, S10a/b the basis-pair
  pins, S11 `principal_dvd`, S12 `exists_algReal_C`, **S13 `hbase_runK`, S14 `hbase_runQ`** (condition (3): totality
  depends on them); S7 retired (internal). Elaborates: exit 0, 25 planned `sorry`s (11 signed, 14 internal P-lemmas).
- **(5) Non-torsion residue-field probe:** `y/(x − 1)·dx` on `y² = x³ − 2`; residues `±i` at `(1, ±i)`; the run takes
  `rbBranchC1`'s `notPrin` exit and answers `notElementary` (coordinates of degree 0, orders 1 and 3, `N = 3`,
  `prinOfC` none on one coordinate). Independent check: `P = (1, i)` has order 6 in `E(𝔽₅)` and 19 in `E(𝔽₁₃)`, both
  good and split in ℚ(i), so `E(ℚ(i))_tors` is trivial. 25 s.
- **Probes:** 34 `#guard`s pass (v1's 23, the non-torsion probe's 6, the collision's 5); negative control 2 errors.
- **Item 7:** 28 rows, exit 0; control (2 rows broken) exit 1. **Item 8** (on v1; bodies unchanged; spec's 8 patterns
  occur once in v2): `mutate_common.py --strict-listings`, 8 caught, 0 survivors, exit 0 (base 343 s). **Item 17:**
  clean. **Item 18:** no `Prop` structure introduced.
- **(4) `native_decide`:** two uses (`piQi_deg`, `Qi_irr`, ℚ(i)'s modulus), draft only; kernel proofs at the build.
- **(2) Revised envelope:** C6c-5 proper 640–1,350; S8′ 1,200–2,600; S1–S3 750–1,350; tests 100–200; **total
  2,690–5,500** (2,570–5,240 de-duplicated); **stop 7,150**. If S1–S3 go to C6c-7: 1,940–4,150, stop 5,395.
- **Open:** Q1 S1–S3 here (recommended) or in C6c-7; Q3 one prime per coordinate (recommended); Q4 the run-time
  base-point guard (its totality is S13/S14); Q5 a new `hBs_runK` (40–80 lines, the `Kᵢ` analogue of `hBs_of_run`).

**Signed off (the lead, 2026-12-19):**

> Signed off: C6c-5 draft v2 (ADR §28.31, 5a00a791): S1–S5, S6 hred_ext', S8′ redSuppC_pullback_divBCK, S9, S10a/b,
> S11, S12, S13/S14 (hbase_runK/Q), S7 internal; envelope 2,690–5,500, stop at 7,150; S1–S3 built in this stage; one
> prime per coordinate (N = lcm); the run-time base-point guard; add hBs_runK. Kernel proofs replace both native_decide
> uses. Keep the collision case and the non-torsion probe as permanent tests. Build in the order S8′ first, since it's
> the largest risk.

#### 28.31 C6c-5 built (2026-12-19, `adr65-c6c5`)

All signed statements proved in their signed (v2) texts, no extra hypothesis, no `sorry`; axioms the three
(`check_axioms.sh` passed); no `native_decide`; each commit built green; preflight passed.
- **Part 1, S8′ and S6** (`47df80e6`..`4cb21e0e`, `Risch/GC/C6c5/Bridge*.lean`, 1,470 lines against 1,200–2,600):
  by (c1′); no disjointness used. Internal departures: the inclusion (a) stated in its zero form (what the core uses);
  `exists_over_of_eq` (substitution along the proved curve equality) in place of going-up.
- **Part 2** (`9aeb243d`..`61167ea6`, 818 library lines): D1–D5, S4, S5, S9, S10a/b, S11, S12, S13 `hbase_runK`, S14
  `hbase_runQ`, `hBs_runK` (46 lines; needs no residue hypotheses: `round2_total` on `C.atInf` gives `checkMax`).
  Script: 24 of 25 copied items identical; `Qi_irr`'s body differs, by kernel proofs replacing `native_decide`
  (`irreducible_X_sq_add_one`: degree 2, no rational root), statement unchanged.
- **Part 3, S1–S3** (`d5a6a5df`..`d123a8a9`, 1,307 lines against 750–1,350): as the genus-0 run's, with `N`.
- **Tests:** the draft's 34 guards unchanged (sorted diff empty), including the collision case and the non-torsion
  residue-field probe, over `Test/Adr65C6c5{,B,C,D}.lean`: 98, 96, 83, 86 s alone (load 5–11); 143, 133, 100, 94 s
  during a gate (load ~26); each file's negative control gives exactly 2 errors.
- **Size: about 4,220 library lines** (envelope 2,690–5,500, stop 7,150). Next: the trust-base package.

### 28.32 C6c-5: the trust-base package (2026-12-19, for the lead's sign-off)

Branch `adr65-c6c5`, commits `66b55293` (pins), `0735b7d0` (perturbations), `fd0dd27b` (lemma-map row
`RISCH-0065-82`; 78–81 were taken by C7a). No library file changed.
- **14 statement pins** (draft v2 texts verbatim; `exact`, `type_of%` `rfl`, `#same_binders`): S1–S6, S8′, S9, S10a,
  S10b, S11–S14 (S7 internal). Namespace `Adr65Check.C6c5`.
- **8 body pins** (`rfl`): D1 `ordAtC`, D2 `rbFactorC1`, D4 `rbAtC1`, `rbBranchC1`, D3 `ratBranchC1`, D5
  `integrateMC1`, `piQi`, `Qi` (named by `ratBranchC1`'s body); the run bodies fix the run's `R2.finite C.atInf` pair at
  the gate (§28.27's recommendation). **`Qi_irr`** (a `Prop`-valued `Fact`; its body a proof, the kernel proof in
  `Risch/`): its type pinned, `type_of% @Qi_irr = Fact (Irreducible Qi.poly)`. One spelling departure:
  `_root_.Risch.GC.C6c.Srch.primeSearchC_spec` in `ordAtC`'s body pin (unqualified it resolves to C5's pin copy).
- **Not pinned:** S7 (retired); the helpers H1–H3, H6 (theorems used as proofs); the internal P1–P7 and `onesOf`;
  other trust bases' definitions.
- **25 perturbations**, each compiled alone: every one fails at the library comparison only (I re-checked the outputs:
  no unknown identifier, parse error or timeout). Among them: `rbFactorC1_pair` with the gate on the accepted pair;
  `rbFactorC1` and `ratBranchC1` bodies on the accepted pair (match scrutinee); both run bodies with `N` dropped;
  `integrateMC1` without the genus guard; `ordAtC` answering `some 1` when `hone` fails. Three first attempts that timed
  out were replaced (S13/S14 with `mci`, two accepted-pair forms).
- **Checks:** statement script `Adr65Statements negative control passed (2 positive, 306 negative controls)`;
  `check_lemma_map.py --text-only` passed, and fails on the 14 names without the row (control); `lake build` green;
  preflight passed on the tip.

**Signed off (the lead, 2026-12-19):**

> Signed off: C6c-5's trust-base package (ADR §28.32, d1f50a07): 14 statement pins, 8 body pins, Qi_irr's type pin,
> 25 perturbations, row RISCH-0065-82; the fully qualified primeSearchC_spec in ordAtC's body pin is fine. Gate
> adr65-c6c5. Then C6c-7.

### 28.33 C6c-7: design and statement draft v1 (2026-12-20, for the lead's sign-off)

Files: `~/scratch/adr65/c6c/d7/` (`DESIGN.md`, `CHECKLIST.md`, `Draft.lean`, `ProofCheck.lean`, probes, `mutants.json`,
`section.md`; checksums in `SHA256SUMS`, `sha256sum -c` all OK). Base: `adr65-c6c5` at `54b3cd54d`; `git diff HEAD
origin/main -- Risch/C7a Risch/GC Risch/AlgC` is empty (C7a milestone B changed none of the cited files).

**Definitions (bodies pinned at the build).**
- D1 `integrateMCc inp := if genusMC inp = 0 then integrateMC0 inp else integrateMC1 inp`.
- D2 `integrateMC`: `integrateM3`; if it refuses, `integrateM4`; if that refuses, `integrateMCc` (§29.2 Q1's order,
  i.e. `runC7a`'s body with `integrateMC0` replaced by `integrateMCc`).

**Statements.**
- T `completeOn_MC : CompleteOn2 SC integrateMC`: the headline, unconditional (no `CG5C`, no `ResThmC`). Pinned alone,
  with the two bodies.
- S1–S4 `integrateMCc_{sound,refused,total,refused_of_invalid}`, S5 `completeOn_MCc` (the class C run alone is
  `CompleteOn2 SC`; milestones 3/4 are not needed for totality).
- S6 `integrateMC_eq_runC7a`: wherever `runC7a` answers, `integrateMC` gives the same answer (item 11; C7a's later
  switch to `integrateMC` changes no answer, so rule 14 cannot fire).
- S7 `AlgResult2.elementary_of_holds`; S8 `integral_of_genus0_resZero` (unpinned, `CG5C` only); S10 `SC_of_inSCB`
  (R1 probes).
- S9 `integral_of_genus0` (full genus-0 corollary with `CG5C` and `ResThmC`): stated, **deferred, not built**. This
  departs from §28.3's C6c-7 row; it needs C6-9 (debt 51), C6-RT (`2026-12-17-curve-residue-thm`) and the class C
  residue calculus (`2026-12-17-residue-calculus-c`).

**Dispatch order: departure from §5.** §5 puts class P before K1. On inputs both K1 and class P the two orders give
different answer forms (probe `y³ + x³ = 1`), so with §5's order S6 fails. The draft keeps §29.2 Q1's order (M3, M4,
class C). Cost: M3 first can be slow where `integrateMC1` is fast (C6c-5's `y² = x³ − 2`, `y/(x − 3)`: M3 did not
finish in 400 s; `integrateMC1` decides it inside a 98 s test file). Speed only; no verdict changes.

**Verification (mine, 2026-12-20, in `wt-adr65c6c5`).** `timeout 1800 scripts/heavy_run.sh --light scripts/capped.sh
16384 -- lake env lean -DautoImplicit=false`:
- `Draft.lean`: exit 0, 11 `declaration uses sorry` (T, S1–S10), no error.
- `ProofCheck.lean`: exit 0, one `sorry` (line 292, S9); `#print axioms` of `completeOn_MC`, `integrateMC_eq_runC7a`,
  `integral_of_genus0_resZero`: `[propext, Classical.choice, Quot.sound]`.

**Checklist (agent's runs; outputs in `CHECKLIST.md`).**
- Probes: `Probes.lean` 36 `#guard`s, exit 0, 61.6 s; `ProbesB.lean` 3, exit 0, 72.3 s; `ProbesC.lean` 1, exit 0,
  88.5 s (load 18.7; not measured under a gate); negative control `ProbesNeg.lean` (2 guards flipped) exit 1 with
  exactly 2 `#guard` failures.
- Item 7: `check_failure_sites.py … --section "28.33 item 7"`: 16 rows, exit 0; control (2 rows broken) exit 1.
- Item 8: `mutate_common.py --strict-listings` (spec first), tries 1–3 exit 75 (lock), try 4 exit 0: 7 caught, 2
  equivalent (M5, M8: milestone 4 skipped/ignored; listed before the run, reason in the spec), 0 unexplained, 0 stale.
- Item 17: `scan_omit.py` flags nothing, exit 0; control flags `hX`.
- Item 18: no new `Prop` structure (`CompleteOn2.mk`, `SC`, `genusMC`, `AlgRefuse.Meaning` already pinned).
- Items 1–6, 9–16: `CHECKLIST.md`; 6, 13, 15 not applicable.

**Item-14 finding (trust base, not fixed).** `scripts/test_adr65_statements.py` (306 negative controls) is in neither
`ci.yml`'s trust-base step nor `scripts/fullsuite.sh`, on `origin/main` (`grep` finds only
`test_adr65c7a_statements.py`). `scripts/run_selftests.py` takes its list from `ci.yml`, so the script has run in no
gate since it was added (5fae1822d, 2026-12-13); the C6c-5 record `bf8b4e22…md` lists 89 statement scripts and not
this one. `Test/Adr65Statements.lean` compiles as a test, so the positive pins are gated; the perturbations were run
only locally at each package. Wiring it in is a change to `ci.yml` and `fullsuite.sh` (trust base: sign-off), and may
need a `LIMITS` entry in `run_selftests.py` (its gate runtime is not yet measured).

**Debt review.** The headline uses no debt-gated statement.
- 51 (CG-5): keep open; update "Where" (D-CG-3 (iii)'s narrowed corollary is stale). Unconditional genus-0 corollary
  needs C6-9 (2,000–4,000 lines), C6-RT (2,500–5,000) and the rest of residue-calculus-c (> 1,000). Recommend not
  building C6-9 now.
- `2026-12-17-curve-residue-thm`: keep open; its "Where" cites `integral_of_genus0_MC0`, which does not exist (only
  `_resZero`, which does not take `ResThmC`). Recommend not building C6-RT now.
- Cross-reference both to `2026-12-17-residue-calculus-c`.

**Estimate.** Library 280–400, tests 200–350, trust-base package 80–200: 560–950 lines (inside §28.3's 500–1,200).
Stop at 1,235.

**Unverified.** Which of `m`, `N` gives the torsion probe's constant 1/2; whether MC1's `notPrin` on the non-torsion
probe comes from the degree gate or `prinOfC`; the genus split of C7a's measurement; whether milestone 2's class
refuses every genus-0 input.

**Sign-off (lead, 2026-12-20).** Signed off: C6c-7 draft v1 (this section, 42f6d751): `integrateMCc`, `integrateMC`
with dispatch M3 → M4 → class C (to keep S6), the headline `completeOn_MC` with no extra hypotheses, S1–S8 and S10;
S9 stated and deferred; stop at 1,235. Known debt: record that milestones 3/4's slowness means a tool-level parallel
run of `integrateMCc` (first answer wins) could help later; correct debt 51's and `2026-12-17-curve-residue-thm`'s
"Where". Approved: add `test_adr65_statements.py` to `ci.yml` and `fullsuite.sh` (with a `run_selftests.py` time
limit after measuring it under load), as a trust-base change for the lead's sign-off; audit every
`scripts/test_*statements*` script against `ci.yml` and `fullsuite.sh`.

**Audit (2026-12-20, `origin/main` 8cc8bf0a).** 72 statement scripts in the tree; 71 are in both `ci.yml` and
`fullsuite.sh`; the only one missing from both is `test_adr65_statements.py`. Cross-check: the C6c-5 record has 71
statement-script rows (the record's 89 = these 71 + 18 other self-tests).

**Wiring `test_adr65_statements.py`: measurement (2026-12-20, `wt-adr65c6c5`, files identical to `origin/main`).**
The driver compiles 308 copies of `Test/Adr65Statements.lean` (4,059 lines) one after another (2 honest, 306
perturbed). One compile, under the gate lock, load 1.6: 11.6 s wall, peak 5.75 GB (`/usr/bin/time`); an
imports-only file (`import Risch`): 2.2 s, 5.5 GB. So a run is about 308 × 11.6 ≈ 3,570 s solo (≈ 60 min), about
twice that under a gate's load. The largest existing limit is `test_s2b_statements.py`'s 2,400 s (≈ 2.3× its solo
time); the default is 900 s. A limit alone does not fit: proposed instead (for the lead's decision) to split the Lean
file by stage and the script to match (precedent `test_adr69{,b,c}_statements.py`), so that each compile elaborates
only its own part, with a check that the split files restate exactly the old file's declarations; then measure each
piece under load and set limits.

### 28.34 C6c-7: build and trust-base package (2026-12-20, for the lead's sign-off)

**Build** (branch `adr65-c6c7`): `Risch/GC/C6c7/{Run,Core,Main,Genus0,InSC}.lean` (381 lines) and
`Test/Adr65C6c7{,B,C}.lean` (201 lines; 40 `#guard`s, 49.6 / 50.6 / 72.0 s alone). Every D/S/H text from the signed
draft appears verbatim (scripted check; S9 not in `Risch/`). `lake build` rc 0; `check_axioms.sh` passed; `#print
axioms` of `completeOn_MC`, `integrateMC_eq_runC7a`, `integral_of_genus0_resZero`: `[propext, Classical.choice,
Quot.sound]`; preflight passed; negative control (2 guards flipped) exactly 2 failures. Known debt (dc6c7130): 51's and
`2026-12-17-curve-residue-thm`'s "Where" corrected, new `2026-12-20-mc-dispatch-slow`. Lemma map RISCH-0065-83
(6a93ce87; `check_lemma_map.py` passed). Follow-up of §28.30 merged in (984964f5): `Test/Adr65C6c4b.lean`'s
`allRows` builds the fibre at infinity on `Bs` (rule-14 record: identical rows on all 13 earlier probe cases; new
guards on `y⁴ = x² + 1` at 13 and `y⁴ = 2x² + 1` at 7, 17 pass on `Bs` and fail on the previous `Bi` text, kept as a
control; reverting `allRows` fails exactly that guard).

**Trust-base package** (the lead, 2026-12-20: its own statement file and script, gated from day one; 062ca15f):
`Test/Adr65C6c7Statements.lean`: T `completeOn_MC` (`type_of%` `rfl`, `#same_binders`), body pins of D1 `integrateMCc`
and D2 `integrateMC` (`rfl`). `scripts/test_adr65c6c7_statements.py`: C7a's driver (`diff`: identical apart from
names), 2 honest and 10 perturbations: T's scope `SC ∧ genus 0`, T's scope `Valid`, T on `integrateMCc`; D1 `≤ 1`,
branches swapped, `integrateMC0` at every genus; D2 milestones swapped (§5's order), milestone 4 skipped (mutant M5:
only the pin catches it), milestone 4's refusal returned, `integrateMC0` for the class C run. Each fails with one
`Type mismatch` at its pin line (no unknown identifier, no parse error). Run: passed (2 positive, 10 negative), 34.0 s
solo under the lock; 33.5 s at `run_selftests.py --jobs 4` with `test_adr65c7a`, `test_adr60`, `test_adr73` (they took
100.2, 185.7, 65.3 s). Default 900 s limit, no `LIMITS` entry. Wired into `ci.yml` (list + comment) and
`fullsuite.sh`.

### 28.35 The statement check split by stage (2026-12-20, for the lead's sign-off)

Branch `adr65-stmt-ci` (9c6624ca, 0784b403, 5c8d41fa). `Test/Adr65Statements.lean` and its script are split into 8
pieces, each the old header (lines 1–39) + a consecutive run of the old sections + `end Adr65Check`, verbatim; all 306
rows moved unchanged; drivers identical apart from names.

| piece | sections | rows | solo | `--jobs 4` | limit |
|---|---|---|---|---|---|
| `Adr65Statements` | K … C3 | 40 | 185 s | 192 / 195 s | 900 |
| `Adr65C4Statements` | C4, C4b, C5a | 34 | 129 | 137 / 143 | 900 |
| `Adr65C5bStatements` | C5b, C5c1, C5c4, C6b, C6c | 61 | 372 | 397 / 404 | **1,200 (proposed)** |
| `Adr65C6aStatements` | C6de, C6a … | 27 | 164 | 175 / 176 | 900 |
| `Adr65C6cStatements` | C6c12 … C6c6Body | 29 | 128 | 140 | 900 |
| `Adr65C6c4Statements` | C6c4 … C6c3Body | 28 | 127 | 139 | 900 |
| `Adr65C6c4bStatements` | C6c4b, C6c4bBody | 59 | 228 | 239 / 247 | 900 |
| `Adr65C6c5Statements` | C6c3b, C6c5, C6c5Body | 28 | 119 | 124 / 123 | 900 |

The gate ratio: `test_adr60` took 200 s in the same runs and median 318, worst 379 s in gates since 2026-12-17
(×1.59–1.89). At ×1.89 the C5b piece projects to ≈ 763 s (85% of 900, 64% of 1,200); the next is C6c-4b at ≈ 466 s
(52% of 900). The C5b piece cannot be cut further: C6-7b's P2/P3 compare against the copies in C5b and C5c-4
(compiled alone, C6b fails with ``Unknown constant `ckPrime` ``).

**Equality check** (`~/scratch/adr65/stmtsplit/check_split.py`, against `git show origin/main:`): exit 0, bodies
concatenate byte-identically to the old body (245,272 bytes), 306 rows as before, HONEST rows per piece, each row's
`old` once in its piece. Controls, each exit 1: a `#same_binders` line dropped, a `type_of%` pin dropped, a row
dropped, the header changed, a row moved to the wrong script. Re-run by me (2026-12-20): exit 0 against current
`origin/main`; my own control (the third `#same_binders` of `Adr65C6c5Statements.lean` dropped): exit 1, "(b) bodies
differ". Self-tests on the branch's tree, all exit 0: `test_ci_local.sh`, `test_docs_only.sh`, `test_gate_merge.sh`,
`test_preflight.sh`, `test_run_selftests.py`, `preflight.sh`, `check_imports.py`.

**Open points.** (1) The `LIMITS` entry `test_adr65c5b_statements.py: 1200` (proposed). (2) Each piece's header still
says "Negative control: `scripts/test_adr65_statements.py`" (verbatim copy); correcting it to each piece's own script
is a header-text change (no pin). (3) `check_lemma_map.py`'s 3b glob `Test/*Statements.lean` misses the existing
`Test/Adr69StatementsB.lean`, `Adr69StatementsC.lean` (the new pieces are named to match it). (4) `adr65-c6c7` and
`adr65-stmt-ci` both add lines at the same place in `ci.yml` and `fullsuite.sh`: additive conflicts, resolved at
whichever merges second.

**Sign-off (lead, 2026-12-20).** (1) The C6c-7 trust-base package (§28.34); gate `adr65-c6c7` once the four queued
self-tests pass. (2) The statement-check split (§28.35), including the 1,200 s limit for
`test_adr65c5b_statements.py`. (3) Each piece's header corrected to name its own script. Also: fix
`check_lemma_map.py`'s glob so it covers `Test/Adr69StatementsB.lean` and `Adr69StatementsC.lean` (e.g.
`Test/*Statements*.lean`), with a control showing a row missing from one of them is now caught; a small separate
change for sign-off.

### 28.36 C7b: the plan, approved in principle (2026-12-20)

The plan as put to the lead (verbatim apart from the title line):

**Goal.** An integrand in `x` and several radicals `rᵢ = aᵢ^(1/nᵢ)`, nested ones included (`aⱼ` may contain `r₁…rⱼ₋₁`), is answered by `integrateMC` on one plane curve `F(x, y) = 0`, with a transfer theorem: the answer reads as an answer about `e`.

**Translation (witnesses only, rule 9c).**
- Untrusted producer: an integral primitive element `y = Σ cᵢ·dᵢ·rᵢ` (the `dᵢ` clear the radicands' denominators, so `F` is monic as `Curve` needs). `F` comes from linear dependency of the powers of `y` over the monomials `r^α`, and each `rᵢ = gᵢ(x, y)` from linear solves.
- Trusted check `checkSrcM`: reduce modulo the triangular relations `rⱼ^nⱼ = aⱼ(x, r<j)`, each monic in `rⱼ`, and confirm two identities: `F(x, Σ cᵢdᵢrᵢ) ≡ 0` and `gᵢ(x, Σ cᵢdᵢrᵢ) ≡ rᵢ`. Then confirm the integrand rewritten by `rᵢ ↦ gᵢ(y)` equals `AlgInput`'s `num/den` modulo `F`.
- Why that is enough: the identities hold in the quotient ring, so they hold for every choice of values satisfying the relations, so for every branch. `y` is then a root of `F`, and `F` absolutely irreducible (the run's own acceptance) gives the realization. No independence or degree check is needed for soundness.
- Dependent radicals (`√x`, `√(4x)`) give a reducible `F`, which the run refuses. The proposed message is "simplify first". Constant radicals (`√2`) give `F` that is not absolutely irreducible, also refused (constants stay ℚ).

**How it builds on C7a.**
- `Reads` and `reads_of_sound` are reused unchanged, and the run is `integrateMC`, now on main.
- `bridge3`'s signed statement stays. Its descent part (L generated over `K = C(x, y)` by the other subterms' values, `gc_bridge`'s tower argument) is factored into a lemma that takes any root `y ∈ L` of the curve with `e.eval = r(x, y)`. The new `bridgeM` is that lemma plus the identities lemma.
- New front end `toXYm` with its semantic lemma, the multi-radical analogue of `toXY`/`assemble_spec`: atoms `exp(c·log aᵢ) ↦ rᵢ^(nᵢc)`, nested radicands included.
- Transfer theorem `integrateMC_readsM`: `toXYm e = some q`, `checkSrcM q cert inp = true` ⟹ `Reads C S X e (integrateMC inp)`.
- Reading sentence: "for any choice of each radical's root, in particular the principal roots".

**Stages.**
1. C7b-0, an untrusted spike on the ~1,300 multi-radical corpus entries. It measures how many convert, the primitive-element degrees, curve sizes, how many runs decide within 60 s, and how many radicals are dependent, constant or nested. It reports before any statement draft (about 1–2 days).
2. C7b-1, design and statement draft, with the checklist (items 1–18) and sign-off.
3. C7b-2, `toXYm` and its spec.
4. C7b-3, the certificate check and the identities lemma.
5. C7b-4, the `bridge3` refactor, `bridgeM` and the transfer theorem.
6. C7b-5, the producer, tool wiring (via the lead, with main's C7a stage), printing through `rᵢ = gᵢ(y)`, the reading sentences and the reach report.
7. The trust-base package (a separate statement file and script), then the gate.

**Size (Lean, excluding the spike).**
- Front end and spec: 800–1,500 lines.
- Check and identities: 600–1,200.
- Bridge and transfer: 500–1,200.
- Producer: 500–1,000.
- Tool and printing: 400–800.
- Tests: 300–600.
- Trust-base package: 150–300.
- Total 3,250–6,600; stop at 8,600.

**Risks.** Degree blow-up (three square roots give degree 8, and genus and the runs' time grow fast), so the spike decides whether C7b pays. Nested radicals may be cut to a later step if `toXYm`'s spec costs too much.

**Decisions put to the lead.**
- (a) Dependent radicals: refused for now, or split by branch later?
- (b) Nested radicals: in C7b's first cut, or later?
- (c) Run the spike before the statement draft, as proposed?

**Lead (2026-12-20).** "C7b plan approved in principle. (a) Refuse dependent radicals for now ("simplify first");
branch-splitting later if common. (b) Decide nested radicals by the spike's count. (c) Yes, spike C7b-0 first: report
conversions, primitive-element degrees, curve sizes, how many runs decide within 60 s (and within 300 s), and the
dependent/constant/nested counts, before any statement draft. Run it as a light/heavy job under the usual rules."

Status at this entry: C6c-7 merged (9c8b7d6, record cbe06abd); the `check_lemma_map.py` glob merged (6799d0e, record
ec4eae2a); the statement-check split (`adr65-stmt-ci`) awaiting its gate; the C7b-0 spike running
(`~/scratch/adr65/c7b/spike/`).

### 28.37 C7b-0: the spike's results (2026-12-21, untrusted measurement)

Spike by a sub-agent in `~/scratch/adr65/c7b/spike/` (its report `REPORT.md` there, 355 lines; no repository file
changed). Built on a copy of `wt-adr65c6c7` at `0a8ab6fe4` (descends from C6c-7's merge 9c8b7d6). Figures below
re-counted by me from its JSON (`universe.json`, `conv.json`, `mc*.json`, `mcm.json`): all match.

- **Universe:** 1,308 entries of `corpus/hyp_results.json` with ≥ 2 distinct x-dependent radicand bases (C7a's
  criterion; 874 with 2, 405 with 3, 29 with 4).
- **Classes:** 2 non-algebraic, 2 constant radicals, 4 dependent (F reducible over ℚ(x)), 6 hidden constant (F
  irreducible, not absolutely), 68 nested among the converted (44 with inner radicals x^(1/q) only, 24 towers).
- **Conversion:** 1,304 convert (c = (1,…,1) always primitive; ≤ 3.3 s). Degree N: 4 → 837, 6 → 7, 8 → 406, 9 → 15,
  10 → 1, 16 → 37, 30 → 1. x-degree mostly 2 or 4 (≤ 18), coefficients ≤ 30 bits, ≤ 80 terms. Genus 0: 581, 1: 639,
  4: 9, unknown 75. Numerical validation (50 digits) passes on all 1,304; controls (wrong F, gᵢ, integrand, c; the
  forgery f(x, −r₀, …)) each rejected on every entry.
- **Runs on the plan's curve** (`integrateMC`, 300 s): integral 596 (594 within 60 s), notElementary 227, refused 10
  (exactly the dependent and hidden-constant entries), timed out 471. Decided within 60 s: 821; within 300 s: 823.
  N = 4: 823 of 837 decide; N ≥ 6: 0 of 467. Nested: 32 of 68 decide (all N = 4).
- **Merging radicals (side measurement):** 1,219 of the 1,226 non-nested full-degree entries lie in a one-radical
  field w^m = T(x), m ∈ {2, 3, 4}; on those curves 1,215 decide within 60 s and all 1,219 within 300 s (575
  integral, 644 notElementary), agreeing with the plan's curve wherever both decided (785/785) and with Rubi's
  labels. Merge first, then the plan's curve: 1,252 within 60 s, 1,257 within 300 s. Caveat: √a·√b = ±√(ab), a sign
  constant on intervals, so the reading needs the sign.
- **Not verified:** answers beyond the run's soundness; conversions only numerically; one run per timeout on a
  shared machine; no real-branch reading checked.

**Spike's recommendation.** Nested radicals out of the first cut (only N = 4 ones decide; x^(1/q) inner radicals
better served later by x = t^q). C7b redesigned merge-first: a cyclic-support test, then C7a's single-radical form
(with the sign in the reading), and the primitive-element curve only for the rest.

**Lead (2026-12-21).** "Approved: (1) nested radicals left out of C7b's first cut (later: x = t^q for the x^(1/q)
cases); (2) C7b-1 redesigned as merge-first, with the primitive-element curve only as a fallback. For the C7b-1
design: the merge is a witness plus a trusted exact check: a polynomial identity relating the original radicals to w
with w^m = T. No numerical checks in the trusted path. Sign lemma proved for each case: even roots on intervals where
the radicands are ≥ 0, odd roots everywhere, mixed indices, and powers with half-integer exponents. Item 2:
degenerate cases (a radicand vanishing at an endpoint, T with repeated factors). Show how merged answers read back in
the user's original radicals (Reads/bridge3), with the sign carried along. Re-estimate the size; say how much of the
primitive-element work is still needed for the fallback, given that at degree ≥ 6 it decided 0 of 467. Item 8: a
mutation that drops the sign must fail."

### 28.38 C7b-1: the sign lemma's statements, for the analytic session (2026-12-21, draft, not frozen)

The merged radical is defined as a monomial in the user's radicals, `w = q(x)·∏ rᵢ^eᵢ` (`rᵢ^nᵢ = aᵢ`), and the
trusted check confirms `w^m = T` as an exact identity in `ℚ(x)[r]/(rᵢ^nᵢ − aᵢ)`. So the algebraic reading (`Reads`,
`bridge3`) needs no sign: it holds for every choice of the roots. The sign enters only where a reading names the
branch of `w^m = T` as a chosen root of `T` (AC-4 P3-style readings): there the user's monomial is `ζ·W` with `ζ` a
constant `m`-th root of unity on each interval (SG), computed for principal roots by SP (`ζ = sign q ·
exp(iπ(Σ eᵢ[aᵢ<0]/nᵢ − [T<0]/m))`), with the lead's case SP2 (`√a·√b = −√(ab)` for `a, b < 0`) and the real
positive-radicand case SR (`ζ = sign q`).

Probe (`~/scratch/adr65/c7b/d1/SignProbe.v1.lean`, proofs `sorry`; compiles, rc 0, only the four `sorry`
warnings). Numerical check of SP on 20,000 random cases (k ≤ 3 radicals, nᵢ ∈ {2,3,4,6}, eᵢ ≤ 7, random signs of
`aᵢ` and `q`): 0 failures; control with `ζ` dropped: 12,038 failures.

```lean
import Mathlib

/-!
# C7b-1 sign lemma: statement probe (draft, proofs `sorry`; scratch only)

The merged radical is `w = q(x) · ∏ rᵢ^eᵢ` (a monomial in the user's radicals `rᵢ`, `rᵢ^nᵢ = aᵢ`), with
`w^m = T` an exact identity checked by the trusted check. The algebraic reading (`Reads`) needs no sign: `w` is
defined as the monomial. The sign enters only when a reading names the branch of `w^m = T` as a chosen root of `T`.
-/

open Complex

namespace C7bSign

/-- The principal `n`-th root, `exp(Log z / n)` (the complex reading's convention). -/
noncomputable def proot (n : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / n)

/-- The merged monomial at `t`, for any choice of roots `r`. -/
noncomputable def mono {k : ℕ} (e : Fin k → ℕ) (q : ℝ → ℝ) (r : Fin k → ℝ → ℂ) (t : ℝ) : ℂ :=
  (q t : ℂ) * ∏ i, r i t ^ e i

/-- **C7b-SG (general).** On a preconnected set where `T ≠ 0`, any continuous choice of the user's roots gives a
monomial that is a constant `m`-th root of unity times any continuous branch `W` of `W^m = T`. -/
theorem sign_general {J : Set ℝ} (hJ : IsPreconnected J) {k m : ℕ} (hm : 0 < m) (e : Fin k → ℕ)
    (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ) (W : ℝ → ℂ)
    (hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (hW : ∀ t ∈ J, W t ^ m = T t)
    (hc : ContinuousOn (mono e q r) J) (hWc : ContinuousOn W J) (hT : ∀ t ∈ J, T t ≠ 0) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  sorry

/-- Whether a real number is negative, as `0` or `1`. -/
noncomputable def neg01 (x : ℝ) : ℝ := if x < 0 then 1 else 0

/-- The constant for principal roots, read at one point `t` of the interval. -/
noncomputable def zetaP {k : ℕ} (n e : Fin k → ℕ) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  (SignType.sign (q t) : ℂ) *
    Complex.exp (Real.pi * I * ((∑ i, (e i : ℝ) * neg01 (a i t) / n i) - neg01 (T t) / m : ℝ))

/-- **C7b-SP (principal roots).** On an interval where no `aᵢ`, `q` vanishes, with `T = q^m ∏ aᵢ^(m·eᵢ/nᵢ)`
(`nᵢ ∣ m·eᵢ`), the principal roots' monomial is `ζ · proot m T`, `ζ = zetaP` (constant on the interval). -/
theorem sign_principal {J : Set ℝ} (hJ : IsPreconnected J) {k m : ℕ} (hm : 0 < m) (n e : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (hdiv : ∀ i, n i ∣ m * e i) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hTdef : ∀ t, T t = q t ^ m * ∏ i, a i t ^ (m * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, a i t ≠ 0) (hq : ∀ t ∈ J, q t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    zetaP n e a q T m t₀ ^ m = 1 ∧ ∀ t ∈ J,
      mono e q (fun i t => proot (n i) (a i t)) t = zetaP n e a q T m t₀ * proot m (T t) := by
  sorry

/-- **C7b-SP2 (the lead's case).** Two principal square roots of negative reals: `√a·√b = −√(ab)`. -/
theorem sqrt_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    proot 2 a * proot 2 b = - proot 2 (a * b) := by
  sorry

/-- **C7b-SR (real roots, positive radicands).** With `aᵢ > 0` on the interval, the real roots' monomial is
`sign q · T^(1/m)` (`Real.rpow`; the reading AC-4's form 3 uses). -/
theorem sign_real_pos {J : Set ℝ} {k m : ℕ} (hm : 0 < m) (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (hdiv : ∀ i, n i ∣ m * e i) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hTdef : ∀ t, T t = q t ^ m * ∏ i, a i t ^ (m * e i / n i)) (ha : ∀ i, ∀ t ∈ J, 0 < a i t) :
    ∀ t ∈ J, q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i = SignType.sign (q t) * |T t| ^ ((1 : ℝ) / m) := by
  sorry

end C7bSign
```

Open for the draft: degenerate cases (a radicand vanishing at an interval's endpoint: SG/SP on the open interval,
the identity at the endpoint is `0 = ζ·0`; `T` with repeated factors), odd real roots of negative radicands (the
convention depends on what the tool's real reading defines there), and the item-8 mutation dropping `ζ`.

### 28.39 C7b-1: the sign lemma, frozen v2 (2026-12-21; analytic's review adopted)

**Lead's relay of analytic's review of §28.38.** SR → SR′ (preconnected `J`, `q ≠ 0` on `J`, a point `t₀`,
conclusion `sign(q t₀)·|T t|^(1/m)` and `W^m = T`; `Real.rpow` kept, analytic proves the bridge from the tool's
`exp(c·log a)`); SG fine; SP/SP2 correct, not on the critical path; negative exponents: choose; degenerate cases:
SR′ on the open gap covers a radicand vanishing at an endpoint, repeated factors in `T` don't matter. Lead: add
SR-odd (real odd roots of any sign) with its own numerical check and control; freeze after the degenerate cases and
the ζ-drop mutation.

**Changes from §28.38.**
- SR′ adopted as analytic wrote it, plus `ContinuousOn q J` (the constant sign of `q` on `J` needs it; without it
  the statement is false: `q` may jump sign).
- SR-odd added: all `nᵢ` odd, `oroot n x = sign x·|x|^(1/n)` (the proposed `∛`): `q·∏ oroot(aᵢ)^eᵢ =
  oroot_m(T)` exactly (`m` odd, `ζ = 1`). SR (pointwise, mixed indices: odd roots any sign, even roots `aᵢ > 0`)
  kept, against `|T|^(1/m)` with `ζ = sign q·∏ sign(aᵢ)^eᵢ` (the lead's formula; correct).
- `ζ` is computable (`zetaP`, `zetaR`, `mergeM`), so the printer and the statements share one definition and
  `#guard`s reach it (item 8).
- **Negative exponents: `eᵢ ∈ ℕ`, with the rewrite in C7b's front-end spec, stated in any field:** from `rⁿ = a`,
  `a ≠ 0`: `r⁻¹ = r^(n−1)/a` (every root, so the real reading too, where `a ≠ 0`). The rewrite goes into the
  integrand's `ℚ(x)` coefficients; the curve's `q` stays a polynomial (the radicands' denominators). No `zpow`.

**Checks.**
- Draft + tests compile (`lake env lean -DautoImplicit=false`, rc 0; only the `sorry` warnings).
- Numerical (Python): SP 20,000 random cases, 0 failures (control, `ζ` dropped: 12,038 fail). SR / SR-odd 20,000
  cases (k ≤ 3, nᵢ ∈ {2,…,9}, odd radicands of random sign, `|T|^(1/m)` in log space): 0 failures each; controls
  (sign dropped) 10,084 and 4,709 fail. SR′ on intervals: 603,000 points, 0 failures, `W^m = T` 0 failures; controls:
  sign dropped 294,666 fail, `q` changing sign inside `J` (hypothesis violated) 272,820 fail.
- **Item 2 (degenerate), numerically on intervals (principal roots, 4,000 points each, 0 failures):** radicand
  vanishing at the endpoint (`a = x − 1` on `(−3, 1)`, both negative: `ζ = −1`; control fails 4,000/4,000);
  repeated factor `√(x²(x−1))·√(x−1)` (`T` a square: reducible curve, refused by the run as dependent; `ζ = 1`);
  half-integer power `(3x+2)^(5/2)·√(1−2x)·√(5x+3)` (`ζ = 1` where all positive; `ζ = −1` where `3x+2, 5x+3 < 0`,
  control fails 4,000/4,000); mixed indices `√(x−1)·∛(x−2)` (`ζ = e^(2πi/3)`); `q < 0` (`ζ = −1`). In SG a zero of
  `T` makes both sides 0 (hypothesis: `{t ∈ J | T t ≠ 0}` preconnected).
- **Item 8** (`scripts/mutate_common.py mutants.json --strict-listings`, exit 0), 9 of 9 caught, the ζ-drops among
  them:
```
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.3 s, peak 7447 MB)
Z1 drop zeta (principal): 4 #guard failures, 0 other errors -> caught
Z2 drop sign q (principal): 1 #guard failures, 0 other errors -> caught
Z3 drop the radicands' signs (principal): 4 #guard failures, 0 other errors -> caught
Z4 drop the T term (principal): 2 #guard failures, 0 other errors -> caught
Z5 drop zeta (real): 3 #guard failures, 0 other errors -> caught
Z6 ignore exponent parity (real): 1 #guard failures, 0 other errors -> caught
Z7 drop sign q (real): 1 #guard failures, 0 other errors -> caught
Z8 no reduction mod 2: 2 #guard failures, 0 other errors -> caught
Z9 merged index without gcd: 1 #guard failures, 0 other errors -> caught
summary: 9 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```
  SR′'s sign is a literal of its statement (`sign(q t₀)`, analytic's form), so no `#guard` reaches it there; its
  drop is caught at the build, when SR′'s proof fails (proofs-on), and in the printer through `zetaR` (Z5, Z7).

Files: `~/scratch/adr65/c7b/d1/{Draft.v2.lean, Tests.lean, mutants.json, mut2.out}`.

```lean
import Mathlib

/-!
# C7b-1 sign lemma: draft (statements `sorry`; scratch only)

`w = q(x)·∏ rᵢ^eᵢ` with `w^m = T` checked exactly; `Reads`/`bridge3` need no sign. The sign enters where a reading
names the branch as a chosen root `W` of `T`: then `w = ζ·W`, `ζ` a constant `m`-th root of unity per interval.
`ζ` is computed (`zetaP`, `zetaR`) from the signs at one point, so the printer and the statements share one
executable definition.
-/

open Complex

namespace C7bSign

/-! ## Definitions (computable: the printer uses them) -/

/-- The least `m ≥ 1` with `nᵢ ∣ m·eᵢ` for all `i` (the merged index). -/
def mergeM (n e : List ℕ) : ℕ :=
  (List.zipWith (fun ni ei => ni / Nat.gcd ni ei) n e).foldl Nat.lcm 1

/-- A root of unity `exp(iπ·ang)`, `ang ∈ [0, 2)`. -/
structure Zeta where
  ang : ℚ
deriving DecidableEq, Repr

/-- Reduce an angle (in units of `π`) to `[0, 2)`. -/
def Zeta.mk' (a : ℚ) : Zeta := ⟨a - 2 * ⌊a / 2⌋⟩

/-- `exp(iπ·ang)`. -/
noncomputable def Zeta.toC (z : Zeta) : ℂ := Complex.exp (Real.pi * I * (z.ang : ℂ))

/-- **C7b-DZP. `ζ` for principal roots**, from the signs at one point: `aneg i` (`aᵢ < 0`), `qneg`, `Tneg`.
`ζ = sign q · exp(iπ(Σ eᵢ[aᵢ<0]/nᵢ − [T<0]/m))`. -/
def zetaP (n e : List ℕ) (aneg : List Bool) (qneg Tneg : Bool) : Zeta :=
  let m := mergeM n e
  Zeta.mk' ((if qneg then 1 else 0) +
    ((List.zipWith₃ (fun ni ei b => if b then (ei : ℚ) / ni else 0) n e aneg).sum) -
    (if Tneg then (1 : ℚ) / m else 0))

/-- **C7b-DZR. `ζ` for real roots** (odd roots of any sign, even roots of positive radicands), against `|T|^(1/m)`:
`ζ = sign q · ∏ sign(aᵢ)^eᵢ`, as `0` (for `+1`) or `1` (for `−1`). -/
def zetaR (e : List ℕ) (aneg : List Bool) (qneg : Bool) : Zeta :=
  Zeta.mk' ((if qneg then 1 else 0) + ((List.zipWith (fun ei b => if b && ei % 2 == 1 then (1 : ℚ) else 0) e aneg).sum))

/-! ## The roots -/

/-- The principal `n`-th root `exp(Log z / n)` (the complex reading). -/
noncomputable def proot (n : ℕ) (z : ℂ) : ℂ := Complex.exp (Complex.log z / n)

/-- The real odd root `sign x · |x|^(1/n)` (the proposed `∛`). -/
noncomputable def oroot (n : ℕ) (x : ℝ) : ℝ := SignType.sign x * |x| ^ ((1 : ℝ) / n)

/-- The merged monomial `q ∏ rᵢ^eᵢ` for any choice of roots. -/
noncomputable def mono {k : ℕ} (e : Fin k → ℕ) (q : ℝ → ℝ) (r : Fin k → ℝ → ℂ) (t : ℝ) : ℂ :=
  (q t : ℂ) * ∏ i, r i t ^ e i

/-! ## Statements -/

/-- **C7b-SG (general; degenerate zeros allowed).** If `{t ∈ J | T t ≠ 0}` is preconnected, any continuous choice
of roots gives `mono = ζ·W` on all of `J` for any continuous branch `W` of `W^m = T`, `ζ^m = 1` (at a zero of `T`
both sides vanish: a radicand vanishing at an endpoint, `q = 0`, repeated factors). -/
theorem sign_general {J : Set ℝ} {k m : ℕ} (hm : 0 < m) (e : Fin k → ℕ) (q T : ℝ → ℝ) (r : Fin k → ℝ → ℂ)
    (W : ℝ → ℂ) (hJ : IsPreconnected {t | t ∈ J ∧ T t ≠ 0})
    (hmono : ∀ t ∈ J, mono e q r t ^ m = T t) (hW : ∀ t ∈ J, W t ^ m = T t)
    (hc : ContinuousOn (mono e q r) J) (hWc : ContinuousOn W J) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ t ∈ J, mono e q r t = ζ * W t := by
  sorry

/-- **C7b-SP (principal roots).** `T = q^m ∏ aᵢ^(m eᵢ/nᵢ)`, `m = mergeM n e`; on a preconnected `J` where no
`aᵢ`, `q` vanishes, `mono = (zetaP …).toC · proot m T`, the signs read at any `t₀ ∈ J`. -/
theorem sign_principal {J : Set ℝ} (hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, a i t ≠ 0) (hq : ∀ t ∈ J, q t ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, mono e q (fun i t => proot (n i) (a i t)) t =
      (zetaP (List.ofFn n) (List.ofFn e) (List.ofFn fun i => decide (a i t₀ < 0)) (decide (q t₀ < 0))
        (decide (T t₀ < 0))).toC * proot (mergeM (List.ofFn n) (List.ofFn e)) (T t) := by
  sorry

/-- **C7b-SP2 (the lead's case).** `√a·√b = −√(ab)` for principal roots of negative reals. -/
theorem sqrt_neg_neg {a b : ℝ} (ha : a < 0) (hb : b < 0) : proot 2 a * proot 2 b = - proot 2 (a * b) := by
  sorry

/-- **C7b-SR′ (real roots, positive radicands, on an interval; analytic's form).** On a preconnected `J` where every
`aᵢ > 0` and `q ≠ 0` (continuous), the real roots' monomial is `sign(q t₀)·|T|^(1/m)`, and that value `W` is a
branch: `W^m = T` (even `m`: `T > 0`; odd `m`: `T` has `q`'s sign). Stated on the open gap, so a radicand vanishing at
an endpoint is outside `J`. -/
theorem sign_real' {J : Set ℝ} (hJ : IsPreconnected J) {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (ha : ∀ i, ∀ t ∈ J, 0 < a i t) (hq : ∀ t ∈ J, q t ≠ 0) (hqc : ContinuousOn q J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    ∀ t ∈ J, q t * ∏ i, (a i t ^ ((1 : ℝ) / n i)) ^ e i =
        (SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) ∧
      ((SignType.sign (q t₀) : ℝ) * |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e))) ^
        mergeM (List.ofFn n) (List.ofFn e) = T t := by
  sorry

/-- **C7b-SR (real roots, pointwise; mixed indices).** Odd `nᵢ`: `oroot`, any sign; even `nᵢ`: `Real.rpow`, `aᵢ > 0`. Then
`mono = ζ·|T|^(1/m)` with `ζ = (zetaR …)` (`±1`), at every `t` (no interval needed: signs read at `t`). -/
theorem sign_real {k : ℕ} (n e : Fin k → ℕ) (hn : ∀ i, 0 < n i) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i))
    (t : ℝ) (heven : ∀ i, n i % 2 = 0 → 0 < a i t) :
    q t * ∏ i, (if n i % 2 = 1 then oroot (n i) (a i t) else a i t ^ ((1 : ℝ) / n i)) ^ e i =
      ((zetaR (List.ofFn e) (List.ofFn fun i => decide (a i t < 0)) (decide (q t < 0))).toC).re *
        |T t| ^ ((1 : ℝ) / mergeM (List.ofFn n) (List.ofFn e)) := by
  sorry

/-- **C7b-SR-odd.** All `nᵢ` odd: `m` is odd and `mono` is exactly the real `m`-th root of `T` (`ζ = 1`). -/
theorem sign_real_odd {k : ℕ} (n e : Fin k → ℕ) (hodd : ∀ i, n i % 2 = 1) (a : Fin k → ℝ → ℝ) (q T : ℝ → ℝ)
    (hT : ∀ t, T t = q t ^ mergeM (List.ofFn n) (List.ofFn e) *
      ∏ i, a i t ^ (mergeM (List.ofFn n) (List.ofFn e) * e i / n i)) (t : ℝ) :
    q t * ∏ i, oroot (n i) (a i t) ^ e i = oroot (mergeM (List.ofFn n) (List.ofFn e)) (T t) := by
  sorry

end C7bSign
```

```lean
namespace C7bSign
-- merged index
#guard mergeM [2, 2] [1, 1] = 2
#guard mergeM [2, 3] [1, 1] = 6
#guard mergeM [2, 2, 2] [5, 1, 1] = 2
#guard mergeM [3, 9] [2, 3] = 3
-- principal: the lead's case (both negative square roots): ζ = −1
#guard zetaP [2, 2] [1, 1] [true, true] false false = ⟨1⟩
-- both positive: ζ = 1
#guard zetaP [2, 2] [1, 1] [false, false] false false = ⟨0⟩
-- one negative: the product is not real (T < 0): ζ = exp(iπ(1/2 − 1/2)) = 1
#guard zetaP [2, 2] [1, 1] [true, false] false true = ⟨0⟩
-- q < 0
#guard zetaP [2, 2] [1, 1] [false, false] true false = ⟨1⟩
-- mixed indices √(x−1)·∛(x−2) at x < 1: 1/2 + 1/3 − 1/6 = 2/3
#guard zetaP [2, 3] [1, 1] [true, true] false true = ⟨2/3⟩
-- half-integer power (3x+2)^(5/2)·√(1−2x)·√(5x+3) where 3x+2 < 0 and 5x+3 < 0: 5/2 + 1/2 = 3 ≡ 1
#guard zetaP [2, 2, 2] [5, 1, 1] [true, false, true] false false = ⟨1⟩
-- real roots: odd roots of negatives
#guard zetaR [1, 1] [true, true] false = ⟨0⟩
#guard zetaR [1, 2] [true, true] false = ⟨1⟩
#guard zetaR [3] [true] false = ⟨1⟩
#guard zetaR [1] [false] true = ⟨1⟩
#guard zetaR [1, 1] [false, false] false = ⟨0⟩
end C7bSign
```

### 28.40 C7b-1: the merge-first design (2026-12-21, design v1, before the statement draft)

**Shape.** `toXYm e` (problem data, computed) → producer (untrusted: exponent witness `e`, input `inp`) →
`checkSrcM` (trusted, exact) → `integrateMC inp` → `Reads C S X e` (C7a's, unchanged). Nested radicals are out
(lead, 2026-12-21): `toXYm` answers `none` when a radicand contains `exp`/`log`.

**1. Front end `toXYm` (problem data, rule 9c).** The radical atoms `exp(c·log aᵢ)` with `aᵢ ∈ ℚ(x)` non-constant,
grouped by radicand (one base with several exponents is one radical, `nᵢ` = the lcm of the exponents' denominators),
each atom ↦ `rᵢ^(nᵢ c)` (`zpowXY`, so negative powers stay `inv (pow …)`). Problem `XYMProblem := {n : List ℕ,
a : List (Lvl 0), src : SourceM}` (the source in `x` and `r₀ … r_{k−1}`, with C7a's steps for the other
`exp`/`log` nodes and an extra step `log aᵢ` per radical, so `L` is generated as in `bridge3`). Spec lemma
`toXYm_def` (the analogue of `toXY_g0_def`): values `rᵢ ∈ L`, `rᵢ ≠ 0`, `rᵢ^nᵢ = aᵢ(X)`, the steps' laws, and
`src.f`'s value is `e`'s value. Constant radicals (`√3`) and `k = 1` are not `toXYm`'s (`k = 1` is C7a's form 3).

**2. Witness and computed data.**
- Witness: `e : List ℕ`, one exponent per radical (from the producer's cyclic-support test), and `inp`
  (`num : List PQ`, `den : PQ`, as C7a's `inpOf3`).
- Computed from `p` and `e` (never supplied): `m = mergeM n e` (§28.39), `q = ∏_{eᵢ>0} den(aᵢ)`, `T = q^m ∏
  aᵢ^(m eᵢ/nᵢ)` (a polynomial since `eᵢ < nᵢ`), the curve `curveM p e = ⟨m, −T :: 0^(m−1)⟩`, and `w(r) = q·∏ rᵢ^eᵢ`.

**3. Trusted check `checkSrcM p e inp` (exact; no numerics).**
(i) `length e = k`, every `eᵢ < nᵢ`, `m ≥ 2`; (ii) `inp.C = curveM p e`; (iii) `inp.den ≠ 0`; (iv) the identity:
`fracGCm src = some (N, M)` (the source as a fraction over `A = ℚ(x)[r]/(rᵢ^nᵢ − aᵢ)`, reduced basis `r^α`,
`αᵢ < nᵢ`; an inverse of a monomial is `r^(n−1)/a`, the field-level rewrite of §28.39), and
`N·den − M·Σⱼ numⱼ·w(r)^j ≡ 0` in `A` (exponents reduced mod `nᵢ`, each reduction multiplying by `aᵢ`).
An identity in `A` holds for every choice of values with `rᵢ^nᵢ = aᵢ`, so for every branch: no sign anywhere.

**4. Bridge `bridgeM`** (the analogue of `bridge3`, same conclusion: `∃ K` D-stable, `R : AlgReal inp C K`,
`R.gVal = e.eval S X`, descent). Proof plan:
- `w := q(X)·∏ rᵢ^eᵢ`; `w^m = T(X)` by ring arithmetic from `rᵢ^nᵢ = aᵢ` (sign-free).
- `K = C⟮X, w⟯`; D-stable since `w′ = w·(q′/q + Σ eᵢ aᵢ′/(nᵢ aᵢ))` (log-derivative of a monomial; `rᵢ′ = rᵢ aᵢ′/(nᵢ aᵢ)`).
- The tower `K ⊆ L`: first the `rᵢ` (algebraic over `K`: `rᵢ^nᵢ − aᵢ`, `aᵢ ∈ K`; `IsElementaryOver`'s first
  case), then C7a's steps. In `bridge3` `y ∈ K`; here the `rᵢ` need not be (`√x ∉ ℚ(x, √(x(x+1)))`), hence the
  algebraic steps. `top` from `hgen` as in `bridge3`.
- The value: the evaluation `ℚ(x)[r] → L` factors through `A`; (iv) and `M ≠ 0` in `L` (from definedness, as
  `fracGC_eval_def`) give `e.eval = Σ numⱼ w^j / den = R.gVal`.
- Shared with `bridge3`: the descent part factored into a lemma (the plan's refactor); `bridge3`'s signed statement
  unchanged.

**5. Transfer.** `readsM_of_sound` and `integrateMC_readsM`: `toXYm e = some p`, `checkSrcM p e inp = true` ⟹
`Reads C S X e (integrateMC inp)`, the shape of `reads_of_sound`/`runC7a_reads`. `Reads` is C7a's, unchanged.

**6. Reading back in the user's radicals.** The answer is in `(x, w)`; the printer substitutes
`w ↦ q·∏ rᵢ^eᵢ`, so the printed antiderivative is in the user's own radicals and is exact for every choice of
roots (`Reads`; no sign). The sign enters only in a reading that names the branch of `w^m = T` as a root of `T`:
analytic's P3-style real readings, which cite SR′ (§28.39) for `w = sign(q t₀)·|T|^(1/m)` on a gap (and SR-odd
once `∛` lands). A compact display `ζ·T^(1/m)` would use `zetaP`/`zetaR`; not proposed for the first cut.

**7. The primitive-element fallback.** On the spike's data, with nested radicals out, the fallback's marginal
reach is **6 entries** (all `integral`, all degree 4) of 1,236 non-nested ones: the merge decides 1,215 within
60 s and 1,219 within 300 s, merge ∪ fallback 1,221 and 1,225. The 17 non-mergeable: 10 refused (4 dependent, 6
hidden constant), 6 decided by the fallback, 1 at degree 30 (timeout). At degree ≥ 6 it decided 0 of 467. Its cost
beyond the merge: witnesses `F`, `gᵢ`, the identities `F(x, Σ cᵢdᵢrᵢ) ≡ 0` and `gᵢ(y) ≡ rᵢ` in the same `A`,
D-stability through the `gᵢ`, a general monic curve in the bridge, and the linear-algebra producer: about
1,200–2,000 lines. **Proposed: defer it** to the later step with nested radicals (`x = t^q`), where it would also
reach the 32 nested degree-4 entries.

**8. Size (merge-first, no fallback; Lean lines).**

| part | lines |
|---|---|
| `toXYm` + `toXYm_def` (multi-radical `toXY`, `assemble_spec`, `toXY_g0_def`) | 700–1,300 |
| `A`, `fracGCm`, the evaluation lemma | 500–1,000 |
| `checkSrcM`, `curveM` facts | 200–400 |
| `bridgeM` (descent refactor, algebraic steps, log-derivative) | 400–900 |
| sign lemma proofs (SG, SR′, SR-odd, SR; SP/SP2 optional, ~150) | 250–500 |
| producer (cyclic-support test, `inpOfM`) | 300–600 |
| tool wiring and printing (`w ↦ q·∏ rᵢ^eᵢ`) | 300–600 |
| tests | 300–500 |
| trust-base package | 150–300 |
| **total** | **3,100–6,100** (stop at 8,000); fallback +1,200–2,000 |

Expected reach (spike): 1,215 of 1,236 non-nested entries within 60 s, 1,219 within 300 s; refusals 10 (4 dependent:
"simplify first"; 6 hidden constant: the run's own `outOfScope`).

**9. Item 2 rows to test at the draft.** `e = 0` (`m = 1`: rejected by (i)); `eᵢ ≥ nᵢ` (rejected); `den = 0`
(rejected); empty `num` (the zero integrand: accepted, answer `integral 0`); one base with two exponents
(`√x·x^(1/3)`: one radical, `n = 6`); `k = 1` (agrees with C7a's form 3 on the same input); `T` a perfect power
(dependent radicals: reducible curve, the run refuses); a radicand vanishing at an interval's endpoint (SR′ on the
open gap); a forged `inp` (the integrand changed in one coefficient: (iv) rejects); a forged `e` (a wrong exponent:
(ii) or (iv) rejects).

**Lead (2026-12-21).** "Approved: primitive-element fallback deferred to the nested-radical step; C7b's first cut
is merge-only. Draft the Lean statements on that basis (3,100–6,100 lines, stop at 8,000). In the draft: toXYm's
spec: show that grouping radicals with the same base (e.g. √x and ∛x into one x^(1/6)) and the dependent-radical
refusal are both stated, so nothing that should refuse slips through. Item 2: a radical with exponent 0, repeated
identical radicals, and radicands differing only by a constant factor. Test the empty-integrand prediction
(integral 0) rather than leaving it a prediction. Item 8: a forged eᵢ, a wrong m, and a source identity off by a
sign must each fail checkSrcM."

### 28.41 C7b-1: statement draft v1 (2026-12-21, merge-only; checklist)

Draft `~/scratch/adr65/c7b/d1/stmt/Draft.lean` (statements `sorry`; computable definitions), probes `Tests.lean`
(45 `#guard`s), compiled together against the built tree (`lake env lean -DautoImplicit=false`, rc 0, 6.4 s, peak
5.5 GB; only `sorry` warnings). Negative control: two guards flipped give exactly 2 `#guard` failures.

**Definitions (to be signed).** C7b-D0 `MExpr`, `MStep`, `MSource`, `MExpr.eval`, `MDef`; C7b-D1 `radBases`
(grouping), `nodeBases`, `atomsM`, `trM`, `stepNodesM`, `srcStepM`, `isConstQ`, `XYMProblem`, `toXYm`; C7b-D3
`mergeM`, `qM`, `curveTM`, `curveM`; C7b-D4 `AP` and its arithmetic (`apMono`, `apMul`, `apPow`, …), `fracGCm`, `wA`,
`checkSrcM`; C7b-D5 `ProducerM` (untrusted). Trusted: `toXYm` (problem data) and `checkSrcM`; the producer's output
is a witness.

**Statements.** S1 `toXYm_groups` (grouping and scope: radicands pairwise distinct, `≥ 2`, each `nᵢ` the lcm of its
nodes' denominators and `≥ 2`, every non-integer radical node in its base's radical, radicands free of `exp`/`log`,
computed in `ℚ(x)`, not constant); S2 `toXYm_def` (semantics: `rᵢ = E(Lg(bᵢ)/nᵢ)`, `rᵢ ≠ 0`, `rᵢ^nᵢ = aᵢ(X)`, the
steps' laws, the source's value is `e`'s, the generated fields, definedness); S3 `notAbsIrr_of_pow` (dependent
radicals: `T = c·U^d`, `d ≥ 2`, `d ∣ m` ⟹ not in `SC`); S4 `checkSrcM_eval` (trusted check's meaning, for every
`r` with `rᵢ^nᵢ = aᵢ`: `w^m = T`, the source's value is `Σ numⱼ w^j/den`); S5 `bridgeM`; S6 `readsM_of_sound`; S7
`integrateMC_readsM`. The sign lemma: §28.39 (separate frozen draft).

**How the lead's points are met.**
- *Grouping stated:* S1's `Nodup` and lcm conjuncts; guard `e2` (`√x·∛x·√(x+1)` → bases `[x, x+1]`, `n = [6, 2]`).
- *Dependent-radical refusal stated:* the check is an identity in `A`, so a branch-dependent merge is rejected
  (guard `e6`: `√x + √(4x)` with `√(4x) = 2√x`: `checkSrcM` false); an honest merge of dependent radicals gives a
  curve outside `SC` (S3), and the run refuses it (guards `e5` `√x·√(4x)` and `e7` `√(4x²+2)·√(6x²+3)`: `refused`).
  S3 is the direction needed (dependent ⟹ not `SC`); an answer the run gave anyway would still read (S6), so nothing
  unsound can slip through; that the run refuses is tested, not stated (`total` promises nothing outside `SC`).
- *Item 2:* exponent 0 (`e4`: `exp(0·log x)` reads 1, `x` is no radicand); repeated identical radicals (`e3`: one
  radical per base); radicands differing by a constant factor (`e5`, `e6`); also one radical (C7a's: `toXYm` none),
  a constant radical (none), a nested radical (none), `e = 0` (`m = 1`, rejected), `eᵢ ≥ nᵢ` (rejected), too few
  exponents (rejected), `den = 0` (rejected), a trailing zero (rejected); a radicand with a denominator (`e8`: `√(1/x)·√(x+1)`, `q = x`); an index with
  `gcd(nᵢ, eᵢ) > 1` (`e9`); a radical-free integrand with `m = 1` (`e10`, rejected); a short exponent list (`e11`,
  rejected: non-canonical).
- *Empty integrand tested:* `0·√x·√(x+1)` with `num = [0, 0]`: `checkSrcM` true, `integrateMC` answers
  `integral 0` (guard `e0`; the prediction holds).
- *Item 8:* a forged `eᵢ`, a wrong `m`, and a source identity off by a sign each fail `checkSrcM` (guards), and their
  mutants (M1–M5) are caught (table below).

**Checklist.**
1. *Rule 9c.* Problem data computed from `e`: `XYMProblem` (`toXYm`), `m`, `q`, `T`, the curve, `w` (D3), the source
   fraction (`fracGCm`). Witnesses: `ex` (exponents) and `inp` (`num`, `den`), checked by `checkSrcM`. Nothing else
   is supplied.
2. *Degenerate settings:* the rows above, each a `#guard`; zero integrand (accepted, `integral 0`); `m = 1` and
   `eᵢ ≥ nᵢ` (rejected). Characteristic `p`/zero derivation: not applicable to the check (it is over `ℚ(x)`); S2,
   S4–S7 take `CharZero L` as C7a's.
3. *Honest controls:* `e1`, `e0`, `e2`, `e3`, `e4`, `e5`, `e7` pass `checkSrcM`; `e1`'s run answers `integral`.
4. *No unstated signatures:* every trusted definition has S1, S2 or S4; the producer is untrusted (signature only).
5. *Path:* `e1` flows through `toXYm`, `checkSrcM` and `integrateMC` (`integral`); `e5`/`e7` through the refusal.
6. *Stand-ins:* the witnesses `ex` and `inp` in the probes are hand-supplied (the producer is C7b-5's); to be
   re-run with the computed output before C7b's completeness is signed.
7. *Failure sites:* the table below; `check_failure_sites.py` output after it.
8. *Mutation:* below.
9. *Reach through the Lean entry points:* the spike's figures (§28.37) are untrusted estimates (no `checkSrcM`
   then); C7b-5 measures reach through `toXYm`, the producer, `checkSrcM` and `integrateMC`.
10. *Non-vacuity:* `bridgeM` gives a realization (`R : AlgReal inp C K`); failure-site row "no realization exists".
11. *Routing conservativity:* guards: C7a's form-3 example keeps its route (`toXY` and `inpOf3` answer, `toXYm`
    none); `toXY` refuses `e1`, `e5`, `e7` (two radicals), where `toXYm` answers.
12. *Controls non-vacuous:* each forgery differs from the honest `i1` in one place (an exponent, the degree, a sign,
    a coefficient, a power, a trailing zero, the denominator), and `e6`'s merge is the natural wrong one.
13. *`ImplSound`:* not applicable (no level questions).
14. *Statement check in `ci.yml` with `fullsuite.sh`:* at the trust-base package (its own statement file and script).
15. *Generalization keeps hypotheses:* `bridgeM`/`readsM_of_sound`/`integrateMC_readsM` restate `bridge3`/
    `reads_of_sound`/`runC7a_reads` with every hypothesis except `hi : inpOf3 p = some inp` (unused in `bridge3`
    too: "only `checkSrc3` is trusted") and with `toXY`/`checkSrc3` replaced by `toXYm`/`checkSrcM` (+ `ex`).
16. *Adversarial instances:* (a) an exp/log structure whose `Lg(4x) = Lg 4 + Lg x` up to a shift making
    `√(4x) = −2√x`: the merge `√(4x) = 2√x` is not an identity in `A` and `checkSrcM` rejects it (`e6`); S4
    quantifies over every `r` with `rᵢ^nᵢ = aᵢ`, so every branch is covered; (b) forged witnesses: the item-8
    guards; (c) a realization in another field: S6/S7 take any (`Reads` as C7a's).
17. *Section hypotheses:* `scan_omit.py Draft.lean`: no findings (exit 0); every statement states its hypotheses.
18. *`Prop` structures:* none new (`MDef` is a definition, body-pinned at the package).

**Item 8** (`scripts/mutate_common.py mutants.json --strict-listings --root <built tree>`, under `heavy_run.sh` and
`capped.sh 16384`). **First run: 12 of 20 caught, 8 survivors** (M1, M3, M4, M6, M7, M10, M15, M17; `mut.v0.out`).
Resolutions: M1 found a real gap in the tests: with `eᵢ ≥ nᵢ` and a radicand with a denominator, `curveTM`'s `m − k`
truncates and the check (without `eᵢ < nᵢ`) accepts a wrong curve (`√(1/x)·√(x+1)`, `e = (3, 1)`: `w² = x + 1`
accepted, truly `w² = (x+1)/x`); the check has the conjunct, no guard reached it; guard added (`e8`). M3, M4, M6, M7,
M10, M17: each existing guard was rejected for another reason first, or no example exercised the case (every radicand
had denominator 1, every gcd was 1); targeted guards added (`e1` degree 3; `e9` gcd 3; `e1` scaled `T`; `e10` `m = 1`;
`e11` a short exponent list, non-canonical; `e8` honest with `q = x`). M15 (nested radicals admitted): the check was
redundant (`toLvl0` with no atoms fails on any `exp`/`log`), so it was removed from `toXYm` and the mutant dropped; S1
still states the property. **Second run: 19 of 19 caught, exit 0:**
```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (6.1 s, peak 6213 MB)
M1 forged e: exponent range unchecked: 1 #guard failures, 0 other errors -> caught
M2 forged e: w ignores the exponents: 5 #guard failures, 0 other errors -> caught
M3 wrong m: degree of the curve unchecked: 1 #guard failures, 0 other errors -> caught
M4 wrong m: mergeM without the gcd: 1 #guard failures, 0 other errors -> caught
M5 identity off by a sign: 10 #guard failures, 0 other errors -> caught
M6 curve's T unchecked: 1 #guard failures, 0 other errors -> caught
M7 m >= 2 unchecked: 1 #guard failures, 0 other errors -> caught
M8 den != 0 unchecked: 1 #guard failures, 0 other errors -> caught
M9 coefficient count unchecked: 1 #guard failures, 0 other errors -> caught
M10 exponent count unchecked: 1 #guard failures, 0 other errors -> caught
M11 reduction drops the radicand factor: 1 #guard failures, 0 other errors -> caught
M12 grouping: first denominator only: 4 #guard failures, 0 other errors -> caught
M13 grouping off: same base twice: 4 #guard failures, 0 other errors -> caught
M14 constant radicals admitted: 1 #guard failures, 0 other errors -> caught
M16 one radical admitted: 2 #guard failures, 0 other errors -> caught
M17 q forgotten: 1 #guard failures, 0 other errors -> caught
M18 T's exponent k off: 2 #guard failures, 0 other errors -> caught
M19 exponent-0 node of another base dropped: 1 #guard failures, 0 other errors -> caught
M20 radical atom's power ignores n: 2 #guard failures, 0 other errors -> caught
summary: 19 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```
Frozen files: `Draft.v1.lean` (sha256 `1b426168a687ce7c…`), `Tests.v1.lean` (`5b171a56d57f15b3…`), `mutants.json` (`097eb3e2c2179e1d…`).

**Failure sites.**

| failure site | excluded by |
|---|---|
| two radical nodes with the same base read as independent radicals | `toXYm_groups` |
| a nested, constant or single radical given a problem | `toXYm_groups` |
| a radical's index not the lcm of its nodes' denominators | `toXYm_groups` |
| `rᵢ` not a root of its radicand, or not the user's root | `toXYm_def` |
| the source's value is not `e`'s | `toXYm_def` |
| an inverse of zero in the source | `toXYm_def`, `checkSrcM_eval` |
| a forged exponent, a wrong `m` or a wrong curve accepted | `checkSrcM_eval` |
| a merge true on one branch only (`√(4x) = 2√x`) | `checkSrcM_eval` |
| `K = C(x, w)` not `D`-stable | `bridgeM` |
| `L` not elementary over `K` (the `rᵢ` need not lie in `K`) | `bridgeM` |
| no realization exists | `bridgeM` |
| dependent radicals treated as independent | `notAbsIrr_of_pow` |
| an answer about the curve, not about `e` | `readsM_of_sound`, `integrateMC_readsM` |

### 28.42 C7b-1: signed off; amendment v1.1 for the real cube root (2026-12-21)

**Sign-off (lead, 2026-12-21).** "Signed off: C7b-1 statement draft v1 (ADR §28.41, 47b33737a), with one item before
the build: Main now lowers ∛u (real cube root) to u·(u²)^(−1/3). As written, toXYm sees base u², so ∛x·√x (bases x², x)
would be refused as dependent. Have toXYm recognize that lowered pattern as one radical r with r³ = u (the check's
identity holds for every root, the real one included), and state in S2 which realization ∛ nodes get (the real cube
root where u ≠ 0). Guards: ∛x·√x, ∛x·√(x+1), ∛(x−1)·∛(x+1), plus a negative control showing x·(x²)^(−1/3) written by
hand gets the same treatment, or a documented different one. Then start the build (stop at 8,000)."

**The change (v1 → v1.1).** Main's lowering is `cbrtE u = u·exp((−1/3)·log(u²))` (`Tool/Syntax.lean`, outside the
library; restated in the draft as `cbrtE`). New: `cubeBases e` (each `u` with `cbrtE u` a subterm) and `cubeNode?`
(a node `exp(c·log(u²))` of a cube `u` with `3c ∈ ℤ`). A cube radical is a radical of index 3, kind cube
(`XYMProblem.cube`, after the plain ones); its nodes read `(r/u)^(−3c)`, so `cbrtE u` reads `u·(r/u) = r`;
`radBases` skips them. S1: radicals are distinct (base, kind) pairs; a cube entry has index 3 and `cbrtE u ∈ e`;
every `cbrtE u` is a cube radical. S2: a cube radical is `r = u·E(−⅓·Lg(u²))` (from definedness `u² ∈ P`, so
`u ≠ 0`, and `r³ = u³·E(−Lg u²) = u`). New S2c `cube_real`: over `ℝ`, `u ≠ 0`: `u·exp(−⅓·log u²) =
sign u·|u|^(1/3)` (the real cube root) and its cube is `u`. The check is unchanged: its identity in `A` holds for
every root, the real one included.

**Guards (11 new, 56 in all, all pass).** `∛x·√x`: radicals `[x (plain, 2), x (cube, 3)]`, not dependent; `e = (1,
1)`, `m = 6`, `T = x⁵`, check true, the run answers `integral`. `∛x·√(x+1)`: `T = (x+1)³x²`, check true.
`∛(x−1)·∛(x+1)`: two cube radicals, `m = 3`, `T = x² − 1`, check true; a forged exponent `(1, 2)` rejected. Negative
control: `x·(x²)^(−1/3)` written by hand is the same `Expr` as `cbrtE x` (guard `hand == cbrtE .x`) and gets the same
radicals. Documented different treatment: `(x²)^(−1/3)` without the factor `x` is a plain radical of base `x²`, index 3.

**Checks.** Draft and tests compile (rc 0). Mutation (4 new mutants for the cube path), 23 of 23 caught, exit 0:
```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (18.2 s, peak 6217 MB)
M2 forged e: w ignores the exponents: 5 #guard failures, 0 other errors -> caught
M20 radical atom's power ignores n: 2 #guard failures, 0 other errors -> caught
M21 cube roots not recognized: 6 #guard failures, 0 other errors -> caught
M22 cube atom's exponent sign flipped: 3 #guard failures, 0 other errors -> caught
M23 cube nodes also made plain radicals: 6 #guard failures, 0 other errors -> caught
M24 cube atom points at the wrong radical: 2 #guard failures, 0 other errors -> caught
summary: 23 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```
`scan_omit.py`: no findings. Failure sites: unchanged rows (S1/S2 carry the cube conjuncts); re-run below.
Frozen: `Draft.v1.1.lean` (c7773c8234849a26…), `Tests.v1.1.lean` (45339c1082bf1c33…), `mutants.json`
(5b70b32d3522e1d5…).

### 28.43 C7b build: the sign lemma's SP is false as signed (2026-12-21, stop and report)

The sign-lemma sub-agent (`~/scratch/adr65/c7b/build/sign/Sign.lean`) proved SR′, SR-odd, SG, SR and SP2 (no
`sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`; statements verbatim, `verify_stmts.py` six `ok`; the
diff against the pristine copy removes only five `sorry` lines), and found **SP (`sign_principal`, §28.39) false**:
it assumes `q` and `aᵢ` nonzero on `J` but not continuous, so their signs can jump inside `J` while `ζ` is read at
`t₀`. Machine-checked counterexample `sign_principal_counterexample` (compiles; axioms the three): `J = ℝ`, `k = 1`,
`n = 2`, `e = 1`, `a ≡ 1`, `q t = −1` for `t < 0` and `1` otherwise, `t₀ = 0` (`ζ = 1`), `t = −1`: left side `−1`,
right side `1`. Re-checked by me (compile rc 0; `#print axioms` as stated).

Why §28.39's checks missed it: the numerical checks of SP used only continuous `q`, `aᵢ` (intervals between zeros),
so a sign jump inside `J` was never tried (item 16's adversarial instance should have been a discontinuous `q`).
SR′ has `ContinuousOn q J` (added at §28.39 for exactly this reason); SP did not get the same hypothesis.
SP is not on the critical path (analytic: "correct, not used"); nothing else cites it.

Proposed repair (for the lead): SP with `(hqc : ContinuousOn q J) (hac : ∀ i, ContinuousOn (a i) J)` added after
`hq`; its proof is being attempted as a proposal (`SignSPfix.lean`). Alternative: drop SP from the library (SP2 stays).

**Decision (lead, 2026-12-21).** "Drop SP from the library; keep SP2. Record the amended SP (ContinuousOn q J and
ContinuousOn aᵢ J) in ADR §28.43 as a deferred candidate, not signed; stop the sub-agent's proof. Rule-14 record for
the removal. Audit: for each frozen statement in §28.39–§28.41 that takes functions on an interval or set, check that
it either assumes the continuity it needs or holds pointwise without it. Add a discontinuous adversarial instance
(item 16) for each, and report any other statement that fails."

Done: the sub-agent's proof of the amended SP was stopped (not completed). `Risch/C7b/Sign.lean` on `adr65-c7b`
(67ddf72db) has SG, SP2, SR′, SR, SR-odd proved, no `sorry`, and no SP.

**Deferred candidate (not signed).** SP with `(hqc : ContinuousOn q J) (hac : ∀ i, ContinuousOn (a i) J)` inserted
after `hq`, the rest of §28.39's text unchanged. Not proved; not in the library.

**Rule-14 record (a signed statement removed).** Old: SP `sign_principal` (§28.39 v2), signed in the frozen sign
lemma, claimed `mono = ζ·proot m T` on a preconnected `J` with `q`, `aᵢ` nonzero, `ζ` read at `t₀`. New: no SP in
the library. Why: false as signed (counterexample above); not cited by any statement or reading (analytic: "not
used"). No test's expected answer changed (`zetaP` and its guards stay: the printer may use it).

**Audit** (`Test/Adr65C7bSignAudit.lean` on `adr65-c7b`; compiles with the library, rc 0; the three theorems' axioms
`propext`, `Classical.choice`, `Quot.sound`). Statements in §28.39–§28.41 that take functions on a set: **SG** and
**SR′** only. SR, SR-odd, SP2 and `cube_real` are pointwise; S1–S7 (§28.41) take field elements, no functions on
sets.
- SG assumes continuity of the monomial (`hc`) and of the branch (`hWc`), nothing of `q`, `T`, `r` separately.
  Discontinuous instance meeting every hypothesis: a root `r = ±1` jumping at 0 with continuous monomial `r²`: SG
  applies (an `example`). Necessity: `sg_needs_hc` (without `hc`: `k = 0`, `mono = q = ±1` jumping, `W = 1`: false)
  and `sg_needs_hWc` (without `hWc`: `mono = 1`, `W = ±1` jumping: false), both proved.
- SR′ assumes `ContinuousOn q J` (`hqc`) and only pointwise positivity of the `aᵢ`. Discontinuous instance meeting
  every hypothesis: `a = 1` for `t < 0`, `4` otherwise, `q = 1`: SR′ applies (an `example`). Necessity:
  `srp_needs_hqc` (without `hqc`: `q = ±1` jumping, `a ≡ 1`: false; SP's failure), proved.
- SR, SR-odd: pointwise (signs read at `t`); an `example` applies SR-odd at every `t` to a jumping `q = a = ±1`.
**No other statement fails.**

### 28.44 After C7b: the order (lead, 2026-12-21)

Remaining class C items listed for the lead (C7b-0 spike's universe of 1,308): nested `x^(1/q)` (44 entries, via
`x = t^q`), nested towers (24), the primitive-element fallback (6 non-nested, up to ~32 nested degree 4), dependent
radicals (4), constant and hidden-constant radicals (2 + 6), one degree-30 entry; C8 (systems), C6-9 and C6-RT
(optional), S9 (deferred proof), debts (mc-dispatch-slow, timeout-only mutants, FFRed and RelMap0/RelMapK
duplication), the amended SP (deferred candidate).

**Lead (2026-12-21).** "Agreed on the picture. Order: finish C7b (gate, tool wiring, reach through the Lean entry
points); then the parallel M3/M4 dispatch (2026-12-20-mc-dispatch-slow), since it helps every timed-out class C input.
Bring a short design with its size and the measured gain on the timeout entries first. C7c (x = t^q plus the
primitive-element fallback) after that. Items 4–6 not now."

### 28.45 Beyond class C over ℚ: scope and order (lead, 2026-12-21)

Scoping plan (plan only) for algebraic constants (Part 1), symbolic parameters (Part 2), mixed towers (Part 3) and
inverse-trig input (Part 4) given to the lead (printed in the session; the text is kept verbatim in §28.45a below, since the scratch file it was
written to now holds a different plan). Correction found while
answering the lead: the tool answers `eˣ·√x` (`notElementary`), `exp(√x)`, `log(x)/√(1−x²)`, `eˣ/√(1+eˣ)`, `√x·log x`
through `routeExpr6` (the single radical's genus-0 curve parametrized, then v1's run on the tower over `ℚ(t)`); it
refuses `eˣ·√(x³+1)` (genus 1). So Part 3's genus-0 slice exists; what remains is genus `≥ 1` and several radicals.
arcsin/arccos of degree-1 `u` are genus 0: `arcsin u = 2·arctan(u/(1 + √(1 − u²)))` on `(−1, 1)`.

**Lead (2026-12-21).** "Revised order approved: (1) arctan, plus arcsin/arccos at genus 0 (half-angle through
routeExpr6); (2) algebraic constants; (3) symbolic parameters after a spike; (4) the primitive half of (3a); (5) the
exponential half last. All after C7b and the parallel dispatch, with the section-5 and mixed-section extraction first.
README goes to main; I'm forwarding your wording."

**Queued (lead, 2026-12-21).** A route-level completeness statement for `routeExpr6`'s genus-0 single-radical mixed
towers does not exist (the G0 level has `rischG0_ne_unknown` and `rischG0_correct_logTower`, relative to a passing
certificate). "Thanks, clear. Not now. Queue for after C7b and the dispatch: measure, through the Lean entry points,
how often routeExpr6's producer fails to find a parametrization on genus-0 single-radical inputs that toXY accepts
(corpus + mixed sections once extracted), and how often the transformed tower is irregular. If both are rare, the
conditional route-level statement (items 1 and 4) becomes worth building; coverage stays answers-some until then."

**Correction (2026-12-21, after analytic's (4b) measurement and the lead's reconcile).** The scope put arctan first
"because the trig layer already integrates over ℚ(i)". That was wrong. ADR 0018's M2-I (`integrateK`) only checks a
supplied antiderivative over ℚ(i) (answers `integral` or `refused`); ADR 0022 decides only integrands in trig of `q·x`,
by descent to `ℚ(t)`, `t = tan(qx/2)`, so `∫ eˣ·sin x` (a second monomial `eˣ`; `x` not rational in `t`) is outside it;
the tool answers none of the 76 mixed entries. A first draft of the reconcile then proposed building full M2 over `K`
(ADR 0018 F1, 12–20 days); that was also wrong, since F1 predates ADR 0039/0051 (S2b), which made the run generic.
**What exists:** S2b's run `rischK₀E` (`Risch/S2b/Run.lean`) is generic over any char-0 `K₀` with `DecidableEq`
(`ConstSpan` for the tower check `checkTowerS`); B-S2 `rischK₀E_sound` (both answers, every realization over `K₀`) and
B-S3 `rischK₀E_total` (given `TotalE`) are generic; B-S7 `RunParamsE.dyn_total` gives `TotalE` for `dyn F` from a
complete root finder `F` and E2-S1 `dynOrc_sound` (generic). Discharged on `main` at `ℚ` (`ofQ_total`) and `FQ k`
(`dyn_total_FQ`, S2b's headline); nothing on `main` instantiated it at a number field.

**Step 0 probe (lead: "run step 0 now in scratch"; 2026-12-21).** `~/scratch/probe-qi/Probe.lean`, compiled with
`lake env lean` against `adr65-c7b`'s build (main at `77239042e`), 29 s, rc 0. `K₀ = NF Pi`, `Pi = z² + 1` (`Fact`
by `decide +kernel` on `zcertOf`), run `rischK₀E (RunParamsE.dyn (rootSystemNF Pi).toRootFinder) checkTowerS`. Nine
`#guard`s, all pass:
- `integral`: `e^{(1+i)x}`; `eˣ·sin x = (e^{(1+i)x} − e^{(1−i)x})/(2i)` and `eˣ·cos x` on the tower
  `ℚ(i)(x)(e^{(1+i)x})(e^{(1−i)x})`; `x·e^{(1+i)x}` (each certificate checked by `checkTowerIntegralK` inside the run);
- `notElementary`: `e^{ix²}`, `e^{(1+i)x}/x`, `e^{x²}`;
- `invalidTower`: `e^{(2+2i)x}` after `e^{(1+i)x}`; `e^{(1+i)x}` after `eˣ`, `e^{ix}` (the check uses `ℚ(i)`'s
  coordinates).
Totality over `ℚ(i)`, and over every number field, is three lines: `RunParamsE.dyn_total _ (rootSystemNF P).complete
(fun orc h => RunParamsE.dynOrc_sound _ orc h)`, then `rischK₀E_total` with `checkTowerS_regular` gives
`rischK₀E … ≠ .unknown` on every tower; axioms `propext`, `Classical.choice`, `Quot.sound`. Harness control: the same
file with one expectation flipped (`e^{ix²}` expected `integral`) fails at that guard (rc 1).
**So ∫ eˣ·sin x lacks only a front end (trig → complex exponentials over ℚ(i), tower building over `NF P`), real
readings (back-substitution; Rioboo for complex-residue logs) and a tool route.** Totality is not a separate stage.
Per the lead, this path becomes item 4.1, replacing "arctan first"; arcsin/arccos at genus 0 stay early; ownership
is the lead's; C7b's gate, wiring and the dispatch design keep priority. Not built; nothing on a branch.

### 28.45a The scope text of §28.45 (verbatim, as printed 2026-12-21 14:51Z)

Recovered from the session transcript (the version given to the lead; §28.45's corrections and the lead's revised
order supersede it where they differ: arctan is not first, the trig layer does not integrate over ℚ(i), and S2b's
generic run exists). Headings demoted two levels; text otherwise unchanged.

### Scope: class C over algebraic constants, symbolic parameters, mixed towers and inverse trig (plan only)

#### Part 1: algebraic constants (√3, i, 2^(1/4))
- **Constant field.** The run works over a number field K = ℚ[z]/(m) instead of ℚ. ADR 0033's N1–N3 give the field type `NF P`, its checked irreducibility certificate (`checkIrrZ`), and general-curve places over K. N4 and N5 were never built.
- **Front end.** `toXY`/`toXYm` also collect constant radicals. The producer computes a primitive element of ℚ(√3, i, …) and its minimal polynomial, and witnesses each constant's expression in it. A trusted check confirms those identities in ℚ[z]/(m), the same idea as C7b's merge check.
- **The run.** The class C stages become generic in the field: absolute irreducibility over K̄, genus, residues, the log part's constants (ADR 0033's places), and the Hermite and Trager steps over `Poly (NF P)`.
- **The torsion test.** Reduction modulo primes of K: residue fields F_{p^f}, so point counts over extension fields; certificates of non-torsion at two good primes, as over ℚ. This is ADR 0033's N5, which was waiting for a consumer.
- **"Hidden constant" curves** (√(4x²+2)·√(6x²+3), refused today) become absolutely irreducible once √2 or √3 is adjoined. The run should find that field itself: the constant field of the curve's function field, computed from a factorisation over ℚ̄.
- **Honest statement.** `CompleteOn2 (SC over K) integrateMC_K`, and `Reads` with C ⊇ K. An answer says: "for the embedding of K that sends z to this root of m", with the root printed explicitly. Is it for every embedding? Yes for the identity of answers in K, but a real reading has to pick the real embedding. Stated per embedding.
- **Size.** About 6,000–12,000 lines. Generalising the class C stages from ℚ to `NF P` dominates; many are written for `PQ`. The torsion test over F_{p^f} alone is about 1,500–3,000.
- **Corpus.** 78 algebraic entries of `hyp_results.json` (5,309 entries) contain algebraic constants, for example `(x + 1)/(√(x³+1)·(x + 1 + √3))`, `(4x² + 3i·x)^(3/2)` and `√(x⁴ − 4√3x² − 4)`. Add the C7b spike's 2 constant-radical and 6 hidden-constant entries.
- **Typical user inputs.** `1/√(x² + √2)`, `√(x² + i)`, `x/((x + √3)·√(x³ + 1))`, and integrands from rotations or complex substitutions.

#### Part 2: symbolic parameters (constant field ℚ(a, b, …))
- **Constant field.** K₀ = ℚ(a, b, …), already used by ADR 0044's `integrateP` (log-only) and ADR 0073's localisation route.
- **The run.** Class C over ℚ(a, b) needs genus, residues and Hermite/Trager over a rational-function field: generic computations with exceptional values recorded. Each division by a nonzero element of ℚ(a, b) adds its numerator to the exclusion list D, as in ADR 0073.
- **Generic torsion.** A divisor is torsion over ℚ(a, b) only if it stays torsion at every good specialisation. So one good specialisation a₀ ∈ ℚⁿ where it is non-torsion, under certified good-reduction conditions at a₀, proves generic non-torsion. A `notElementary` answer is then generic: "for all a outside a proper Zariski-closed set". Its exceptional set is not computed, only proved proper. Generic torsion (an `integral` answer) needs the torsion relation over ℚ(a, b) itself, checked symbolically.
- **Honest statement.** `integral`: ADR 0073's form, "for every a with d(a) ≠ 0 for each d ∈ D"; zeros of D are not covered (not failures). `notElementary`: "for all a except a proper algebraic subset", plus "and at the certified specialisation a₀". The exceptional set itself is not listed (deciding it is the hard problem). Specialisation lemma: answers over K₀ read at a₀ through the local ring (ADR 0073's LOC-T1–T4).
- **Size.** About 5,000–10,000 lines on top of Part 1's field-generic stages. Without Part 1 it is larger, since the same generalisation from `PQ` is needed, to `QT k`.
- **Corpus.** The corpora we hold are instantiated (`hyp_results.json`: 0 entries with parameters), and `param_entries.json` (490) is log-only, with no radicals. Rubi's algebraic sections (1.1.x, 1.2.x) are parametric at the source (`(a + b x²)^(3/2)`, `x^m/√(a + b xⁿ)`). Their count is unmeasured; the first step would be a parametric algebraic corpus extracted through the Lean entry points.
- **Typical user inputs.** `1/√(a + b x²)`, `x/√(x³ + a)`, `√(x² + a)/x`, `1/(x √(x³ + a x + b))` (genus 1: notElementary generically).

#### Part 3: mixed towers
**(a) Transcendental over algebraic** (eˣ·√x, log(x)/√(1−x²)).
- **Today:** nothing general. v1's `risch` works over ℚ(x) towers only. ADR 0036 (S1) is the transcendental core over an *abstract level*, designed for this, but its later stages (S3/S5: extension over an abstract level) were never built. Class C supplies the algebraic level: curve, genus, residues, Hermite over ℚ(x, y).
- **What it would take:** the level ℚ(x, y) as an ADR 0036 level (canonical form, derivation, equality). The RDE over the function field (Risch's degree bounds at the curve's places; Bronstein 1990, Davenport) and the parametric RDE. The log-derivative problem (is f = u′/u + c·v′ over ℚ(x, y)?), which over a curve is a divisor question: principality and torsion. That is class C's torsion test again, so (a) reuses it.
- **Honest statement:** `CompleteOn` for towers `ℚ(x, y)(θ₁ … θₙ)` with regular steps, `Reads` as in C7a/C7b, `notElementary` through Liouville over the curve.
- **Size:** about 12,000–25,000 lines (the RDE over a function field is the largest single piece in the project's plan).
- **Corpus:** in the corpora we hold, 3 entries (`x·log(√(x+2))`, `x·log(∛(3x+1))`, `log(√((x+1)/x))`), all of which simplify to towers over ℚ(x). The exp/log corpora were filtered to towers over ℚ(x), and `hyp_results.json` has 7 transcendental entries. Rubi's sections 2–3 have mixed entries at the source, but the count is unmeasured.
- **Typical inputs:** `eˣ√x`, `eˣ/√(1 + eˣ)`, `log(x)/√(1 − x²)`, `x·e^(√x)`, `atan`-free physics integrands.

**(b) Algebraic over transcendental** (√(log x), √(1 + eˣ)).
- **Today:** a slice exists. C7a's `toXY` already routes a single radical whose radicand is in ℚ(e^(q₀x)) or ℚ(log x) (`RouteKind.sub`) through the genus-0 substitution and G0 routes. Nothing at genus ≥ 1.
- **Shared with (2):** the curve lives over a rational function field ℚ(θ), and the torsion test needs specialisation θ ↦ θ₀ with good-reduction certificates: the same core as (2)'s generic torsion. **Not shared:** θ is not a constant (θ′ ≠ 0), so residues and the log part live over the differential field ℚ(x, θ), not over constants. That is Bronstein's algebraic case over a tower, which needs (a)'s RDE machinery for the non-constant base.
- **Size:** about 8,000–15,000 lines beyond (2) and (a).
- **Corpus:** 0 in the corpora we hold beyond the `sub` routes' existing entries; unmeasured at Rubi's source.
- **Typical inputs:** `√(log x)/x` (elementary), `1/√(1 + eˣ)`, `√(eˣ − 1)`, `eˣ·√(1 + e^(2x))`.

#### Part 4: inverse-trig input (arctan, arcsin, arccos)
**arctan: close.**
- **Today:** the tool refuses `atan`/`asin`/`acos` (`Tool/Syntax.lean`'s `notYetInputNames`). The trig layer already integrates over the constant field ℚ(i) (ADR 0018's M2I, v1's log towers over ℚ(i)), and `Tool/Rioboo.lean` turns complex log pairs into real arctans.
- **Encoding:** `arctan(u) = (1/(2i))·log((1 + iu)/(1 − iu))`, `u ∈ ℚ(x)`: a log monomial over ℚ(i)(x). The run is unchanged. New are the front-end lowering and a transfer theorem: the answer about the lowered expression is an answer about `arctan(u)`.
- **Real values:** for real `u`, `(1 + iu)/(1 − iu)` has modulus 1 and argument `2·arctan u ∈ (−π, π)`. So the principal `Log` gives exactly `2i·arctan u` at every real `x` where `u` is defined. The integrand needs no branch correction.
  - The answer's θ reads back as `arctan u` exactly.
  - Its other complex logs go through Rioboo for continuous real arctans; the real reading (ADR 0069's jumps, AC-4-style intervals) is extended to the new step kind.
- **Size:** about 1,500–3,000 lines (lowering and its semantics, the transfer, printing, the real reading).
- **Alternative:** arctan as a general primitive monomial over ℚ (`θ′ = u′/(1 + u²)`) needs ADR 0036's `MonoKind.general` (S3/S5, unbuilt): larger. The ℚ(i) route is the close one.

**arcsin, arccos: depend on (3a), but only its primitive half.**
- `θ = arcsin u` has `θ′ = u′/√(1 − u²)` ∈ K = ℚ(x, y), `y² = 1 − u²`: a primitive monomial over a curve's function field. No ℚ(i) is needed if it is taken directly as a primitive.
  - (Through `−i·log(iu + y)` it would be a log over ℚ(i)(x, y) and need (1) as well.)
- Risch's primitive case over K needs no RDE:
  - integration in K (class C's run, exists);
  - limited integration in K (`∫ f = c·θ′ + g′`: class C's run with one prescribed log, a small extension);
  - the monomial check (θ′ has no antiderivative in K: class C answers `notElementary` on θ′);
  - a tower over the curve (ADR 0036's abstract level instantiated at ℚ(x, y)).
- So: confirmed to depend on (3a), on its primitive (log) half only; the exponential half's RDE is not needed. **Size:** about 5,000–10,000 lines.

**Corpus.** 0 integrands with inverse trig in the corpora we hold: the 16 hits in `sympy_crosscheck.json` and the textbook file are in answers, not integrands. Rubi's section 5 (inverse trigonometric functions) is large at the source and unmeasured: extract it through the Lean entry points first.

**Calculus-class examples.**
- arctan: `∫ arctan x dx = x·arctan x − ½·log(1 + x²)`, `∫ arctan(x)/(1 + x²) dx = arctan(x)²/2`, `∫ x·arctan x dx = ((x² + 1)·arctan x − x)/2`, `∫ arctan(1/x) dx`.
- arcsin/arccos: `∫ arcsin x dx = x·arcsin x + √(1 − x²)`, `∫ arcsin(x)/√(1 − x²) dx = arcsin(x)²/2`, `∫ x·arcsin x dx`, `∫ arccos x dx = x·arccos x − √(1 − x²)`.

#### Recommendation
- **arctan (4) first:** small (1,500–3,000), reuses the ℚ(i) run, Rioboo and the real reading, and it is the most common calculus-class gap.
- **Then (1):** measured reach (78 + 8 entries), N5's consumer, and the field-generic refactor of class C's stages that (2), (3) and arcsin/arccos reuse.
- **Then (2), after a measurement spike** (Rubi's parametric algebraic entries through the Lean entry points); (3b) shares its specialisation core.
- **Then the primitive half of (3a), which brings arcsin/arccos (4);** the exponential half (the RDE over a function field) last, after measuring Rubi's mixed sections.
- **Shared risk:** class C's stages are pinned at ℚ; field-generic versions need generalised copies of signed statements (checklist item 15).

### 28.46 C7b: build and trust-base package (2026-12-21, for the lead's sign-off)

**Build** (branch `adr65-c7b`). All signed statements proved by sub-agents, verified by me (statements verbatim by
`verify_stmts.py`; only `sorry` lines replaced; axioms `propext`, `Classical.choice`, `Quot.sound`): `Front.lean`
(S1, S2, S2c), `Check.lean` (S3, S4), `Bridge.lean` (S5–S7), `Sign.lean` (SG, SP2, SR′, SR, SR-odd; SP removed,
§28.43), `Producer.lean` (untrusted: `prodM`, `runC7b`, `runC7bFull`). S1/S2/S2c's statement text is byte-identical
(sha256) in the signed draft, the bridge agent's input and result, the proved front end and the library
(`~/scratch/adr65/c7b/same_text.py`, exit 0); the library's `Bridge.lean` imports the proved `Front.lean`. Full build
of the branch (13,151 jobs) and `check_axioms.sh` (52,647 declarations) passed; `Test/Adr65C7b.lean` (74 guards,
35 s) and `Test/Adr65C7bSignAudit.lean` (3 s) pass; `check_lemma_map.py` passed (532 proved rows); `check_imports.py`
passed after `Sign.lean` imports `Risch.Lint.DroppedHyp` (no linter findings in C7b).

**Two fixes found against the built branch (no statement, definition or proof text changed).** (1) `Front.lean`'s
proof helpers used `′` before the file's `open scoped Differential` (in the scratch concatenation `Defs`' opens were
in scope): the opens added at the file's top (7626c11b2); also found by main building `c7b-wiring` (ADR 0070 §28.21).
(2) In the statement file, `checkSrcM`'s body pin ended `delta …; with_reducible rfl`; against the built library the
body's `match` is the library's own matcher and the copy's a new one, which a reducible comparison does not unfold
(the single-file check shared one matcher). Now `delta …; rfl`: **pinned-check text changed** (the tactic only; the
copied body unchanged); flagged to the lead.

**The package.** `Test/Adr65C7bStatements.lean` (`import Risch`): 13 statement pins (S1–S7, S2c; SG, SP2, SR′, SR,
SR-odd), each a verbatim copy proved by the library theorem, `type_of%` `rfl` and `#same_binders`; body pins for
every definition they name (recursive ones by equations; `trM` by `eq_def`; `checkSrcM`, `apAdd`, `apMul` by
`delta`; `XYMProblem`, `MStep`, `MSource`, `Zeta` by constructor types, `MExpr` by its constructors and `casesOn`),
the producer's contract (`ProducerM`, `type_of% @prodM`, `runC7b`'s body: the run only on inputs passing
`checkSrcM`). `scripts/test_adr65c7b_statements.py`: C7a's driver, logic unchanged (diff: names only), 2 honest and
76 perturbations (22 statement, 54 body), including the ∛ pattern (`cbrtE` −1/3 → 1/3, `cubeBases` matching 1/3,
`cubeNode?` without `3c ∈ ℤ`, the cube atom's sign, S2's cube conjunct), S4 without `hr` and with `w^(m+1)`, S1
without `Nodup`, S3 with `1 ≤ d`, `checkSrcM` without `eᵢ < nᵢ` and without the curve's degree, SR′ without `hqc`, SG
without `hc`. **Against the built library:** the script passed ("2 positive, 76 negative controls", 339 s solo); the
per-error runner: honest clean, all 76 fail at their own comparison line (kinds only `Type mismatch`, `rfl` failed,
`binders differ`; no unknown identifier, parse error or timeout). Wired into `ci.yml`'s statement step and
`fullsuite.sh` (checklist item 14); `run_selftests.py`'s default 900 s limit (339 s solo, ×1.9 gate ratio ≈ 645 s,
72%). Lemma map RISCH-0065-84 (transfer), -85 (sign lemma).

**∛ (lead's point 1).** `toXYm` reads `u·(u²)^(−1/3)` as one radical (cube kind, index 3, `r = u·E(−⅓·Lg u²)`, `r³ = u`;
S1, S2, S2c `cube_real`); guards in `Test/Adr65C7b.lean`: `∛x·√x` (radicals `[x plain 2, x cube 3]`, `m = 6`,
`T = x⁵`, integral), `∛x·√(x+1)` (check true), `∛(x−1)·∛(x+1)` (`m = 3`, `T = x² − 1`, check true; a forged exponent
rejected), the hand-written `x·(x²)^(−1/3)` equal to `cbrtE x` with the same radicals, and `(x²)^(−1/3)` without the
factor `x` a plain radical (documented); the producer's re-runs pass the check on all three. Pinned: `cbrtE`,
`cubeBases`, `cubeNode?`, `atomsM`, S2, S2c; perturbed as listed.

**Reach through the Lean entry points** (`~/scratch/adr65/c7b/reach/`: an exe per entry, the tool's parser and
lowering, then `routeExpr6` with the tool's producers, `toXY`, and `toXYm → prodM → checkSrcM → integrateMC`; 300 s,
6 at a time; the spike's 1,308 entries): **(a) library reach** 1,216 decided within 60 s, 1,220 within 300 s (576
integral, 644 notElementary); 70 outside `toXYm` (nested, constant), 9 no merge, 6 refused (dependent), 2 not read by
the lowering, 1 timeout. **(b) tool reach** (entries `routeExpr6` and C7a do not answer: 768; C7a answers none of the
1,308, `toXY` refuses them): C7b decides 685 within 60 s, 689 within 300 s (45 integral, 644 notElementary). Where
`routeExpr6` and C7b both decide (531), they agree on all. Decided runs: median 102 ms, 90th percentile 611 ms.

## 29. Amendment C7a/C7b: C7 split; C7a's transfer theorem (frozen draft v1, 2026-12-19, for the lead's sign-off)

**Decision (the lead, 2026-12-19, approved in principle; the general-curves session agreed the same day).** Stage C7
(§7; decision (3) of §8) is split:
- **C7a (the main session, now):** typed inputs that name the curve or carry one radical: (1) an explicit curve
  `r(x, y) where F(x, y) = 0`; (2) `RootOf(F)`; (3) exactly one x-dependent radical `p(x)^(k/n)`, `k/n` in lowest terms,
  `p ∈ ℚ(x)`. With the transfer theorem for these forms, the monicity map with its round trip, and ADR 0070 §13's
  printing on the principal branch.
- **C7b (the general-curves session, later):** the general translation (several or nested radicals to one plane model
  by a checked birational map) and the reach measurement on the ~1,300 multi-radical entries. Systems stay in C8.

C7a replaces those parts of C7 and does not duplicate them.

### 29.1 Measured gain (untrusted measurement, 2026-12-19, `~/scratch/c7a/`)

Universe: corpus entries with exactly one polynomial x-dependent radicand, 2,299 of the reach triage's 5,309. The tool
(`f41956996f19`) answers 1,593 of them (1,181 integral, 412 notElementary). Of the 706 it does not answer, 629 convert to
an `AlgInput` (77 have constant radicals such as √3, out of scope over ℚ); on `integrateMC0`, `integrateM2`, `integrateM3`
and `integrateM4` (one process per run, 60 s), some run decides 562 (401 integral, 161 notElementary), with no two runs
disagreeing. 304 of them move from refused or timed out to decided (161 new non-elementarity proofs); 258 the tool
proves to exist but cannot print get an explicit antiderivative (printing not yet measured); 67 stay undecided. The
fastest deciding run: median 0.8 s, 90th percentile 7.2 s, maximum 57.6 s. Hand examples: §13's
`x⁶·y/((1 − x³)(1 + x³))` on `y³ = 1 − x³` integral (M3, M4); `y/x`, `1/y` on `y² = x³ − x` notElementary; three genus-0
`RootOf` inputs integral (`integrateMC0`); `y⁴ + x⁴ = 1` undecided at 60 s; the reducible `y³ + y² − x³ − x²` refused by
every run (a permanent control). Chebyshev's neighbours `x/√(x⁴ + 10x² − 96x + c)`: `integrateM3` decides each in
30–1,747 ms (known debt 2026-12-19-chebyshev-pell).

### 29.2 The general-curves session's points (2026-12-19, through the lead)

1. **Q1, the run's order:** `integrateM3`, `integrateM4` where they do not refuse (their scope tests accept), then
   `integrateMC0`: the order `integrateMC` will use. Optional: try `integrateMC0` when M3/M4 time out on a genus-0
   curve.
2. **Refusals:** `integrateMC0` refuses `.outOfScope` at genus ≥ 1 and on curves its check does not accept. The tool's
   message says that genus ≥ 1 comes later, with no hint about elementarity.
3. **The transfer theorem:** (i) the `AlgInput` is computed from `e` by the front end, never supplied (rule 9c, in
   `checkSrcGC`'s style); (ii) the answer is read back through `Y = a·y`, and the round trip checks the answer as well
   as the integrand; (iii) form 3 takes `k/n` in lowest terms and assumes no irreducibility: reducible curves are
   refused, with `(x²)^(1/2)` as a control; (iv) the reading: "y any root of F; in particular the principal root".
4. **Citations:** only pinned statements: `integrateMC0_sound`, `integrateMC0_refused` (this ADR), `completeOn_M3`
   (ADR 0060), `completeOn_M4` (release statements), and for the germ reading `germ_holds` (ADR 0067). The
   general-curves session checks this at review.

### 29.3 Form 3 first: routed first, every producer bounded

Order in the tool: `integrateExpr`; forms 1–2 go to the class runs only; form 3 tries the routed path (U6) first, then
the class runs when the routed path does not answer; otherwise refused. **Every routed producer gives up fast when it
cannot answer**, so the fallback never costs the time limit (the lead): `hypB`'s Pell search has Mazur's cap (degree 12 on
quartics, applied on `web-width-cheb`); C7a lists each producer's bound with a timing test on an input it cannot answer.

### 29.4 Frozen draft v1: definitions and statements

`~/scratch/c7a/draft/frozen-v1/DraftC7a.lean`, sha256 `ab39195546a0620e2daf4a4b5e74e721cefd013ddaf7ac4fb4e441c494fb1560`,
type-checked against `main` (`lake env lean`, only `sorry` warnings; proofs are the build's).

- **C7a-D1 `inpOf3 : XYProblem → Option AlgInput`** (form 3): computed from `toXY e` (`kind = .g0`; `y = a^(1/n)`, `n` the
  exponent's denominator in lowest terms): the curve ADR 0045's `curveOf p` (`wⁿ = T`, `w = Q·y`, `Q` the radicand's
  denominator: the read-back `Y = a·y` of point 3(ii)), the coefficients by `fracGC` and reduction modulo `wⁿ − T`. An
  untrusted, deterministic body; what is trusted is D2.
- **C7a-D2 `checkSrc3 p inp`:** `inp.C = curveOf p` and `checkSrcGC p ⟨inp.num, inp.den, 0, …⟩` (the integrand equals
  `toXY`'s source modulo `wⁿ − T`; `checkSrcGC` reads no Eisenstein field).
- **C7a-D3 `runC7a inp`:** `integrateM3`; on a refusal `integrateM4`; on a refusal `integrateMC0` (point 1).
- **C7a-D4 `Reads C S X e r`** (as ADR 0045's `gcReads`): `integral a`, a realization inside `L` whose integrand is
  `e.eval S X`, and `a` holds in every realization; `notElementary`, `¬ HasElementaryIntegralAnyConstants L (e.eval S X)`;
  `refused`, nothing.
- **C7a-D5 `monicModel F r`** (forms 1–2): `Y = a(x)·y`, `F̃ = a^(n−1)·F(x, Y/a)`, `r` rewritten in `Y`, with the round
  trip (the rewritten integrand at `Y := a·y` equals `r` modulo `F`; in the tool the answer read back through `Y = a·y`
  is re-checked the same way).
- **C7a-S1 `runC7a_reads`** (the transfer theorem, form 3): under `routeExpr6_sound`'s hypotheses, `toXY e = some p`,
  `inpOf3 p = some inp`, `checkSrc3 p inp = true` ⟹ `Reads C S X e (runC7a inp)`.
- **C7a-S2 `runC7a_sound`:** `(runC7a inp).Holds R` in every realization (from `completeOn_M3.sound`,
  `completeOn_M4.sound`, `integrateMC0_sound`).
- **C7a-S3 `runC7a_germ`:** `GermHolds hY (runC7a inp)` at every branch `Y` at every point (S2 and `germ_holds`).
- **C7a-S4 `runC7a_refused`:** a refusal is `integrateMC0`'s, with `integrateMC0_refused`'s meaning (off
  `SC ∧ genus = 0`).

### 29.5 The reading sentences (the tool's status lines; frozen with the draft)

- **Form 3, `integral`:** "Proved in Lean, for y any root of y³ = 1 − x³, in particular the principal root
  (1 − x³)^(1/3): near each point where the integrand and the formula are defined, the formula's derivative is the
  integrand (--details for the theorem)."
- **Form 3, `notElementary`:** "No elementary formula has this derivative, for y any root of y³ = 1 − x³, in
  particular the principal root (1 − x³)^(1/3): proved in Lean, not a failed search."
- **Forms 1–2:** the same two sentences with "for y any root of F(x, y) = 0" (no principal root is named).
- **Refused at genus ≥ 1:** "Not answered yet: this curve has genus 1 or more, and outside the classes decided so far
  (yⁿ = p(x) and smooth plane curves) such curves come in a later version."
- **Refused, curve not accepted:** "Not answered: y² = x² factors (y = ±x), so it is not a single curve; simplify the
  radical first." (the control `(x²)^(1/2)`).
- The real reading on intervals stays the germ reading (C7a-S3) until the analytic session's interval forms; the
  printed formula is checked numerically and by the round trip (ADR 0070 §24.3).

### 29.6 Estimate and stop

Tool front end and dispatch 600–1,000; the transfer theorem and the bridge 600–1,500; printing of class-run answers
800–1,500; tests 300–600: **2,300–4,600 lines**, stop at 6,000. Open: the 67 undecided entries; how many of the 258
existence-only answers print.

### 29.7 C7a draft v2 signed off (the lead, 2026-12-19), with two amendments

**Signed off:** draft v2 (`~/scratch/c7a/draft/frozen-v2/DraftC7a.lean`, sha256
`53b9188ed3b0c3700560f44dac3cf74a0b06f7ee647ee646c849398ee9f86079`): C7a-S0 `bridge3`, C7a-S1′ `reads_of_sound`, S1–S5
and the reading sentences. The general-curves session reviewed `Reads`, S1–S4 and the citations, and confirmed the
descent: `L = C(x, y)(log a)`, `K = C(x, y)`, by `gc_bridge`'s tower argument (`K ≠ ⊤`).

**v2's changes against v1 (§29.4–§29.5):**
- the statements at `Type` (`L C : Type`), as `completeOn_M3/M4` and `integrateMC0_sound` (review point 1, blocking);
- S0 `bridge3`: `gc_bridge` for an `AlgReal`, without its degree part (`R.y = w = Q·y`), its own lemma, to be pinned
  (point 2);
- S1′ `reads_of_sound`: any answer that holds in every realization reads about `e`, so M3, M4 and `integrateMC0` each
  run with their own time budget and a timeout in one does not stop the next (point 4); `runC7a_reads` its corollary;
- S5 `monic_reads`: forms 1–2's read-back through `Y = a(x)·y` as a theorem (point 3); the tool still re-checks the
  answer's read-back;
- C7a-NV `nonvacuous13` on §13's integrand (the lead's point 2);
- the reading sentences: an antiderivative is proved (near each point where defined), the formula shown is checked
  numerically and by the round trip unless the display checker covers it; the genus ≥ 1 refusal names the decided
  classes with a hedge ("among them yⁿ = p(x) with p(x) squarefree, and smooth plane curves in which y has the full
  degree"); `(x²)^(1/2)` "is |x|" (its curve `y² = x²` factors), the permanent reducible control.

**Amendments at sign-off (recorded here; in v2.1, sha256
`58570372673a93b06b3dfa25b6c8963e776b78008015ffeb9248a225962fd19f`):**
1. `nonvacuous13` states the full conjunction: `∃ F C S X` with every hypothesis of `reads_of_sound` (`hconst`, `hC`,
   `X′ = 1`, `hgen` on the values subfield `F`, `hdef`), via `valField_germ`'s pinned statement (`Test/Adr46Statements.lean`).
2. `Curve` has exactly the fields `n` and `low` (`Risch/GC/Defs.lean`, checked on `main` 2026-12-19), so `checkSrc3`'s
   comparison of `n` and `low` compares the whole curve.

**Pinning (point 5, checked):** `integrateMC0_refused`, `integrateMC0_sound` (`Test/Adr65Statements.lean`), `germ_holds`
(`Test/Adr67Statements.lean`), `completeOn_M3` (`Test/Adr60Statements.lean`), `completeOn_M4`
(`Test/ReleaseStatements.lean`) are text-pinned (each restated and its type compared with the library's).

**The build** (the lead): with checklist items 7 (failure sites) and 8 (the mutation table from the shared harness), the
rule-14 conservativity check (every radical input the routed path answers today keeps its verdict; a flip stops for the
lead), and the stop at 6,000 lines.

### 29.8 C7a's lemmas for AC-4 signed off (the lead, 2026-12-19)

AC-4 part 3 (ADR 0068 §17) cites C7a's form-3 source identity, its curve and its root, and forms 1–2's model and
integrand, as named lemmas. The analytic session confirmed that the list suffices for P3's algebra and asked for two
additions.

**Signed off:** frozen draft `~/scratch/c7a/draft/frozen-ac4/AC4Lemmas.lean`, sha256
`140a28a418fd74a378b0e0ea933314db5bf1187abd35e9def221dda783443ae4`. These are additions to v2.1 (§29.7), in namespace
`Risch.C7a`:
- **(a)** `checkSrc3_quot`: if `checkSrc3` passes, `toXY`'s source `N/M` (with `y` read as `w/Q`) has coefficients in
  `ℚ[x]`, and `num(w)·M(w) − den·N(w) = q·(wⁿ − T)` in `ℚ[x][w]`.
- **(b)** about the curve of form 3:
  - b1 `curveOf_spec`: the curve is `wⁿ − T`, with `T = P·Q^(n−1)`;
  - b2 `curveOf_toPoly`: the same curve as a polynomial in `w` over `ℚ[x]`;
  - b3 `pow_Qy_eq_T`: `(Q·y)ⁿ = T` at any point where `Q ≠ 0` and `yⁿ = P/Q`, in any field of characteristic 0.
- **(c)** `monicModel_spec`: what `monicModel` checked, as identities in `ℚ[x][Y]`:
  - `a = lc_y F ≠ 0`, and the monic curve;
  - `F̃(a·Y) = a^(n−1)·F(Y)`;
  - the scaled numerator;
  - the round trip as an explicit multiple of `F̃`.
- **Addition (1)** `toXY_g0_root`: `toXY_g0_def` with its `y` named as `exp((1/n)·log A)`, where `A` is the radicand
  node. In the germ model this is the principal branch, so AC-4's `W = Q·y` is the principal branch.
- **Addition (2)** `rOfXY_value`: pointwise in any field of characteristic 0, where `F(x, y) = 0`, `r` is defined and
  `rDen(x) ≠ 0`, the user's `r(x, y)` equals `Σ rNumᵢ yⁱ / rDen(x)`. It needs these definitions:
  - `fracXY`: ring operations only, so `r` becomes `A/B` over `ℚ[x][y]`;
  - `checkR`: `rDen ≠ 0` and `B·rNum − rDen·A = q·F` exactly, with `q` a witness;
  - `rOfXY`;
  - `prodR`, which is untrusted.

**Proved before sign-off** (branch `c7a`, `d8b6dd51f`): b1–b3 and (c). Their texts are identical to the frozen draft.

**At sign-off:** add forged-`q` and zero-`rDen` controls for `checkR`, as for `checkSrc3`.

### 29.9 C7a's build: milestone A (2026-12-19)

Branch `c7a` (worktree `~/scratch/wt-c7a-build`). It adds `Risch/C7a/` (Defs, SrcDef, Run, Bridge, Reads, NonVac,
Monic, AC4), three test files, the statement check and its negative control, the `hypK` give-up bound and the
lemma-map rows `RISCH-0065-78..81`. Every signed text (§29.7 v2.1, §29.8) is proved, with axioms `propext`,
`Classical.choice` and `Quot.sound` only.
- **Statement check:** `Test/Adr65C7aStatements.lean` pins 15 theorems and the signed bodies. Its negative control,
  `scripts/test_adr65c7a_statements.py`, was signed off by the lead on 2026-12-19 (`daea36047`). It runs 2 positive
  and 27 negative controls, and every perturbation fails at a comparison.
- **Tests:**
  - `Test/Adr65C7aRun.lean`: form 3, forms 1–2, rule 9d's unreduced inputs, forgeries and honest controls;
  - `Test/Adr65C7aAC4.lean`: `rOfXY`, and `checkR`'s forged-`q` and zero-`rDen` controls;
  - `Test/Adr65C7aHypKCap.lean`: the bound.
- **Producer bound** (step 1, approved): `Tool/Prod/HypK.lean`'s `findUKMaxRows = 56`, in `findUK` and in
  `componentU`. Known debt `2026-12-19-hypk-row-bound`.
- **Changes during the build:**
  - `toXY_g0_def` became a corollary of `toXY_g0_root_u` (addition 1);
  - `k1_def` names its witness;
  - `prodR`'s untrusted body was implemented.
- **Not in milestone A:** the tool's dispatch and output (milestone B, proposed to the main session first), the
  per-run budget and rule 14's conservativity run (step 7).

#### 29.9 item 7: C7a's failure sites

The claims: S1 `runC7a_reads` (and S1′ `reads_of_sound`), S2 `runC7a_sound`, S3 `runC7a_germ`, S4 `runC7a_refused`, S5
`monic_reads`, C7a-NV `nonvacuous13`, and §29.8's lemmas for AC-4. The draft for the check is the concatenation of
C7a's library files, `Risch/C7a/*.lean`. `python3 scripts/check_failure_sites.py <ADR> --section "29.9 item 7" --draft
<concat of Risch/C7a/*.lean>` printed "failure-site check passed (21 rows)", exit 0.

| failure site | excluded by |
|---|---|
| a forged input: the run's curve is not `e`'s (`inp.C ≠ curveOf p`) | `checkSrc3_parts`, `bridge3` |
| the input's integrand is not `e`'s value in the realization (a forged numerator or denominator) | `bridge3`, `fracGC_eval_def`, `checkSrc3_quot` |
| an inverse in `toXY`'s source has a zero argument at the realization (the source is undefined there) | `toXY_g0_def`, `fracGC_eval_def`, `tr_def`, `assemble_def` |
| the curve is reducible, so `gc_bridge`'s independence of `1, …, wⁿ⁻¹` fails | `fracGC_eval_def`, `bridge3` |
| the realization's `y` is not a root of `curveOf p` (`w = Q·y` with `wⁿ ≠ T`) | `bridge3`, `pow_Qy_eq_T` |
| `K = C(x, y)` is not stable under the derivation, or not generated by `x, w` over the constants | `bridge3` |
| an elementary antiderivative in `L` (with `log a` or new constants) does not descend to `K` | `bridge3`, `reads_of_sound` |
| an answer holds in every realization of `inp` but says nothing about `e` | `reads_of_sound`, `runC7a_reads` |
| milestone 3 or 4 answers wrongly where it does not refuse | `runC7a_sound`, `runC7a_reads` |
| both milestones refuse and `integrateMC0` answers outside its class | `runC7a_sound`, `runC7a_refused` |
| a refusal whose reason claims something false | `runC7a_refused` |
| an answer that does not hold for an analytic branch of the curve (the germ reading) | `runC7a_germ` |
| an unreduced input (`num.length > C.n`) answers differently from the reduced one | `runC7a_sound`, `runC7a_reads` |
| no realization exists, so every reading is vacuous (checklist item 10) | `nonvacuous13` |
| forms 1–2: `a(x) = 0` in the realization, so `Y = a·y` loses `y` | `eval₂_ne_zero_of_deriv_one`, `monic_reads` |
| forms 1–2: `monicModel`'s untrusted body gives a wrong curve or integrand | `monic_reads`, `monicModel_spec`, `toPolyY_yreduce` |
| forms 1–2: the rewritten integrand at `Y = a·y` is not `r(x, y)` | `monic_reads`, `monicModel_spec`, `eval₂_of_yreduce_zero` |
| forms 1–2: the user's `r(x, y)` is not `Σ rNumᵢ yⁱ / rDen` at a point where `F = 0` (`prodR` untrusted) | `rOfXY_value`, `fracXY_eval` |
| AC-4: the root `toXY` picks is not the principal branch `exp((1/n)·log A)` | `toXY_g0_root`, `toXY_g0_root_u` |
| AC-4: the source identity holds only over `ℚ(x)`, so it cannot be read at a real point | `checkSrc3_quot`, `fracGC_lifts`, `dvd_of_wZero` |
| AC-4: `(Q·y)ⁿ ≠ T` at a point where `Q ≠ 0` | `pow_Qy_eq_T`, `curveOf_toPoly` |

#### 29.9 item 8: C7a's mutation table

The run was `python3 scripts/mutate_common.py ~/scratch/c7a/item8/mutants.json --root ~/scratch/wt-c7a-build
--strict-listings --timeout 1200`, exit 0 (`~/scratch/c7a/item8/run2.out`).
- **The draft** is the library files `Risch/C7a/{Defs,SrcDef,Bridge,Run,Reads,Monic,AC4}.lean` (rule 10), with 56
  proofs sorried in the executable phase.
- **The tests** are `Test/Adr65C7aRun.lean` and `Test/Adr65C7aAC4.lean`.
- **The first run** (exit 1) left 10 survivors:
  - six were caught after new guards (M1, M5, M7, M10, M12, M15; commit `8d5e0af48`);
  - four are listed as equivalent, with reasons in the spec. M4: `integrateM4` falls back to `integrateM3` outside
    class P, and both are complete on S3, so only the form of an answer can change; the order is pinned by the body
    pin. M8, M9: `monicBody`'s output always passes the round trip and `rDen ≠ 0`. M19: `prodR`'s output always passes
    `checkR`. Each of these checks is what a proof reads instead of an untrusted body or producer (rule 9c).
- **Summary lines:**
  - BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (122.9 s, peak 5834 MB)
  - summary: 17 caught, 4 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
  - BASE (proofs on): 0 #guard failures, 0 other errors (112.1 s, peak 5933 MB)
  - proofs-on summary: 3 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []

| mutant | change | `#guard` failures | other errors | verdict |
|---|---|---|---|---|
| M1 | checkSrc3: no comparison of n | 1 | 0 | caught |
| M2 | checkSrc3: no comparison of low | 1 | 0 | caught |
| M3 | checkSrc3: no source check | 4 | 0 | caught |
| M4 | runC7a: milestone 3 skipped | 0 | 0 | equivalent (reason in the spec) |
| M5 | runC7a: milestone 4 skipped | 1 | 0 | caught |
| M6 | runC7a: no genus-0 run | 5 | 0 | caught |
| M7 | monicModel: no a ≠ 0 | 1 | 0 | caught |
| M8 | monicModel: no round trip | 0 | 0 | equivalent (reason in the spec) |
| M9 | monicModel: no rDen ≠ 0 | 0 | 0 | equivalent (reason in the spec) |
| M10 | monicModel: no 3 ≤ F.length | 1 | 0 | caught |
| M11 | monicLow: exponent n − i | 3 | 0 | caught |
| M12 | scaledNum: exponent m + 1 − i | 1 | 0 | caught |
| M13 | roundTrip: the integrand's term dropped | 15 | 0 | caught |
| M14 | fracXY: inv without the swap | 4 | 0 | caught |
| M15 | fracXY: neg without the sign | 1 | 0 | caught |
| M16 | lpow: 0th power [0] | 8 | 0 | caught |
| M17 | checkR: no rDen ≠ 0 | 1 | 0 | caught |
| M18 | checkR: q compared without F | 3 | 0 | caught |
| M19 | rOfXY: no check | 0 | 0 | equivalent (reason in the spec) |
| M20 | fracXY: y read as 1 | 4 | 0 | caught |
| M21 | prodR (untrusted): q dropped | 4 | 0 | caught |
| P1 | Reads: notElementary without the negation | 0 | 1 | caught (proofs on) |
| P2 | Reads: a refusal reads False | 0 | 1 | caught (proofs on) |
| P3 | XYDef: inv without the nonzero argument | 0 | 8 | caught (proofs on) |

### 29.10 C7a's build: milestone B, the tool (2026-12-19)

The lead approved milestone B on 2026-12-19 with three conditions:
- until AC-4's P3 merges, a C7a answer prints only the germ reading, plus "The interval reading is unavailable" where
  `ac4GapsOf` gives none;
- the reducible refusal prints its factorization only after multiplying it back exactly;
- the change to `Tool/Run.lean` and coverage is announced to the main session first. It was.

Branch `c7a-b`, from `origin/main` `27a5f81e9`:
- `c5afe15ee`: form 3 in the tool (`Tool/C7a.lean`), and its hook in `runCoreD`'s `.report` branch, before
  `m3Refusal?`;
- `56aa467fb`: forms 1–2 (`r where F = 0`, `RootOf`) in `run`, and the coverage entries.

A printed integral passes `DispCheck`, `displayOk` and `unicodeOk` like every other displayed answer. μ of degree 1 or 2
is printed. μ of degree ≥ 3, and any integral on a typed curve (forms 1–2, which have no display check yet), is reported
as "proved, not printed" (§29.5).

#### 29.10 rule 14: changed test expectations

None of these changes is a flip between `integral` and `notElementary`. All four are in `Test/Adr70U6.lean`.

| input | old answer | new answer | why |
|---|---|---|---|
| `x^6/((1-x^3)^(2/3)*(1+x^3))` | not answered: "Not available from typed input yet… (milestone 3)" (elliptic, `y³ = 1 − x³`) | not answered: proved, not printed (`C7a.notPrinted`, route `runC7a`) | C7a proves an integral, but its μ has degree 3 |
| `1/(x^5+1)^(1/3)` | not answered: the same milestone-3 text (genus 4) | `notElementary`, route `runC7a` | `runC7a_reads` |
| `1/(x^2+1)^(1/3)` | not answered: the same milestone-3 text (an elliptic curve) | `notElementary`, route `runC7a` | `runC7a_reads` |
| `1/((x^3+1)*(x^2+1)^2)^(1/3)` | not answered: `Explain.absentRoute` (outside milestone 3's scope check) | not answered: `C7a.genusRefusal` (§29.5) | `genusMC ≥ 1`, and every class run refuses it |

`Test/Adr70U6.lean` went from 10 s to 72–91 s. One of its milestone-3 runs is interpreted (87 s alone). It is below
`run_tests.py`'s 300 s default.

All tool tests pass: every `Test/Adr70*.lean` and `Test/Adr65C7a*.lean` file, 45 files, `fail=0`, 142 s on 8 jobs, peak
6000 MB. New: `Test/Adr65C7aTool.lean` (21 s), which covers:
- printed answers, and the `notElementary` and reducible sentences, for every form;
- rule 9d's unreduced inputs;
- negative controls;
- checklist item 11.

#### 29.10 rule 14: conservativity run

The run compares the old CLI (`origin/main` `27a5f81e9`) with the new one (`c7a-b`) on every entry of the expression
corpus. There are 2,299 entries, run with `certirisch --json --time-limit 60`. The data and the script are in
`~/scratch/c7a/cons/` (`cons.py`, `cons.json`).
- **No flip.**
- **All 1,594 answered entries are unchanged** (1,182 integral, 412 `notElementary`): the same verdict, antiderivative
  and route.

The 705 entries main does not answer:

| old | new | entries |
|---|---|---|
| refused | `notElementary` (route `runC7a`) | 157 |
| refused | integral, printed (route `runC7a`) | 64 |
| refused | proved, not printed (route `runC7a`) | 79 |
| refused | C7a refusal (genus, reducible, other) | 38 |
| refused (0.1 s) | **time limit (60 s)** | 20 |
| unchanged: unsupported (`integrateExpr` 262, other 61), refused (`runE`) 14, time limit 8, needs input 2 | | 347 |

So 221 entries are newly answered. On the 338 entries that take route `runC7a`, the time is median 1.1 s, p90 13.3 s and
max 42.7 s.

**The 20 new time limits** are a regression in kind: a fast refusal became a 60 s wait for no answer. They are mostly
classical pseudo-elliptic integrands, where milestones 3 and 4 run past the time limit:
- `1.1.2.3:241`, `:244`;
- `1.1.2.4:1599–1603` and `:1614–1618` (the family of `1/((1 − x²)^(1/3)·(x² + 3))`);
- `1.1.2.4:1637`, `:1638`, `:1691`, `:1692` (`(2 − 3x²)^(1/4 or 3/4)·(4 − 3x²)`);
- `1.1.3.3:255` (`1/((x⁴ + 1)^(1/4)·(x⁴ + 2))`);
- `1.1.3.4:423` (`x/(√(1 − x³)·(4 − x³))`);
- `1.1.3.8:1229`;
- `1.2.1.2:1153` (`1/((x + 1)·(x² + 1)^(1/6))`).

The remedy is the lead's decision. It is open.

### 29.11 Milestone B, continued: the per-run budget and the per-gap reading lines (2026-12-19)

**The lead (2026-12-19), verbatim:**

```
(a): give C7a its own child budget of ~45 s, falling back to main's old
refusal text on timeout; tell main first since it touches Tool/Run.lean.
Also: (1) record a known-debt entry for the 20 (they're classical
elementary pseudo-elliptic integrals, so the goal is answering them),
and profile one (e.g. 1/((1−x²)^(1/3)·(x²+3))): which milestone and
which step (prime search, order search, principal test, residues)
takes the time; (2) the fallback text should say the input was tried
and ran out of time, not imply it's out of scope. Then add the per-gap
reading lines (P3 is on main), merge main, pre-flight, and the gate.
```

and, before it: "AC-4 P3 is on main (402158d): real_reading_form3, notElementary_form3, real_reading_form12. You can now
add the per-gap reading lines to milestone B ("On (a, b): …" and "y is not real on (a, b)"), citing these theorems.
Bring the final sentences with the build."

#### 29.11 the per-run budget

- **How it works** (`bbc994104`):
  - The CLI's child first runs `run s (probe := true)`. That run stops just before `runC7a` and returns the verdict
    `pending`.
  - A pending input goes to a grandchild (`--internal-c7a`), which runs the whole `run s`. It gets at most 3/4 of
    `--time-limit`, which is 45 s of the default 60 s.
  - Past that budget, the answer is `c7aTimeOutcome`: kind `timeLimit`, route `runC7a`, and the hint to raise
    `--time-limit` (the budget scales with it).
  - The grandchild is in the child's process group, so the parent's `Child.kill` (on the time limit or Ctrl-C) ends
    it too.
  - Every input that does not reach the class runs is answered by the probing run itself. With `--time-limit 0` there
    is no budget. Nested runs (the special answers at parameter values) are not probed: they stay under the overall
    limit.
- **The fallback text.** The lead's condition (2) says the text must not imply the input is out of scope. Main's old
  refusal texts ("Not available from typed input yet … until the planned front end (C7) is built") are now false, so
  they are not reused. The fallback is: "This integral was tried: CertiRisch's runs for algebraic integrands take this
  input, but they did not finish within 45 s. Some integrals take longer: try --time-limit 300."
- **Main was told first**, through the lead: `~/scratch/c7a/budget-for-main.md`. The note also records a fact about
  the existing code: when the parent is killed from outside (SIGTERM), its `setsid` child is orphaned.
- **Checks:**
  - `Test/Adr65C7aTool.lean`: the probe on all three forms, honest controls (the probing run's answer equals the full
    run's), and the timeout text with its hint;
  - `scripts/check_still_working.py` on the new binary: all 7 cases and the negative control pass;
  - by hand (`~/scratch/c7a/budget/ctrlc.py`), Ctrl-C during a budgeted run: exit 130, "Stopped.", and no process
    left.

**Rule 14 again, after the budget** (`~/scratch/c7a/cons/cons2.py`, `cons2.json`; built from the merge with `main`).
The 358 entries that took route `runC7a` or newly timed out in §29.10's run were run again with the new CLI, with
`--time-limit 60` (budget 45 s) and 8 jobs.
- No verdict, antiderivative or route changed, and there was no flip:
  - 157 `notElementary`, 64 integrals, 79 proved but not printed, and 38 refusals, as before;
  - the 20 slow entries now end at 45.1 s with the new text, instead of 60 s.
- The slowest answer kept took 43.8 s. That is close to the budget, so a slower or busier host could turn it into a
  time limit. Such a change is not a flip, and the hint to raise `--time-limit` applies to it.

#### 29.11 the per-gap reading lines (the final sentences)

AC-4's P3 (ADR 0068 §17.9–§17.11, on main at `402158d`) ties the run's branch to the user's `y`. Each gap that
`ac4GapsOf` computes gets one line, and the tool checks the cited theorem's hypotheses before it prints the line
(`Tool/C7a.lean`: `gapLines3`, `gapLines12`). Each line cites its theorem as a reading under `--details`: `rP3Form3`,
`rP3NE` or `rP3Form12`. In the sentences:
- `(a, b)` is the gap. A rational end is printed exactly: a point cell, or a rational root with a small denominator
  inside an open cell, checked to be a root of `E`. An irrational end is printed to four decimals, as the tool's
  excluded points are (`−1.4142…`). An open end is `−∞` or `∞`.
- `R` is the principal root, as in §29.5.
- `C` is the curve as the user typed it.

| when | the line | cites |
|---|---|---|
| form 3, `integral`, `a > 0` at the gap's sample, every `c(ρ)` real | "On (a, b), where y = R is real: proved in Lean that the answer, read with real logarithms log\|u\|, is an antiderivative of the integrand there, up to one constant, away from the points where the answer is undefined." | `real_reading_form3` (P3-3) |
| the same, some `c(ρ)` possibly not real | "On (a, b), where y = R is real: proved in Lean that the answer, read with real logarithms log\|u\| and continuous arguments, is an antiderivative of the integrand there, up to a constant that can change only where the answer is undefined, and then only by a sum of integer multiples of 2π·Im c (c the logarithms' coefficients)." | P3-3 |
| form 3, `notElementary`, `a > 0` at the sample | "On (a, b), where y = R is real: no function elementary on that interval has the integrand as its derivative there (proved in Lean)." | `notElementary_form3` (P3-3N) |
| form 3, `a < 0` at the sample | "y is not real on (a, b)." | a fact (ADR 0068 §17.5; F10) |
| forms 1–2, `integral`, `a_F ≠ 0` on the gap, `k ≥ 1` real roots of `F(sample, ·)` | "On (a, b), along the real branch y of C: …" (`k = 1`) or "On (a, b), along each of the k real branches y of C: …", then the same text as the two form-3 `integral` lines | `real_reading_form12` (P3-12) |
| forms 1–2, `integral`, no real root at the sample | "y is not real on (a, b)." | a fact (§17.9 F13) |
| forms 1–2, `a_F` not shown nonzero on the gap | "On (a, b): no interval reading (the leading coefficient of C in y vanishes there)." | none |
| forms 1–2, `notElementary` | no per-gap line: the germ reading only. P3 has no theorem for this case. | none |
| `ac4GapsOf` gives `none` | "The interval reading is unavailable for this input." (as before) | none |

**The checked hypotheses:**
- P3-3 and P3-3N's `hpos`: `a(sample) > 0`, exactly over `ℚ`.
- P3-12's `haF`, that `a_F ≠ 0` on the gap: `lcNonzeroOn`. On an open rational interval `(L, U)` containing the gap,
  the number of real roots of `a_F` must equal the number of real roots of `γ = gcd(a_F, E)` in the two end cells.
  Each end cell holds exactly one root of `E`, and that root is not in the gap. So when the counts agree, every root
  of `a_F` near the gap is an end root of the gap. When they differ, no reading is claimed.
- P3-12's `hc`, a real root at the sample: Sturm counts the roots of `F(sample, ·)` (`RealRoots.countReal`).
  Separability on the gap keeps the number of real branches constant there.
- **"One constant":** `realCoeffs`. Every block's `μ` has only real roots (Sturm), or its `c`s are constant in `z`.
  Then `realJumpLattice` is `0`, so `F − realAlgFn` is a single constant on the gap minus `exclAlg`. Otherwise the
  sentence names the jumps.

**What the user sees.** A `notElementary` or printed `integral` answer shows the lines in plain text. A "proved, not
printed" answer (`unsupported`) shows main's refusal sentence in plain text; the lines are in `--details` and the JSON
`notes`. This is main's rendering, unchanged.

**Examples** (`Test/Adr65C7aTool.lean`, exact strings):
- `1/(x^5+1)^(1/3)`: "y is not real on (−∞, −1)." and "On (−1, ∞), where y = (x⁵ + 1)^(1/3) is real: no function
  elementary …";
- `1/((x^2-2)*(x^2-2)^(1/3))`: "y is not real on (−1.4142…, 1.4142…).";
- `y/x where x*y^2 = 1` (`a_F = x`, with `0` an end of the gap): "y is not real on (−∞, 0)." and "On (0, ∞), along
  each of the 2 real branches y of x·y² = 1: proved in Lean …".

**Negative controls:**
- `lcNonzeroOn` with a root of `a_F` inside the gap `(0, ∞)` is refused, whether the gap's end is a point cell or an
  open cell around 0. It is accepted for the same `a_F` on `(−∞, 0)`, and for `a_F = E = x`, which share their root.
- `realCoeffs` on a block over `z² + 1` whose `c` depends on `z` is `false`. It is `true` over `z² − 2`, and for a `c`
  constant in `z`.
- Typed `notElementary` has no per-gap line.

#### 29.11 the profile of the 20 (the lead's item (1))

`1/((1 − x²)^(1/3)·(x² + 3))`, compiled (`~/scratch/c7a/prof`): `superM1` holds on `y³ = 1 − x²`, so milestone 3 runs
milestone 2. `integrateM3` answers **integral** in 339 s. The residue polynomial `z⁶ + 1/27648` is irreducible: a
residue field of degree 6.

| step | time |
|---|---|
| `psiOf` | 2.9 s |
| the residues: `resDivNFC`, six divisors over the degree-6 field | 5.2 s |
| **the prime search** `primeRBS` (p = 31) | 17 ms |
| **the order search** `ordRedK` (orders 1, 1, 1, 1, 3, 1) | 32 ms |
| `supportNK` (4 places, precision 32) | 10.7 s |
| **the principal tests** `prinOfK` (six divisors, all principal) | 4.9, 72.0, 5.7, 6.1, 37.2, 4.7 s: **130.5 s** |
| `logBlocks` | 0.1 s |
| **`remBlocks`** (the integrand minus the log terms' derivatives, traced over the field by `ldTr`) | **124.5 s** |
| `bReduce`, `ratPart2`, `solveRest2` | < 0.1 s |

The two steps that take the time are the principal tests and `remBlocks`. Both runs were diagnostics, outside the gate
lock: the first's total was 339 s, the second's 264 s. Known debt `2026-12-19-c7a-pseudoelliptic-time` records this,
with the suggested fixes:
- share the linear algebra over the one support across the six principal tests;
- compute each block's trace once per factor, or modulo primes.

### 29.12 The pseudo-elliptic speed-ups (2026-12-20; branch `c7a-speed`)

**The lead (2026-12-20), verbatim:**

> Approved: proved @[csimp] versions of the principality test's column building (series expanded once per
> place, shared across unknowns and divisors) and remBlocks' matrix (entries computed once into an array), in new
> files, with import lines added to Run2.lean only. Include a test comparing compiled outputs with the original
> definitions on sample inputs, and a control. If a faster determinant needs a real proof against Matrix.det, come
> back to me first. Then measure the 20 and the 43.8 s case.

**Inside the two steps** (before the change; `1/((1 − x²)^(1/3)·(x² + 3))`, compiled, `~/scratch/c7a/prof`):
- `prinOfK`, divisor 1 (27 unknowns): the 27 columns 64.0 s, `kernelF` 0.25 s, `invOfK` 1.4 s,
  `checkPrinRest` 5.3 s. One `condAllK` call on the zero element alone took 2.0–2.7 s: each call re-expanded
  the places' `y`-powers.
- `remBlocks`: `zInv` (one column of the 6×6 adjugate) 72.9, 27.2 and 15.4 s, and the determinant 13.5, 5.2 and
  3.0 s, for the three nonconstant terms; the traces under 0.5 s. `zMat` is a function, so every read of an entry
  by `Matrix.det` recomputed `(zʲ·N) mod μ`.

**Built** (no signed text changed; `Run2.lean` gains two `import` lines only):
- `Risch/AlgC/M2/RB/PrinKFast.lean`: `@[csimp] prinOfK_eq_F : @prinOfK = @prinOfKF`. `prinOfKF` expands each
  place's `y`-powers once (`supPre`) for the row count and every column (`condAllK_eq`).
- `Risch/AlgC/M2/RB/RemFast.lean`: `@[csimp] remBlocks_eq_F : @remBlocks = @remBlocksF`. `ldTrF` computes the
  columns `(zʲ·N) mod μ` once into an array (`zCols`, `zMat_eq_cols`); the determinant is still Mathlib's.
- **Not built: sharing across divisors.** A `@[csimp]` acts only on code compiled after it is imported, and
  `rbFactor`, which calls `prinOfK` once per divisor, is itself in `Run2.lean`; sharing the expansions across
  divisors needs a `@[csimp]` on a caller of `rbFactor` and so an import line in a file other than `Run2.lean`.
  It would save about 1.3 s per divisor (`supPre`, below).
- `Test/Adr65C7aFast.lean` (73 s, peak 4.58 GB): verbatim copies of the signed bodies (`prinOfKOrig`,
  `remBlocksOrig`, each `= the signed definition` by `rfl`) against the compiled fast code, on every divisor and
  log block that R-B builds for `1/(x·(x²+1)^(1/3))` (two divisors with 6 unknowns, both principal; a residue
  factor of degree 2) and `1/((x−2)·(x²+1)^(1/3))` (three divisors, one not principal, so the `none` answer); every
  column compared too. Controls: the `y`-powers reversed, and the columns shifted by one power of `z`, each shown
  to differ from the signed body on the same samples; a wrong shape is rejected by the check's own reading. Both
  runs answer as with the old build (`integral`, 3 blocks; `notElementary`; old build: 0.9 s and 1.5 s).
- Also passed: `Test/Adr58BB3Statements.lean`, `Test/Adr58BB4Statements.lean` (the signed statements),
  `Test/Adr58BB5Unreduced.lean` (rule 9d), `Test/Adr65C7aTool.lean`; full `lake build` (12977 jobs).

**After** (same example, `~/scratch/c7a/prof2`): `remBlocks` 124.5 → 2.6 s; the six principal tests 130.5 → 51.2 s
(3.7, 23.1, 3.4, 3.5, 14.0, 3.5 s). Inside divisor 1: `supPre` 1.3 s, the row count 0.3 s, the 27 columns 16.2 s
(0.6 s each: one dense truncated product per place), `invOfK` 1.3 s, `checkPrinRest` 4.5 s. Milestone 3's
R-B path on this example: psiOf 3.0 s, `resDivNFC` 5.1 s, `supportNK` 10.8 s, principal tests 51.2 s, remainder
2.6 s: about 76 s (before: 264–339 s).

**The 20 and the slowest kept answers** (`~/scratch/c7a/cons/cons3.py`, the CLI with both `@[csimp]`s, 60 s limit,
45 s budget, one at a time under the gate lock):
- **1 of the 20 now finishes within the budget:** `1.1.2.3:244` `1/((3 − x²)·(x² + 1)^(1/3))`, refused
  (`unsupported`) in 30.2 s. It is not answered. The other **19 still end at the budget** (45.07–45.11 s).
- **The 43.8 s case** (`1.2.2.3:650`, `notElementary`): 41.65 s, margin 3.35 s (was 1.19 s).
- The next four slowest kept answers (`unsupported`): 39.2–41.0 s (were 42.7–43.3 s).

### 29.14 The planned showcase for typed-curve printing (the lead, 2026-12-20)

**The lead (2026-12-20), verbatim:**

> When typed-curve printing lands, propose 1–2 showcase examples in the where syntax with a short, verifiable
> elementary answer (e.g. on the nodal cubic y² = x²(x+1), or an exact derivative on a curve whose y isn't a single
> radical), for the page/tutorial.

> Record the showcase candidates in the repository, not just scratch: add them to ADR 0065 §29 (or the known-debt
> entry for typed-curve printing) as the planned showcase once typed printing lands, highlighting
> `y where y^5 + y = x` (the Bring radical: y not expressible by radicals, integral 5y⁶/6 + y²/2) as the lead example,
> with the lead's note (2026-12-20). Docs-only merge.

**Status today.** Typed-curve answers that are `integral` are proved but not printed: `typedOutcome?` withholds every
one ("the display check for a typed curve is not built yet"). Each candidate below is answered `integral` by the CLI
today (main plus the C7a speed-up branch, 2026-12-20), and is withheld for that reason. Each expected answer was checked
by hand and in SymPy (untrusted): its derivative along the curve equals the integrand. When typed printing lands, the
showcase is whatever the tool prints, after `DispCheck` and the round trip, compared with the answer below.

**The lead example: the Bring radical.** `y where y^5 + y = x`. Here y is not expressible by radicals. From
x = y⁵ + y, dx = (5y⁴ + 1) dy, so ∫ y dx = ∫ (5y⁵ + y) dy = **5y⁶/6 + y²/2**. Check: d/dx (5y⁶/6 + y²/2) =
(5y⁵ + y)·y′ = y(5y⁴ + 1)·1/(5y⁴ + 1) = y.

**Other candidates:**
- `1/y where y^2 = x^2*(x+1)` (the nodal cubic): **log|(y − x)/(y + x)|**. With y = x√(x + 1), this is
  log|(√(x+1) − 1)/(√(x+1) + 1)|, the familiar antiderivative of 1/(x√(x + 1)).
- `x/y where y^2 = x^2*(x+1)`: **2y/x** (that is, 2√(x + 1)).
- `y where y^3 + y = x`: **3y⁴/4 + y²/2** (dx = (3y² + 1) dy).
- `1/(3*y^2 + 1) where y^3 + y = x`: **y** (the integrand is dy/dx: an exact derivative).

### 29.15 C7a's switch to class C's full run (the lead, 2026-12-20)

**The lead (2026-12-20), verbatim:**

> The class C headline is on main (9c8b7d6): integrateMC with completeOn_MC. Swap it into the tool in place of
> integrateMC0 in runC7a's last step (C6c-7's S6 says wherever runC7a answers, integrateMC gives the same answer, so no
> existing answer changes; confirm with a conservativity run). Genus ≥ 1 singular curves then get decided. Update the
> transfer/reading citations, coverage.json ("genus 1 and higher in progress" → decided), and tests. For the release
> after Preview.2.

**The change (branch `c7a-mc`).**

- **C7a-D3 `runC7a`**, signed text (§29.7): the last step `Risch.GC.C6c.integrateMC0 inp` becomes
  `Risch.GC.C6c7.integrateMCc inp` (C6c-7-D1: `integrateMC0` at genus 0, `integrateMC1` otherwise). Nothing else in
  the body changes, so `runC7a` is now C6c-7-D2 `integrateMC` by definition (`runC7a_eq_integrateMC`, by unfolding).
  The body pin in `Test/Adr65C7aStatements.lean` is updated to the new body. That is the only change to pinned text.
  The negative-control script's row label now reads "M3, M4, MCc; MC0 until §29.15"; its logic is unchanged. The
  script passes: 2 positive and 27 negative controls.
- **The signed statements S1–S4 are unchanged; only their proofs change.**
  - S2 `runC7a_sound` now follows from `completeOn_MC.sound`.
  - S4 `runC7a_refused` (meaning for `SC ∧ genus = 0`) follows from `completeOn_MC.refused_meaning` (meaning for
    `SC`). `outOfScope` claims `¬ SC`, which implies `¬ (SC ∧ genus = 0)`; the other three reasons do not depend on
    the scope.
  - S1 `runC7a_reads` and S3 `runC7a_germ` are unchanged, since they rest on S2.
  - The citations in `Risch/C7a/Run.lean`'s header now name `completeOn_MC`.
- **S4′ `runC7a_refused_SC`** (new, unpinned): a refusal's reason is true of the input for `SC`, at every genus. It
  is the stronger form that the tool's refusal text uses.
- **C6c-7's S6 `integrateMC_eq_runC7a`**: same statement, now proved by unfolding. Its original proof is kept as
  `new_eq_old` in `Test/Adr65C7aMC.lean`, against `runC7aOld`, a verbatim copy of the body signed at §29.7. So the
  switch's own argument stays machine-checked: wherever the old run answered, the new run gives the same answer
  (checklist item 11). The file's guards:
  - two genus-1 inputs outside milestones 3 and 4 (`y³ − y = x²`, C6c-7's `Ib1` and `Ib2`) were refused by the old
    body and are decided by the new one;
  - milestone 3 (`y² = x³ + 1`), milestone 4 (`y³ + xy + x³ + 1 = 0`) and genus 0 (`y² = x² + 1`) answer as before;
  - `y² + x² = 0` (not absolutely irreducible) is still refused.

  Negative control (scratch): with the copy's last step changed to `integrateMCc`, the two "old body refused" guards
  fail. The file takes 12 s.

**The tool** (`Tool/C7a.lean`; no change to the main session's files).

- `runC7a` is called as before, so the swap reaches both form 3 and forms 1–2 with no dispatch change.
- An `outOfScope` refusal used to print `genusRefusal`, which said genus ≥ 1 curves "come in a later version". After
  the switch that text is no longer true. It now prints `scopeRefusal`: the curve is not a single curve over ℂ (S4′;
  the tool's inputs have a nonzero denominator and a valid curve). `genusRefusal` is removed.
- On the probes, the new genus ≥ 1 answers take 0.2–0.4 s each.

**Changed expectations (rule 14).** No flip between `integral` and `notElementary`; every change is from a refusal.

| test | input | before | after |
|---|---|---|---|
| `Test/Adr70U6.lean` | `1/((x^3+1)*(x^2+1)^2)^(1/3)` (genus ≥ 1, class K2) | notAnswered, `genusRefusal` | `notElementary`, route `runC7a` |
| `Test/Adr65C6c7.lean` (6) | `runC7a Ib1`, `runC7a Ib2` (`y³ − y = x²`) | refused (kind 2) | integral, notElementary (= `integrateMC`) |
| `Test/Adr65C7aTool.lean` (new) | `1/(3*y^2 - 1) where y^3 - y = x^2` | (refused, genus ≥ 1) | `notElementary` |
| `Test/Adr65C7aTool.lean` (new) | `1/y where y^2 = x^2*(x^3+1)` (singular, genus 1) | (refused, genus ≥ 1) | proved, not printed |
| `Test/Adr65C7aTool.lean`, `Test/Adr70U6.lean` (new) | `1/y where y^2 + x^2 = 0`, `1/(-x^2)^(1/2)` | refused, `otherRefusal` | refused, `scopeRefusal` |

**coverage.json**, as asked:

- Class `singular`: the library theorem is `Risch.GC.C6c7.completeOn_MC` (was `integrateMC0_sound` and
  `integrateMC0_refused`), with the note "every genus".
- The tool status changes from `decides-conditional` (banner condition "genus 0") to `decides`, with the condition
  "within the time limit; some proved integrals are not printed yet".
- Class `algebraic`: the notes say class C's run decides at every genus, and only a curve that is not a single curve
  over ℂ is refused.
- The README's generated coverage block is regenerated.
- `Test/Adr70Coverage.lean`:
  - class C now appears in the Decides line of the banner and of the summary, with no conditional line;
  - the missing-condition control and the conditional banner line are kept, run on a manifest where class C is made
    conditional, so they are not vacuous.
- `Test/Adr70CoverageNames.lean` imports `Risch.GC.C6c7.Main`. Both files pass.

**Not changed (for the lead).** The README's prose still describes class C as genus 0 only, with genus ≥ 1 in progress,
at lines 93–96, 102, 160, 183, 303, 312 (the theorem table) and 406. They are outside this request and are listed here
instead.

**Conservativity run** (rule 14, item 11; untrusted, correctness mode, no lock): the old CLI (main 9c8b7d6's code, `runC7a` with `integrateMC0`) and the new (`c7a-mc`) on the 2,299 radical entries
of `today-f4195699.json` and 29 typed inputs (the tool tests' typed examples, §29.14's showcase candidates, genus ≥ 1
singular curves, an off-`SC` curve), 60 s limit, 8 jobs (`~/scratch/c7a/mc/consmc.py`, `consmc.json`). Result: 2,328
inputs; **2,324 identical** (verdict, kind and antiderivative); **0 answers changed**; 4 gained; 0 errors:
  - three typed inputs refused before (genus ≥ 1, outside milestones 3 and 4), decided now in 0.18–0.25 s:
    `1/(3*y^2 - 1) where y^3 - y = x^2` and `1/y where y^3 = x^2*(x^4+1)` notElementary,
    `(8*x + 18*x^3*y - 12*x*y^2)/(27*x^4-4) where y^3 - y = x^2` integral (proved, not printed: typed);
  - `1.1.2.4:1655` timeLimit → proved, not printed at 44.95 s: a milestone-3 answer at the 45 s budget's edge under 8
    parallel jobs (§29.11's 43.8 s class), timing, not the switch.

No radical entry of the corpus was refused for its genus before, so the corpus gains nothing from the switch; its gains
are typed inputs (none in the corpus, §29.14).

### 29.16 Printing typed curves' answers: step 1, and the twelve genus-0 μ (the lead, 2026-12-20)

**The lead (2026-12-20), verbatim:**

> Census and plan approved, in your order: step 1 (typed printing via y's real branches, Sturm-isolated, with DispCheck
> along each branch and the round trip), then step 2 (sums over roots), reusing the existing RootSums compact form and
> its checks where possible. Before step 2, check cheaply whether the 12 genus-0 μ's split into quadratics over ℚ(√d);
> if so, print those without a root sum. #515/#1707 stay withheld. Both steps for the release after Preview.2.

**The census it approves** (`~/scratch/c7a/census`, 2026-12-20). All 79 form-3 answers of §29.11 that are proved but
not printed are integral.
- **77 need a sum over the roots of μ.** The printer takes μ of degree 1 or 2 only. The largest degrees are:
  - 3 for 46 entries (milestone 3, genus 1);
  - 4 for 19 entries (milestone 3, genus 1);
  - 4 for 12 entries (genus-0 run, Rubi 1.2.1.9 #785–815).
- **2 have every μ of degree ≤ 2 but fail the numeric check and the round trip:** #515 and #1707, whose radicand
  `−3x² − 1` is negative for every real x.
- The corpus has no typed inputs.

**Step 1, built (branch `c7a-typedprint`, stacked on `c7a-mc`).** Everything is in the tool and untrusted; no change
to the main session's files.

- **The answer, printed in `x` and `y`.** `answerInT` is given the run's answer rewritten from `Y = a_F·y` into `y`.
  `scaleAnt` multiplies the coefficient of `Yⁱ` by `a_Fⁱ`, which is exact, so on `x·y² = 1` the answer prints
  `−2·y`, not `−2·(x·y)/x`.
  - It is rendered with a placeholder for `y`, which is then written `y`. A placeholder left anywhere blocks printing.
  - Only typed answers get `tidy`: constants folded, and negative addends printed as subtractions.
  - The main session's headline already adds `, where F` after an integral's formula.
- **The checks** (`Tool/C7aPrint.lean`). A formula is printed only if all three pass:
  - `branchCheck`: at rational sample points `t`, the real roots of `F(t, ·)` are isolated by Sturm sequences over ℚ
    (`RealRoots.realRoots`, to 1e-12). Points where two roots lie within 1e-6 are left out. Each branch is followed
    to `t ± h` by Newton's method. The formula's central difference along the branch must match the integrand at
    every branch point where both are defined, with at least three such points.
  - `displayOkXY`: the round trip against the exact form at the same points.
  - the Unicode check.
- **`RootOf` inputs** stay proved but not printed, with the hint to write `r where F = 0` (`rootOfNotPrinted`).
- **`answerInT`, which form 3 shares:**
  - in the real-roots quadratic case, zero parts and `log 1` are left out, and a part that does not depend on the
    root becomes one term whose coefficient is the trace `2c₀ + 2p·c₁`;
  - in the complex case, `log 1` is left out.
- **Tests.** `Test/Adr65C7aTypedPrint.lean` (51 s) pins:
  - §29.14's showcase: the Bring radical `(5/6)*x*y - (1/3)*y^2` (equal to 5y⁶/6 + y²/2 on the curve); the nodal
    cubic's `log|(-(1/2)*x - 1)/x + y/x^2|` and `2*y/x`; `y³ + y = x`'s `y` and `1/(3y² + 1)` → `y`;
  - the non-monic `x·y² = 1`, and a singular genus-1 curve.

  Its negative controls (rules 9, 9b):
  - a forgery right on one branch only, `(2/3)·x·|y|` on `y² = x`;
  - a wrong coefficient, and a constant multiple of the right answer;
  - a different exact form;
  - a curve with no real points, where nothing passes.

**Changed expectations (rule 14).** No flip between `integral` and `notElementary`.

| test | input | before | after |
|---|---|---|---|
| `Test/Adr65C7aTool.lean` | `x*RootOf(y^3 - x - 1)` | proved, not printed (`notPrinted`) | proved, not printed (`rootOfNotPrinted`) |
| `Test/Adr65C7aTool.lean` | `1/y where y^2 = x^2*(x^3+1)` | proved, not printed (§29.15) | integral, printed |

**Display comparison** (untrusted, correctness mode, no lock; `~/scratch/c7a/tp/dispcmp.py`). The CLIs of `c7a-mc`
and `c7a-typedprint` were run on the 395 entries that take route `runC7a` or time out in §29.15's run (366 corpus
entries, 29 typed inputs), with a 60 s limit and 8 jobs. **344 are identical and 51 differ:**
- 12 typed inputs go from proved-not-printed to printed (§29.14's showcase among them);
- 38 corpus answers keep their verdict and their display loses the zero parts, for example #514:
  `(0 + 0*(0 + (sqrt(6)/12)))*log(1 + 0*(0 + (sqrt(6)/12))) − …` becomes
  `(sqrt(6)/24)*log|…| + …`. Each new display passed the numeric check and the round trip;
- #1699 went from timeLimit to `notElementary`. Printing cannot change a `notElementary` verdict, so this is timing
  near the 45 s budget, with the two CLIs run side by side under 8 jobs.

No answer printed before is withheld now.

**The twelve genus-0 μ (before step 2).** The genus-0 run's μ of degree 4 for the 12 entries #785–815 were read off
the run (`~/scratch/c7a/tp/Mu.lean`).
- Each is biquadratic, `z⁴ + b·z² + c`, with `b < 0`, `c > 0` and `D = b² − 4c > 0`.
- None of `c`, `D` and `c·D` is a rational square, so the Galois group is D₄.
- So each splits into quadratics only over ℚ(√D), as `(z² − r₁)(z² − r₂)` with `r = (−b ± √D)/2 > 0`. It does not
  split over ℚ(√c). Its four roots are real, the nested radicals `±√((−b ± √D)/2)`.
- Printing these without a root sum therefore needs the quadratic printer over ℚ(√D) (coefficients `α + β√D`) rather
  than over ℚ. This is planned as the first part of step 2, before the general sums over roots.

**Not printed after both steps:** #515 and #1707, whose radicand is negative everywhere, stay withheld.

### 29.17 Printing step 2: sums over the roots of μ (2026-12-21; branch `c7a-rootsum`)

**The lead (2026-12-20), verbatim** (§29.16 has the approval of the plan):

> Target for the speed-ups and root-sum printing: the Rubi entries that the library answers and FriCAS doesn't (main
> is writing a note; the list includes 1.1.2.3:241/244/247/248/271/275/496/497, 1.1.3.8:1229,
> 1.2.1.2:1106/1127/1130/3828/3836, 1.3.2:1877). Measure after each step how many the tool answers and prints within
> the time limit; these are the Preview.3 showcase for "computes what FriCAS can't".

**Built** (untrusted display; no change to the main session's files):
- `Tool/C7aRootSum.lean` (new). A block whose `μ` has degree 3 or more is printed as
  `Σ_{P(α) = 0} (C(α))*log(U(α))`, in the tool's root-sum notation (`rootSumText`): `P` is `μ` scaled to integer
  coefficients, and `C` and `U`'s coefficients are reduced modulo `μ` (the same values at its roots). A term whose
  coefficient is `0` modulo `μ` is left out.
- **The check reads the printed text back** (`C7aRootSum.check`). `sumsOf` splits the display into its explicit part
  and its sums and parses each piece again: `P` and `C` exactly, as polynomials in `α`; `U` as a source tree. At the
  sample points, the explicit part's derivative plus `Re Σ_α C(α)·U′(α)/U(α)` over the complex roots of `P`
  (Durand–Kerner) must equal the integrand, and the imaginary part must vanish (both to `1e-5·(1 + |f|)`; at least
  three points, none failing). Derivatives are central differences with Richardson's extrapolation, at two step sizes;
  a point where the two disagree is ill-conditioned in doubles and is skipped.
  - Why the skip: on 1.1.2.3:244 at `x = 1.73`, `U(α)` for the real root `α ≈ −0.182` is `1.2·10⁻⁸` after
    cancellation, and doubles give 88.767, 88.781 or 91.69 for the derivative as the step shrinks, against the
    integrand's 88.7794. The formula itself is right there: at 40 digits (mpmath, untrusted) its derivative is
    88.7793934170473, as is the integrand. A wrong formula is wrong at every step size, so it still fails.
- `Tool/C7a.lean`: `answerInT`'s `skipHigh` leaves those blocks out of the explicit part; `printWithSums` joins the
  two and requires the check on both the display and the exact form, and the round trip and the Unicode check on the
  explicit part; `form3?` tries it before "proved, not printed". The note under the answer says how many of `P`'s roots
  are real (`sumLine`).
- **Not built yet:** typed curves (`r where F = 0`) with `μ` of degree 3 or more (the check needs `y` along each real
  branch, as step 1's `branchCheck`); the twelve genus-0 biquadratic `μ` written with nested radicals over `ℚ(√D)`
  (§29.16): they are printed as sums for now.

**Tests.** `Test/Adr65C7aRootSum.lean` (20 s):
- printed: 1.2.1.2:1106 (exact display) and 1.1.2.3:247 (`μ` of degree 3, with the note under the sum);
- the check on a hand-written sum, `∫ 1/(x³ − 2) dx = Σ_{α³ − 2 = 0} (α/6)·log(x − α)`, alone and after an explicit
  part;
- negative controls (rules 9, 9b), each near the honest sum: a wrong coefficient (`1/5`), a wrong polynomial
  (`α³ − 3`), a wrong argument (`x + α`), a wrong explicit part (`x³` for `x²`), text after the sum, a constant
  polynomial, and a display with no sum.

**Changed expectations (rule 14).** No flip between `integral` and `notElementary`.

| test | input | before | after |
|---|---|---|---|
| `Test/Adr70U6.lean` | `x^6/((1-x^3)^(2/3)*(1+x^3))` | proved, not printed (`notPrinted`) | integral, printed with `Σ_{108α³ − 1 = 0}` |

**The lead's 15 entries** (`~/scratch/c7a/fricas15.py`, the CLI, default 60 s limit and 45 s C7a budget, one at a time
under the gate lock):

| build | printed | proved, not printed | time limit |
|---|---|---|---|
| Preview.2 (the FriCAS note, 300 s limit) | 3 | 10 | 2 |
| main `248385607` (speed-ups, typed printing) | 3 | 10 | 2 |
| `c7a-rootsum` (this step) | **13** | 0 | 2 |

- Printed with a sum: `μ` of degree 3 (247, 248, 1106, 3828, 3836, 1877), 4 (271, 496, 497) and 6 (244, at 28.7 s,
  the slowest). 271 also has two quadratic blocks, printed with arctangents as before. 275, 1127 and 1130 print as
  before.
- At the time limit: 241 (263 s on the pre-speed-up code) and 1229 (64 s): they need the run to be faster, not the
  printer.

**Display comparison** (untrusted, correctness mode, no lock; `~/scratch/c7a/rs/dispcmp.py`, 8 jobs, 60 s limit). The
CLIs of main (`248385607`) and `c7a-rootsum` were run on §29.16's 395 entries (route `runC7a` or timed out in §29.15's
run):
- 317 identical; **no flip** between `integral` and `notElementary`; **no display that main prints changed**;
- 75 proved, not printed → printed with a sum (of §29.16's census of 77 needing a sum: the other two are timing, below);
- 2 time limit → printed (1.1.2.4:1724, 1725): timing near the budget under the parallel run;
- 1 proved, not printed → time limit (1.1.2.4:1656): timing. Alone it prints in 40.7 s (main's build took 42.9 s to
  reach "proved, not printed"), near the 45 s budget, and the parallel run pushed it over;
- still proved, not printed: #515 and #1707 (radicand never real, withheld as §29.16 planned) and one typed input
  (`typed:23`, `1/y where y^3 + x*y + x^3 + 1 = 0`). **Correction (2026-12-21):** this line first said `typed:23`
  needs a sum on a typed curve. It does not: its two blocks both have `μ` of degree 2. Step 1's checks refuse its
  explicit display (5,189 characters, polynomials of degree 12 in `x`): both the branch check and the round trip in
  `x` and `y` fail (`~/scratch/c7a/rs/P5.lean`). Whether that is ill-conditioning in doubles or a wrong display has not
  been investigated.

**Coverage and README.** `coverage.json`'s class C condition and the README's typed-input bullet and "In progress"
line now say that sums of degree 3 or more are printed with `Σ` for one radical, and not yet on a typed curve or for
`RootOf`. The README's generated block was regenerated (`certirisch --coverage-markdown`).

#### 29.17a The lead's answers (2026-12-21): six points, typed-curve sums

**The lead (2026-12-21), verbatim:**

> 1. Before gating: the check must require at least k accepted points (say k = 6, spread over the interval) after
>    skipping ill-conditioned ones; with fewer, don't print ("proved, not printed"). Add a negative control: a wrong
>    formula where every point disagrees between step sizes must not print. Then gate c7a-rootsum.
> 2. Σ is enough for the 12 genus-0 μ's for now; nested radicals over ℚ(√D) later, as polish.
> 3. Next: typed-curve sums, following y along each real branch as in step 1.
> 4. 241/1229: no more speed work for now; keep them in the measurement. Note 1656's near-budget timing in §29.17,
>    and make sure no test depends on it finishing within 45 s.
>
> Later: printed root sums should go through ADR 0074's checker once it covers them, so they're proved rather than
> checked numerically. Main owns that wiring.

**1. Six points, spread.** `C7aRootSum.classify` sorts the sample points into accepted, failed and skipped (as before:
skipped when the two step sizes disagree; a point where the integrand or a piece is undefined is in none). `check`
now requires no failed point, at least `minGood = 6` accepted points, and `spreadOk`: the accepted points span (largest
minus smallest) at least half of what the defined points (accepted, failed or skipped) span. It was: at least 3
accepted, none failed. One radical's printer passes it 32 points (`SelfCheck.candidates` and 22 more in
`[−1.84, 1.84]`).
- **Why relative, not absolute.** A first version required the accepted points to span at least 1. On the display
  comparison (rs3 = `c477db482` against that version, the 395 entries, 8 jobs) it refused four entries that printed
  before, 1.1.3.4:880, 881, 901 and 902. Their exact forms write the root as `exp((1/3)*log(1 − x³))` beside
  `log(x³)`, so they are defined only on `(0, 1)`: 880's has 7 accepted points there (`0.21` to `0.94`), none failed,
  one skipped, spanning `0.73`. An absolute spread cannot be met on a short interval; a relative one still refuses
  accepted points bunched in one part while the rest are skipped, which is what the rule guards against. With
  `spreadOk` the four print again, with the same displays as before.
- Controls in `Test/Adr65C7aRootSum.lean`: a wrong sum (coefficient `10¹²·α` for `α/6`) whose derivative disagrees
  between the step sizes at every point: `classify` shows all 10 points skipped and none failed, so the count alone
  rejects it; the honest sum on 5 spread points (all accepted: rejected by the count); six accepted points in
  `[0.1, 0.6]` with defined points at `−3.7` and `6.9` (rejected by `spreadOk`); the honest sum on 6 spread points,
  and 880's exact form on the 32 points (every accepted point in `(0, 1)`), pass.

Effect on the display comparison (`~/scratch/c7a/rs/dispcmp3.py`: rs3 = `c477db482` against the final build, the
395 entries, 8 jobs, 60 s limit, correctness mode): **all 395 identical** (verdict, kind and display), so the stricter
check refuses nothing that §29.17 printed. In the first version's comparison, 1.1.2.4:1724 and 1725 timed out on the new side, and run alone under load both
builds timed out on them (45.2 s); here both print on both sides: they are near the 45 s budget, like 1656.

**3. Typed-curve sums (built).** `C7a.printTypedWithSums`: in `typedOutcome?`, when step 1's `printTyped` gives no
display, the blocks with `μ` of degree 3 or more are printed as `Σ_{P(α) = 0} (C(α))*log(U(α))` in `x` and `y` (the
run's `Y = a_F·y` rewritten in `y`, as `printTyped`), after the explicit part. The check is
`C7aRootSum.checkXY`: at step 1's branch points (`C7aPrint.branchPoints`: real roots of `F(t, ·)` Sturm-isolated,
away from branch points), `y` is followed by Newton's method to `t ± h/2` and `t ± h`, and the derivative along the
branch (the explicit part plus `Σ_α C(α)·ΔU/(2h·U)` over the complex roots of `P`, each extrapolated) is taken at the
two step sizes; skipped, accepted and failed as in `classify`, with the same six points and `spreadOk` (in `x`). Both forms must
pass it, and the explicit part the round trip in `x` and `y` and the Unicode check. The note under the answer says how
many of `P`'s roots are real (`sumLine`). `RootOf(…)` inputs are still not printed.
- `Test/Adr65C7aRootSumTyped.lean` (30 s): the typed forms of 1106 (`y³ = 27x² + 4`, exact display) and 247
  (`y³ = 1 − x²`, with the note) print; negative controls on 1106's sum: a wrong coefficient (`α/4`), a wrong
  polynomial (`431α³ − 1`), `−y` for `y` in the argument, the honest sum against `1/((3x + 2)·y²)`, and the
  `10¹²·α` sum skipped at every branch point (none accepted, none failed).
- The comparison's typed entries had none needing a sum (`typed:23` above), so the corpus count does not change.

**4. 1.1.2.4:1656's timing.** `1/(x^3*(3*x^2 - 2)*(3*x^2 - 1)^(1/4))` prints alone in 40.7 s, 4.3 s under the 45 s C7a
budget, and timed out in the 8-job comparison. No test names it (`grep` for `1656` and for its radicand over
`Test/`, `scripts/`, `Tool/`, `coverage.json` and the README: no match), so no test depends on its finishing within
45 s.

**The lead's 15 entries again** (`fricas15.py`, under the gate lock, the final build merged with main `3e6735134`):
13 printed, 2 at the time limit (241, 1229; no speed work for now, item 4), as before; 244 at 30.2 s is the slowest
printed. (None of the 15 is a typed curve, so step 3 does not change this count.)

**2 and later.** The twelve genus-0 biquadratic `μ` stay printed as sums (nested radicals over `ℚ(√D)` are later
polish). Printed sums are checked numerically, not proved; routing them through ADR 0074's checker is the main
session's.

**Coverage and README.** `coverage.json`'s condition: "a sum over the roots of a polynomial of degree 3 or more is
printed with Σ, after a numeric check over its complex roots (on a typed curve, along each real branch); some proved
integrals are not printed yet (RootOf inputs)". The README's typed-input bullet says the same, and its "In progress"
line now names only `RootOf(…)` input; the generated block was regenerated.

### 29.17b Step 1's checks with the two-step rule; typed:23 (2026-12-21; branch `c7a-twostep`)

**typed:23** (`1/y where y^3 + x*y + x^3 + 1 = 0`; §29.17's correction: blocks `[(2, 2), (2, 2)]`, no sum needed,
not printed). The lead asked whether its 5,189-character display is rejected for precision or because it is wrong
(report only). **It is correct and rejected for precision.** At 60 digits (`mpmath`, `~/scratch/c7a/t23/hp.py`), at
all 18 branch points over the samples, the display's derivative along the branch is `1/y` to a relative `5.1·10⁻⁵³`,
and the display equals its exact form to `9.2·10⁻⁴⁵`. In doubles (`dbl.py`) its degree-12 polynomials cancel
away from the origin: right near it (`x = −0.93`, `0.37`), off in the 11th digit at `1.73`, value `−1.685` for
`−2.340` at `6.9`, and central differences `49.76` for `−0.262` at `4.13` and `5300.6` for `−0.152` at `6.9`. So step
1's branch check (one step size) and round trip failed on rounding, not on a printer bug.

**The lead (2026-12-21), verbatim:**

> Low priority, after the speed profiling: apply the two-step-size skip (with the ≥ 6-point, relative-spread rules)
> to step 1's branch check and its exact-form comparison, for consistency; negative controls as in step 2. Report
> typed:23's outcome and any other entry whose printing changes.

and, on the exact-form comparison: "the shifted-point comparison for the exact-form check sounds right; include a
negative control for it."

**Built** (`Tool/C7aPrint.lean`; `minGood` and `spreadOk` moved there from `C7aRootSum`, which keeps them as
abbreviations; `passes` = no point failed, at least `minGood` accepted, `spreadOk`):
- `branchClassify` / `branchCheck`: the branch check's points sorted as `C7aRootSum.classifyXY` sorts them: the
  derivative along the branch, Richardson-extrapolated, at step sizes `1e-6·(1 + |t|)` and `1e-4·(1 + |t|)`;
  skipped when they disagree by more than `1e-5·(1 + |f|)`, else accepted or failed against the integrand. It was:
  one step size `1e-5·(1 + |t|)`, no skip, at least 3 points.
- `displayClassify` / `displayOkXY`: at each branch point both forms are also evaluated at `t ± δ` along the branch
  (`δ = 1e-7·(1 + |t|)`, `y` by Newton's method). If either form's second difference `g(t + δ) − 2g(t) + g(t − δ)`
  exceeds a tenth of the tolerance `1e-9·(1 + |e(t)|)`, its value is rounding noise (a smooth function's second
  difference is of order `δ²`) and the point is skipped; else accepted or failed on `|d − e| ≤ tol`. A wrong but
  smooth exact form is not skipped. It was: no skip, at least 3 points. `displayOkXY` now takes `fibF` as well.
- Controls (`Test/Adr65C7aTypedPrint.lean`): `noise` = `(x + 10⁸)² − 10¹⁶ − 2·10⁸·x − x²`, zero exactly and rounding
  noise of order 1 in doubles, added to the honest `(2/3)·x·y` on `y² = x`: the branch check and the round trip
  accept no point and skip at least 30 of 38, and reject; at one `x` each (1.73, 1.36) the noise looked
  well-conditioned by chance and the point failed, which only rejects more. Wrong smooth exact forms (`+ y`,
  `+ 10⁻⁶·x`) fail at points and are skipped at none. The honest checks accept at least 6. An honest formula on
  `y² = 1/100 − x²`, whose only sample is `x = 0.08` (2 points), is rejected by the count.

**Outcome.** On the 29 typed entries of the display comparison (`~/scratch/c7a/ts/cmp.py`, main `96fd52e6b`'s CLI
against the branch's, 60 s limit, correctness mode): **all 29 identical**; no entry's printing changes. **typed:23
is still not printed, now by the spread rule:** the branch check accepts 24 points, fails none and skips 12, but the
accepted points lie in `[−1.21, 1.36]` (span 2.57) and the defined ones in `[−3.7, 6.9]` (10.6); the round trip
accepts 18 in `[−1.07, 0.94]`, skips 18, fails none. The display is right only near the origin in doubles, and the
rule refuses accepted points bunched there.

### 29.17c The 20 FriCAS-gap entries on main (2026-12-21)

The lead's list (`~/scratch/fricas-gap/for-c7a-speedups.md`, Preview.2 timings at `--time-limit 300`) re-measured
end to end through the CLI on main `96fd52e6b` (`~/scratch/c7a/gap20.py`, `--json --time-limit 300`, sequential,
under the gate lock). Per-stage profiles of 241, 244, 496 and 1229 are the main session's.

| id | Preview.2 | main |
|---|---|---|
| 1.1.2.3:241 | notAnswered 225.1 s | printed (Σ, μ deg 6) 74.9 s |
| 1.1.2.3:244 | notAnswered 58.3 s | printed (Σ) 28.1 s |
| 1.1.2.3:247 | notAnswered 3.0 s | printed (Σ) 2.1 s |
| 1.1.2.3:248 | notAnswered 3.1 s | printed (Σ) 2.1 s |
| 1.1.2.3:271 | notAnswered 8.7 s | printed 6.2 s |
| 1.1.2.3:275 | integral 3.0 s | printed 2.4 s |
| 1.1.2.3:496 | notAnswered 17.1 s | printed (Σ) 17.4 s |
| 1.1.2.3:497 | notAnswered 18.1 s | printed (Σ) 17.5 s |
| 1.1.2.4:1601 | notAnswered 225.1 s | printed (Σ) 73.4 s |
| 1.1.2.4:1642 | notAnswered 25.1 s | printed (Σ) 17.4 s |
| 1.1.3.8:1229 | notAnswered 87.1 s | printed (Σ) 62.0 s |
| 1.2.1.2:1106 | notAnswered 1.6 s | printed (Σ) 0.9 s |
| 1.2.1.2:1127 | integral 1.8 s | printed 0.9 s |
| 1.2.1.2:1130 | integral 1.7 s | printed 0.9 s |
| 1.2.1.2:3828 | notAnswered 1.5 s | printed (Σ) 1.0 s |
| 1.2.1.2:3836 | notAnswered 1.6 s | printed (Σ) 0.9 s |
| 1.3.2:1237, 1240, 1832 | notAnswered 0.2 s | refused 0.07 s (not C7a's: `integrateExpr`) |
| 1.3.2:1877 | notAnswered 4.0 s | printed (Σ) 2.7 s |

17 of 20 print at a 300 s limit (Preview.2: 3). At the default limit (60 s; C7a budget 45 s) 241, 1601 and 1229
still stop at the time limit, as in §29.17's 15 (13 printed).

### 29.18 C7a speed-up (a): `prinOfK3`'s y-powers once per call (2026-12-21; branch `c7a-prinK3fast`)

**The lead (2026-12-21), verbatim:** "Go: (a) on c7a-prinK3fast, with the four identity checks as you list them. Gate
it when they pass, unless an answer or display changes; then stop and report. It isn't part of Preview.3, so don't let
it delay the release gates." The design (the same day): "(a) give prinOfK3 the fast path prinOfKF already has
(y-powers once per call), with the same proof pattern as c7a-speed; (b) share supPre across calls; (c) whatever the
probe shows for the slow outlier calls" — separate changes, each with its own measured gain.

**The measurement behind it** (`~/scratch/c7a/pk`, a stage-by-stage copy of `prinOfKF` and `prinOfK3` on main
`3d036b48c`, under the gate lock; `pk.log`). The slow `prinOfK` calls are the divisors with nonzero multiplicities
(241: 27 and 18 unknowns, 23.6 s and 13.8 s; 1229: 14 and 10, 20.3 s and 13.1 s); their time is the number of
columns times a per-column series cost (0.29 s on 241 with `supPre` shared; 1.1 s on 1229, where `prinOfK3` re-expands
every place's `y`-powers for each column). Coefficients stay small (≤ 23 bits) and `kernelF` is ≤ 0.25 s. The calls
with all-zero multiplicities (4 of 6 on 241, 6 of 8 on 1229) still cost 3.5–4.5 s each; within a factor their inputs
(curve, support, multiplicities) are identical. `supPre` alone: 1.2–1.3 s per call on 241, 0.8–0.9 s on 1229.

**Built.** `Risch/AlgC/M3/PrinK3Fast.lean`: `prinOfK3F` (M3-D35 `prinOfK3` with `M2.supPre` computed once per call and
`M2.condAllKP` for the row count and every column; the rows at infinity, `condInfK3`, unchanged) and
`@[csimp] prinOfK3_eq_F : @prinOfK3 = @prinOfK3F`, proved from `M2.condAllK_eq` as `prinOfK_eq_F` (§29.12).
`RunK1.lean`, which calls `prinOfK3`, imports it (a `@[csimp]` changes only code compiled after its import). No
signed statement or body changes; `prinOfK3` occurs in `Test/Adr60Statements.lean` only inside statements.

**The four identity checks.**
1. The theorem `prinOfK3_eq_F` (equality of functions).
2. `Test/Adr65C7aFastK3.lean` (as `Test/Adr65C7aFast.lean`): a verbatim copy of the signed body, equal to it by `rfl`
   and compiled without the `@[csimp]`, against the fast code on the divisors of `1/(x·(x³+1)^(1/3))` on
   `integrateK1`'s R-B path (two divisors, 9 unknowns each, both principal): same certificates, same columns; a wrong
   fast variant (each place's `y`-powers reversed) differs; a wrong shape is rejected; the run gives `integral 3`.
3. The display comparison on the 395 C7a entries (`~/scratch/c7a/k3f/cmp395.py`, main's code against the branch's,
   60 s limit, 8 jobs, correctness mode): **391 identical, 0 other differences, 4 time-limit only**: 1.1.2.4:1637,
   1691, 1725 and 1.1.3.8:1229 time out on main and print on the branch. Main's binary run on those four with no
   time limit (`four.py`) gives the same verdicts and displays as the branch (4 of 4 identical).
4. The 20 FriCAS-gap entries under the gate lock, at 60 s and 300 s (§29.17c): every answer at 300 s identical.

| | main 60 s | branch 60 s | main 300 s | branch 300 s |
|---|---|---|---|---|
| 1.1.3.8:1229 | time limit (45.1 s) | **printed 37.6 s** | 62.0 s | 35.7 s |
| 1.1.2.3:496 / 497 / 1.1.2.4:1642 | 17.7 / 17.9 / 17.8 s | 12.0 / 12.6 / 12.5 s | 17.4 / 17.5 / 17.4 s | 11.1 / 11.5 / 11.6 s |
| 1.1.2.3:241 / 1.1.2.4:1601 (M2 path, not changed) | time limit | time limit | 74.9 / 73.4 s | 79.6 / 76.5 s |
| the other 13 | unchanged within noise | | | |

**At the default limit 15 of 20 print** (main: 14); 241 and 1601 remain over C7a's 45 s budget: they go through
M2's `prinOfK`, which already has the fast path; (b) and (c) are for them.

### 29.19 C7a speed-ups (b) and c3: a factor's divisors share `supPre` and equal results (2026-12-22; branch `c7a-share`)

**The lead (2026-12-21/22), verbatim excerpts:** "Go on (b) and c3 as designed, two commits, one branch, after (a).
Measure them cumulatively in the order (a), (b), c3 ... For c3, also report how often a divisor's result was actually
reused on the 20 entries ... the wrong-version control for c3 should be a memo that reuses a result for unequal
multiplicities." On placement: "put the fast version between the factor body and its callers ... a csimp lemma
applies to later definitions in the same file; test that on a small example, and in the compiled code (IR)". And:
"Turn the generated-C check into a permanent test ... Control: the same check on a copy where the fast version comes
after its caller must fail." "(b) and c3 approved as built." "If the repeats confirm at least about 1 s on 1229 and
241, keep c3; if not, drop its commit."

**Placement.** A `@[csimp]` replaces a definition's calls only in code compiled after the theorem. Checked on a small
example (`~/scratch/c7a/csimp/SameFile.lean`, `Dep.lean`, with an instance and a proof argument as `rbFactor` has): a
caller defined after the theorem in the same file calls the fast version in its IR. So each fast factor body and its
theorem sit right after the signed body, before its caller: `rbFactorS` / `rbFactor_eq_S` after `M2.rbFactor` in
`Run2.lean` (before `rbAt`), `rbFactorLS` / `rbFactorL_eq_S` after `M3.rbFactorL` in `RunK1.lean` (before `rbAtL`). No
signed body, statement or proof changes; the ADR 0058 and 0060 statement checks pass on the branch
(`test_adr58bb3_statements.py`: 2 positive, 18 negative controls; `test_adr60_statements.py`: 2 positive, 14).

**(b)** `prinOfKF` / `prinOfK3F` are split into `prinOfKP` / `prinOfK3P` (the places' `y`-powers given) and a wrapper;
`rbFactorS` / `rbFactorLS` compute `supPre CK s'` once per factor (the curve and support are the same for every
divisor) and call them. **c3** `M2.memoMap` / `memoMapM`: a map computing its function once per key, proved equal to
`List.map` whenever equal keys give equal values (`memoMap_eq`, `memoMapM_eq`, keyed by a `Mults`'s two lists); the
fast factor bodies map over the divisors through it, keyed by `N·m`. Equal inputs, equal outputs: no certificate
argument.

**Reuse on the 20 FriCAS-gap entries** (the probe, `~/scratch/c7a/pk/dups.log`, on the path each entry takes): 27
reuses (241: 3, 1601: 3, 244: 4, 1229: 4, 496/497/1642: 2 each, ...), every one a divisor with all multiplicities zero
(in each factor, reuses = zero divisors − 1); no two nonzero divisors coincide.

**Checks.** (1) The theorems. (2) `Test/Adr65C7aShare.lean`: verbatim copies of `rbFactor` and `rbFactorL` (by `rfl`)
against the compiled fast code on `1/((x−2)·(x²+1)^(1/3))`, `1/(x·(x²+1)^(1/3))` (M2) and `1/(x·(x³+1)^(1/3))`
(Kummer); controls: a fast body sharing wrong `y`-powers (reversed) differs; a memo keyed only on the multiplicities at
infinity reuses the first divisor's result for the non-principal middle divisor and differs; the memo's shape (3
divisors, 2 distinct). (3) `Test/Adr65C7aCsimpCalls.lean` (7 s): reads the compiled IR of the callers (with their
lambdas and specializations, following compiler helpers shared between declarations: `rbFactorL` reuses
`rbFactor3`'s lambdas) and checks that `rbAt` calls `rbFactorS`, `rbAtL` `rbFactorLS`, the fast bodies `prinOfKP` /
`prinOfK3P` and `memoMapM`, and that `rbFactor`, `rbFactor3`, `rbFactorL` call `prinOfKF` / `prinOfK3F` and
`rbBranch2`, `ratTail2`, `ratTail3`, `rbBranchL` `remBlocksF`, never the signed `prinOfK`, `prinOfK3`, `remBlocks`;
controls: a false claim about `rbAt` is rejected; a copy whose theorem comes after its caller calls the slow version.
(4) The 395 C7a entries (`cmp395.py`, (a)'s build against (b) + c3, 60 s limit, 8 jobs): **391 identical, 0 other differences, 4 time-limit only** (1.1.2.4:1637, 1692, 1.1.3.3:255, 1.2.1.2:1153 time out on (a)'s binary under the 8-job load and print on the branch; (a)'s binary run on them with no time limit gives the same verdicts and displays, 4 of 4). (5) The 20 entries under the gate lock, 300 s limit, every answer identical:

| | (a), main | (b) | (b) + c3 |
|---|---|---|---|
| 1.1.2.3:241 | 79.6 s | 67.9 s | 64.2 s |
| 1.1.2.4:1601 (same integrand) | 76.5 s | 67.8 s | 67.3 s |
| 1.1.3.8:1229 | 35.7 s | 29.7 s | 27.4 s |
| 496 / 497 / 1642 | 11.1 / 11.5 / 11.6 s | 10.1 / 9.6 / 9.8 s | 8.3 / 8.6 / 8.9 s |

**c3, repeated** (the lead: keep it if it saves at least about 1 s on 241 and 1229; `~/scratch/c7a/share/rep.py`,
three rounds, the two binaries alternating, under the lock): 241 (b) 68.2 / 67.7 / 69.0 s, (b) + c3 62.4 / 62.6 / 62.8 s,
median gain **5.6 s**; 1229 (b) 30.6 / 29.5 / 29.6 s, (b) + c3 24.1 / 25.4 / 24.4 s, median gain **5.1 s**. Kept.

241 stays over C7a's 45 s budget. **c1's probe** (`~/scratch/c7a/pk/c1.log`): on 241's two slow divisors the columns'
x-powers (Horner, `sevalQ` of `xʲ`) take 9.2 s (1,088 series products) and 3.9 s (512), the product with the `y`-power
2.2 s and 1.3 s, `resCoords` 0.2 s; the rest (≈4.4 s on the first) is `numSerP`'s work on the monomial's zero entries.
c1's design is reported separately.

**Note for GC** (the field-generic work's scope): `~/scratch/c7a/note-for-gc.md` lists every C7a fast version and
`@[csimp]` theorem in GC-scope files and why their placement matters.

### 29.20 C7a speed-ups c1 and c2: monomial columns from shared series; `checkPrinRest` from the shared `y`-powers (2026-12-22; branch `c7a-colfast`)

**The lead (2026-12-22), verbatim excerpts:** "c1 approved as designed (c1a + c1b), its own branch after the gate, no
signed body changes. Probe c2 alongside. Report 241 after c1 alone and after c1+c2, on a quiet host, three alternating
runs as for c3. Target: 241 under about 40 s, so it clears the 45 s budget with margin." "After the c7a-share gate:
build c1 and the c2 probe, and time 241 three times, alternating (target under about 40 s). ... Bring c1 and c2
together in the morning, with timings."

**Form.** Both change only the untrusted `M2.prinOfKP` and `M3.prinOfK3P` (§29.19 (b)), which compiled code runs
through `prinOfK_eq_F` and `prinOfK3_eq_F` (re-proved with the two equalities below; no new `@[csimp]`). No signed
body, statement or proof changes.

**c1 (`PrinKFast.lean`, section `Mono`).** A column of the matrix is `condAllKP` on a monomial `xʲ yⁱ`.
- c1a: `sevalQ_X_pow`: Horner's evaluation of `xʲ` is the step with coefficient 0 repeated `j` times after the step
  with coefficient 1 (`hornerStep`), by induction on the coefficient list, with no series associativity. So each
  place's `x`-powers `x⁰ … x^(L−1)` are built once per call, one step each (`xpowsK`, `List.iterate`; `supPreX`,
  aligned with `supPre`; `L = xLen us`, one more than the largest `j` among the unknowns).
- c1b: `lget_numSerP_mono`: over `powBK`, the monomial's numerator series is, entry by entry, the single product of
  `xʲ`'s series and `yⁱ`'s. The other entries are zero (`lget_sevalQ_zero`, `lget_smul'_of_zero`, `nred_zero`), and
  `powBK`'s `denExcept` is 1 (`denExcept_powBK`), with the numerator polynomial read entrywise
  (`lget_numPoly_powBK`).
- `monoCol` is the column from `(yp, xp)`; `condVecKP_mono`, `condAllKX_eq` and `condMonoK_eq` (with `flatMap_zip_map`
  and `flatMap_zip_assoc` for the alignment) prove `condMonoK C s pre (supPreX s L) m i j = condAllKP C s pre m (monoUK
  C.n i j)`.
- `prinOfK3P`'s row count keeps its old form, `condAllKP` on `(0, 0)`, because it occurs in the matrix's type
  (`Fin rows`), where `simp` cannot rewrite.

**A compiled-code pitfall found on the way.** c1's first build gave 241 only 60.3 → 53.5 s (rough, unlocked). The IR
showed why: the column read its `x`-power with `xp.getD j (sevalQ … (xʲ) …)`, and compiled code evaluates `getD`'s
default argument before the call, so Horner still ran on every column. Since `xpowAt`, a `match` on `xp[j]?` whose
`none` branch alone runs Horner (`xpowAt_xpowsK`), the column no longer calls `sevalQ`: 53.5 → 41.4 s. This is now a
permanent check in `Test/Adr65C7aCsimpCalls.lean`, with a control.

**c2 (section `MonoC2`).**
- The probe (`~/scratch/c7a/pk/c2.log`, main at `3d036b48c`, before (b) and c3): `checkPrinRest` on 241 is almost all
  `ordFin`. It takes 1.7 s on a zero-multiplicity divisor and 3.1–4.3 s on a nonzero one. `checkMults` takes 0 ms,
  `prodCoords` + `leqN` 0–89 ms, and `ordInf` 36–129 ms. On 1229, `ordFin` takes 1.0–1.5 s and `ordInf` about 0.1 s.
- Most of `ordFin` is `elemSeries` expanding each place's `y`-powers again, which `supPre` already holds: about
  1.25 s on 241 and 0.9 s on 1229 per call.
- `ordFinP` reads them from `pre` (`ordFin_eq_P`, by `elemSeries_fst_eq` of §29.12), and `checkPrinRestP` is
  `checkPrinRest` over `powBK` with `ordFinP`.
- `checkPrinRest_eq_P` proves the two equal at `pre = supPre C s`, with `all_zip_map` and `all_zip_assoc`. That is the
  only `pre` either caller passes: `prinOfKF` / `prinOfK3F` pass it, and so do `rbFactorS` / `rbFactorLS` (§29.19).
  `checkPrinRest` itself (G4a's checker) is unchanged.

**Checks.**
1. The theorems.
2. `Test/Adr65C7aColFast.lean` compares the compiled signed factor bodies `M2.rbFactor` and `M3.rbFactorL`, which run
   the new code, against copies of the factor bodies that call verbatim copies of `prinOfKP` and `prinOfK3P` from main
   `c5c94e7` (before c1 and c2). The samples are those of §29.19: M2 `notPrin` and `ok N=2`, Kummer `ok N=3`. Two
   controls, each the new body with one fault, turn `ok` into `notPrin` on the principal samples, M2 and Kummer
   alike: the `x`-powers off by one (column `xʲ yⁱ` from `xʲ⁺¹`'s series; c1), and the final check reading each
   place's `y`-powers reversed (c2).
3. `Test/Adr65C7aCsimpCalls.lean` now also checks that `prinOfKP` and `prinOfK3P` call `supPreX`, `condMonoK` and
   `checkPrinRestP`, and neither `checkPrinRest` nor `condAllK`; and that `monoCol` calls `xpowAt` and not `sevalQ`.
   Its control is a copy of the column with `List.getD` (c1's first version), which the check finds calling `sevalQ`.
4. `Test/Adr65C7aShare.lean` and `Test/Adr65C7aFastK3.lean` pass unchanged.
5. The 395 C7a entries (`~/scratch/c7a/colfast/cmp395.py`, main `c5c94e7` against c1 + c2, 60 s limit, 8 jobs,
   correctness mode): **391 identical, 0 other differences, 4 time-limit only**. On 1.1.2.3:241 and 1.1.2.4:1599,
   1600 and 1601, main's binary stops at the time limit under the 8-job load, and the branch answers. Main's binary
   run on those four with a 600 s limit gives the branch's verdicts and displays, 4 of 4 (241 and 1601 `integral`,
   1599 and 1600 `notElementary`), so no flip.
6. The ADR 0058 and 0060 statement checks pass on the branch: `test_adr58bb3_statements.py` (2 positive, 18 negative
   controls) and `test_adr60_statements.py` (2 positive, 14). `preflight.sh` and `pregate_t8.sh` pass.
7. The timings below.

**Timings** (`~/scratch/c7a/colfast/rep.py`, under the gate lock, three rounds with the binaries' order rotating, 300 s
limit, `--json`; main `c5c94e7`, the branch at c1 `adabbb83e` and at c1 + c2 `f0cd7ce41`; every answer identical
across the three in every round):

| | main | c1 | c1 + c2 |
|---|---|---|---|
| 1.1.2.3:241 | 60.18 / 60.99 / 59.89 s (median 60.18) | 40.77 / 40.81 / 41.26 s (40.81) | 36.76 / 36.98 / 37.34 s (**36.98**) |
| 1.1.3.8:1229 | 24.03 / 23.79 / 24.01 s (24.01) | 20.70 / 20.07 / 20.22 s (20.22) | 16.63 / 16.61 / 16.78 s (**16.63**) |

Median gains: c1 19.4 s on 241 and 3.8 s on 1229; c2 a further 3.8 s and 3.6 s. 241 is now 8 s inside C7a's 45 s
budget (the lead's target: under about 40 s).

## Note (2026-12-19): section hypotheses the proved statements leave out (`Risch.Lint.DroppedHyp`)

- `Risch.GC.C5b.iota_vD` leaves out `hR`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5b.kappaQ_mul_sub_eps` leaves out `hR`, `hgood`, `hxA`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5b.le_orderAt_W` leaves out `hA`, `hgood`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5b.le_orderAt_psi` leaves out `hR`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5b.place_eq_A` leaves out `hR`, `hgood`, `hxA`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5b.vInf_Psi_le` leaves out `hA`, `hgood`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5c.branchC_eq_WA` leaves out `hW`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.
- `Risch.GC.C5c.exists_branchC'` leaves out `hY`: none is among its binders, so the proved theorem is the signed text without them. It is more general than its text and implies it; it is proved, so nothing false is claimed.

These are under `Risch/GC/C5b/` and `Risch/GC/C5c/`, never edited, so they are exempt from the linter and not in its baseline (found by its census of 2026-12-19, before the exemption).

Lean leaves a section `variable` out of a theorem whose statement does not mention it. `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` only, and each statement's elaborated binders were listed (a `run_cmd` over `forallTelescope`). Recorded at the lead's request (2026-12-19); no fix is planned here (the files are never edited).

### 28.47 Field-generic class C: direction approved (lead, 2026-12-21)

Plan (in the session; plan only): class C generic in the constant field `K₀`, aimed at `NF P`, later `ℚ(a, b)` (`FQ k`)
as one more instance of a reduction-system interface. Staging S0 (measure) → S1 input, spec, checked primitive
element → S2 absolute irreducibility, genus, places → S3 integral basis, Hermite, residues/Trager → S4 torsion as an
instance of C6-7's `K` chain (closes debt 52) → S5 milestones and C7a/C7b fronts over `K` → S6 consolidation (debt 21's
remainder, RelMap0/RelMapK, `FFRed`/`bcMapK`, debt 20) → S7 typed algebraic constants. Rough total 45–70 working days,
firm after S0. Signed ℚ statements stay textually unchanged and are re-proved as instances of generic statements
(checklist item 15); no parallel copies.

**Lead (2026-12-21).** "Plan approved as the direction, ADR to follow S0 (after C7b and the dispatch). One addition:
make 'no ℚ-path slowdown' a gate criterion for each stage group: the parity set and the class C timing set must not
slow down by more than an agreed margin (propose one in S0, e.g. 10% median, no new timeouts), measured before/after
under the lock. The ℚ pins stay textually unchanged throughout."

**Ownership (lead, 2026-12-21).** Analytic takes the ℚ(i) transcendental path (§28.45's probe) after P3-MC; this
session keeps C7b, the dispatch design, then this ADR; the shared `NF P` instantiation is coordinated through the lead.

**S0 measurement 1 (2026-12-21, read-only): the closure of `integrateMCc`.** A Lean walk of the constants used by
`integrateMCc` and `completeOn_MCc`, against `integrateMC` and `completeOn_MC` (`~/scratch/adr65/s0/Closure.lean`,
`closure_*.tsv`; declaration lines summed per module; approximate, auxiliary declarations can share a range):

| | `integrateMCc` + `completeOn_MCc` | `integrateMC` + `completeOn_MC` |
|---|---|---|
| constants / Risch modules | 97,685 / 735 | 119,733 / 1,667 |
| declaration lines (all `Risch/`; in files naming ℚ types) | 83,400; 35,600 | 247,200; 137,600 |
| of which M1–M4 (in files naming ℚ types) | 12,900 (8,900): M2 7,400 (RB), M4 4,200 (P6, P2), M1 1,000, M3 300 | 107,500 (73,400) |

The transcendental core, the G5 bulk and C5/C5b are outside `integrateMCc`'s closure (C6's `K` chain is used).

**Lead (2026-12-21): stage around `integrateMCc` instead of choosing scope A or B up front.** "integrateMCc has to
become generic under either scope, so stage the work around it: (1) integrateMCc's dependency closure, generic over
K₀, including whatever parts of M1–M4 it uses, with completeness over NF P as the first headline; (2) tune it, with
the speed-ups proved generically, so ℚ benefits too; (3) then decide, from timings, whether M3/M4 need generalizing,
stay as ℚ-only fast paths, or can eventually be retired. The closure measurement comes first, since it sets the size
of step 1." Also (earlier the same day): `integrateMCc` has had no tuning of its own (no `@[csimp]` under
`Risch/GC/C6c*`), so the dispatch timings do not show it is inherently slower; profile it by stage (244 and two or
three mid-speed entries), classify its costs, and estimate its tuned time before step 3.

**Stages as restated (rough working days; firm in the ADR draft after S0):**
- **Step 1 (20–30):** the input and spec over `K₀` (`AlgInput K₀`, `CompleteOn2` over `K₀`), the checked primitive
  element (`K(α)` as `NF P′`), then `integrateMCc`'s closure generic (about 35,600 declaration lines in files naming ℚ
  types, M1–M4's 8,900 among them), ℚ statements re-proved as instances with their pins unchanged; headline
  `completeOn_MCc` over `NF P`. Gate criterion per stage group: no ℚ-path slowdown beyond S0's margin.
- **Step 2 (5–10):** tune `integrateMCc` with generic `@[csimp]` speed-ups (the c7a-speed and ADR 0062 §2.29.26
  pattern), sized by the profile.
- **Step 3 (0 to 25–40, decided from timings):** M3/M4 kept as ℚ-only fast paths (0), retired (small: the chain
  becomes `integrateMCc`, a rule-14 check of every changed answer form), or generalized (25–40).
- **Tool (3–5):** typed algebraic constants, sharing the `NF P` front end with analytic's work (through the lead).

**Debt by step.** Step 1 closes known debt 52 (C5's ℚ chains become instances of C6's `K` chain; C5 is outside the
closure, so this is independent of scope) and `FFRed`/`bcMapK` (both in the closure); it closes RelMap0/RelMapK and
debt 21 in part (the RB `K`-level files and the GC/Places, Div files in the closure). Step 2 bears on debt 20 (generic
code slower at ℚ). Waiting for step 3: `2026-12-17-b2gen-dup` and `2026-12-17-remblocks-dup` (originals in class
P/M4), the rest of RelMap0/RelMapK and debt 21, and `2026-12-20-mc-dispatch-slow` (gone if M3/M4 retire).

### 28.48 Field-generic class C, stage 1: route R and draft v0 (2026-12-21, definitions and statements for sign-off)

**Lead's decisions (2026-12-21), in order.** Focus on `integrateMCc`: generalize it, then tune it (the dispatch race
dropped, debt entry updated on `main`, 777530bc4). OPT profiles and tunes `integrateMCc`; its and [FRONT]'s fast
versions stay outside the signed bodies, on the generic functions (route R). Route R approved: "define the ℚ run as
`integrateMCcQ inp := ofK (integrateMCcK (toK inp))` … `SC` and `CompleteOn2` stay the signed texts." The switch is
its own step and gate: "Stage 1 merges the generic chain, completeOn_MCc over NF P, and integrateMCcQ with its
CompleteOn2, while integrateMC and runC7a keep calling the old run, so the ℚ path can't slow down at that gate. Then
tuning. Then the switch: the two bodies re-signed, the comparisons, and the ℚ-speed criterion applied there." At the
switch: list every changed written form, bring any that gets longer or stops printing before the gate; a verdict that
differs inside `SC` would contradict the theorems: stop and report.

**The riskiest piece, tried first (`~/scratch/adr65/s1/InstTest.lean`, axioms clean).** The spec generic in `K₀`
(`AlgInputK`, `Valid`, `SCK`, `AEltK`, `AlgAntider2K`, `AlgResult2K`, `AlgRealK` with `K₀ → Ck → L`, `Holds`,
`meaningK`, `CompleteOn2K`) and the signed ℚ texts as its instance through field-wise conversions `toK`, `ofK`.
Definitionally equal (`rfl`): `Valid`, `SC`, each refusal reason's meaning, `gVal`, every realization field; instance
search at `ℚ` finds `Algebra ℚ Ck` and `IsScalarTower ℚ Ck L`. Not definitional, proved: `Holds` on `integral`
(`holds_ofK`: the conversion maps the block lists). Transfer: `completeOn2_of_K : run = ofK ∘ runK ∘ toK →
CompleteOn2K ℚ … runK → CompleteOn2 S run`. No ℚ text re-signed.

**Routes (sized).** (E) prove `ℚ function = generic at ℚ` for each of the 362 changed definitions: about 15–25 days on
top of stage 1, two code paths kept in step. (R) replace the run: 4–6 days (at the switch), one code path; the ℚ path
then runs generic code (debt 20's risk, held by the gate criterion and by tuning). **Recommended and approved: R.**

**Staging.**
1. *Stage 1 (gate 1):* the generic chain (`integrateMCc`'s closure over `K₀`), `completeOn_MCcK` with its instance at
   `NF P` as the headline, `integrateMCcQ` with `completeOn_MCcQ : CompleteOn2 SC integrateMCcQ`. `integrateMC`,
   `runC7a` unchanged, so the ℚ path cannot slow down at gate 1.
2. *Tuning (OPT):* on the generic functions.
3. *The switch (gate 2):* `integrateMC` and `runC7a` call `integrateMCcQ` (two bodies re-signed: C6c-7-D2, C7a-D3, and
   their pins and perturbations); comparisons on the parity and class C sets (verdicts must agree inside `SC`; every
   changed written form listed, longer or unprinted ones brought before the gate); the ℚ-speed criterion.
4. *Stage 3 (later, from timings):* milestones 3 and 4 kept, retired or generalized; include what restating ADR 0068's
   Coverage2 for `integrateMCc` would free.

**What names the old run (Lean scan of `Risch/`, `Tool/`; 41 direct users of `integrateMCc`, `integrateMC0`,
`integrateMC1`, `genusMC`, `integrateMC`, `runC7a`).** 17 statements about the inner functions stay true of the old
functions (unchanged). 8 theorems about `integrateMC`/`runC7a` and 10 ADR 0068 statements keep their texts and get new
proofs at the switch (through soundness and completeness). The tool's `form3?`, `typedOutcome?` and C7b's `runC7b`,
`runC7bFull` call `runC7a`/`integrateMC` by name (no change). **Correction to the earlier reply:** the two theorems
expected to need generic counterparts do not.
- `runC7a_refused` (C7a-S4): its proof uses only `completeOn_MC.refused_meaning` and `runC7a_eq_integrateMC`; `genusMC`
  occurs only as a predicate on the input in the statement. It is re-proved at the switch from the re-proved
  `completeOn_MC`; no inner fact of the new run is needed.
- `integral_of_genus0_resZero` (C6c-7-S8): its hypotheses read the old functions (`absIrrDecide`, `resZeroC`), and its
  proof already argues by soundness: the old `integrateMC0` answers `integral` (an elementary integral exists in the
  realization `exists_algReal_C`), so a sound run complete on `SC` cannot answer `notElementary` and must answer
  `integral`. That argument applies unchanged to `integrateMCcQ` (S-K2) in place of `integrateMCc`; stated in the draft
  as **S-K4** (below), no generic counterpart of `integrateMC0`'s lemma needed.

**Draft v0 (`~/scratch/adr65/s1/Draft.lean`, sha256 prefix 94204171ee5fcf37; compiles, `sorry` only in D-K2 and
S-K1).** Definitions for sign-off:
- **D-K0** (the spec over `K₀`): `AlgInputK`, `AlgInputK.Valid`, `SCK`, `AEltK`, `AlgAntider2K`, `AlgResult2K`,
  `AlgRealK`, `AlgRealK.{vx,gVal,kx,eval}`, `cvalK`, `rootsZK`, `blockValK`, `AlgResult2K.Holds`, `meaningK`,
  `CompleteOn2K` (the ℚ texts with `ℚ` replaced by `K₀`; `sound` quantifies over `[Algebra K₀ Ck] [Algebra K₀ L]
  [IsScalarTower K₀ Ck L]`); the conversions `toK`, `ofKE`, `ofKA`, `ofK`, `toKR`.
- **D-K1** `ClassCBase K₀`: `fs : FactorSystem K₀`, `dp : DegOnePrimeSystem K₀`, `absPres` (an absolute presentation
  of `K₀[z]/(q)`, witness only, checked at use). Instances: `ℚ` (F2's ℚ system, `degOnePrimeQ`, `nfParams q`) and
  `NF P` (`factorSystemNF`, `degOnePrimeNF`, C6a-1's `flattenNF`).
- **D-K2** `integrateMCcK`: `integrateMCc`'s body with each stage replaced by its port; the ported signed bodies
  (C6c-1+2's, C6c-5's, C6c-7-D1) are body-pinned like the ℚ ones, the rest are untrusted helpers as today.
- **D-K3** `integrateMCcQ inp := ofK (integrateMCcK (toK inp))`.
Statements for sign-off:
- **S-K0** `holds_ofK`, `completeOn2_of_K` (proved in scratch).
- **S-K1** `completeOn_MCcK : CompleteOn2K K₀ SCK integrateMCcK` for every `[ClassCBase K₀]`; **headline:** its
  instance at `NF P`.
- **S-K2** `completeOn_MCcQ : CompleteOn2 SC integrateMCcQ` (from S-K1 at `ℚ`; proved in the draft by
  `completeOn2_of_K … (fun _ => rfl)`).
- **S-K3** (non-vacuity, rule R1–R2): `#guard`s of `integrateMCcK` at `NF P` (`ℚ(i)`, `ℚ(√2)`) on valid in-scope inputs
  with `integral` and `notElementary` answers, and of `integrateMCcQ` on the ℚ statement check's inputs.
- **S-K4** (at the switch, replacing S8's proof): `integral_of_genus0_resZero` with `integrateMCcQ`: same statement,
  proof through S-K2's soundness and totality.

**Open items before sign-off (S0, parts stage 1 depends on).** O1: `absPres`'s exact type (the ℚ instance has no
generator to map, so C6a-1's `Flat` is not the type as is). O2: which closure files carry over unchanged (from
`~/scratch/adr65/s0/mcc_defs.tsv`: 1,444 computable definitions in the run's closure, 362 with ℚ-specific types;
module-level list to follow). O3: import order: route R adds new generic modules and leaves the ℚ files alone, so the
module cycle that blocked debt 21 (generic chain importing the ℚ chain through `Risch.GC.Generic`) does not arise;
to confirm on the first ported group. O4: the checklist (items 1–18) on the draft once D-K2's stage list is fixed.

**O5 (lead's question on D-K1, 2026-12-21): what the completeness proof uses from degree-one primes.** Not an
abstract "reduction with good reduction almost everywhere". The torsion test's proofs use the p-adic structure
concretely: a prime `R` of degree one with an embedding `σ : K →+* ℚ_p` (`R.Realizes σ`), tubes over `ℤ_p⟦t⟧` (C5b's
CK′), lattices over `ℤ[x]` (C5c), residue maps to `ZMod p`. Files naming `Realizes` or `ℚ_[p]`: C6 52, G5/K 36–54, C5b
16, C5c 9, C6c3b 9, C6c4 9, C6c5 5. Restating them for an abstract complete discrete valuation (mixed or equal
characteristic) is weeks of work, not a day or two, so **D-K1 stays as drafted**, with one simplification to check:
the run needs degree-one primes of the residue fields `K′` (absolute number fields through `absPres`), and C6c-4's
`comapSys` already pulls a `K′` system back to `K`; so `dp` may be derivable from `absPres` and `degOnePrimeNF`, and
then dropped from the class (decided with O1).
**What would change later for `ℚ(a, b)` (`FQ k`), not built now:** (1) a second torsion test, by good specialization of
the parameters to rational values, with its own soundness and completeness proofs (the analogue of C6-7's CK′ for a
function field over `ℚ`); (2) D-K1's `B` and `emb` replaced for `FQ k`: there is no absolute number field to embed it
in, so residue fields would need a presentation over `FQ k` itself (v0.1: `B`/`emb` replaced `absPres`, and `dp`
is gone, so these two fields are what changes); (3) D-K1 split into a torsion-system interface with two
implementations (the p-adic one for `ℚ` and `NF P`, through `B`/`emb`; the specialization one for `FQ k`), the run
taking the interface. S-K1's statement would not change; its proof would go
through the interface's two soundness lemmas.
**O5 addendum (lead, 2026-12-22): `coordQ` and symbolic parameters; `coordQ` kept.** Decision 1's generalized rational
branch (and decision 5's root-block split) use `coordQ`, coordinates over a ℚ-basis of `K`; `FQ k` has none, but the
ℚ-span `V` of the residues that occur is always finite-dimensional. (1) **What the proofs use** (`SemTors2`'s `lamK`,
`SemResSpec`, `SemSound`/`SemSound1`, `RatKExits`' `coord_sum`): only that `coordQ(·)ⱼ` is ℚ-linear; that it extends to
a ℚ-linear `λⱼ : Ck → ℚ` (by choice: true for any ℚ-linear functional on a ℚ-subspace, so for one on `V`); and
reconstruction `q = Σⱼ coordQ(q)ⱼ·basisⱼ`. (2) **Span-basis design:** a per-run ℚ-basis `b₁…bₛ` of `V` with rational
coordinates `qᵢ = Σⱼ cᵢⱼ bⱼ` (a witness, checked by equality in `K`), coordinate functionals on `V` in place of
`coordQ(·)ⱼ`; `coordQ` is its number-field instance (`V ⊆ K`, the global basis restricted). (3) **The independence
certificate is a D-K1 change:** coordinates are functionals only if the `bⱼ` are ℚ-independent (else a
`notElementary` could rest on a functional that does not exist); checking that is field-specific (a rank check on
`coordQ` vectors for `NF P`; on numerator coefficients over a common denominator for `FQ k`), so `ClassCBase` would
provide a per-run ℚ-linear map to `ℚᴺ` injective on `V`. (4) **Timing and cost:** now ≈ 2–3 days (≈ 600–1,200 lines of
churn over 15 GK files: `resDivK`/`resCoordK`, `ratBranchC0K`/`C1K`, `crdKQ`, the producer and checker, the semantic
proofs, the guards; written forms of log coefficients change in general, checked at the switch); later about the same,
plus re-signing what is built on it by then (D-K2's body if it names `resDivK`'s shape; S-K1). **Kept `coordQ`.** Until
D-K2's body comes for sign-off, `coordQ`'s uses stay as concentrated as now (2026-12-22: 15 GK files; `ResDivK` 18,
`SemTors2` 8, the rest 1–5), and no new code spreads its shape. **Before D-K2's body is brought for sign-off, remind the
lead of this addendum**, to decide then whether to make the change first.
**O5b (lead, 2026-12-22): the interface split, recorded, not built.** A scan of `Risch/GK` on `adr65-gk6` (`67658edad`;
`~/scratch/adr65/s1/cbscan/`): of 631 declarations taking `ClassCBase` (72 modules), 79 use nothing from it, 20 only
`fs`, 200 `fs` and the ℚ-coordinates, 332 reach `pres`/`PresComplete`; by module only 9 of 72 never reach presentations
(`GK.Real`, `M2.RB.PsiRowQK`; `C6c.SemRem`, `M4.P8.RemBlocksP`; `M2.BCData`, `M2.RB.EmbK`, `M2.RB.PsiBlockK`,
`M2.RB.PsiRowK`, `M2.RB.Run2`). The rest reach `pres` mostly through the geometry, not the torsion test: group 3's
support producer (decision 2: `M4/P6/SupportNFP`, `ResNFP`, `FibNF*`, `C2/FibreProdNF`) presents each residue field
`K[z]/(π)` as a number field to factor fibres there, and every place computation inherits it; the torsion test
(`BaseSearchK`, `BaseK`, the genus ≥ 1 order step) is the second user. **The split:** I1 (geometry: factoring over `K`
and over each simple extension `K[z]/(π)` as an abstract field), I2 (coordinates: `coordQ`/`basis`, or the span-basis
of the O5 addendum above), I3 (torsion: presentation to a number field + `PresComplete`, p-adic degree-one primes);
`ClassCBase` for ℚ and `NF P` = I1 + I2 + I3; for `FQ k`, I1 plausible, I2 needs the span-basis, I3 the second torsion
test (O5). **Cost (2026-12-22):** I1 is not a binder change: the producer and the residue-reading chain (`ιOf`, `backOf`,
`crdKQ`, readings, `factorSystemNF` on `NF M`) handle `NF M` concretely; re-typing them ≈ 3,000–6,000 lines (estimate,
not measured), plus a D-K1 change (signed). After D-K2 is signed: the same, plus re-signing the class binders of D-K2,
S-K1, S-K2/D-K3 and their pins (a few hundred lines and a review round; D-K2's body names no service). The cheap part
(smaller classes on the 9 modules) is skipped. **Decided when symbolic parameters are scheduled.** `coordQ` stays as
I2 of this item: nothing about it is left to decide at D-K2's sign-off; new uses are kept out where possible.

**Draft v0.1 (2026-12-21; `Draft.lean` sha256 prefix in the commit message; compiles, `sorry` only in D-K2, S-K1,
S-K5).**
- **O1 settled, `dp` dropped (lead: "a smaller interface is better").** D-K1 is now `fs : FactorSystem K₀`, an absolute
  number field `B` with `Fact (Irreducible B.poly)`, and `emb : K₀ →+* NF B`. The ℚ run already works this way: it
  flattens `NF Qi[z]/(q)` through `ℚ → NF Qi` (C6c-5-D, `embOf`, `flattenNF`) and takes `degOnePrimeNF` of the
  flattened field; C6c-4's `comapSys` pulls primes back. So the residue fields' presentations and primes are derived,
  not interface data. Instances, compiled in the draft: `ClassCBase ℚ := ⟨factorSystemQ, Qi, _, algebraMap ℚ _⟩`,
  `ClassCBase (NF P) := ⟨factorSystemNF P, P, _, RingHom.id _⟩`. Adversarial instances (item 16) are limited by the
  types: `fs` carries its correctness proof, `emb` is a ring hom.
- **analytic's review (2026-12-21).** `AlgRealK`, `AlgAntider2K`, `CompleteOn2K` work for its readings. The real-place
  presentation (a real root `θ` of the modulus with an isolating interval, restricting to `κ` on `K₀` and sending `z`
  to the chosen root of `μ`) is **supplied separately as a checked witness**, as analytic preferred: the run never
  needs it, and with `absPres` gone D-K1 has nothing to accommodate. Readings quantify over every witness that passes
  the check. Added, as asked: **S-K0b `CompleteOn2K.sound_hom`** (proved, 6 lines): soundness for the algebras
  `κ : K₀ →+* Ck` induces (`Algebra K₀ L` through `Ck`, the scalar tower by `of_algebraMap_eq`).
- **S-K5 `exists_algRealK`** (checklist item 10): every `SCK` input has a realization over `AlgebraicClosure K₀` (the
  generic analogue of C6c-5's `exists_algReal_C`), so the answers' meanings are not vacuous.

**Ports and OPT's profile (`~/scratch/mcprof/REPORT.md`; lead, 2026-12-21: under route R the generic bodies need not
match the ℚ ones; compute repeated work once where it does not make the proofs harder, otherwise keep the simple body
and OPT adds a `@[csimp]`).**
- `resDivCK` with `resSuppC`, `resFieldC`, `resFactorsC` (53–78% on mid-speed entries): **computed once.** The generic
  port splits them into a shared part (the support over `K₀`, the factorization of the residue polynomial, the pair at
  infinity), computed once per run, and a per-factor part taking it as an argument. The per-factor specs keep their
  form (they read the shared value through its definition), so the proofs are no harder.
- `remBlocksP` (30% on 244): **simple body kept.** The block-remainder lemmas the run uses (C6c-1+2's, copied from class
  P; debt `remblocks-dup`) are proved on the simple body; a fast body would need them redone through an equality. OPT
  adds the generic `@[csimp]` on M2's `remBlocks_eq_F` pattern once the port lands (group 4).
- `prinOfC`, `liftW1`/`liftWN` (already generic): unchanged by stage 1; OPT's `@[csimp]`s on them carry over as they
  are. No conflict.
- `psiOf` (up to 7%): ported as is.

### 28.49 Field-generic class C, stage 1: draft v1 for sign-off (2026-12-21)

Files (Lean, outside the repo): `~/scratch/adr65/s1/Draft.v1.lean` (sha256 prefix 4b73cdb8a32a9bd2), `Tests.v1.lean` (066242f9311e8dfb),
`mutants.json`. v1 = v0.1 (§28.48) with `completeOn2_of_K`'s proof in tactic form (the harness cannot `sorry` a
`where` proof) and the tests below. Draft + tests compile against `main` 0a69b4d83 (`lake env lean`, light mode, 0
errors); `sorry` only in D-K2 `integrateMCcK` (the stand-in, item 6), S-K1 `completeOn_MCcK`, S-K5
`exists_algRealK`.

**O2 (which closure files carry over).** Of the 735 modules in `integrateMCc`'s closure
(`~/scratch/adr65/s0/o2_modules.tsv`): **289 generic already** (57,000 file lines; carry over unchanged), **67 base
arithmetic** (number fields over ℚ, polynomials, linear algebra; unchanged by design), **379 to port** (88,900 file
lines, 42,100 declaration lines used; an upper bound: the test is textual and flags generic files that mention a ℚ
type, e.g. some R2 files). Largest areas to port: M2 (59 modules), M1 (36), C6c (32), M4 (31), C5c (29), C6 (20),
C4 (17), C6c5 (14), C6c3b (12), C6a (11).

**O3 (import order).** Route R adds new modules above the closure and edits no ℚ file before the switch, so no cycle
can arise at gate 1 (the debt-21 cycle needed ℚ files to import generic ones). One rule for the build: no new module
imports `Risch.GC.C6c7.Run` (nor `Core`, `InSC`, `Risch.C7a.*`), since at the switch `Run.lean` will import the
new run; today `Run.lean` imports only `C6c.Defs`, `C6c5.Defs`, `M3.RunK1`, `M4.P8.RbBranchP`, which the new
modules may import. Checked by an import-graph scan at the build.

**Pre-sign-off checklist (items 1–18).**
1. *Rule 9c.* Problem data: the input (`AlgInputK`: curve, numerator, denominator). Interface data, fixed per field,
   not per problem, each carrying its own correctness: `ClassCBase` (`fs` with its spec, `B` with its
   irreducibility, `emb` a ring hom). Witnesses computed by the run and checked: flattened residue fields
   (`flattenNF` + `checkFlat`), factorizations (`fs`, proved), degree-one primes (`degOnePrimeNF`, searched and
   proved). No problem data supplied. Unchanged from the ℚ run.
2. *Degenerate settings.* Characteristic `p`: excluded (`CharZero K₀`). Zero derivation: impossible (`x′ = 1` in
   `AlgRealK`). Zero or constant inputs: `den = 0` → `zeroDenominator`; `n < 2` → `invalidCurve`; empty numerator
   → integrand `0`; `toK` keeps each unchanged (machine-checked, `Tests.v1`: `inpD`). Repeated factors: `Valid`
   requires irreducibility over `K₀(x)`. Degenerate witnesses: a block list that is empty, or a block with no logs
   (`ofKA`'s guards). Item 2's call-site generality: `ClassCBase` instances other than the two (a larger `B`, a
   non-identity `emb`, e.g. conjugation on `ℚ(i)`) are legitimate; S-K1 quantifies over them (item 16).
3. *Honest-input controls.* For the conversions: every `ofK` constructor (`integral`, `notElementary`, each refusal
   reason) is guarded to come through unchanged. For the run: S-K3's `#guard`s at the build (`integral` and
   `notElementary` at `ℚ(i)`, `ℚ(√2)` and at `ℚ` through `integrateMCcQ`).
4. *No unstated signatures.* D-K0–D-K3 and S-K0–S-K5 are stated (Draft.v1); the ported stages' statements are the ℚ
   stages' texts with `ℚ` replaced by `K₀` (item 15).
5. *Path coverage.* `integrateMCcK` has `integrateMCc`'s branches (genus 0: zero residues → C4b, rational residues →
   `ratBranchC0`, otherwise `rbBranchC0`; genus ≥ 1: the same three through C6c-5; anything not accepted →
   `outOfScope`). The end-to-end path test runs at the build on `ℚ(i)` inputs reaching each branch (S-K3).
6. *Stand-ins.* `integrateMCcK`'s body is `sorry` in the draft; it is the port of `integrateMCc`'s body, pinned at
   the build. Recorded here; S-K3 re-runs on the computed run.
7. *Failure-site table* (below), checked by `check_failure_sites.py`.
8. *Mutation table* (shared harness, `--strict-listings`; exit 0): 9 caught of 9 (`toK`, `ofKE`, `ofKA`, `ofK`;
   by `#guard`), and in the proofs-on mode 9 caught of 9 (`Valid`, `SCK`, the refusal meaning, `Holds` on
   `integral` and on `notElementary`, `gVal`, `CompleteOn2K`'s `refused_meaning`, the realization's curve
   equation, `rootsZK`). The proofs-on catches are the point of the instance design: any divergence from the
   signed ℚ text breaks `holds_ofK`, `completeOn2_of_K` or the `rfl` checks.
9. *Reach through the Lean entry points:* at the build (S-K3) and at the switch (the parity and class C sets).
10. *Non-vacuity:* S-K5 `exists_algRealK` (every `SCK` input has a realization over `AlgebraicClosure K₀`).
11. *Routing conservativity:* at the switch (gate 2), not stage 1 (no routing change at gate 1).
12. *Negative controls are non-vacuous:* the mutants above fail; at the build, the statement check's perturbations.
13. *`ImplSound`:* not applicable (no level questions are implemented here).
14. *Statement check in ci.yml:* at the build (`Test/Adr65GKStatements.lean` and its script).
15. *Generalization keeps hypotheses.* S-K1 against `completeOn_MCc`: no hypothesis dropped; it adds only the
    instance `[ClassCBase K₀]` (discharged at `ℚ` and `NF P`). S-K2 is `completeOn_MCc`'s statement with
    `integrateMCcQ`. `CompleteOn2K.sound` adds `[IsScalarTower K₀ Ck L]` (item 16).
16. *Adversarial instances.* `ClassCBase`: `fs` carries its spec and `emb` is a ring hom, so forgeries are limited to
    legitimate alternatives (a larger `B`, conjugation as `emb`); S-K1 holds for every instance, so the build adds a
    permanent `#guard` that the run's verdict is the same under `ℚ(i)`'s identity and conjugation instances. The
    realization: without `IsScalarTower K₀ Ck L` the constants of `K₀` could reach `L` other than through `Ck`,
    and `Holds` (which reads `μ` through `K₀ → Ck → L`) would be false for a sound answer; so the binder stays in
    `CompleteOn2K.sound`, and `sound_hom` shows every `κ : K₀ →+* Ck` supplies it.
17. *Section hypotheses:* the draft compiles with `Risch.Lint.DroppedHyp` active (imported through `C6c7.Main`); no
    flag. `sound_hom` omits the unused instances explicitly (`omit … in`).
18. *Prop structures body-pinned:* `CompleteOn2K` and `AlgRealK` are named by signed statements; both get body pins
    in the statement check (as `CompleteOn2`'s).

| failure site | what goes wrong | excluded by |
|---|---|---|
| the generic spec at `ℚ` differs from the signed ℚ spec | ℚ statements would need re-signing | `holds_ofK`, `completeOn2_of_K` |
| constants of `K₀` reach `L` other than through `Ck` | a sound answer's `Holds` fails | `CompleteOn2K.sound_hom` |
| no realization exists | every answer vacuously sound | `exists_algRealK` |
| the ℚ run through the generic one is incomplete on the signed scope | `integrateMCcQ` refuses an `SC` input | `completeOn_MCcQ` |
| the generic run is unsound or incomplete at `NF P` | wrong or missing answers over number fields | `completeOn_MCcK` |
| a refusal reason is false | a refusal claims something untrue of the input | `completeOn_MCcK`, `completeOn2_of_K` |

Item 7 output: `python3 scripts/check_failure_sites.py notes/decisions/0065-class-c.md --section "28.49 Field-generic
class C" --draft ~/scratch/adr65/s1/Draft.v1.lean --root <main worktree>`: 6 rows ok, "failure-site check passed",
exit 0. Item 8 command: `scripts/heavy_run.sh --light scripts/capped.sh 16384 -- python3 scripts/mutate_common.py
~/scratch/adr65/s1/mutants.json --strict-listings --root <main worktree>`: exit 0, "9 caught … 0 unexplained
survivors", proofs-on "9 caught … 0 unexplained survivors".

### 28.50 Roadmap: genus-0 mixed towers over number fields, its own track (lead, 2026-12-21)

From the session's estimate (read-only; G0K is level 0, radicand over ℚ, parametrization over `K`, `integral` only;
`routeExpr6`'s mixed path ties to ℚ in its front end, `toXY`, the parametrization producer, v1's `risch` and the
bridge statements). **Lead:** "Record it in the roadmap as its own track, after analytic's ℚ(i) route and arctan:
(a) the level-n G0 checks and transfer, stated over any K₀ from the start rather than for ℚ(i); (b) arcsin/arccos
on top; (c) radicands with coefficients in NF P. Ownership is decided then. Constants in typed input are built once,
by whichever of your S7 and analytic's front end gets there first. Stay on stage 1."
Rough sizes (working days): (a)+(b) about 8–12 (the level-n checks and transfer over `K₀` are most of it; the run is
analytic's `rischK₀E` over `NF P`); (c) about 7–14 more (`toXY` over `K₀`, a parametrization producer over `NF P`
using C6a-1's `flattenNF` for `NF P(√d)`, readings).

### 28.51 Field-generic class C, stage 1: group 2 (the curve front) built on `adr65-gk2` (2026-12-22)

18 new files under `Risch/GK/` (GCInt: Defs, Herm, Real, Places, Lin, Coords, PlaceOf, Witnessed, Nil, ResInf,
Complete, Embed, EmbedFib, GIS4; GCInt5: Defs, ResRead, Sound; C2: FibreProd), **3,109 lines** (estimate 4,000, stop
5,500), 16 commits `e4f508d1b`…`68026e56c`, pushed; builds; axioms `propext`, `Classical.choice`, `Quot.sound`
(scan of all 314 declarations; re-checked by hand on `herm_sound`, `GReal.res_fin_read`, `GReal.res_inf_read`,
`GReal.det_vals_ne_zero`); `check_gk_imports.py`: 21 modules, 0 forbidden. Scope from a closure fixpoint
(`~/scratch/adr65/s1/g2/ClosureG2.lean`): 330 ℚ-specific declarations in the group's modules. `Div.Data`'s `aexp`,
`aexp'`, `u`, `u'` needed no port (fields of the already-generic `PCert`; S0's textual test counted them).
Retirement map (`notes/adr65-gk-retirement-map.tsv`) extended with every ported function and the reused twins
(`GInput` → `AlgInputK`, `rootsZ` → `rootsZK`, `IsExpansion`, `PlaceCheck`, …).
**Internal statements that differ from ℚ** (unsigned helpers; needed because a ring hom need not fix a general `K`):
lemmas about the realization assume `[Algebra K Ck] [IsScalarTower K Ck L]` (as `CompleteOn2K.sound`); `map_eval₂₂`,
`ffHom_ext`, `exists_place_of_hom(Inf)`, `det_vals_ne_zero` gain a "fixes `K`" (or "fixes `Ck`") hypothesis, discharged
inside the proofs; `card_roots_irr` takes an `IrrCertSystem`'s `check` in place of `checkIrrQZ`.
**Moved to group 4:** `emaxOf`, `fibreC2`, `fibreC2F`, `fibreC2_eq_F`, `checkFibre_fibreC2`: their bodies call M4's
`fibreP` (factoring over `K[z]/(π)`, i.e. the residue-field presentation), which is group 4. Ported there with
`fibreP`, keeping `fibreC2F` and its `@[csimp]` right after the definitions (no new interface; the group's own budget).
**Slow spots noted, not tuned (for OPT, at tuning):** `resFinAt`/`resInfAt` through `PlaceWK.elemSeries` rebuild
y-powers per `i` (as `PlaceWK.G`); `resInfAt` recomputes `infCoords … R.d [0]` and both readings `R.d * denExcept B n n`
at every place; `checkDeriv` recomputes `denExcept B n k` per row; `checkHerm` re-runs `checkDeriv` and recomputes
`derivative H.d` per coordinate; `cPowNeg` powers without reducing mod `μ`; `precK` recomputes the curve-level
`normFyE C B mc` per fibre.

### 28.52 Field-generic class C: D-K1 amendment A (residue-field presentation) and decision 1 revisited — draft v0 for sign-off (2026-12-22)

**Why.** The fibre producer needs every place over `K` of a fibre over an irreducible `π`, i.e. factoring over the
residue field `K[z]/(π)` with the factors written back over `K`. D-K1's `B`/`emb` cannot give that: `π` can split
over `NF B` (`ℚ`'s `B = ℚ(i)`, `π = z² + 1`), the flattened field is larger than `K(α)` whenever `NF B ≠ K`, and `emb`
has no inverse. **Lead (2026-12-22):** option (d): replace `B`/`emb` by a residue-field presentation, a producer whose
output is checked (rule 9c); hold `adr65-gk1` and gate it with the amended D-K1 as one group 1; decision 1 revisited
(below).

**Draft** (`~/scratch/adr65/s1/dk1a/Draft.lean`, sha256 prefix 8e5786bc182de920; `Tests.lean` 8a681147e692a226;
`mutants.json`; compiles against `adr65-gk1` with `sorry` only in four proofs: S-K6, S-K7a/b, the `NF P` instance's
`coordQ_basis`).
- **D-K1a `ClassCBase K₀`:** `fs : FactorSystem K₀`; `d : ℕ` and `coordQ : K₀ → Fin d → ℚ` (additive, ℚ-linear,
  injective) with `basis : Fin d → K₀` of unit coordinates (the proofs are fields); `pres : Poly K₀ → PresW`, the
  producer (untrusted). `B` and `emb` are removed.
- **D-K1a-W `PresW`:** `M : PQ`, `ιb : List PQ` (images of the basis in `ℚ[w]/(M)`), `θ : PQ` (the image of `z`),
  `back : List (List ℚ)` (the back matrix: `NF M`'s ℚ-coordinates → the `K₀`-coordinates in the basis `θⁱ`, through
  the basis of `K₀`). Data only.
- **D-K1a-C `checkPres π w`:** `M` monic, degree ≥ 2, irreducible (`checkIrrZ`), `deg M = deg π · d`; `ι` (ℚ-linear
  from `ιb`) has `ι 1 = 1` and is multiplicative on basis pairs; `π^ι(θ) = 0`; the back map inverts
  `c ↦ Σᵢ ι(cᵢ) θⁱ` on `NF M`'s power basis. `presOf π` = the producer's witness if it passes, else `none`.
- **D-K1a-P `PresComplete K₀`** (a `Prop` class over `ClassCBase`, an instance obligation, so S-K1 can assume it for
  every instance): on monic irreducible `π` with `deg π · d ≥ 2`, the producer's witness passes.
- **Instances.** `ℚ`: `d = 1`, `pres π = (M := π, ιb := [1], θ := w, back := identity)` (as the ℚ run today; a linear
  `π` over ℚ has no presentation: the run keeps its ℚ path for ℚ-linear factors). `NF P`: `coordQ = NF.coord`, the
  power basis; `pres` = C6a-1's `flattenNF` (`M`, `β`, `α`), `ιb = βʲ`, `θ = α`, `back` = the ℚ-inverse of
  `(i, j) ↦ coords(βʲ αⁱ)` (through `solveArr`).
- **Statements.** **S-K6 `checkPres_sound`:** a passing witness gives `Fact (Irreducible M)`, a ring hom
  `ι : K₀ →+* NF M` equal to `ιOf w`, `π^ι(θ) = 0`, and `c ↦ Σ ι(cᵢ)θⁱ` a bijection `K₀ⁿ → NF M` with inverse `backOf`.
  **S-K7a/b:** `PresComplete ℚ`, `PresComplete (NF P)`.
- **What else changes.** The "rational residue" test reads `coordQ` (a residue is rational iff its coordinates are those
  of a rational multiple of `1`); decision 1's coordinates come from `coordQ`. S-K1 gains the instance argument
  `[PresComplete K₀]`. Group 1's package is updated (D-K1a's body pins, the instances, the new statements) and gated
  with it as one group 1. Analytic's real-place reading still fits: a real place `κ : K₀ →+* ℝ` and a real root of `M`
  restricting to it through `ι` are a separate checked witness on top of a checked presentation; readings quantify
  over both. **O5 update:** for `ℚ(a, b)` (`FQ k`) both new parts change: `FQ k` has no finite ℚ-coordinates and no
  absolute number field to present residue fields in, so `d`/`coordQ`/`basis`/`pres` give way to a torsion-system
  interface with the p-adic implementation (`ℚ`, `NF P`) and a specialization one (`FQ k`).

**Checklist (items 1–18) on amendment A.** 1 (9c): `PresW` is a witness, every part checked by `checkPres`; the
producer is untrusted; nothing supplied is problem data. 2 (degenerate): linear `π` over ℚ rejected (no NF of degree
1; tested); reducible `π` presented by one factor's field rejected by the degree check (tested); reducible `M`
rejected (tested); `ι(1) ≠ 1` and non-multiplicative `ι` rejected (tested, each so that only that check catches it);
the conjugate root (`θ = −w` for `z² + 1`) is legitimate and passes (tested). 3 (honest controls): the producer's
witnesses pass for `z² + 1`, `z³ − 2` over ℚ and `z² − 3`, `z − √2`, `z² + 1` over `ℚ(√2)` (tested). 4: D-K1a,
D-K1a-W/C/P and S-K6, S-K7a/b stated. 5/6: the generic run uses `presOf`; stand-ins: S-K6/S-K7 proofs (`sorry`) are
built after sign-off. 7: the table below. 8: shared harness on `mutants.json`, `--strict-listings`: 6 caught, 1
equivalent (M3, `ι(1) = 1`, implied by multiplicativity and the back check: `ι(1)` is an idempotent of the field
`NF M`, and `ι = 0` cannot span), exit 0. 9/11/14: at the build. 10: S-K5 unchanged. 12: the mutants. 13: n/a.
15: S-K1 keeps its hypotheses and adds `[PresComplete K₀]` (an instance obligation discharged at ℚ and `NF P`).
16: adversarial instances: a producer that always fails is excluded by `PresComplete`; a wrong witness is excluded by
`checkPres` (tested forgeries). 17: no `Prop` section variables. 18: `PresComplete` is a `Prop` class named by S-K1:
body-pinned in the package.

| failure site | what goes wrong | excluded by |
|---|---|---|
| a witness presents the wrong field (wrong `M`, `θ`, `ι`, or a reducible `π`) | places over `K` computed in a different field | `checkPres_sound` |
| the producer fails on a valid `π` | the run refuses an input in scope | `presComplete_Q`, `presComplete_NF` |

**Decision 1 revisited (analysis, read-only; `~/scratch/adr65/s1/d1an/` scope).** The lead's route (residues in
coordinates over a ℚ-basis of `K`, one integer divisor per coordinate) **carries over, and the multi-coordinate
argument is already proved**: `torsion_of_elementary_CK_of` (`Risch/GC/C6c/SemTorsCK.lean`) is Trager's span step
(`trager_span_any`) with the coordinate functionals `lamK` and gives one torsion statement per coordinate divisor; for
residues already in `K` the averaging map is the identity (`avgOver_self`), so the generalized rational branch is that
argument with no base change. The run side exists too: `rbFactorC0`/`rbFactorC1` are "the rational branch per
coordinate" over a residue field; the generalized branch is their body with `C` itself, no averaging, and block
coefficients `θᵏ·g_k/(m·N)`; at ℚ (`d = 1`) it is today's single block. Rough cost: 1,000–1,300 new lines (residue
divisor by coordinates, S1 per coordinate, S9 per coordinate, the genus-0 and genus-≥1 gates, the residue-free tail,
bookkeeping), reusing `trager_span_any`, `lamK`, `avgOver_self`, `principal_descent_gen`, `ordAtC`, `prinOfC`,
`residueFreeC`. **The root-block route does not work as written** for a residue `√2` over `ℚ(√2)`: linear factors are
assumed to have rational roots throughout (`rbAtC0`'s linear case, `psiOf` zeroing them, `avgOver` killing `√2`:
`avgOver_zero_sqrt2`), and with only linear factors `rbTail_residueFree` is false (documented, `SemTail4.lean`).
Making it work needs `ψ`/`reconE`/`exists_recon`/`checkPsi` restated over `K` (about 3,100 lines). **Recommendation:
the Trager-style generalized rational branch** (power basis of `K` first); the root-block branch over `K` keeps
residues outside `K`. Tests at the build: genus 0 `y² = x`, `√2·dx/x` (integral, `√2·log x`); genus 1 `y² = x³ − 2`,
`5√2·dx/((x − 3)·y)` (not elementary: the `√2`-coordinate divisor `(3, 5) − (3, −5)` is non-torsion, Nagell–Lutz);
the same with `1 + √2`; the ℚ regressions unchanged. Statements false over `K` as written (to be restated, not ported):
`resDivC` (`q.den`), S1 `resDivC_res` and S9's `hS1`, `res_of_match`/`phiC_rat`, `hnl_of_resRat` (true only if the
guard means "splits over `K`"), `rbTail_residueFree`, `checkPsi_linear_zero`, `rbAtC0`'s linear case, the `pC(g/m)`
blocks.

Item 7 output: `check_failure_sites.py … --section "28.52 Field-generic class C" --draft
~/scratch/adr65/s1/dk1a/Draft.lean`: 2 rows ok, "failure-site check passed", exit 0 (the instances' completeness is
named by `presComplete_Q`, `presComplete_NF`, from which the instances are built).

**Lead (2026-12-22): signed off** D-K1 amendment A (§28.52, `7b61464be`: D-K1a, D-K1a-W/C/P, S-K6, S-K7a/b, the two
instances) and the Trager-style generalized rational branch as decision 1's design. Conditions: prove S-K6 first (stop
if it needs a change); group 1 (amended) gates as one package with updated pins and perturbations, at its turn after
oom-guard; the amendment counts in group 1's budget, the branch in group 5's; report before group 5 would pass its stop;
the three `√2` tests and the ℚ regressions become permanent guards.

### 28.53 Field-generic class C, stage 1: overnight decisions and the group 1 package sign-off (2026-12-22)

Built overnight on `adr65-gk5` (not merged; groups 1–5 chain `adr65-gk1` ← … ← `adr65-gk5`): the generalized rational
branch over `K` (run side `901dce29e`; soundness and totality of both genera through C6c's semantic layer over `K`,
`ba9fde64d`: `ratBranchC0K_holds`/`_ne_refused`, `ratBranchC1K_holds`/`_ne_refused`, internal); the genus ≥ 1
base-point search over `K` (`63e2fae82`, `afc96be60`: `xASearchK`, `baseSearchK_spec`, `ratBranchC1Ks_holds`/`_ne_refused`).

**Item 17 (lead): the base point when `deg π · d < 2`.** Option (a), triggered exactly when `deg π · d < 2`:
present `K[z]/(z² + 1)` (irreducible over `K` when `d = 1`), `K′ = NF M`, `y_A = ι(−π₀)` (C6c-4 departure 5's analogue).
When `deg π · d ≥ 2` and `presOf` returns none, that `x` is rejected and the search moves on, as the ℚ code's
`checkFlat` guard (never the fallback; unreachable under `PresComplete`). Tests: a `d = 1` input with a linear first
factor (M = z² + 1), a `d ≥ 2` input that never uses it, and the mutant "fall back whenever `presOf` fails", caught
by a broken-producer test (`mutate_common.py`: 1 caught, exit 0). Item 18 (lead): that reading confirmed.

**Lead (2026-12-22): signed off** the amended group 1 package (`adr65-gk1` at `99de68df4`: amendment A in
`Risch/GK/Defs.lean`; `Test/Adr65GKStatements.lean` with the old D-K1 pins dropped and S-K6/S-K7a/b, the D-K1a body
pins, instance fields and constructor types added; negative control in four parts a 26, b 24, c 22, d 25 (85 s,
78 s, 74 s, 82 s under the lock); part d wired in `ci.yml`/`fullsuite.sh`; RISCH-0065-88). Merge main and gate next.

**Lead (2026-12-22): decisions.** (1) Group 4 next (group 2 was already built). (2) Group 3's fibre producer presents
residue fields through `ClassCBase (NF P)` instead of M1's `alphaIn` route (an untrusted producer; output passes
`checkFibreK`). (3) The generic run's services are fixed (`Fk = ClassCBase.fs`, `Sk`, `FDk = factorSystemNF`), to be
confirmed again at D-K2's sign-off. (4) Group 4's budget: estimate 7,000, stop 8,500; the overall stop (37,000)
unchanged. (5) Root-block divisors over `K` are split by `coordQ` (`deg Rᵢ · d` divisors per factor, log coefficients
`c_k · basis_j`). (6) Mixed linear and nonlinear factors mirror ℚ, "linear" meaning linear over `K`, the averaging
map relative to `K`: the rational branch when every residue is in `K`, otherwise the root-block branch, folding the
`K`-residues in. (7) Base change `K → Kᵢ = NF(presField w)` by a computable coefficient map through `ιOf`, with S-K6's
`ι` in proofs. (9) The semantic layer counts in group 5. (10) Accepted: coordinates with divisor 0 are skipped; the
base point is a witness checked by `baseCheckC`. (16b) `ratBranchC1K_holds`/`_ne_refused` keep the stronger form
(no genus hypothesis). Addition for (5)–(6): a permanent test over ℚ(√2) where a linear factor carries residue `√2`
(or `1 + √2`) and another factor is nonlinear, so the mixed branch folds a residue in `K∖ℚ` into the root-block run;
an integral case and a not-elementary case (the `√2` coordinate deciding it) if both can be found; stop and report if
it needs anything beyond (5)–(6).

**Lead (2026-12-22, later): group 4's base change, option (a), written generically.** Base change is written over a
general `φ : K → Kᵢ`, with the existing ℚ results (M2 `B2`/`CheckBC`/`ExpBC`/`BCMap`/`Under`/`Bases`/`DivBC`/`LocalBC`,
C6a's base-change files) as instances of it; each pair is recorded in the retirement map. `rbFactorC1K` carries both
proofs (`checkAccept_runK`, `suppFacts_runK`) exactly as ℚ's `rbFactorC1`, with no run-time checks in its body.
Reason: the tool does not use the generic run before the switch, which needs these proofs for S-K1 anyway; run-time
checks would put text into D-K2's signed body to be removed or kept for no reason. Budget: group 4's stop 8,500 → 9,000
(report at 8,500), group 5's stop 12,000 → 11,500; the overall stop stays 37,000. If restating the ℚ results as
instances costs much more than a port, stop and report first. Then the genus ≥ 1 run and the not-elementary half of the
mixed test. (The hour's look: no direct instantiation; ≈ 25 ℚ-specific proof steps, none through `ratCast`; port-sized,
≈ 2,600–2,900 lines.)

**Lead (2026-12-22, evening): group 4 stop 9,000 → 10,500, taken from group 5 (stop 11,500 → 10,000); overall 37,000
unchanged.** Group 4 (8,189 inserted at `47d7f1384`; net ≈ 6,840, the ℚ base-change files shrinking as instances of the
generic ones) finishes as one piece: the C6a closure, `suppFacts_runK`, `rbFactorC1K`/`rbAtC1K`/`rbBranchC1K` carrying
both proofs, the not-elementary mixed test, and `GK/M2/BCData` merged into `GK/BC/Data`. Line reports from now on give
both inserted lines and the net change. Before group 5's remainder: a one-hour scope scan (the root-block semantic
layer, D-K2, S-K1, S-K3, measured from `completeOn_MCc`'s closure) against the overall 37,000, including what stage 3
could retire and the net size; the decision on the overall stop is taken then, before the work.

**Lead (2026-12-22, evening): group 5 scope scan and the overall stop.** Scan (`~/scratch/adr65/s1/g5scope/REPORT.md`,
on `adr65-gk5` `47d7f1384`): group 5's remainder ≈ 6,900–9,600 inserted (root-block semantic layer port 4,450–6,200;
restating `DescentK`/`FFRed`/`Descent`/`PlaceOverK`/`BCK` over `φ` 1,400–1,600; D-K2 60–120; S-K1 assembly 650–850;
S-K3 guards and D-K2 pins 400–800); stage 3 could delete 8,236 ℚ lines (switch only), 14,729 (with ADR 0068's
`Coverage*` restated), 65,219 (milestones 3 and 4 retired), 71,975 (both). **Overall stop 37,000 → 40,000; group 5's stop
10,000 → 15,500, report at 13,500.** Decisions: (1) the genus ≥ 1 dispatch follows the same rule as decision 6,
mirroring ℚ's, and is signed with D-K2's body, together with decision 3's confirmation and the §28.48 O5 `coordQ`
reminder; (2) `DescentK`, `FFRed`, `Descent`, `PlaceOverK`, `BCK` are restated over `φ` with the ℚ files as instances,
pairs in the retirement map; (3) group boundary: the genus ≥ 1 root-block exits in group 4, `C6a/ReadBC` in group 5;
(4) retiring pinned ℚ bodies (`Test/Adr65C6c`, `C6c5`, `C6c7`, `C7a`, `Adr68c` statement files) is decided at stage 3
with its own sign-off. The 350 root-block lines the scan counted as ported only by a name match are checked early in
group 5. Line reports give inserted and net lines.

**Lead (2026-12-22, night): group 4's last pieces.** (1) The genus ≥ 1 totality proof (`rbAtC1K_ne_noOrder`,
`rbBranchC1K_ne_refused`) stays in group 4 (stop 10,500). (2) The not-elementary mixed guard: a cheaper guard showing
that the `√2` coordinate decides (the `√2`-coordinate divisor and its order step directly); the full-run guards
(396 s, 347 s) stay in scratch until the run is tuned, then are promoted; budget entries (≈ 500 s) only if the cheaper
guard cannot isolate the `√2` coordinate's effect, and only after telling the lead. (3) `coordQ`: decided when D-K2's body
comes for sign-off. Then group 4 is done, reported with inserted and net lines.

**Lead (2026-12-22, night): OPT's speed-ups in the generic callers.** OPT's `integrateMCc` speed-ups are on main
(`e69a972`): `Risch/GC/C4/LiftFast.lean` (`@[csimp] liftWN_eq_F`, `liftWNF`) and `Risch/GC/C6c/PrinFast.lean`
(`@[csimp] prinOfC_eq_F`, `prinOfCF`). Every GK module whose compiled definitions call `liftWN` or `prinOfC` (the
generic genus-0 and genus ≥ 1 callers: `RatK`, `RatK1`, `RBK`, `RBK1`, `C4/Defs`, `C4/ReadRes`, and any other found)
imports both, on `adr65-gk6` (group 5; `adr65-gk5` stays frozen for its gate). A permanent compiled-callers test
(`Test/Adr65GKCsimpCalls.lean`, modeled on FRONT's `Test/Adr65C7aCsimpCalls.lean`) reads the compiled IR and checks that
each caller calls `liftWNF`/`prinOfCF` and not the old versions, with a control the check must reject. The IR check of
`remBlocksP`'s fast version joins it once that exists.

**Lead (2026-12-22, night): group 5 steps 1–3 questions.** (1) `FFRed` needs no restatement (already generic over any
field map); its three parallel coefficient maps (`FFRed.bcMap`, M2 `bcMapK`, `GK.BC.bcMap`) are duplication debt,
recorded in the group notes and the retirement map, to clear at stage 3 or during tuning. (2) The internal hypotheses
`hεK` (`res_fin_bc`/`res_inf_bc`), `hτ` and `hK` (the root-block semantic layer) are accepted, provided each is
discharged at the run by a named lemma (`embP_presHom`, `isAlgebraic_NF`, …) and none appears in a signed statement;
each is listed with its discharging lemma in the group notes (`notes/adr65-gk-group5.md`).

**Amendment B to signed text (lead, 2026-12-22): `PresComplete` on the run; D-K3 and S-K2 without a class binder.**
Found while drafting D-K2's package (`~/scratch/adr65/s1/dk2/`): the signed slot `integrateMCcK` (draft v1) takes only
`[DecidableEq K₀] [CharZero K₀] [ClassCBase K₀]`, and amendment A added `[PresComplete K₀]` to S-K1 alone; the genus ≥ 1
stages need it (`xASearchK = Nat.find (exists_baseOKK …)`, whose existence uses `checkPres_presPolyK` from
`PresComplete`): `DK2.lean` with the slot's binders fails to synthesize `PresComplete K` at the `ratBranchC1Ks` and
`rbBranchC1K` calls; with `[PresComplete K₀]` every D-K2 definition compiles (`DK2a.lean`; reproduced 2026-12-22).
D-K3 (`integrateMCcQ [ClassCBase ℚ] …`) and S-K2 (`completeOn_MCcQ [ClassCBase ℚ] : CompleteOn2 SC integrateMCcQ`) take
a `ClassCBase ℚ` binder that shadows the library instance. **The adversarial instance:** the library `ClassCBase ℚ` with
`pres := fun _ => default` (a witness failing `checkPres`, `M = 0`): no `PresComplete ℚ` holds for it, the genus ≥ 1
base-point search has no passing `x` (even the `z² + 1` fallback fails `checkPres`), so S-K2's proof from S-K1 does not go
through for it; `probe3.lean`: the shape with the binder fails, without it compiles. (No formal counterexample to S-K2
under that instance was built; the binder is dropped because the statement must not depend on it.) **Amended:** (a) `integrateMCcK` takes
`[PresComplete K₀]` (no built code changes; S-K1 unchanged); D-K3 and S-K2 drop `[ClassCBase ℚ]` and use the library
instances (`ClassCBase ℚ`, `presComplete_Q`); `probe2.lean`: D-K3 compiles without the binder. The new binders are
pinned in D-K2's statement package.
**Audit of §28.49–§28.53's signed texts for the same flaw** (a class binder admitting an instance the text is false for,
or shadowing the library instance): D-K0 (`AlgInputK`, `SCK`, `AlgRealK`, `Holds`, `meaningK`, `CompleteOn2K`,
`toK`/`ofK`): `[Field K₀]` only, no class binder. D-K1/D-K1a (`ClassCBase`, `PresW`, `presField`, `ιOf`, `backOf`,
`checkPres`, `presOf`, `PresComplete`): generic in `[ClassCBase K₀]` by design; correct for every instance (the
coordinate laws are fields of the class; `checkPres` checks the producer). S-K6 `checkPres_sound`: true for every
instance (it assumes only the class's own laws). S-K7a/b `presComplete_Q`, `presComplete_NF`: no class binder (the
library instances). The two instances: `ClassCBase ℚ`; `ClassCBase (NF P)` with `[Fact (Irreducible P.poly)]` only (a
`Prop`, not a choice). S-K0 `completeOn2_of_K`, S-K0b `sound_hom`: no class binder. S-K5 `exists_algRealK`: binder
`[ClassCBase K₀]` unused (true for every instance; harmless, kept as signed). D-K2 `integrateMCcK`, S-K1
`completeOn_MCcK`: generic in `[ClassCBase K₀] [PresComplete K₀]`, true for every lawful pair (the factor system, the
coordinate laws and `PresComplete` are what the proofs use). **Flawed:** D-K3 and S-K2 only (amended above). **The `NF P`
headline** (§28.49's failure-site row "the generic run at `NF P`", excluded by `completeOn_MCcK`): not stated as its own
signed text; it is S-K1 at `K₀ := NF P` with the library instances. To keep it free of the flaw, D-K2's package states it
as `completeOn_MCcNF {P} [Fact (Irreducible P.poly)] : CompleteOn2K (NF P) SCK integrateMCcK` (the `Fact` its only
binder) and pins it.

### 28.54 Field-generic class C, stage 1: the D-K2 package — signed off (lead, 2026-12-22)

**Signed off** (lead, 2026-12-22), as presented: the body with `[PresComplete K₀]`, decision 3's fixed services
(confirmed), S-K1, S-K2 and the `NF P` headline, the S-K3 guards, the pins, and the new negative-control part e with
its `scripts/` change; at landing, the S-K3 files share one helper module. **Definitions.** D-K2 `integrateMCcK` (with amendment B's `[PresComplete K₀]`) and its stage functions
`genusMCK`, `integrateMC0K`, `integrateMC1K` (`~/scratch/adr65/s1/dk2/DK2.lean`): `integrateMCc`'s, `genusMC`'s,
`integrateMC0`'s and `integrateMC1`'s bodies with each stage replaced by its port (side-by-side diff: `DK2-vs-Q.md`;
the bodies differ only by port names). D-K3 `integrateMCcQ` without a class binder (amendment B). **Statements:** S-K1
`completeOn_MCcK` (signed text, amendment A's `[PresComplete K₀]`), S-K2 `completeOn_MCcQ` (amendment B), the `NF P`
headline `completeOn_MCcNF` (amendment B): all proved in scratch (`SK1.lean`), axioms `propext`, `Classical.choice`,
`Quot.sound`.

**Decision 3 confirmed** (lead, at this sign-off): D-K2's text names no service; its stages read
`Risch.GK.C4.Fk K = ClassCBase.fs`, `Sk K = (Fk K).toIrrCert`, `FDk = factorSystemNF`. **Decision 6 / the genus ≥ 1
dispatch:** zero residues ↦ `residueFreeC`; every residue in `K` (`resRatC` over `K`) ↦ `ratBranchC1Ks`; otherwise
`rbBranchC1K`, as ℚ's `integrateMC1`. **`coordQ`:** nothing to decide here (I2 of O5b); D-K2 adds no use.
**The derivation is fixed to `d/dx` by choice** (lead, 2026-12-22): `checkDeriv` and `AlgRealK` (`x′ = 1`, constants
`Ck`) fix it, so curves over a transcendental level will need a supplied derivation; nothing to rework now.

**Failure-site table.**

| failure site | what goes wrong | excluded by |
|---|---|---|
| a genus-0 answer is wrong | an `integral` that does not differentiate back, or a false `notElementary` | `integrateMC0K_sound` (through `logBranchC0K_holds`) |
| a genus ≥ 1 answer is wrong | the same at genus ≥ 1 (base point, order step) | `integrateMC1K_sound` (through `logBranchC1K_holds`) |
| residues in `K∖ℚ` reach code that assumes rational linear factors | a wrong root-block answer | `integrateMC0K_sound`, `integrateMC1K_sound` (decision 6: `hnl_of_resRatK` in the dispatch) |
| the genus-0 run refuses an in-scope input | incompleteness | `integrateMC0K_refused` |
| the genus ≥ 1 run refuses an in-scope input (no base point, no order) | incompleteness | `integrateMC1K_refused` (`logBranchC1K_ne_refused`, `baseSearchK_spec`) |
| the genus dispatch sends an input to the stage that refuses it | incompleteness | `integrateMCcK_refused` |
| a refusal reason is false | a refusal claims something untrue of the input | `integrateMCcK_refused` |
| an invalid input gets an answer | an answer outside the specification's domain | `integrateMCcK_refused_of_invalid` |
| the run is used with a producer that never passes `checkPres` | the base-point search has no passing `x` | `completeOn_MCcK` (amendment B: `[PresComplete K₀]` on the run, so no such instance can be passed) |
| the ℚ run through the generic one is incomplete or unsound | wrong ℚ answers at the switch | `completeOn_MCcQ` |
| the generic run at `NF P` is incomplete or unsound | the headline over number fields fails | `completeOn_MCcNF` |

**Before the gate (lead, at the sign-off).**
1. **M12, the run's `checkAccept` test.** The lead asked for a test where a forged producer's certificate fails
   `checkAccept`, so that the run must refuse, or the reason none can reach that point. **None can:** the
   certificate comes from `R2.absIrrDecide inp.C`, a fixed function whose only instance arguments are `[Field K]
   [DecidableEq K]` (`Risch/GC/R2Decide.lean`). It reads neither `ClassCBase` nor `PresComplete`, and `DecidableEq`
   is a subsingleton, so no instance a caller passes can change the certificate. A test that fails when the check is
   dropped would need an input on which `absIrrDecide` accepts with a certificate failing `checkAccept`, that is, a
   bug in `absIrrDecide`. Under `SCK` there is none (`absIrrDecide_complete`; S-K1's `checkAccept_of_SCK`). Outside
   `SCK` no such input is known, but `absIrrDecide`'s acceptance is not proved sound by itself: soundness goes
   through `checkAccept` (`accept_sound`). So the test stays, listed in the mutation table as required by S-K1
   (`integrateMC0K_sound` applies `logBranchC0K_holds`, which needs `hA`). Added at landing: `Test/Adr65GKDK2g.lean`
   checks over `ℚ(√2)` that `checkAccept` passes `absIrrDecide`'s own certificates on `y² = x` and `y² = x³ − 2` and
   rejects two forgeries of each (`δ₁ := 0`; `δ₁` raised by one, which only `Bi = z^δ·B` can reject). (A third
   candidate, the finite basis given as the basis at infinity, is no forgery on these curves: the two bases coincide
   there, so `checkAccept` rightly accepts it; first landing run, corrected in `046756df8`.) This is the check
   over `K`, not the run's use of it.
2. **A genus ≥ 1 root-block `integral`: found.** (T1) `dx/(x·y)` on `y² = x³ − 2` over `ℚ(√2)`. Its residues
   `±√−2/2 ∉ ℚ(√2)` lie at the flexes `(0, ±√−2)`, so the divisor is `3`-torsion: `3·((0, √−2) − (0, −√−2))` is the
   divisor of `(y − √−2)/(y + √−2)`. The route is guarded as `(accepted, genus 1, not resZero, not resRat)`, so the
   input takes `rbBranchC1K`. The answer is `integral`, with residue polynomial `z² + 1/2` and log coefficient `1/6`,
   compared with one specific value in `Test/Adr65GKDK2h.lean`: 67.6 s, peak 5.5 GB, under the 300 s default. Not
   tried to the end: `6·dx/(x² − 3)` on the same curve (principal, `N = 1`; still running after 5 min, stopped)
   and `√2·dx/(x·y)`. The mixed genus ≥ 1 input M1 (347 s) stays in scratch until tuning.
3. **D-K3's agreement with the ℚ run rests on five inputs** (`Test/Adr65GKDK2f.lean`: J1, Q2, J4, H1 with the
   `d = 1` fallback, and R1): verdicts and written forms are identical there. This is a spot check, not evidence of
   agreement in general. **The real check is the switch's comparison** (parity, the class C set and the Bee), which
   runs when route R's switch is its own gate.

**Landing** (`adr65-gk6`): D-K2 and D-K3 in `Risch/GK/C6c7/Run.lean`; S-K1, S-K2 and `completeOn_MCcNF` in
`Risch/GK/C6c7/Complete.lean`. The S-K3 helpers are in `Risch/GK/C6c7/TestData.lean`: untrusted test support that no
proof uses. It is in `Risch/` because `Test/` files cannot import each other and `lakefile.toml` stays unchanged. The
guards are `Test/Adr65GKDK2a.lean`–`h.lean` (h is item 2's T1). The pins are appended to
`Test/Adr65GKStatements.lean` (`Risch.AlgCK.PinDK2`), and part e of `scripts/test_adr65gk_statements.py` (wrapper
`scripts/test_adr65gke_statements.py`) holds the 14 perturbations; it is wired in `fullsuite.sh` and `ci.yml`.
`Complete.lean` does not import `Risch.GC.C6c7.Core` (condition 5: `check_gk_imports.py`, 0 forbidden chains).

**Checklist results (from the package, `~/scratch/adr65/s1/dk2/PACKAGE.md`).** Items 1–6 as in the package. Item 7,
the failure-site table above: `check_failure_sites.py`, 11 rows ok, exit 0. Item 8, the shared harness on
`~/scratch/adr65/s1/dk2/mutants.json` (`mutate_common.py --strict-listings --timeout 900`, BASE 247.5 s, peak 6,948
MB), exit 0:
```
summary: 11 caught, 0 equivalent, 1 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory [], 0 listed crashed [], 0 unlisted crashed []
```
M1–M11 are caught. M12 (the `checkAccept` test dropped) is required by `completeOn_MCcK` (item 1 above). The
statement package's negative control (part e): 2 positive and 14 negative controls, each rejected at its comparison.

### 28.55 D-K2 landed; the switch planned; its dry run (2026-12-23)

**Landed.** Merged to `main` through the gate: merge `b9df077`, record `a8f7bb839`. Local CI passed; no timed item
came within 80% of its limit (891 items). Before the gate: `adr65-gk6` merged with `main`, build (13,421 jobs) and
preflight passed; full suite 809 files, 0 failures; the four CI self-tests passed.

**Lead, 2026-12-23:**
1. `test_preflight.sh` case 21 (`5ee34ee0b`, option (a): the expected count subtracts RB/ modules reached only
   through `Risch.GK`) signed off. It has broken twice on correct changes, so it is recorded as debt: it should check
   named modules, not a count (`notes/known-debt.md`, 2026-12-23-preflight-case21-count).
2. The switch's speed criterion: compiled code only (rule 25): median at most 10% slower and no new timeouts, on the
   parity set and the class C timing set. Every input over 1 s that gets more than 25% slower is listed. For `Test/`
   files, the only condition is that none goes above 80% of its limit. No interpreted timings.
3. The switch plan (route R, §28.48 step 3) approved, with these changes:
   - The main comparison is direct, `integrateMCc` against `integrateMCcQ`, on every class C input, including those
     milestones 3 and 4 answer: verdicts, written forms, times. The `integrateMC` comparison is the second check.
   - The old run gets an end point: the comparison record lists what still depends on `integrateMCc` and what
     retiring it would take (re-prove, restate or drop), and the lead decides.
   - The switch is built after OPT's generic move is on `main`, and that move starts from `main` after gk6.
4. M12's explanation accepted: no forged certificate can reach the run's `checkAccept` test.

**The dry run** (compiled code, light jobs, first pass at the tool's 60 s limit; `integrateMCc` against
`integrateMCcQ`, each in its own process; harness and data in `~/scratch/adr65/s1/switch/dry/`):
- **Inputs:** 491 candidates (the class C timing set 71, the parity set 136, the Bee's 284 indefinite integrands).
  147 reach class C's input.
- **Verdicts and answers:** both runs answer 111 of them, with identical verdicts and identical raw answers (hash of the
  answer data) on all 111: 84 `integral`, 26 `notElementary`, 1 refused. The comparison's control (a changed answer
  hash and a changed verdict planted in a copy) is caught.
- **Times** (78 inputs both finish, ≥ 50 ms): median new/old 0.955, p90 2.16. By set: the class C timing set 1.056
  (30), the parity set 0.962 (24), the Bee 0.899 (24). 18 inputs over 1 s are more than 25% slower (worst
  1.1.2.3:271, 26.5 → 55.6 s).
- **Finished by the old run only** (light mode): 1.2.1.2:3828, 1.2.1.2:3836 (10.4 s and 10.6 s old) and
  bee:2024-final-TB1 (33.8 s old). 33 more finish in neither run within 60 s. All 36 are re-timed under the lock
  after the gates (`retime-shortlist.json`).
- **Where the time goes** (stage harness, 6 inputs, all through the root-block branch):
  - Before that branch, the stages take the same time in both runs.
  - Per nonlinear residue factor, the `ordAtC` part is 3.1–4.6× slower for base-point fields of degree 2–4, and
    8.5× at degree 9 (3828).
  - The base search is 2–4.5× slower; `resDivCK` +10–20%; `prinOfC` and the answer step are unchanged.
  - `ordAtC` is the same function in both runs. Its arguments differ: the embedding (`presHom`/`ιOf` against
    `embOf`) and the certificate system (`FDk` against `C4.F P`). These two are not yet separated.
  - Sent to OPT as facts (`~/scratch/notes-between/TO-OPT-2026-12-23-switch-dry-run-hotspots.md`).

**The old run's exclusive part** (environment scan, `~/scratch/adr65/s1/switch/retire/`):
- After the switch, 40 declarations are reachable only through `integrateMCc`: the definitions `integrateMCc` and
  `integrateMC1`, and 38 theorems (C6c7/Core's S1–S5; GC/C6c5 30; GC/C6c/RunARef 6; GC/C6c4 `xASearch_spec`).
- `integrateMC0` stays, used by Analytic.AC4.
- `rbBranchC1`/`ratBranchC1` stay, used by the GK ports.
- Tests naming the old run: 10 files.

### 28.56 Symbolic parameters (constants in ℚ(a)): the plan, the lead's answers, and a correction to §28.45a (2026-12-23)

**Correction to §28.45a, Part 2.** §28.45a says a `notElementary` answer holds "for all a outside a proper
Zariski-closed set". That is false in general.
- The values a₀ where the divisor D_{a₀} becomes torsion can be infinitely many (countably many) complex numbers,
  and a proper Zariski-closed subset of the a-line is finite.
- For rational a₀ they are finitely many (Masser–Zannier 2020, Proposition 1.4; checked below). Nothing about
  particular values would be proved by the run.
- §28.45a stays as the verbatim record of the session text; this section supersedes its "honest statement" for
  `notElementary`.

**The plan** (plan only, printed in the session 2026-12-23):
- **Carries over unchanged.** The generic GK run, `R2.absIrrDecide`, `checkAccept`/`checkMax`, Hermite, residues,
  genus, `prinOfC`, and `FQ k`'s arithmetic.
- **Another algorithm.**
  - Factoring over ℚ(a): specialize, Hensel-lift (a − a₀)-adically, recombine.
  - Generic shift-and-norm factoring over K₀(θ).
  - Simple extensions over K₀ in place of number-field presentations (I1).
  - The span-basis (I2).
- **New mathematics: torsion by good specialization** a ↦ a₀, or a place of ℚ(a)(θ) with a number-field residue
  field. Two results are needed:
  - (i) principal divisors stay principal under good specialization;
  - (ii) CK′ in equal characteristic 0: a divisor that becomes principal under good specialization but isn't
    principal is non-torsion.

  One good a₀ then decides: run the number-field test on D_{a₀}, then check N·D principal over ℚ(a). Genus 0 needs
  no torsion test.
- **Stages.**
  - S0: measure.
  - S1: base services.
  - S2: the O5b split.
  - S3: genus 0 over ℚ(a), end to end.
  - S4: torsion by search, sound, with refusals.
  - S5: (ii), making S4 complete.
  - S6: several parameters.

**The lead's answers (2026-12-23):**
1. **Meaning.** Generic a only (realizations embed ℚ(a)), plus ADR 0073's exclusion list for `integral` ("for every
   a with d(a) ≠ 0 for each d ∈ D"). `notElementary` answers say "for generic a" and nothing about particular
   values.
2. **Torsion.** S4 first with honest refusals, then S5. Before S5 is estimated, find the most elementary proof of
   (ii): in residue characteristic 0 the kernel of good specialization is torsion-free (J[N] étale for every N, or
   the formal-group logarithm). Check whether CK′'s one-disc argument adapts with the p-adic difficulties gone, and
   re-estimate after that.
3. **Factoring over ℚ(a).** A complete certificate (Hensel lifting plus exhaustive recombination; no Hilbert
   irreducibility), with an irreducible specialization as the fast path.
4. **The O5b split.** Needed, but after the switch and the old run's retirement, so the re-proofs are not done
   twice. The re-signed binders come as one ADR section for sign-off.
5. **Parameters.** `FQ 1` first. Genus 0 may take `FQ k` from the start if that costs nothing extra.
6. **Genus 0 route.** Decided after S0. Strong preference for the class C run over ℚ(a). A separate route through
   parametrization only if it covers every genus-0 curve (including conics with no point over ℚ(a)), not only
   quadratic radicals, and is much smaller.
7. This correction is recorded now, as docs only.
8. **Order.** The switch, tuning, retiring the old run, then this. GC owns it. Budget: S0–S3 as one stage, stopping
   at 22,000 lines with a report; each later stage gets its own budget when reached.
9. **Sources.** The lead obtains Silverman (1983). GC finds a reference for (ii) and lists what it would want.
   Copyrighted PDFs stay out of the public repository.

**S0 starts now as light work** (measurement only). Rubi's parametric entries are used as they are: no input
chosen or rewritten to make the tool look good.

**§28.56's correction checked against the sources: Masser–Zannier (2020) is the main reference, Silverman (1983) stands beside it** (background only: nothing the tool prints rests on either;
local copies in `~/sources-local/`, listed in `sources/SOURCES.md`, not in the repository; cited by reference).
- **Masser & Zannier**, "Torsion points, Pell's equation, and integration in elementary terms", *Acta Math.* 225
  (2020), 227–312, read on the page image of p. 233:
  - **Theorem 1.3.** For f in a one-parameter family over the algebraic numbers that is not elementary integrable,
    either (a) only finitely many complex specializations c make f(c) elementary integrable, or (b) ("elusive" f)
    infinitely many do. Both cases occur; their example (1.5), `x/((x² − t²)√(x³ − x))`, is case (b).
  - **Proposition 1.4.** For any bound D, only finitely many c with [ℚ(c):ℚ] ≤ D make f(c) elementary integrable.
    So for rational a the exceptional values are finitely many, with no further hypothesis.
  - The correction stands: for complex a the exceptional set can be infinite (Theorem 1.3(b)), so no proper
    Zariski-closed set is claimed; for rational a it is finite (Proposition 1.4), but nothing about particular values
    is printed or proved (the lead's answer 1).
- **Silverman**, "Heights and the specialization map for families of abelian varieties", *J. reine angew. Math.* 342
  (1983), 197–211, **Theorem C** (§5, p. 208, read on the page image). For a family of abelian varieties over a curve
  with no constant part, the points where specialization of sections fails to be injective have bounded height. Over
  a number field it is therefore injective at all but finitely many points of bounded degree. This is the background
  for the specialization approach to torsion (S4, S5).

**Result (ii), the most elementary proof, and S5 re-estimated (2026-12-23; the lead's answer 2).**
- **References for (ii)** (in `~/sources-local/`, listed in `sources/SOURCES.md`; background only):
  - Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Proposition IV.3.2(b), p. 124 (read on the page image). A formal group over a complete
    local ring whose residue field has characteristic p ("p is allowed to equal 0") has only p-power torsion, so none
    when p = 0. The first proof is one line: [m] is an automorphism since m is a unit. Its proof works unchanged in
    any dimension, since [m] has linear term m·I.
  - Same book, Proposition VII.3.1, p. 192: for elliptic curves, the kernel of reduction has no m-torsion for m
    prime to char k, and m-torsion injects under good reduction.
  - Serre & Tate, "Good reduction of abelian varieties", *Ann. of Math.* 88 (1968), §1, Lemma 2, p. 495 (read on the page image). For any
    discrete valuation and residue characteristic, via the Néron model: the kernel of reduction is uniquely divisible
    by m prime to char k, so with good reduction all torsion of order prime to char k (all torsion in residue
    characteristic 0) injects. This is the "J[N] étale" proof.
  - The link for that route, good reduction of the curve (our certificates) implies good reduction of its Jacobian:
    Milne, "Jacobian Varieties" (revised 2021 version of Ch. VII of *Arithmetic Geometry*, Springer 1986), §8,
    Theorem 8.1 (p. 27) and the paragraph after it (p. 28; read on the page image). The Jacobian scheme of a
    projective flat family of integral curves commutes with base change, and it is an abelian scheme when the family
    is smooth. The proof there is a sketch, citing Grothendieck's Bourbaki talk 232; enough for a background
    cross-check. Bosch–Lütkebohmert–Raynaud, *Néron Models* (1990), §9.5, Theorem 1 (p. 264; read on the page
    image) states it with full proof and these hypotheses: X a flat projective curve over a discrete valuation ring,
    regular, with geometrically reduced and irreducible fibres; then Pic⁰_{X/S} is a Néron model of the generic fibre's
    Jacobian. A smooth model whose special fibre is geometrically irreducible (as HC4 asks of the normalization)
    meets them, and Pic⁰ of a smooth projective geometrically integral curve is an abelian variety, so the Jacobian
    has good reduction. Background only; not part of the proof to be formalized (the lead, 2026-12-23).
- **The most elementary proof for Lean is CK′'s own argument, with t = a − a₀ in place of p.**
  - CK′'s one-disc argument (ADR 0062 PK′ steps 1–7 with TA and LL; §10 here) is the formal-logarithm proof written
    for divisors: abelian integrals of the differentials `ω_{i,a}` in A's residue disc.
  - In residue characteristic 0 the series `log(1 + tB/D) = Σ (−1)^{j+1} t^j (B/D)^j / j` converges formally (each
    `1/j` is a unit), so HC3 (p odd) and the convergence estimates go.
  - HC1, HC2, HC4–HC10 become the same checks mod t at a₀; the residue field ℚ (or a number field) needs a rational
    base point, as now.
  - Everything can be formal power series over finite extensions of ℚ̄((t^{1/e})); no analogue of ℂ_p is needed.
  - Checked against the code: the point and tube counts (M4 `PointCount`, `TubeCount`) are geometric and do not use
    that 𝔽_p is finite.
  - The Néron-model route is not available in Lean: Mathlib has neither Néron models nor Jacobians.
- **Census of what a port touches** (scan of CK′'s Lean proof `GC/C5b` and its import closure, 731 modules):
  - About 27,300 lines in 165 files are p-specific: AlgC/M4 6,040, G5/K 4,752, GC/C5b 3,267, Jac/Disc 3,202,
    G5/Base 1,461, JacK/Cp 1,116, Tor/Kernel 641, and others.
  - Only about 4% of those lines touch estimates, valuations or limits; the rest is algebra written over ℤ_p and
    𝔽_p (Hensel over ℤ_p⟦T⟧, Weierstrass preparation, reduction maps).
  - So removing the p-adic difficulties simplifies the mathematics more than it shortens the code.
- **S5 re-estimated** (replacing 8,000–20,000):
  - (a) A parallel t-adic copy of the p-specific chain, estimates dropped: about 11,000–19,000 lines; a duplication
    debt, as `JacK/Cp` was for `Jac/Disc`.
  - (b) Generalizing the chain to an abstract complete discrete valuation ring of characteristic 0 (p-adic and
    t-adic as two instances; the §28.47 "reduction-system interface"): about 15,000–25,000 lines of churn, no
    duplication; proofs change, signed statements need not.
  - A calibration spike would firm up either figure: port tiny Abel (`JacK/Cp`, 1,116 lines) to t-adic, about 2–3
    days, and measure the ratio. A decision for the lead when S4 is done.

**S5's target example (the lead, 2026-12-23).** Masser–Zannier's (1.5), `x/((x² − t²)·√(x³ − x))`, with t as the
parameter: not elementary integrable over ℚ(t), but elementary integrable at infinitely many complex values of t
(Theorem 1.3(b), p. 233). It is the target example for S5: the run must answer `notElementary` "for generic t", with
the good specialization and the equal-characteristic CK′ doing the work, and must print nothing about particular
values. It also exercises the honest-statement rule of the lead's answer 1.
**S5's choice** waits until S4 is done. The lead's preference is (b), one chain over an abstract complete discrete
valuation ring (96% of it is algebra; no second copy of 27,000 lines). The calibration spike is therefore a
generalization: tiny Abel over an abstract complete DVR, with ℤ_p and k⟦t⟧ as instances, measured. Scratch only,
in time S0 and the re-timing leave free.

**S0 results (2026-12-23; records in `notes/research/adr65-s0/`; untrusted measurement).**
- **Population and sample.**
  - Rubi's algebraic files, as they are, hold 20,164 parametric entries: 17,484 algebraic in x, 2,674 with a
    symbolic exponent, 6 not algebraic.
  - Seeded stratified sample: seed 20261223; 2,005 entries; 97 strata (file × 0, 1 or 2+ radicals).
  - Each sampled entry with a radical is classified through the tool's class C input builder at two seeded
    specializations, combined by the lead's rule.
- **Shares of the 17,484** (95% margins):
  - **Genus 0:** 39.1% ± 1.4 (≈ 6,840 entries).
  - **Genus ≥ 1:** 20.2% ± 1.2 (≈ 3,530).
  - **Outside class C:**
    - no radical (rational in x): 32.3% (5,646);
    - radicals only of constants (ℚ(a) with a root added, not a curve): 1,013 exactly (5.8%; strict 50, plus 963
      after removing perfect powers of x, e.g. `sqrt(c*x^2)`), and 439 more that mix such radicals with radicals
      in x;
    - no single curve: 2.9% ± 0.4.
  - **Not classified in time (20 s):** 0.5% ± 0.3.
- **Entries with two or more radicals:** 47.4% ± 3.5 reduce to one genus-0 curve and 37.5% ± 3.2 to one curve of
  genus ≥ 1; 13.1% ± 2.0 to no single curve; 2.0% ± 1.4 are not classified in time.
- **What S3 alone would answer:**
  - All of genus 0 with `FQ k`, but only 4.7% ± 1.4 of it with `FQ 1` (most entries have two or more parameters).
  - At genus ≥ 1, the residue-free part needs no torsion: 61.6% ± 4.1 of genus ≥ 1 with `FQ k` (1.0% with `FQ 1`).
    The rest, 38.4% ± 4.1, has algebraic residues (root blocks) and waits for S4/S5. No sampled genus ≥ 1 entry
    had all residues in ℚ(a).
- **The tool today** answers none of the sampled genus 0 or genus ≥ 1 entries (all "Not answered"). Of the rational
  entries it answers 320 and does not answer 326 (the parametric rational route; not class C).
- **Disagreement between the two draws:** 32 of 1,359 (2.4%): 29 branch only (rb, rat or residue-free, from
  specially simple values), 2 a time limit on one side, 1 constant radicals. Only 1 (0.1%) changes the group.
- **Checks of the method:**
  - The first specialization (sympy substitution) pulled constants out of radicals, creating irrational constants
    the front end refuses; replaced by text substitution.
  - 30 entries with negative or fractional values agree numerically with exact substitution on the parsed form. A
    control without parentheses (`a^2` at a = −3) is caught.

**S5 calibration spike (2026-12-23; scratch only, `~/scratch/adr65/params/s5spike/`; the lead's preference (b)).**
- **What was generalized.** Tiny Abel (`JacK/Cp` `Decay`, `Series`, `TinyAbel`; 867 lines over ℂ_p), now over an
  abstract complete ultrametric normed field 𝕂 of characteristic 0 with an element ϖ, ‖ϖ‖ ≤ 1/2, and ‖n‖·n ≥ 1 for
  n ≥ 1 (class `TAData`).
  - Result: 861 lines plus a 23-line setting.
  - Edits are mostly renames (ℂ_p → 𝕂, p → ϖ). About 40 lines changed in substance: the decay bound from
    ‖ϖ‖ ≤ 1/2 in place of p ≥ 2, the p-adic lemma ‖1/n‖ ≤ n as a field of the setting, two imports, and a
    characteristic-0 assumption.
- **Instances.**
  - ℂ_p with ϖ = p: 23 lines, reusing `norm_p` and `one_le_norm_natCast_mul`.
  - K((X)) for any field K of characteristic 0, with ϖ = X: 89 lines. A `RankLeOne` from Mathlib's value-group
    embedding composed with `WithZeroMulInt.toNNReal` at base 2, `RankOne` at X, completeness from Mathlib's
    `instLaurentSeriesComplete`, a `CharZero` instance, ‖X‖ = 1/2, and ‖n‖ = 1.
  - Both instantiated theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **Cost.** About 50 minutes. For this layer the generalization is line-neutral and the t-adic instance small.
- **Not extrapolated.** This is 1,116 of about 27,300 p-specific lines. The deeper layers (Hensel over ℤ_p⟦T⟧,
  Weierstrass preparation, reduction to 𝔽_p in M4 and G5/K) have more p-specific structure. The S5 choice still
  waits for S4.

**The lead's decisions after S0 (2026-12-23), and what followed.**
1. **S3 scope.** S3 covers genus 0 and the residue-free part of genus ≥ 1, over `FQ k` (several parameters) from the
   start. This replaces answer 5; torsion (S4/S5) still starts with one parameter.
2. **S1 re-estimated for `FQ k`: 8,300–15,500 lines** (was 4,500–9,000 for `FQ 1`). Anchors: factoring over ℚ is
   4,093 lines (`Risch/Fac`), shift-and-norm over number fields 1,163 (`AlgC/F2`), and `FQ k` arithmetic exists
   (`Risch/FF`, 4,443).
   - Factoring in ℚ[a₁…a_k][z] with a complete certificate: 6,000–11,000. The one-parameter case is
     specialization, (a − a₀)-adic Hensel lifting and recombination within degree bounds, 3,000–5,000; Kronecker
     substitution reduces k parameters to one, with exhaustive recombination and the inverse map, 1,500–3,000; the
     irreducible-specialization fast path and multivariate content and primitive parts take the rest.
   - Generic shift-and-norm over K₀(θ): 1,500–3,000.
   - Simple extensions over K₀: 800–1,500.
   - With S2 (3,600–7,200) and S3 (2,500–6,500, now with residue-free genus ≥ 1), S0–S3 comes to
     14,400–29,200 lines. The upper end exceeds the 22,000 stop, so the lead decides before S1 starts.
3. **The 963 entries like `sqrt(c*x^2)` are not covered by S1's simple extension alone.**
   - Class C cannot take them by design: y² = c·x² splits over the algebraic closure.
   - They need a front-end rewrite to √c·x, with a statement of the branch, and rational integration over
     ℚ(a)(√c). `integrateRational` is over ℚ, and the parametric route's constants are ℚ(a, …).
   - The tool today refuses them (`runE refused: notFree`; a lone `sqrt(a)` goes to D6).
   - An add-on of about 1,500–4,000 lines, not counted in S3.
4. **Why the tool does not answer 326 of the 646 sampled rational parametric entries** (diagnosis only):
   - 183 (179 D6 "an answer shape with new constants", 4 "the imaginary unit i") come from Rubi's coefficient names
     `e` and `i`, which the tool reads as Euler's number and the imaginary unit. Every one of them uses `e` or `i`
     as a parameter; renamed (e → k), the examples checked are answered (e.g. `(A + B*x)*(a + b*x)/(d + k*x)^5`).
     A reading convention, not a gap in the integrator.
   - 113 hit the 30 s limit, almost all at 3 or more parameters (4 parameters: 48 of 165 time out). Examples:
     `x^2/((a + b*x)*(c + d*x))` (over 60 s; the same shape with two parameters takes 0.2 s) and
     `1/((a + b*x)^3*(c + d*x)^8)`. A speed gap of arithmetic in ℚ(a, …); it bears on `FQ k` in S1–S3.
   - 30: "the printed form failed the numerical check at a sample value". Examples: `(a + b*x)^2*(c + d*x)^7`
     (a polynomial; `^6` passes), and `(a + b*x)^5/(c*(a + b*x))^6`, which is `1/(c^6 (a + b x))`. Not degree
     alone (`(c + d*x)^9` passes). Most likely a fault in the printed form or in its check; nothing wrong is
     printed, since the check refuses it. The display layer's question.

**The lead's decisions on the re-estimate (2026-12-23):**
- S1 takes option (a): 22,000 stays the report-and-decide point.
- S1 does not start until arithmetic in ℚ(a, …) is fast enough; FRONT profiles it first.
- The switch comes before all of this.
- The 963 `sqrt(c*x^2)`-type entries are not scheduled now. They are an add-on after S3. When done, it is done in
  general: take the square part out of any radicand, not a special case for c·x².

**S2 (the O5b split) sized from OPT's list** (`~/scratch/notes-between/TO-GC-2026-12-23-o5b-scope.md`;
`~/scratch/layers/options/remaining78.txt`; after the generic move's medium option). Of the 78 ℚ-located modules GK
still uses, 66 are the O5b split; 59 of them were matched by name here.
- **I3 (residue fields as number fields, base points, p-adic torsion):** 23 modules, 64 declarations used by GK,
  5,563 lines in those modules, used by 26 GK modules.
- **I1 (curve geometry stated over `NF P` or ℚ coordinates):** 36 modules, 73 declarations used by GK, 7,005 lines,
  used by 46 GK modules.
- **Re-estimate (replacing 3,600–7,200):** about 7,000–14,000 lines of churn.
  - I1: re-typing most of the 36 modules over an abstract simple extension of K₀, 4,000–8,000.
  - I3: extracting the interface while keeping the ℚ and `NF P` implementation, 2,000–4,000.
  - Re-pointing the GK users and re-signing D-K1/D-K2's binders, S-K1, S-K2 and the pins, 1,000–2,000.
- With S1 (8,300–15,500) and S3 (2,500–6,500), S0–S3 now comes to about 17,800–36,000 lines against the 22,000
  report point.

**S0: Rubi's `e` and `i` renamed (the lead, 2026-12-23; recorded as rule 14 asks).**
- **Why.** The tool reads `e` as Euler's number and `i` as the imaginary unit. Rubi uses both as coefficient names,
  so as given those entries ask a different question (a transcendental constant e, a complex constant i).
- **What changed.** In every sampled entry that uses `e` or `i` as a parameter (639 entries), the parameter was
  renamed to the first letter of k, q, r, s, u, v, w, z not used in that entry (whole-token substitution). Records
  in `notes/research/adr65-s0/`: `s0_renamed_e_i.json` (old text, new text, map) and `s0_renamed_runs.json` (new
  verdicts).
- **Old answer → new answer** (the tool today, 30 s limit), over the 639:
  - 96 not answered → `integral` (all rational entries);
  - 541 not answered → not answered;
  - 2 `integral` → `integral`;
  - no flip between `integral` and `notElementary`.
  - Among rational entries, those that stay unanswered now hit the time limit (185 in all) or the printed-form
    check (45 in all). Both notes were extended.
- **Corrected share of rational parametric entries the tool answers today:** 64.5% ± 3.3 (was 49.6% ± 3.1 with the
  names as given). Of the 646 sampled rational entries, 230 are still unanswered: 185 time limits, 45 check failures.
- **Entries with radicals:** no change (406 renamed, all still not answered).
