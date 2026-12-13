# ADR 0065: class C, general (possibly singular) plane curves — scoping (docs only, for sign-off)

**Status:** scoping signed off by the lead (2026-12-12) with decisions 1–5 (§8); stage C0 started (§10).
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
| **C1** | normalization producer: Round 2 in Lean (reference finder) emitting `OrderBasis` + `MaxCert` for finite and infinite parts; the converse of (5.53) for completeness; absolute irreducibility certificate | `Round2.lean` 470, `M1/P2.lean` 835, `maxcert.py` 570 | 4,000–8,000 |
| **C2** | places from the normalization: Newton–Puiseux producer of place witnesses (`PlaceWK`) at every fibre over the discriminant and at infinity, completeness via `fibre_complete` and an existence argument for the expansions | P6's place pieces (Branch, Ram, RamWit, Fibre, AtInf ≈ 5,000), P4's branches | 6,000–12,000 |
| **C3** | Hermite on the integral basis: the basis's derivation matrix, Trager's H1/H3 for a general maximal basis, `checkHerm` reused | P3 1,799, M1's Hermite | 2,500–5,000 |
| **C4** | residues at every place from its expansion (finite and infinite), the residue polynomial and divisors; the residue-free path (P5's analogue) | P4 2,613, P5 1,299, P7 residue part | 4,000–8,000 |
| **C5** | Theorem K′ for the normalization in Lean (C0's argument): reduced bases and certificates, the prime search, the reduction model with several places per point, the genus and Riemann's inequality | M4 top level 10,598, P2 1,582, M3's reduction model | 12,000–25,000 |
| **C6** | support, order search, `prinOfP` and the R-B path on the basis's coordinates (the soundness halves already take `SuppFacts`), over `ℚ` and `Kᵢ`; `completeOn_MC` | P6's order/prin parts, P7, P8 ≈ 25,000 | 12,000–22,000 |
| **C7** | front end: radicals and `RootOf` to one plane model with the checked birational map, the transfer theorem, routing; reach measurement | G0-F 360 + producer, ADR 0045's route 1,251, `Route/Norm` 521 | 5,000–10,000 |
| **C8** (later) | systems: elimination and the one-curve certificate | — (no analogue) | 8,000–15,000 |

**Total through C7:** 45,500–90,000, rounded to **50,000–100,000** for the risk in C0/C5. C8 adds 8,000–15,000.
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

- No Lean, no spike: the numeric evidence for §4 is C0's first task.
- Survey reports are model-written (`~/scratch/adr65/survey-*/REPORT.md`); the claims used above were spot-checked
  against the checkout (`checkMax`, `span_eq_integralClosure`, `fibre_complete`, `SuppFacts`, the cusp tests). The
  page numbers in §2.1 marked "text layer" are unverified.
- The pre-sign-off checklist (CLAUDE.md) applies to the stages' design drafts, not to this scoping note.
