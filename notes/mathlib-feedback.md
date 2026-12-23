# Mathlib gaps we have hit (feedback for Mathlib maintainers)

Started 2026-12-10 at the lead's request. The project is pinned at Mathlib v4.35.0, and every
"missing" below was checked against that pin when it was found. None has yet been checked against
Mathlib master.

The note has four sections:
1. computational gaps, the main interest of the maintainers;
2. missing theory;
3. results we proved that could go upstream;
4. a survey of `hex`, the Lean FRO's verified computer-algebra libraries, against §1.

Each entry gives:
- **what is missing**;
- **where we hit it**: ADR and section, and the Lean files;
- **our workaround**;
- **cost**, as recorded in the project's own text. Lines are raw lines of Lean. "Not recorded"
  means no figure was written down; "estimate" means the work was planned but not built.

**Every session appends here** whenever it works around a Mathlib gap (CLAUDE.md, "Mathematical
sources"). Use the same format, and cite only names checked with `#check` on the pin (rule 1).

Some computational gaps are in CompPoly, our executable polynomial library, rather than in
Mathlib. They are kept here, marked "(CompPoly)", because Mathlib's noncomputable `Polynomial` is
why we use CompPoly at all.

## 1. Computational gaps

### 1.1 `Polynomial` is noncomputable
- **Missing:** `#eval` fails on `+` and `*` for Mathlib's `Polynomial`.
- **Where:** ADR 0003 §2, "Executable representation"; `Risch/Rational/Poly.lean` (`Risch.Poly K`
  is `CompPoly.CPolynomial K`).
- **Workaround:** an external dependency, CompPoly, with audited bridge lemmas (`toPoly_*`) into
  `Polynomial`. Every Mathlib bump now needs a matching, re-audited CompPoly commit (ADR 0003 §2).
- **Cost:** ADR 0003 says adopting CompPoly saved "roughly 3–5 weeks" compared with our own
  library. The ongoing cost is the coupled bumps.

### 1.2 `RatFunc` is noncomputable, and so is a field built by `Function.Injective.field`
- **Missing:**
  - `RatFunc K` cannot be evaluated (ADR 0005).
  - Building a computable field from an injective map into `RatFunc`, with
    `Function.Injective.field`, kept noncomputable data. It also took over 5 minutes to elaborate.
- **Where:**
  - ADR 0003 §2 "Rational functions" (`Risch/Rational/RatFn.lean`).
  - ADR 0005 "P1 results and the revised plan" (`Risch/Tower/Frac.lean`, `instField`).
  - ADR 0047 F-D6 (`Risch/FF/Field.lean`, `instField`).
- **Workaround:**
  - Our own executable `RatFn`, and `Frac K`, reduced fractions.
  - A hand-built `Field` instance: the data fields are our operations, and only the proof fields
    come through the injective map into `RatFunc`.
- **Cost:**
  - Elaboration went from over 5 minutes to about 5 s.
  - The library cost of `RatFn`/`Frac` is not recorded separately. It is part of Phase 1's
    "about 4,300 lines of library code" (ADR 0004 "Estimates").

### 1.3 Resultants: `Polynomial.resultant` is a specification only
- **Missing:** an executable resultant. Mathlib's `Polynomial.resultant` is noncomputable, and
  CompPoly only imports it.
- **Where:**
  - ADR 0003 §3 and task 8.
  - ADR 0005 "P10c status 13: `FastResultant`".
  - Lean files:
    - `Risch/Rational/Resultant.lean`: `Poly.resultant` by the Euclidean remainder sequence,
      proved equal to Mathlib's (`toPoly_resultant`).
    - `Risch/Rational/RothsteinTrager.lean`: `rtResultant`, by evaluation and interpolation.
    - `Risch/Run/FastResultant.lean`.
- **Workaround:** our own algorithms, each proved equal to `Polynomial.resultant`.
- **Cost:**
  - Planned at 5–8 weeks for task 8, of which 2–3 weeks for the interpolation proof (ADR 0003;
    estimates).
  - Speed: one test's twelve resultants went from about 40 minutes to 0.69 s
    (`notes/2026-11-04-followup.md`).
- **Related:** no subresultant theory (§2.10).

### 1.4 `Nat.find`'s compiled code is not tail-recursive
- **Missing:** constant-stack compiled code for `Nat.find`. `Nat.findX` is a `WellFounded.fix`, so
  the compiled search recurses through closures, one stack frame pair per candidate.
- **Where:**
  - ADR 0051, "Debt 27 step 0": 9 of 20 sampled Rubi inputs overflowed the stack in `searchPt`.
  - Route A's mutation M22: a crash 871,356 frames deep.
  - Lean: `Risch/NatFindImpl.lean`, `Risch/FF/CanonDefs.lean`.
- **Workaround:**
  - `@[csimp] theorem natFind_eq_impl : @Nat.find = @natFindImpl`, a constant-stack loop with a
    proof.
  - `findFirst_eq_impl` for our own wrapper.
  - Every module that calls `Nat.find` at run time must import the file (listed in its header).
- **Cost:**
  - Small: `Risch/NatFindImpl.lean` is 51 lines and `Test/NatFindImpl.lean` 23. The test's search
    reaches 20,000,000 candidates where the control aborts at about 871,000 frames.
  - The import discipline is an ongoing cost. An upstream `@[csimp]` would remove it.

### 1.5 Multivariate gcd: no `NormalizedGCDMonoid (MvPolynomial σ ℤ)`, and slow executable multivariate polynomials
- **Missing:**
  - Mathlib has `UniqueFactorizationMonoid (MvPolynomial (Fin n) ℤ)` but no `NormalizedGCDMonoid`
    instance. So there is no canonical reduced form for fractions of multivariate polynomials, and
    no executable multivariate gcd.
  - (CompPoly) `CMvPolynomial` is 60–300× slower than a sparse recursive representation: 9
    variables, products of `p^d·q^d`, `d = 3`: 46 ms against 14,032 ms.
- **Where:**
  - ADR 0047 "Benchmarks before the Lean draft" and "Decision 4". Lean: `Risch/FF/Poly.lean`
    (`SP`, with its meaning in `MvPolynomial ℕ ℤ`) and `Risch/FF/Field.lean` (`FQ k`, the
    field `ℚ(c₁,…,c_k)`).
  - ADR 0051, "Route A: A2 design" and "A2 proofs" (`Risch/FF/Canon*.lean`).
- **Workaround:**
  - Our own sparse polynomials and field of fractions.
  - The gcd (content plus primitive remainder sequence) is untrusted: its result is checked by
    multiplying back.
  - A canonical representative comes from a checked coprimality certificate (`CopCert`).
- **Cost:**
  - ADR 0047: 3,965 lines, of which the library is 2,614.
  - ADR 0051's canonical form: 1,680 lines, against an estimate of 2,550–5,050.
  - Run time: the multivariate gcd is 9–27% of the run time of our slowest inputs (ADR 0051 "FQ
    performance: scoping").

### 1.6 (CompPoly) Univariate gcd and division over a field scale at every step
- **Missing:** CompPoly's `gcdMonic`, `mod` and `div` scale the dividend by `lc(q)⁻¹` at every step.
  - Over `ℚ` this inflates coefficients: about 291,000 bits against about 1,600 at one remainder
    of a degree-31/30 example.
  - Over nested fields of fractions every scaling is itself a full normalization.
- **Where:**
  - ADR 0005 "P1 results and the revised plan". Lean: `Risch/Rational/FastDiv.lean` (`gcdU`,
    `gcdU_eq`, `divR`).
  - ADR 0051 "FQ performance: scoping", 2026-12-10: the remaining `divR` scaling by 1 was the main
    cost of the slow inputs.
- **Workaround:** drop-in replacements, each proved equal to CompPoly's operation. Further fast
  paths go through `@[csimp]` (ADR 0051 fix (A)).
- **Cost:**
  - A degree-4 gcd over `ℚ(x)` went from 33 s to 171 ms.
  - Fix (A)'s prototype is 10–60× faster on the slow inputs.
  - Known-debt 44's scoping (2026-12-15, `notes/2026-12-15-debt44-absirr-profile.md` §3, F4): `/` over `ℚ`,
    degree 33 by 11, ~200-bit coefficients: 11 ms per call, against 0.26 ms for plain array long division (43×);
    `%` is the same. The quotient loop (`divModByMonicAux.go`) multiplies by `X.pow k` in full at every step.
    Not yet worked around in `Risch/` (proposed there as a `@[csimp]`).
- **Note:** Mathlib's `EuclideanDomain.gcd` on `Polynomial` has the same structure, but it is
  noncomputable, so the point is moot there.

### 1.7 Determinants: `Matrix.det` is computable but factorial
- **Missing:** a polynomial-time computable determinant (Bareiss or Gaussian elimination) with a
  proof that it equals `Matrix.det`.
  - `Matrix.det` and `Matrix.adjugate` are computable as sums over permutations, and we do
    evaluate them (`Risch/AlgC/M2/RB/RemDefs.lean`).
  - Our own Laplace expansions (`detQ`, proved equal to `Matrix.det`) are also `n!`.
- **Where:**
  - ADR 0038 amendment H, "Tests in genus ≥ 5".
  - `notes/known-debt.md` entry 19.
  - Lean: `Risch/G5/Defs.lean` and `Risch/G5/Det.lean`; `Risch/G5/K/Det.lean`; `Risch/GC/Defs.lean`.
- **Workaround:**
  - None yet for G5: genera are kept small.
  - Planned: `detQBareiss` as a `@[csimp]` replacement proved equal to `detQ` (the lead,
    2026-11-23: near-term).
  - **Added 2026-12-10 (ADR 0062 §2.26):**
    - `Risch.GC.detGE`, a Gaussian-elimination determinant over any field with a decidable `=`
      (first nonzero pivot in column 0, no row swaps), with `detGE_eq` stating that it equals
      `Matrix.det`.
    - `Risch.GC.resGE`, with `resGE_eq` stating that it equals `Polynomial.resultant`.
    - Both are in `Risch/GC/DetGE.lean`.
    - The proof clears column 0 with `Matrix.det_eq_of_forall_row_eq_smul_add_const`, then uses
      `Matrix.det_succ_column_zero`.
    - Used as `@[csimp] rFinAt_eq_rFinAtQ` (`Risch/AlgC/M4/P4/ResPoly.lean`).
    - It could also serve as G5's planned replacement for `detQ`.
- **Cost:**
  - Genus 5 to 10: 2, 4, 17, 112, 966 and 9,410 ms, about ×10 per step; genus 12 is extrapolated
    at about 20 minutes (`notes/reviews/2026-11-23-adr38h.md`).
  - Bareiss's cost: not recorded.
  - **ADR 0062 §2.26:**
    - A 24 × 24 outer resultant: one value of the Laplace version did not finish in 900 s. With
      `detGE`, the whole run (18 values and the rest of the integration) takes 13 s.
    - `detGE` and `resGE` with their proofs come to about 190 lines.
    - The project already had an executable resultant proved equal to Mathlib's (§1.3,
      `Risch.Poly.resultantMN`, by the remainder sequence), which §2.26 did not use.

### 1.8 Kernel reduction: `decide` cannot evaluate ℚ arithmetic or CompPoly
- **Missing:** kernel-reducible arithmetic on `ℚ`.
  - Plain `decide` fails even on `(1:ℚ)/2 + 1/2 = 1`: it is stuck on the `Rat`, `Int`, `Array` and
    `Subtype` decidability instances (ADR 0003 §6).
  - `decide +kernel` gets stuck in CompPoly's well-founded arithmetic.
  - `by decide` on `Squarefree 29` gets stuck at `Nat.minSqFac`.
  - Our own sparse polynomials (`Risch/FF/Poly.lean`, the arithmetic of `FQ k = ℚ(c₀, …, c_k)`;
    not CompPoly) are defined by well-founded recursion (`termination_by sizeOf …`). So
    `decide +kernel` cannot evaluate `(2 : FQ 0) + 1 = 3`: it gets stuck at the match on
    `SP.sub`/`SP.mul`. Hence no run of ADR 0055's builder can be evaluated in the kernel, even on
    `log(log x)`. ADR 0063 step 3's non-vacuity instance therefore checks its run half by evaluation
    (`#guard noLedgerB …`, `Test/Adr63NonVacuity.lean`) plus the check's soundness lemma
    (`noLedgerB_spec`), not by a kernel proof. The lead decided on 2026-12-10 not to schedule making
    this arithmetic kernel-reducible.
  - Factorization over `ℚ` (`factorQ`, CompPoly) in the kernel runs out of memory rather than getting stuck.
    `decide +kernel` on `2 ≤ ((resFactorsP inpB).getD 2 0).natDegree` was tried on the residue polynomial of
    `x³ + y³ = 7` with `(y² − y + 1)/(3(x − 2))`: degree 16, factors of degrees 1, 1, 2 and 1. It was killed at the
    16 GB cap after 2 min 29 s (peak RSS 21 GB; ADR 0062 §2.29.9, 2026-12-11). Tests therefore evaluate `resDivPK`
    behind a checked `Option` wrapper (`factResFieldP` from `checkIrrZ`) instead of proving the degree in the kernel.
- **Policy constraint:** `native_decide` adds an axiom, which our policy forbids (CLAUDE.md rule 3).
- **Where:**
  - ADR 0003 §6 "Per-example verification".
  - ADR 0005 "P1b results: go with the Kronecker checker" (`Risch/Certificate/Kronecker.lean`).
  - Reviews `2026-11-06-adr0006-v3`, `2026-11-12-adr23v3` and `2026-11-29-adr51v1`.
- **Workaround:**
  - The kernel never computes a gcd: certificates carry Bézout or inverse witnesses (CLAUDE.md,
    "Lean conventions").
  - The Kronecker checker evaluates at integers, so the kernel's GMP-backed `Nat` does the work.
- **Cost:**
  - CompPoly in the kernel: 1.5 s, 9.1 s, 29.0 s, 86.6 s and over 120 s on five examples.
  - The Kronecker checker on the same five: 0.07–0.19 s.
  - A 3-level tower with `decide +kernel`: 153 s and 31 GB.
  - The library cost of the Kronecker route is not recorded separately.

### 1.9 Factorization over ℚ and ℤ, and rational roots
- **Missing:**
  - Mathlib has no executable factorization or root finding, since its `Polynomial` is
    noncomputable (§1.1).
  - (CompPoly) No squarefree factorization over `ℚ` and no rational-root finding (ADR 0003, "Not in
    CompPoly").
- **Where:**
  - ADR 0052, "F1 build status": `Risch/Fac/*`, with Berlekamp, Rabin, Hensel and Zassenhaus
    (`factorQ`, `factorQ_spec`).
  - Yun's algorithm in `Risch/Rational/Squarefree.lean`.
  - ADR 0007, "Option 2" (`Risch/Rational/RationalRoots.lean`, `FastRoots.lean`,
    `HenselRoots.lean`).
- **Workaround:** our own implementations. The factorizer's output is checked, and its
  irreducibility claims carry certificates.
- **Cost:**
  - About 4,070 library lines (`Risch/Fac` 3,786, `Risch/AlgC` 283; ADR 0052).
  - Zassenhaus recombination is still exponential in the number of factors: one input took 67 s
    (known debt 39).
  - Root finding: not recorded.

### 1.10 Power series, Puiseux series and p-adic numbers do not compute
- **Missing:**
  - `PowerSeries`, `LaurentSeries` and `ℚ_[p]` are noncomputable.
  - There is no Puiseux series and no Newton polygon (`notes/research/v2-scope.md`).
  - There is no `HenselianLocalRing` instance for power series (ADR 0059 §5.3; ADR 0051, the
    "Family 2" spike).
- **Where:**
  - Truncated power series as coefficient lists (`Risch/G5/Defs.lean`: `sMul`, `shiftC`,
    `taylorM`).
  - Truncated Puiseux witnesses, with a hand-written Newton/Hensel step (ADR 0025 D5,
    `Risch/GC/Places/Defs.lean`).
  - Exact mod-p checks (`Risch/G5/Defs.lean`) and `henselSqrt` mod `pⁿ` (`Risch/JacK/Defs.lean`),
    proved against `ℤ_[p]` (`Risch/JacK/HenselSqrt.lean`).
  - ADR 0038 amendment D: p-adic evidence comes only as proved lemmas.
- **Workaround:** the producer computes truncations; the checker verifies finitely many
  coefficients; the proofs use Mathlib's noncomputable objects.
- **Cost:** not recorded separately.

### 1.11 Number fields and elliptic curves: no computable arithmetic
- **Missing:**
  - Computable number-field arithmetic (`notes/research/v2-scope.md`).
  - Computable chord-and-tangent addition on `WeierstrassCurve` points over a computable field.
- **Where:**
  - ADR 0033 "N2, the field": `NF P`, built on CompPoly's `Ext`, which is ring-isomorphic to
    `AdjoinRoot`, with our own inverse by `normXgcd`.
  - ADR 0020: `toPoint_addPt` ties our addition to `WeierstrassCurve.Affine.Point`'s.
- **Cost:** `NF` is 470 lines (ADR 0033). The elliptic-curve addition was estimated at 700–1,800
  lines and 3 days (ADR 0020; estimate).
- **Not a gap:** Mathlib's `QuadraticAlgebra` is computable, and we use it directly
  (`Risch/Const/Quadratic.lean`).

### 1.12 Context: why our speed-ups must be `@[csimp]`
Our policy bans `@[implemented_by]` and `@[extern]` in `Risch/` (ADR 0052 rule R2,
`scripts/check_no_implemented_by.py`): a speed-up must come with a proof. So every computational
gap above costs a proof of equality as well as an implementation. Upstream `@[csimp]` lemmas
(§1.4, §1.7) would save that work for every downstream project.

## 2. Missing theory

### 2.1 Places, valuations and divisors of function fields over a non-constant base
- **Missing:**
  - Places of a function field over a non-constant (differential) base.
  - Weil divisors including the infinite places: fractional ideals of `ringOfIntegers` cover only
    the finite places.
- **Where:**
  - ADR 0025 D5; ADR 0029 "Scope".
  - `notes/research/algebraic-case-bronstein-1990.md`, `notes/research/v2-scope.md`.
  - Lean: `Risch/GC/Places/*`, `Risch/GC/Div/Defs.lean`, and the `K`-generic copies in
    `Risch/GC/K/`.
- **Workaround:**
  - Places are checked Puiseux/Hensel witnesses (`PlaceW`, `checkPlace`).
  - Completeness of the fibres comes through `Ideal.sum_ramification_inertia_eq_finrank`.
  - Divisors and `L`-spaces are our own.
- **Cost:**
  - ADR 0025: 2,179 lines, against an estimate of 3,200–6,700.
  - ADR 0029: 724 + 2,450 lines.
  - The number-field-generic stack is estimated at 6,000–15,000
    (`notes/research/2026-11-22-adr54-tds-spike.md`).

### 2.2 Residues of differentials; Laurent-series calculus
- **Missing:**
  - A residue on `LaurentSeries` or `HahnSeries`: both names are unknown identifiers on the pin.
  - A Leibniz rule for the Laurent-series derivative, and its compatibility with `K(x) → K((x))`
    (ADR 0003 §1).
  - Invariance of the residue under a change of parameter (Stichtenoth 4.2.9).
- **Where:**
  - `Risch/Rational/Residue.lean`; `Risch/Hyp/Laurent.lean` (`derivative_mul`, `res`,
    `res_deriv`).
  - `Risch/JacK/ResChange.lean` (`res_change`).
  - `Risch/GCInt/Family.lean`: residue-free Liouville over abstract places (ADR 0032 GI2).
- **Workaround:** the residue is defined as `coeff (-1)`, and the Leibniz rule, `res f′ = 0`,
  `res f′/f = ord f` and the change of parameter are proved here.
- **Cost:**
  - ADR 0011's S2: 1,549 lines, against an estimate of 2,500–7,000.
  - ADR 0032's GI2: 2,050 lines, against an estimate of 2,000–4,000.
  - Both include more than the residue work.
- **Also missing: the residue theorem on smooth projective curves** (the residues of a differential sum to 0; e.g.
  Stichtenoth 4.3.2). Mathlib has no residues on function fields, and so no residue theorem.
  - **Where it bites:** ADR 0062 P7 needs the residue divisor of `g dx` to have degree 0 on class P (smooth plane
    curves). Milestones 1–3 got degree 0 fibre by fibre (`fibre_res_sum_of`, `fibre_V_sum`), which works only on
    superelliptic curves, where the traces of `y^k` vanish.
  - **Workaround (ADR 0062 §2.28.24–25, option (b)):** the run tests the degree and answers `notElementary` when
    it is nonzero. That is sound by Trager's step (an elementary integral makes the divisor torsion, and torsion
    divisors have degree 0), and never fires. Proving the theorem on P was estimated at 1,000–2,500 lines.
  - **Class C will face the same choice.**

### 2.3 Derivations on fraction fields and localizations; meromorphic germs
- **Missing:**
  - A derivation on `RatFunc`, `FractionRing`, or a localization.
  - The monomial derivation on `K(t)` (Bronstein Thm 3.2.2).
  - A field of meromorphic germs with its derivation.
- **Where:**
  - ADR 0001 "Decision" (named as the first library task); ADR 0004 D1; ADR 0037 "Context".
  - Lean: `Risch/Rational/Derivation.lean`, `Risch/DifferentialAlgebra/MonomialDerivation.lean`,
    `Risch/Analytic/Germ.lean`.
- **Workaround:** built here.
- **Cost:**
  - Inside Phase 1's "about 4,300 lines of library code" (ADR 0004).
  - The germs took about 700 lines, against an estimate of 500–1,000 (ADR 0037).

### 2.4 Liouville's theorem in its classical form; elementary extensions
- **Missing:** Mathlib has `IsLiouville`, a descent property, with `IsLiouville.trans` and
  `isLiouville_of_finiteDimensional`. It does not state the classical theorem about elementary
  integrals, or define elementary extensions or towers.
- **Where:** ADR 0004 D6; `Risch/DifferentialAlgebra/Elementary.lean` (`liouville`,
  `IsElementaryOver`, `ElementaryTower`, `HasElementaryIntegral`), built on Mathlib's `IsLiouville`.
- **Related, also missing:**
  - Transitivity of elementary towers (review `2026-11-12-adr22`).
  - Amalgamation of two differential extensions (review `2026-11-14-adr28v2`; avoided through
    algebraically closed constants).
- **Cost:** Phase 2 was planned at 2–4 weeks (ADR 0004; estimate). The actual time is not recorded.

### 2.5 The Risch structure theorems
- **Missing:** Bronstein Lemma 9.3.1, Thm 9.3.1 and Cor. 9.3.1. Nothing on the pin combines
  Kähler differentials with transcendence bases, or `Derivation` with `Algebra.trace`
  (`notes/research/structure-theorems-scope.md`).
- **Where:** ADR 0006; `Risch/Structure/*` (`exp_step_descent`, `log_step_descent`).
- **Workaround:** a descent through the tower, for constants `ℚ`, avoiding the Kähler/trace route.
- **Cost:** estimated at 400–1,200 lines and 2–5 weeks (ADR 0006 "Estimates"). The actual cost is
  not recorded.

### 2.6 Derivations on algebraic extensions; trace and norm commuting with the derivation
- **Missing:**
  - The unique extension of a derivation to an algebraic extension or algebraic closure.
  - `Tr(z′) = Tr(z)′` and `Tr(logDeriv U) = logDeriv N(U)`.
  - Constant control for `Differential (AdjoinRoot p)`.
- **Where:**
  - ADR 0055, "A second gap…" (Kolchin–Ostrowski).
  - `notes/research/t2-algebraic-bottom-base.md`; review `2026-11-15-adr31v2`.
- **Workaround:** avoided. ADR 0055 took a route through gcd and Yun's algorithm commuting with
  field extension.
- **Cost:** estimated at 1,500–3,000 lines (ADR 0055; not built).

### 2.7 Hensel lifting beyond simple roots
- **Missing:**
  - Mathlib's Hensel results lift roots only: `hensels_lemma`, and `HenselianRing`.
  - `HenselianLocalRing` needs a monic polynomial.
- **Where:**
  - ADR 0025 D5.
  - Reviews `2026-11-19-adr38G` and `2026-11-21-adr52`.
  - Lean: `Risch/NumField/HenselLift.lean` (multi-factor lifting mod `pᵏ`),
    `Risch/GC/Places/Hensel.lean`, `Risch/AlgC/M4/FactorLift.lean`.
- **Workaround:** proved here (§3).
- **Cost:** ADR 0051's root finder, which includes Hensel uniqueness, was estimated at 2,250–4,400
  lines and 6–10 working days. The other pieces are not recorded.

### 2.8 Puiseux series, Newton polygons, power-series re-centring
- **Missing:**
  - Puiseux series and Newton polygons (no hits on the pin).
  - Substitution into Laurent series. `PowerSeries.subst` exists for power series.
  - Re-centring `f(t₀ + u)` at a non-nilpotent `t₀`.
- **Where:**
  - ADR 0025 D5: the producer finds the expansion and the checker verifies it, so Newton–Puiseux
    is never needed as a theorem.
  - ADR 0062 §2.15–§2.17 (`Risch/AlgC/M4/Recentre.lean`, `recentreHom`, through Mathlib's
    norm-summable Cauchy product).
  - `Risch/GCInt/Complete.lean` (`lpow` and `lsub` on `LaurentSeries`).
- **Cost:**
  - Newton–Puiseux over number-field towers: 9,000–25,000 lines
    (`notes/scoping/2026-12-02-milestone3-classes.md`; estimate, not built).
  - Laurent substitution: 450–700 lines (estimate).
  - Re-centring: not recorded.

### 2.9 Wronskians over a differential field
- **Missing:** `Polynomial.wronskian` covers pairs only. There is no `n`-row Wronskian over a
  differential field and no "Wronskian ≠ 0 iff linearly independent over the constants"
  (Bronstein Lemma 3.3.5).
- **Where:**
  - ADR 0004 "Risks": avoided in Phase 2 by `exists_const_dependence`
    (`Risch/Monomial/Specialize.lean`).
  - `Risch/AlgC/M2/Wronskian.lean` (`wronskianD_ne_zero`).
- **Cost:** estimated at 500–1,500 lines (`0058-partA-route-a.md`). The actual cost is not recorded.

### 2.10 Subresultants
- **Missing:** subresultant theory (ADR 0005 G5).
- **Where:** ADR 0005, "P10.7 Q3 assessment". Lazard–Rioboo–Trager was avoided; Rothstein–Trager
  uses interpolated resultants (§1.3).
- **Cost:** the avoided route was estimated at 2,000–3,500 lines.

### 2.11 Schur's theorem and Chebotarev density
- **Missing:**
  - Schur's theorem in general: a nonconstant integer polynomial has roots mod infinitely many
    primes. Only the cyclotomic case is on the pin, in `Mathlib/NumberTheory/PrimesCongruentOne.lean`.
  - Chebotarev density.
- **Where:** ADR 0051, "2. The termination argument, corrected"; ADR 0057 §1;
  `Risch/NumField/Schur.lean` (`exists_prime_gt_dvd_eval`, `exists_prime_gt_root_mod_one`).
- **Cost:** about 150–300 lines (ADR 0027, "H-1"; estimate). The actual cost is not recorded.

### 2.12 Transcendence: Lindemann–Weierstrass, Schanuel
- **Missing:**
  - Only the analytic part of Lindemann–Weierstrass is on the pin
    (`LindemannWeierstrass.exp_polynomial_approx`).
  - There is no statement of the theorem, no transcendence of `e` or `π`, and nothing on Schanuel
    (ADR 0026 "Follow-ups").
  - The transcendence of `log 2` is missing too (`notes/research/tower-construction-scope.md`).
- **Workaround:** algebraic independence is an explicit hypothesis, so some `notElementary` answers
  are conditional.
- **Cost:** not recorded. The cost is in what our answers can claim.
- **Hermite–Lindemann in particular (ADR 0063 step 4; the lead, 2026-12-11).** The statement:
  `e^α` is transcendental for every non-zero algebraic `α`, so `log a` is transcendental for every
  algebraic `a ∉ {0, 1}`.
  - It would make the step-4 independence hypothesis (`IndepRun`, stated as the ledger values being
    `AlgebraicIndependent` over `κ(FQ k)`) provable for every run over `ℚ` whose ledger has one
    entry. Examples: `x^{log 3}` (`log 3`), `log x + exp(x·log(2x) − x·log 2)` (`log 2`), and an
    input whose ledger is `e`.
  - Without it, ADR 0063 records it as known but unformalized. Step 4's non-vacuity uses the
    empty-ledger instance (`log(log x)`) instead.
  - Two or more entries (`log 2`, `log 3`) stay open in any case (Schanuel).

### 2.13 Other gaps (shorter)
- **Integral bases:**
  - **Missing:** no computable algorithm.
  - **Workaround:** an untrusted producer plus a certificate checked against `integralClosure`
    (ADR 0025, `Risch/GC/Maximal.lean`, 1,012 lines).
- **Genus, Riemann–Roch, Jacobians, `Pic⁰`, formal groups of curves:**
  - **Missing:** all of these (ADR 0023 "Context"; ADR 0054 D5; `notes/research/v2-scope.md`).
  - **Workaround:** p-adic disc arguments and witnessed divisors instead (`Risch/G5`, `Risch/JacK`).
- **Hilbert irreducibility:**
  - **Missing:** the theorem (review `2026-11-21-adr52`; ADR 0057).
  - **Workaround:** Rabin certificates, and refusal outside scope.
  - **Cost:** estimated at 3,500–9,000 lines.
- **Linear disjointness and regular extensions** (`Ck ⊗_ℚ FF` a domain):
  - **Missing:** only the finite Galois case is on the pin (ADR 0032, amendment A1).
  - **Workaround:** a degree hypothesis instead.
  - **Cost:** estimated at 1,200–2,500 lines; not built.
- **Capelli's theorem for even `n ≥ 4`** (irreducibility of `Xⁿ − c`):
  - **Missing:** the theorem (ADR 0028 §4).
  - **Workaround:** those inputs are refused.
- **The tame upper bound on the different:**
  - **Missing:** the bound (ADR 0032 "Context").
  - **Workaround:** a nilpotency route (`Risch/GCInt/Nil.lean`).
- **"Regular ⇒ normal" for affine plane curve rings:**
  - **Missing:** Mathlib's DVR characterizations all assume `IsDomain` (ADR 0062 §2.2, §2.11).
  - **Workaround:** proved here (`Risch/AlgC/M4/Normality.lean`; see §3).
- **Squarefree factorization:**
  - **Missing:** not found on the pin (`notes/lemma-map.md` INF-5).
  - **Workaround:** Yun's algorithm, with a validated output (§1.9).
- **The orders of a function on a curve sum to 0 (the degree of a principal divisor):**
  - **Missing:** not on the pin, for any model of a curve.
  - **Workaround:** proved for smooth plane curves of class P, in any characteristic (`sum_ordP_zero`,
    `Risch/AlgC/M4/P6/DegZero.lean`; ADR 0062 §2.27.16; see §3, item 8). It needed two small gaps filled locally:
    `orderTop` of a finite product of Laurent series (`orderTop_prod_finset`; only `orderTop_mul` is on the pin),
    and the factorization of a monic polynomial over `k⟦t⟧` into tubes (milestone 4's `FactorLift.liftMany`;
    Mathlib's `HenselianRing` lifts only simple roots, as §3 item 3 records).
- **The residue field of `PadicAlgCl p` is algebraic over `ZMod p`:**
  - **Missing:** not on the pin. Mathlib has the spectral norm on `PadicAlgCl` and `spectralValue_le_one_iff`, but
    no statement about the residue field. The project had `IsAlgClosed 𝓀[ℚ̄_p]` (`Risch/JacK/ResAlgClosed.lean`), but
    not algebraicity.
  - **Workaround:** `isAlgebraic_residue` (`Risch/AlgC/M4/P6/ResAlgP.lean`; ADR 0062 P6-S5). An integral `x` has
    `‖x‖ = spectralValue (minpoly ℚ_[p] x) ≤ 1`, so its minimal polynomial is integral, and the residue of `x` is a
    root of its reduction. About 50 lines.
- **An instance defect: the `Algebra ℤ (RatFunc K)` diamond:**
  - **Workaround:** a scoped instance (`Risch.ratFuncIntAlgebra`).
  - Two candidate fixes are in `notes/mathlib-diamond.md`.

### 2.14 A maintained Jacobian / `Pic⁰` of a smooth proper curve (the lead, 2026-12-10)
- **Missing:** a Jacobian, or `Pic⁰`, of a smooth proper curve, maintained in Mathlib, with an API
  to divisors and to the curve's function field.
  - Mathlib has `WeierstrassCurve.Affine.Point` with its group law in genus 1, and nothing in
    higher genus (ADR 0023 "Context"; ADR 0054 D5; §2.13).
- **Where we hit it:**
  - Our torsion decisions are stated about our own curve and divisor definitions, not about a
    standard object. Examples: `torsion_iff_red_a`, `torsion_iff_red_b` and `torsion_iff_red_bK`
    (`Risch/AlgC/M1/TorB.lean`, `Risch/AlgC/M2/TorA.lean`, `Risch/AlgC/M2/TorBK.lean`), and
    `rischJac_torsion_iff` (`Risch/Jac/RunSpec.lean`).
  - Related ADRs: 0020 (genus 1), 0023 (Jacobians of genus `g`), 0038 and 0054.
- **Our workaround:** divisor classes as checked witnesses over our own places
  (`Risch/GC/Div/Defs.lean`, `Risch/G5`, `Risch/Jac`, `Risch/JacK`). So a reader must trust that our
  definitions are the standard ones.
- **What a Mathlib Jacobian would give:** projects like ours could state their results about the
  standard object.
- **What we can offer in return:** concrete curve infrastructure:
  - places and valuations (`Risch/GC/Places/*`, §2.1);
  - orders and maximality (`Risch/GC/Maximal.lean`, `Risch/GC/Round2.lean`);
  - normality of smooth plane curve rings (`Risch/AlgC/M4/Normality.lean`, §3 item 1);
  - residues and their invariance (`Risch/Hyp/Laurent.lean`, `Risch/JacK/ResChange.lean`, §2.2).
- **Outside Mathlib:** the lean-eval Jacobian challenge has external solutions, but none is in
  Mathlib. (This is the lead's information, 2026-12-10; this note has not checked the solutions.)
- **Cost:** not recorded. Our own route is ADRs 0020, 0023, 0038 and 0054. Bridge theorems, if
  Mathlib gains a Jacobian, are an open question in `notes/2026-11-21-roadmap.md`.


### 2.15 `Complex.arctan` has no derivative or analyticity lemma (ADR 0068 AC-1, 2026-12-14)
- **Missing:** `Complex.arctan` (`Mathlib/Analysis/SpecialFunctions/Complex/Arctan.lean`, defined as
  `-I / 2 * log ((1 + z * I) / (1 - z * I))`) has `tan_arctan`, `arctan_tan`, `ofReal_arctan` and the series
  `hasSum_arctan`. It has no `HasDerivAt` (`1/(1 + z²)` off `±i` and the branch cuts) and no `AnalyticAt`
  lemma. `Real.arctan` has both (`Real.hasDerivAt_arctan`, `Trigonometric/ArctanDeriv.lean`; analyticity through
  `Real.contDiff_arctan` at `n = ω` and `ContDiffAt.analyticAt`, with no named lemma: §3 item 11). Checked on the pin
  by searching `Mathlib/` for `arctan` together with `deriv`, `analytic` or `differentiable`: only the real
  versions exist.
- **Where we hit it:** ADR 0068 AC-1. The positive control `elementaryOn_arctan` needs an elementary antiderivative
  of `1/(1 + z²)` as a complex-analytic function near every real point (`Risch/Analytic/Coverage.lean`).
- **Workaround:** our own `wArc z = (1 + iz)/(1 − iz)`. We prove that it lies in the slit plane on `ℝ`
  (`wArc_slit`, from its real and imaginary parts) and differentiate `log ∘ wArc` with `HasDerivAt.clog`. This is
  `Complex.arctan` up to the factor `−i/2` and `z·I` for `I·z`.
- **Cost:** about 60 lines of Lean.

## 3. Results we proved that could go upstream

Moved here from ADR 0062 §2.20 on 2026-12-21 (the lead; that list was started 2026-12-08). Each item was checked
absent on the pin when written, not yet against master. For these items, "workaround" is the proof we wrote. "Cost"
gives no figure from the project's text, since none was recorded: the Lean file's length, measured on 2026-12-21, is
an upper bound. Items 1–6 are milestone 4's, ADR 0062 (where each was used is in that ADR).

1. **A Noetherian local ring whose maximal ideal is `(π)`, `π` not nilpotent, is a domain.**
   - **What is missing:** Mathlib's characterizations of a DVR all assume `IsDomain`.
   - **Where:** ADR 0062 (milestone 4); `Risch/AlgC/M4/LocalDVR.lean` (`LocalDVR.isDomain_of_maximalIdeal_eq_span`,
     `isDVR_of_maximalIdeal_eq_span`).
   - **Workaround:** every nonzero element is `πⁿ·unit`, by Krull's intersection theorem. With
     `IsDiscreteValuationRing.TFAE`, that gives a DVR without assuming `IsDomain` first.
   - **Cost:** not recorded; the file is 70 lines.
2. **Hensel's lemma without monicity** in an `I`-adically complete ring.
   - **What is missing:** Mathlib's `IsAdicComplete.henselianRing` assumes `Monic`, which its proof does not use.
   - **Where:** ADR 0062 (milestone 4); `Risch/AlgC/M4/Hensel.lean` (`Hensel.exists_root_of_isAdicComplete`), and
     `Risch/GC/Places/Hensel.lean`.
   - **Workaround:** Mathlib's proof, without the unused hypothesis.
   - **Cost:** not recorded; the files are 104 and 140 lines.
3. **Coprime factor lifting** over an `I`-adically complete ring.
   - **What is missing:** a monic `P ≡ ∏ ḡᵢ` mod `I`, with the `ḡᵢ` monic and pairwise coprime, is `∏ gᵢ` with monic
     lifts. Mathlib's `HenselianRing` covers only simple roots.
   - **Where:** ADR 0062 (milestone 4; used for its Lemma 5); `Risch/AlgC/M4/FactorLift.lean` (`FactorLift.lift2`,
     `FactorLift.liftMany`).
   - **Workaround:** Newton's iteration on one factor, coefficientwise limits by precompleteness, exactness by
     Hausdorffness.
   - **Cost:** not recorded; the file is 238 lines.
4. **Units of `R[y]/(F)`, `F` monic over a local ring.**
   - **What is missing:** `mk g` is a unit iff `g` is coprime to `F` mod the maximal ideal.
   - **Where:** ADR 0062 (milestone 4); `Risch/AlgC/M4/ReducedTube.lean` (`ReducedTube.isUnit_mk_iff_isCoprime`).
   - **Workaround:** proved through the resultant.
   - **Cost:** not recorded; the file is 441 lines (it also holds the reduced tubes themselves).
5. **A smooth projective plane curve is irreducible**, without Bézout's theorem.
   - **What is missing:** over an algebraically closed field, `F` monic in `y` with every monomial of total degree
     `≤ deg_y F`, smooth at its affine points and at its points at infinity, has no nontrivial monic factorization.
   - **Where:** ADR 0062 (milestone 4); `Risch/AlgC/M4/SmoothIrr.lean` (`SmoothIrr.factor_trivial_of_smooth`).
   - **Workaround:** weights through `x ↦ t, y ↦ tY`, the resultant, and Bézout's identity with degree bounds.
   - **Cost:** not recorded; the file is 288 lines.
6. **`∂/∂x` on `K[x][y]` as a derivation.**
   - **What is missing:** a partial derivative on iterated polynomial rings; Mathlib has only `MvPolynomial.pderiv`.
     A Mathlib version would more likely be a statement about `Polynomial.map derivative`.
   - **Where:** ADR 0062 (milestone 4); `Risch/AlgC/M4/Normality.lean` (`dXL_add'`, `dXL_mul`, `dXL_C`, `dXL_pow`).
   - **Workaround:** the four lemmas, proved directly.
   - **Cost:** not recorded (a few lemmas in a larger file).
7. **Riemann's inequality for smooth plane curves**, over any perfect field and in any characteristic
   (`Risch.AlgC.M4.P6.riemann_P`, `Risch/AlgC/M4/P6/Riemann.lean`; ADR 0062 §2.27.7; added at the lead's
   request, 2026-12-10).
   - **Statement:** for a smooth plane curve of degree `n` (monic in `y`, `F_n(1, ·)` separable) over a perfect
     `k`, with `K ⊇ k` algebraically closed and algebraic over `k`, and a `k`-rational divisor `D`:
     `ℓ(D) ≥ deg D + 1 − g`, `g = (n − 1)(n − 2)/2`. It is stated as `r` linearly independent polynomial vectors
     `b` with `ord_P(b) ≥ ord_P(q₀) − D(P)` at every point.
   - **Proof:** a dimension count on the monomials `xⁱyʲ`, `i + j ≤ M`. The order conditions at a smooth point are
     read along a Hensel branch, in `y` if `F_y ≠ 0`, else in `x`; their number is `Σ ord_P q₀ = n·deg q₀`, since
     `ord_{(ξ,η)}(x − ξ) = mult_η F(ξ, ·)` (`ordAff_xsub`). There are `n` points at infinity with `e = 1`.
   - **Mathlib** has no Riemann–Roch for curves and no divisors on plane curves. The proof needs no normality and
     no `OC`: it works with orders of polynomial vectors only.
   - **Reusable pieces:** `root_unique` (uniqueness of Hensel roots in `E⟦s⟧`, by `binomExpansion`),
     `order_shift` (`ord f(η + s) = mult_η f`), and `normalize_branch` (`τ(σ(t)) = c₀tᵉ` for `τ` of order `e`).
8. **The degree of a principal divisor is 0 on a smooth plane curve**, in any characteristic
   (`Risch.AlgC.M4.P6.sum_ordP_zero`, `Risch/AlgC/M4/P6/DegZero.lean`; ADR 0062 §2.27.16).
   - **Statement:** over an algebraically closed field, for `F` monic in `y` with every monomial `xⁱyʲ` of degree
     `i + j ≤ n`, smooth, `F_n(1, ·)` separable, and `b` with `Res_y(F, b) ≠ 0`, the orders of `b` sum to 0.
   - **Route:** at a fibre `x = ξ`, the orders sum to `mult_ξ Res_y(F, b)` (`fibre_sum`). Each tube of `F(ξ + t, y)`
     over `k⟦t⟧` counts the order at its point through the resultant (`tube_order_eq`, `tube_order_ram`,
     `tube_order_unram`). At infinity the orders sum to `−deg Res_y(F, b)` (`inf_sum`, through Mathlib's
     `resultant_eq_prod_eval` over `k⸨s⸩`).
   - **Generic piece worth upstreaming on its own:** `tube_order_eq`. If `A[y]/(R)` is local with maximal ideal `(π)`,
     `ord Res(R, π) = 1`, and a ring hom `ρ` to `k⟦s⟧` has `ord ρ(π) = 1`, then `ord Res(R, g) = ord ρ(g)`.

9. **Trace integrality for a finite free algebra that need not be a field** (`isIntegral_trace_of_free`,
   `Risch/GC/K/TraceIntegral.lean`; ADR 0065 §11.11, C1; added at the lead's request, 2026-12-13).
   - **Statement:** for `A → K → L` with `K` a field and `L` a commutative `K`-algebra, free and finite over `K`,
     if `x ∈ L` is integral over `A` then `Algebra.trace K L x` is integral over `A` (and lies in `A` when `A` is
     integrally closed with fraction field `K`: `trace_mem_range_of_free`).
   - **Mathlib** has this only for a field: `Algebra.isIntegral_trace` assumes `[Field L]` (checked on the pin,
     ADR 0065 §11.6a). Étale algebras such as `K[y]/(F)` with `F` squarefree but reducible are not covered.
   - **Proof:** the matrix of multiplication by `x` is annihilated by `x`'s integral equation, so over a splitting
     field of its characteristic polynomial every eigenvalue is integral; `Polynomial.isIntegral_coeff_of_factors`
     then makes every coefficient integral, and `trace = −coeff_{n−1}`. About 95 lines, `Test/Adr65TraceIntegral.lean`
     applies it to `ℚ × ℚ`.

10. **Fujiwara's bound on polynomial roots** (`Risch.Analytic.AC4.EP.fujiwara`, `Risch/Analytic/Endpoint.lean`;
   ADR 0068 §17.17, EP-F; added at the lead's request, 2026-12-21).
   - **Statement:** if `Σ_{k ≤ n} cₖ zᵏ = 0` with `cₙ ≠ 0`, `M ≥ 0` and `‖cₖ/cₙ‖ ≤ M^(n−k)` for every `k < n`, then
     `‖z‖ ≤ 2M` (over `ℂ`; the proof uses only the norm, so any normed field should do).
   - **Mathlib** has Cauchy's bound (`Polynomial.IsRoot.norm_lt_cauchyBound`, `Mathlib/Analysis/Polynomial/CauchyBound.lean`:
     `‖z‖ < 1 + maxₖ ‖cₖ/cₙ‖`), but not this homogeneous form, which scales: it is what gives `|f| ≤ K·|t − a|^(−α)`
     from orders of vanishing at `a` (checked on the pin, 2026-12-21; not yet against master).
   - **Proof:** if `‖z‖ > 2M`, write `zⁿ = −Σ_{k<n} (cₖ/cₙ) zᵏ`; with `M < ‖z‖/2`,
     `‖z‖ⁿ ≤ ‖z‖ⁿ·Σ_{k<n} 2^(−(n−k)) < ‖z‖ⁿ`. About 40 lines with the geometric sum.
11. **(Withdrawn, 2026-12-23.) `Real.arctan` is real-analytic.** Not missing: it is
   `(Real.contDiff_arctan (n := ω)).contDiffAt.analyticAt` (`ContDiffAt.analyticAt`, `Calculus/ContDiff/Defs.lean`).
   Only a named `Real.analyticAt_arctan`, as for `sin`/`cos`/`exp`, is absent, so a search for `arctan` with
   `analytic` finds nothing. ADR 0076 §13 uses the one-liner (`Risch.Analytic.QI.analyticAt_arctan`). Recorded so the
   next search does not miss it again.

ADR 0062 §2.22b adds `charpoly = minpoly^[L : K(a)]`, through
`smulTower_leftMulMatrix_algebraMap`, as a candidate.

**Not on that list, but proved here and recorded as absent from the pin** (candidates; not yet
reviewed for upstreaming):
- the derivation on `RatFunc` and the monomial derivation with its uniqueness (§2.3);
- the classical Liouville theorem (§2.4);
- the Laurent-series Leibniz rule and residue lemmas, and residue invariance under a change of
  parameter (§2.2);
- multi-factor Hensel lifting mod `pᵏ` (`Risch/NumField/HenselLift.lean`);
- Schur's theorem (§2.11);
- the differential-field Wronskian criterion (§2.9);
- the field of meromorphic germs (§2.3);
- `natFind_eq_impl`, a `@[csimp]` constant-stack `Nat.find` (§1.4).

## 4. Survey: `hex` (leanprover/hex and the hex-dev monorepo) (the lead, 2026-12-10)

Docs only; nothing of ours was changed.

**What was read:**
- `leanprover/hex` at `7750a15`, release `v0.12.0` (2026-12-01), synced from `hex-dev@ef203c60`;
- `kim-em/hex-dev` at `ef203c602` (2026-12-01): `libraries.yml`, `PLAN/`, `SPEC/`, each library's
  README and SPEC, and the source.

Theorem statements below were read from hex's source, not `#check`ed. They are hex's names, not
Mathlib's (rule 1). The GitHub account `Hex-Dev` (Montpellier) is unrelated.

**Two trial builds** (scratch only, `~/scratch/hex-survey/` (since removed), under the 16G cap):
- **(a)** `hex-resultant` and `hex-bareiss` `v0.12.0`, with their Mathlib-free dependencies, under
  our Lean v4.35.0:
  - the dependencies are `HexBasic`, `HexArith`, `HexPoly`, `HexMatrix` and `HexDeterminant`;
  - it built cleanly in 65 s wall time (3 min 48 s CPU, 32 cores).
- **(b)** `hex-resultant-theory` and `hex-bareiss-theory` `v0.12.0` against our Mathlib
  (`56a00585`), using a copy of the shared checkout's packages. Prebuilt Mathlib was replayed, not
  rebuilt:
  - The theory modules built in 75 s wall time:
    - `HexPolyTheory`;
    - `HexMatrixTheory`;
    - `HexDeterminantTheory`;
    - `HexBareissTheory`;
    - `HexResultantTheory`'s `Basic`, `Chain`, `PseudoDivMod`, `Roots`, `Specialize` and
      `Sylvester`.
  - **One module failed:** `HexResultantTheory.Discriminant`.
    - On our pin, `Polynomial.derivative_ne_zero` sits in a section with `[HasUniqueDiv R]`, which
      hex's call sites do not supply.
    - Hex's own `#guard_msgs` axiom checks then reported `sorryAx` in `disc_mul` and
      `disc_ne_zero_iff_separable`.
    - The discriminant is not on our path. It does show that hex's bridges do not build unchanged
      on our Mathlib.

### 4.1 What hex is

- **Authors and licence:** a Lean FRO project (Kim Morrison), Apache-2.0.
  - Announced on Zulip, including in the "AI-authored projects" channel (the number-field
    release).
  - Released on a fast cadence: `v0.2.0` on 2026-09-08 to `v0.12.0` on 2026-12-01.
- **Structure:**
  - each computational library is **Mathlib-free**;
  - a separate `*Theory` library proves its Mathlib correspondence (`SPEC/design-principles.md`).
- **Speed-ups go through proved `@[csimp]`, never `@[implemented_by]`** (their design principle 11).
  This is our ADR 0052 rule R2 (§1.12). §4.4 lists the exceptions.
- **Maturity:** each library is at a phase 0–7 (`libraries.yml`, `done_through`).
  - Proofs may be `sorry` until phase 5, whose exit criterion is zero `sorry`.
  - Every released library is at phase 7.
  - A grep finds no `sorry` in the released libraries. Two unreleased ones have some:
    `HexMvHensel` (17) and `HexMvFactor` (1).

### 4.2 The libraries

Key to the table:
- **Rel.:** R means released in `v0.12.0`; *dev* means only in hex-dev, with its phase.
- **Mathlib bridge:** what the `*Theory` library proves. "None" means there is no theory library.
- **Overlap with us:** which entry of §1 it touches.

| Library | Computes | Rel. | Mathlib bridge | Overlap with us |
|---|---|---|---|---|
| HexBasic | foundations; exact-division classes (`ExactDivLaws`) | R | none | — |
| HexArith | word and GMP-backed integer arithmetic, primality helpers | R | none | — |
| HexModular | CRT, rational reconstruction | R | none | — |
| HexModArith | `ZMod64` arithmetic | R | yes | — |
| HexPrimality / HexECPP / HexIntFactor | certified primality (incl. ECPP); integer factorization | R / R / dev 7 | yes (ECPP's needs TauCeti for Hasse) | — |
| HexPoly | dense univariate `DensePoly R`: arithmetic, division, gcd, xgcd | R | `equiv : DensePoly R ≃+* Polynomial R`; `toPolynomial_mod` (=); `toPolynomial_gcd_associated` (up to `Associated`) | CompPoly `CPolynomial`; §1.6 |
| HexPolyFast | fast multiplication, division, half-gcd | R | none | §1.6 |
| HexSparsePoly | sparse univariate polynomials | R | yes | — |
| HexMvPoly | sparse multivariate polynomials | R | yes (`MvPolynomial`) | §1.5 (`Risch/FF/Poly.lean`) |
| HexPolyZ / HexPolyFp / HexGF2 | `ℤ[x]`, `F_p[x]`, packed `GF(2)[x]` | R | yes | — |
| HexGFqRing / HexGFqField / HexConway / HexGFq | `F_p[x]/(f)`, Conway polynomials, canonical `F_q` | R | HexGFq only | — |
| HexBerlekamp | finite-field factorization | R | yes | `Risch/Fac` (Berlekamp) |
| HexHensel | Hensel lifting over `ℤ` | R | yes | `Risch/Fac`, `HenselRoots` |
| HexBerlekampZassenhaus | `ℤ[x]` factorization; van Hoeij lattice recombination for large cases | R | `factorize_normalized`, `factorize_unique`, `Irreducible_iff_polynomialIrreducible` | §1.9, `factorQ` (known debt 39: exponential recombination) |
| HexRoots / HexRealRoots | complex / real root isolation | R | yes (`isolateComplexRoots_roots`; real roots need TauCeti) | §1.9 (rational roots) only loosely |
| HexMatrix / HexRowReduce | dense matrices; row reduction | R | yes | — |
| HexDeterminant | Leibniz determinant (`n!`), identities | R | `det_eq : Hex.Matrix.det M = Matrix.det (matrixEquiv M)` over any `CommRing` | §1.7 |
| HexBareiss | Bareiss over any commutative ring with an exact quotient (`bareissWith quot`) and over `ℤ` (`bareiss`); determinant witnesses | R | `bareissWith_eq_det` (any `CommRing`, `hquot : quot (a*b) b = a` for `b ≠ 0`); `bareissDet_eq_det` (`ℤ`, to `Matrix.det`); `det_eq_of_checkRat'` (`ℚ`, by certificate) | **`detGE`**, §1.7 |
| HexGramSchmidt / HexLLL | Gram–Schmidt; LLL | R | yes | — |
| HexResultant | resultant and discriminant over any exact-division ring, by the Collins–Brown subresultant PRS (`O(n·m)` ring operations); subresultant chain with Bézout cofactors | R | `toPolynomial_resultant`: equals `Polynomial.resultant` at formal degrees `natDegree`; vanishing ⇔ common root. Discriminant module breaks on our pin (above) | **§1.3, `resultantMN`, `resGE`, the inner resultant** |
| HexNumberField / HexNumberFieldTower | algebraic numbers (minimal polynomial + isolating region); towers | R | `toComplex_injective`, `p_eq_minpoly`; `Field` instance with executable data | §1.11 (`NF P`, ADR 0033); M2's residue fields |
| HexTruncatedSeries | truncated power series | R | `quotEquiv : … ≃+* PowerSeries R ⧸ (X^n)` | §1.10 (truncations) |
| HexPermGroup / HexGraphIso | permutation groups; graph canonical labelling | R | yes | — |
| HexRCF | `rcf` tactic (real-closed-field decision) | R | is the tactic; needs TauCeti | — |
| HexRationalFn | canonical `K(x)`: coprime num/den, monic den; field arithmetic, derivative | dev 4 | `toRatFunc_injective` (into `RatFunc K`) | `Risch.RatFn` |
| HexOrderedFn | positive infinitesimals, bounds on rational functions | dev 7 | yes | — |
| HexPolyZGcd | modular gcd for `ℤ[x]` with cofactors and a coprimality witness | dev 7 | yes (`divExact?_eq_dvd`, …) | §1.6 (over `ℚ`, via content) |
| HexMvGcd | multivariate gcd, cofactors, content, squarefree decomposition | dev 3 | theory library planned, not present | §1.5 (our untrusted gcd + `CopCert`) |
| HexMvHensel / HexMvFactor | multivariate Hensel, factorization (Wang) | dev 3 (17 / 1 `sorry`) | none | — |
| HexPolyDet | polynomial-matrix determinant by fraction-free elimination, with witnesses checked by Bareiss's list checker | dev 3 | plain-check soundness | the inner resultant (§4.3) |
| HexDet / HexCharPoly / HexMinPoly | one determinant entry point (Berkowitz / Bareiss / modular); characteristic and minimal polynomials | dev 0 | statements present (`berkowitzDet_eq_det`, …), phase 0 | §1.7; ADR 0062 §2.22b (`charpoly`) |
| HexModularMatrix | modular integer determinants and rational solves | dev 1 | yes | §1.7 |
| HexRank / HexGenericRank | rank with certificates; generic rank of polynomial matrices | dev 4 | yes | — |
| HexHermite / HexSmith / HexPolySmith | Hermite and Smith normal forms (integer, polynomial) | dev 4 / 7 / 7 | yes | — |
| HexDeterminantalIdeal, HexKronecker, HexReflect, HexLatticeEnum, HexPosDef | minors and determinantal ideals; polynomial identity checks; reflection of ring expressions; lattice enumeration; positive-definiteness certificates | dev 1–7 | yes | — |
| HexGroebner | prime-field F4 Gröbner bases | dev 0 | statements only | the class C front end (roadmap), much later |
| HexSturm, HexSignDet, HexRealAlgebraic, HexRealClosure, HexRealFormula, HexInterval | Sturm sequences, sign determination, real algebraic numbers, real closure, formulas, intervals | dev 0–7 | yes (some need TauCeti) | — |
| HexDiscreteLog, HexIntervalAlgebraic | — | planned | — | — |

### 4.3 Would it replace anything of ours?

**`detGE` (`Risch/GC/DetGE.lean`; ADR 0062 §2.26): no.**
- `detGE` is about 190 lines. It is proved equal to `Matrix.det` over any field with decidable `=`.
- Hex's equivalent over a field is `bareissWith (· / ·)` with `bareissWith_eq_det` and `det_eq`.
  Using it would mean:
  - converting our `List (List K)` to `Hex.Matrix`, with a proof;
  - giving our fields `Lean.Grind.CommRing` instances. Mathlib's `Field.toGrindField` exists on our
    pin (`Mathlib/Algebra/Field/Basic.lean:170`, found by grep).
- The saving is smaller than the bridge. Hex matters for `detGE` only when the entries are not in a
  field (next item).

**CompPoly's gcd and division (§1.6): no.**
- Hex's field `divMod` divides each quotient coefficient by `lc(q)` and does not rescale the
  dividend. So it avoids the defect our `divR`/`gcdU` fixed.
- But its `gcd` is plain Euclid, and its Mathlib statement is only up to `Associated`. Our
  replacements are proved *equal* to CompPoly's operations, so they drop in by `@[csimp]`.
- Switching would mean converting `CPolynomial ↔ DensePoly` on every call. Both sides reach Mathlib
  (`toPoly`; hex's `equiv`), so the proof is a composition, but the run-time copy is new.
- No speed gain has been measured, and none is expected over our current `gcdU`.
- The real win over `ℚ` would be the modular `ℤ[x]` gcd (HexPolyZGcd), which is **unreleased**.

**CompPoly's / our resultant (§1.3): no for univariate resultants over a field.**
- `resultantMN` and `rtResultant` are proved and fast enough.

**The inner resultant at `n ≥ 5` (ADR 0062 §2.26.4): yes, possibly, by the lead's route 1.**
- The lead's likely route 1 was Bareiss over `ℚ[x]`, blocked on proving Sylvester's identity.
  Hex has that proof, released:
  - `HexBareiss.bareissWith` with `quot := (· / ·)` on `DensePoly ℚ`;
  - `ExactDivLaws (DensePoly R)` (`instExactDivLawsDensePoly`) supplies `hquot`;
  - `bareissWith_eq_det` and `HexDeterminantTheory.det_eq` give `Matrix.det` of the Sylvester
    matrix;
  - from there, the Sylvester-matrix half of `resGE_eq`'s proof applies.
- **Alternatively, `HexResultant.resultant` on `DensePoly (DensePoly ℚ)`.** It computes the
  subresultant PRS directly over `ℚ[x]`, with no Sylvester matrix, no evaluation points and no
  degree bound. `toPolynomial_resultant` identifies it with `Polynomial.resultant` over
  `DensePoly ℚ`.
- **What our side would still have to prove (estimates, not built):**
  - **The bridge to `Polynomial (Polynomial ℚ)`:** `Polynomial.map` of hex's `equiv`, plus
    resultant-under-ring-hom. That Mathlib lemma's name has not been `#check`ed.
  - **The degree conventions:** hex uses formal degrees `natDegree`. `F` is monic in `y`, so the
    two agree, but this must be checked at the call site.
  - **The conversion from our representation of `F`.**
- **Against this:** route 2 (evaluate in `x`, run `detGE`, interpolate) reuses only our own proved
  lemmas, and the lead judged it the smaller proof. No speed comparison exists.
- **Recommendation:** keep route 2 as the default. Measure hex's `resultant` on a class P `n = 5`
  input only when one enters a corpus (the trigger §2.26.4 already sets).

**Other overlaps, for the record (no proposal):**
- **HexBerlekampZassenhaus** against `Risch/Fac`: van Hoeij recombination would remove known debt
  39's exponential case.
- **HexNumberField** against `NF P` (ADR 0033).
- **HexTruncatedSeries** against our coefficient-list truncations (§1.10).
- **HexRationalFn** against `RatFn` (unreleased).

Each has the same bridge cost as above. None is on a current milestone's path.

### 4.4 What depending on hex would cost

**The toolchain pin.**
- Hex `v0.12.0` pins Lean `v4.35.0-rc3` and Mathlib `6b7abb3c` (2026-09-28). This is an ancestor of
  ours, `56a00585` (v4.35.0, 2026-10-13).
- Hex-dev's main branch is on the same pins.
- Lake keeps our root `mathlib` require. But in trial (b) it took Mathlib's *own* dependencies from
  hex's manifests:
  - `batteries` moved to `33131f4`, and so did `aesop`, `Qq`, `plausible` and others;
  - the Mathlib cache then no longer matched.
  - So `lakefile.toml` would have to pin every one of Mathlib's dependencies explicitly.
- The bridges do not all build on our pin (the `Discriminant` failure above). Each bump would then
  have to line up four pins: Mathlib, CompPoly (ADR 0003 §2), hex, and hex's view of Mathlib.
- Hex moves fast (eleven releases in twelve weeks). Its `rev = "main"` quickstart is unsuitable for
  us; we would pin a tag.

**The trust base.**
- **Kernel axioms:** none added.
  - A grep of the libraries we would use finds no `axiom` and no `native_decide` on a code path.
  - `scripts/check_axioms.sh` is transitive and would catch either.
- **Compiled code:** three exceptions to hex's `@[csimp]` rule would run in our `#guard`s and in
  `routecheck`:
  1. `@[implemented_by decEqRuntime]` on `DecidableEq (DensePoly R)` (`HexPoly/Dense.lean:67`; an
     `unsafe def` comparing arrays, pending lean4#14270). It is on the path of any `DensePoly`
     equality test, including the zero tests inside a resultant over `DensePoly ℚ`.
  2. `@[implemented_by]` on `iterUp` and `fuelRec` (`HexBasic/Kernel.lean`). These are not used by
     `HexPoly` through `HexResultant` (grep).
  3. `@[extern "lean_hex_nat_extended_gcd"]` on `Nat.extendedGcd` (`HexArith`, GMP C code).
     `HexBareiss` depends on `HexArith`.
- Our R2 checks (`check_no_implemented_by.py` and the Lean check of record) read **only `Risch.*`
  modules**. So these would pass silently. This is the situation R2 was written against: a
  `#guard` evaluating other code than the theorems are about.
  - Decided (the lead, 2026-12-10; see "Decision" below): any future dependency with compiled
    code needs an audited allow-list of its attributes in R2 first.
  - CompPoly and Mathlib were not surveyed for the same attributes here.
- **Statements:** the bridge definitions we would rely on would need the review CompPoly had
  (ADR 0003):
  - `toPolynomial`, `equiv`, `matrixEquiv`;
  - the formal-degree convention of `toPolynomial_resultant`.
- **Other dependencies:** the aggregator `hex` also pulls in TauCeti and AINTLIB (needed by
  `HexRCF`, `HexECPPTheory` and the real-roots theory). Require individual libraries, never the
  aggregator.

**Build time.**
- Resultant and Bareiss with their dependencies come to about 51,000 lines (Mathlib-free) and about
  12,400 lines (theory):
  - Mathlib-free: `HexBasic` 2.0k, `HexArith` 6.2k, `HexPoly` 14.0k, `HexMatrix` 7.0k,
    `HexDeterminant` 10.9k, `HexBareiss` 2.6k, `HexResultant` 8.5k;
  - theory: `HexPolyTheory` 2.3k, `HexMatrixTheory` 2.0k, `HexDeterminantTheory` 3.3k,
    `HexBareissTheory` 3.2k, `HexResultantTheory` 1.6k.
- From scratch, on 32 cores, with Mathlib prebuilt: 65 s + 75 s wall time.
- That is small against our own build, and it is paid once per pin. Memory was not measured (both
  runs were under the 16G cap, and neither hit it).

**Summary.**
- Nothing of ours should be replaced now.
- Hex is the strongest candidate for the inner resultant at `n ≥ 5` if route 2 proves slow:
  `bareissWith_eq_det` is the Sylvester-identity proof route 1 lacked.
- Before any dependency, three things are needed:
  1. a hex tag on our Lean and Mathlib, or our next bump landing on hex's;
  2. an audited allow-list in R2 for its `@[implemented_by]`/`@[extern]` attributes (decided
     below);
  3. explicit pins for Mathlib's dependencies in `lakefile.toml`.
- **Feedback for hex**, in the spirit of this note:
  - the bridges do not yet build on Mathlib v4.35.0 (`Discriminant`);
  - `DensePoly`'s `DecidableEq` is the one `implemented_by` on a common path.

**Decision (the lead, 2026-12-10).**
- No dependency on hex now.
- Any future dependency (hex or another) that brings compiled code (`@[implemented_by]`,
  `@[extern]`) onto a path our checks evaluate needs, **before** it is added, an audited
  allow-list of those attributes in R2. That extends `check_no_implemented_by.py` and the Lean
  check beyond `Risch.*` modules, a trust-base change that needs sign-off like any other.
