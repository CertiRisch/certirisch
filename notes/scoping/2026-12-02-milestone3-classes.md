<!--
Origin: a verbatim copy of ~/scratch/m3scope/REPORT.md, the milestone 3 scoping report written by a
read-only scoping session on 2026-12-02 (read on origin/main 265de0b0), on which the lead chose
class K1 for milestone 3 (ADR 0060 §0). Copied into the repository on 2026-12-07 at the lead's
request; SHA-256 of the copied text: e35a5c374142e199a269c40642ecd65f9e84b6bfef815883b774746cdce4d796.
Everything below this header is the report, unchanged. Paths under ~/scratch name the scoping
session's working files, which are not in the repository.
-->

# Milestone 3 scoping: completeness beyond the superelliptic family (2026-12-02)

Read-only. No repo file changed. Read on `origin/main` `265de0b0`. Everything marked *our reading* is
this session's interpretation, not machine-checked. Line figures are Lean lines; "raw" means not
calibrated.

## 0. Summary

**What exists.**
- **Two complete runs.** `completeOn_A` and `completeOn_M2` are the only complete runs, and both are
  on `superM1`: `yⁿ = T`, `T` squarefree, `gcd(n, deg T) = 1`, genus ≥ 1.
- **The general-curve stack** (ADRs 0029, 0032, 0035, 0043, 0045) is sound for every monic curve.
  - It is only a checker: every run takes a producer argument, and the witnesses come from Python.
  - It refuses whenever a witness is missing, and wherever torsion would have to be decided
    (`logPartUnproved`).
  - It proves no completeness at all.

**The corpus.**
- The 194 one-radicand corpus curves (913 entries) are all of the form `yⁿ = T`. None is a genuinely
  general curve.
- Of the 913 entries, **752 (82%) are outside `superM1`**:
  - 741 entries have squarefree `T` with `gcd(n, deg T) > 1`. 592 of them are `y² = P` with
    `deg P` even, mostly quartics.
  - 11 entries have non-squarefree `T`. All 11 become squarefree under `w = y/Q`, where `T = S·Qⁿ`
    with `S` squarefree.

**Recommendation: class K1**, i.e. `yⁿ = T` with `T` squarefree and any `n`, `deg T`. This drops
`gcd(n, deg T) = 1`.
- **Shape of the work.** Every closed form M1/M2 rely on survives, because the cover stays cyclic.
  The work is concentrated at infinity, which now has several places.
- **Estimate:** ≈ 14,000–35,000 lines.
- **Reach:** the 741 entries, or 752 with the `S·Qⁿ` normalization.
- **Mixed case:** it is also exactly what S5's quartic curves `y² = P(θ)` need.

**Alternative: class P**, smooth plane curves.
- It is the first non-cyclic class, and it builds the general services: Hermite, places at smooth
  points, and a plane Theorem K′.
- **Estimate:** ≈ 28,000–69,000 lines.
- **Reach:** 0 corpus entries.
- **Research risk:** in the plane K′, which so far exists only as a numerical spike with an unreviewed
  reading.

**Fully general plane curves** (Puiseux, Round 2, equisingular reduction) are ≈ 60,000–150,000 lines,
and not a first class.

## 1. The existing general-curve stack: what it proves, where it refuses

All runs below take `prod : GInput → …` (witnesses from Python). They are sound for every monic
`f = yⁿ + Σ lowᵢ yⁱ` over ℚ[x]. None states completeness.

| ADR | Run / content | Proves (built) | Refuses |
|---|---|---|---|
| 0025 (base) | G1: orders and `checkMax` (Round-2 conditions); G2: `checkPlace`, `checkFibre` | Soundness: `span_eq_integralClosure`; a passing fibre is every place | Bad primes it cannot witness (fixed for `x⁴ + 1` by ADR 0033's `ZCert`). No `MaxCert` existence, even superelliptic. No places producer in Lean; in Python, general curves have hand-entered seeds only |
| 0029 | `L(D)` (Hess's basis, checked by band matrices), `checkPrin`, reduced representatives along a rational place; amendment 1: the exact constant field (D-S10–12) | `L(D)` and principality certificates are sound; `checkPrin_complete` (classical) | A constant field other than ℚ: a degree-1 place must be listed. No run finds certificates |
| 0032 (GI1–GI4) | `rischGC`: Hermite certificate, `checkNil`, residue at ∞, `D∞`, `L(D∞)`, linear system | **GI-S4: residue-free Liouville on a general curve** (the deep theorem, curve-independent); `integral`/`notElementary` sound | `notCurve`, `sourceMismatch`, `hermiteRejected`, `residueFinite`, `residueAtInfinity`, `boundRejected`, `linRejected`. Each names only the failed check, so a producer failure and a genuine residue look the same |
| 0035 (GI5a) | `rischGC5`: residues read off place witnesses (`resFinAt`, `resInfAt`, `readRes`); rational log terms (`checkInv`); the remainder re-run | Residue reading proved (GI5-S1a/b); answers sound; `logPartUnproved D` characterized semantically | `residuesIrrational`, `logPartUnproved D` (D is the torsion question; nothing decides it on general curves), `residueCheckFailed`, `remainder` |
| 0043 (GI5b) | `rischGC5b`: root terms `(1/e)·Σ α·log u(α)` with a trace over ℚ | Sound; canonicity at the level of residues | `logPartUnproved A v`. It does not separate a producer failure from a log part that does not exist (stated in the ADR) |
| 0045 (R1) | `routeExpr6`: `toXY` → `wⁿ = T` → `rischGC5b` | Conservativity GC-S1–S3; soundness GC-S7 | Anything without producer data. Answers 4 Rubi entries, from a two-curve producer |
| 0038 (G5) | Theorem K′ (single disc) on `yⁿ = f`, `gcd(n, deg f) = 1` | Torsion and non-torsion certificates; T20′; `rischG5_total_enum` (classical decoder) | Everything outside `gcd = 1`; no base point (fixed later by route (a), ADR 0058 A) |

**Net:** the general stack decides nothing on its own. Witness-finding and the torsion decision are
missing on every curve outside `superM1`. On `superM1`, M1 and M2 built both in Lean.

## 2. What `CompleteOn` on a class needs, and what M1/M2 already supply

Per service, under rule R2 and decision 5 (computable producer, checker, soundness, completeness on
the scope):

| Service | Generic today (reusable as is) | Superelliptic-specific today | General curve needs |
|---|---|---|---|
| **Spec** | `CompleteOn`, `CompleteOn2`, `AlgResult`, `AlgReal`, `Holds`, `exists_algReal` | — | — |
| **Factorization** | F1 `factorQ`/`zcertOf` (complete); F2 `FactorSystem (NF P)`; ADR 0059's `RootSystem` | — | Bivariate factorization over ℚ, or a curve-irreducibility certificate (W4; Hilbert irreducibility is not in Mathlib) |
| **Irreducibility and constant field** | `IrrCertSystem`; base change `Curve.baseChange` | M1-S1: Eisenstein at a factor of `T` gives absolute irreducibility | General `F`: W4, and the constant field when `f` is not absolutely irreducible (ADR 0052's "constant fields", deferred by the lead) |
| **Integral bases** | Checkers `checkMaxAt`/`checkMax`, sound | Closed forms `powB` (M1-S4, from `inR_of_regular`) and `biInf` (M1-S4b), with the `checkSuppP`/`checkLP`/`checkPrinP` entry points | Round 2 or van Hoeij/Montes with completeness (W2: 5,000–12,000); none if the model is smooth (class P) |
| **Places** | `checkPlaceK`/`checkFibreK` over `K` (K0), fibre completeness | `fibreOfN` (factors of `Yⁿ − T(α)` via F2; one totally ramified place over `π ∣ T`), `fibreInfOf` (one place at ∞) | Newton–Puiseux over number-field towers (W3: 9,000–25,000 raw; Mathlib has none). Not needed at smooth points |
| **Hermite** | Checker `checkHerm`, `checkDeriv`; `Risch/Linear` solver | `hermOf`: diagonal Hermite (Trager App. A); the split `g = g₀ + upper` (Trager p. 74, `Tᵢ`), which needs the cyclic Galois action | Trager pp. 43–48 general Hermite with completeness (system (11) solvable mod `V`) |
| **Residue-free decision** | GI-S4 (general), `dInf`, `L(D∞)` checker | `lcOf`/`lcExps` (closed-form exponents, one ∞ place), `linOf` | `L(D∞)` producer on a general basis (Hess in Lean, W6) |
| **Residues** | `readRes`/`resFinAt`/`resInfAt` (general, proved); GI5b's trace | `resPoly` = `rPoly n T …` (Trager pp. 56–58 for `yⁿ = T`); `res_upper_branch` (M1-S22: no `y`-part residue at totally ramified places) | `R(Z)` at ramified places. The factor-`e` trap: the review's `1/(x + 1)` on `y² = x³ + 1`, where `R(Z)` reads 1 and the residue is 2. Or read residues place by place |
| **R-B chain** (number-field residues) | Averaging and reconstruction (M2-S8a/b, S11, S12, `checkPsi`, `psiOf`): residue algebra, curve-independent; `principal_of_baseChangeK` (any `Curve K`) | `trager_span` (stated on `S2`; its proof goes through `liouville_anyConstants`, so *our reading*: largely curve-independent); `principal_descentK`, `resDivNF`, `prinOfK`, `ordRedK` (take `superM1`; `inf_len_one` in 3 M2 files) | The same chain off `superM1` |
| **Torsion decision** | `DegOnePrime` service, Schur (`exists_prime_gt_dvd_eval`), route (a)'s base change and descent, `checkPrin_complete` | TD-S `torsion_iff_red_bK` (takes `superF` and `gcd(n, deg f) = 1`); G5's K′ chain: `kprime5`, `lemmaS5`, `disc_kernel5`, `riemann_core`, `exists_reduced`, `taylorM`, `goodRed5`; `ordRed` (`superF`) | Injectivity of torsion under reduction on general Jacobians (T3), reduction of divisors on a general good model (T2), Riemann's inequality on general models (T4) |

**Where M1/M2 assume one place at infinity:**
- `inf_len_one` is used in 5 M1 files and 3 M2 files.
- `fibreInfOf`, `infData` or `infWOf` appear in 45 M1 files and 22 M2 files. Most of these pass the
  data along.
- G5 assumes `inScope5`'s `gcd(n, deg f) = 1` throughout.

## 3. The corpus picture

Source: the 194 distinct curves of `corpus/gc_route_results.json`, as extracted by the TD-S spike
(`~/scratch/spike-tds/curves.json`; ids and residue labels from the triage), classified here by a
sympy script. These are triage counts, not reach measured through Lean. Some entries are already
answered by routes that are not complete (Hyp, Tor, Jac, ADR 0020's quartic milestone).

| Class | Curves | Entries | Residue-free | Rational | Irrational |
|---|---|---|---|---|---|
| `superM1` (M1/M2's scope) | 21 | 161 | 84 | 14 | 63 |
| outside: squarefree `T`, `gcd(n, deg T) > 1` | 170 | 741 | | | |
| ── `y² = P`, `deg P` even (quartic: 147 curves, 498 entries) | 158 | 592 | | | |
| ── `y⁴ = quadratic` / `y⁴ = quartic` | 8 | 113 | | | |
| ── `y³ = cubic` / `y³ = sextic` | 4 | 36 | | | |
| outside: `T = S·Qⁿ`, `S` squarefree (normalizes to squarefree) | 3 | 11 | | | |
| **all outside** | 173 | 752 | 483 | 65 | 204 |

- **Genus outside `superM1`:**
  - genus 1: 160 curves, 655 entries;
  - genus 2: 4 curves, 56 entries;
  - genus ≥ 3: 9 curves, 41 entries.
- **Non-Kummer curves:** none in the corpus. ADR 0032's spike found 0 genuinely general curves among
  96 entries, and the 2026-11-13 general-curve spike found 0 reach for its classes.

## 4. Candidate first classes

### K1: `yⁿ = T`, `T` squarefree, any `n` and `deg T`, genus ≥ 1 (recommended)

- **Scope:** `superM1` without `gcd(n, deg T) = 1`. `S3 inp := kummerSqf inp.C ∧ den ≠ 0`.
  - The headline would be `CompleteOn2 S3 integrateM3`, with conservativity on `S2`.
- **Unchanged.** Absolute irreducibility still comes from Eisenstein at any factor of `T`. The
  finite integral basis is still `powB`. The finite fibres are still `fibreOfN`: a ramified fibre
  over `π ∣ T` is still one totally ramified place.
  - Diagonal Hermite and the `Tᵢ` split still apply: the cover is still cyclic over ℚ̄(x).
  - Route (a), Schur, the R-B averaging and reconstruction, and the residue reading carry over.
- **What changes is infinity.** There are `g = gcd(n, deg T)` places over ℚ̄, each with `e = n/g`.
  Over ℚ or `Kᵢ` they are grouped by the factors of a `Yᵍ − c`. For example, `y² = quartic` with a
  non-square leading coefficient has one place of degree 2.

| Piece | What changes | Raw lines |
|---|---|---|
| ∞ basis | `biInf` when `n ∤ r` fails (`wⁱ/t^⌊ir/n⌋` stays a closed form, *our reading*); M1-S4b analog | 500–1,500 |
| ∞ places | `fibreInfOf` with `g` places; producer via `factorQ`/F2; completeness (M1-S6 analog) | 1,000–2,500 |
| Residues of the `y`-part at ∞ | M1-S22 covered only totally ramified places. With `g > 1`, `σ` permutes the ∞ places and the `y`-part has residues there (`∫ x dx/√(x⁴ + 1) = ½ log(x² + y)`). `R(Z)` needs an ∞ component (Trager, `x ↦ 1/x`) | 2,000–5,000 |
| The residue chain | `inf_len_one` uses, and statements stated on `superM1`, re-proved for a list of ∞ places (part B §4.5 M-1 restricted them for this reason) | 3,000–8,000 |
| G5's geometry | `riemann_core`/`exists_reduced` with several ∞ places. In Lemma S′, "units are constant" fails (`(y − x²)(y + x²) = 1` on `y² = x⁴ + 1`) and is replaced by pole bounds at every ∞ place: the `σ`-trace recovers each `bₖyᵏ` with the same bound (*our reading*). Plus the holomorphic index set (`taylorM`), T20′, and `goodRed5` without `gcd` | 4,000–10,000 |
| Producers | `lcOf`, `prinOf`, `ordRed`, `ordRedK`, `prinOfK` with several ∞ multiplicities | 1,500–4,000 |
| Run and checks | `integrateM3`, conservativity on `S2`, the headline, the statement check, the tests | 1,500–3,000 |
| **Total** | | **≈ 13,500–34,500** |

- **Optional additions:**
  - **(i) `T = S·Qⁿ` normalization:** `w = y/Q`, with the integrand transformed and `gVal` preserved.
    500–1,500 lines; +11 entries.
  - **(ii) Genus 0 in the family:** `Pic⁰ = 0` via Riemann's inequality, which is being re-proved
    anyway, so no TD-S is needed. 500–1,500 lines. Today these go to G0, which is not complete.
- **Calibration:** M2 came to 31,265 lines in `Risch/AlgC/M2/` against 24,200–52,900 estimated.
  Builds have run at 0.34–0.5 of their upper figures.
- **Main risk:** the ∞ part of K′/Lemma S′, which is *our reading*. A 1–2 day numeric spike (as
  `spike-g5general` did for quartics) on `y² = quartic` and `y⁴ = quadratic` would test it before
  the ADR.

### K2: general Kummer `yⁿ = c·Π Tᵢ^{aᵢ}`, `gcd(n, a₁, …) = 1` (absolutely irreducible)

- **Adds to K1:**
  - finite bases `yⁱ/dᵢ`, `dᵢ ≠ 1` (Trager p. 30; still a closed form);
  - partially ramified fibres over the roots of `Tᵢ` with `gcd(n, aᵢ) > 1`;
  - `y`-part residues at those places;
  - good reduction of a singular model (G5's `goodRed5` assumes `f̄` squarefree).
- **Size:** +8,000–20,000 raw.
- **Reach:** 0 corpus entries beyond K1's normalization. The first new member is `y³ = T₁T₂²`.

### P: smooth plane curves

- **Scope:** `F` monic in `y` with `deg_y F` equal to the total degree `d ≥ 3`, the projective closure
  smooth, and `F_d` squarefree (transversal to the line at infinity; 130 of 133 random quartics in
  `spike-g5general`).
- **What smoothness buys:**
  - **irreducibility:** a smooth plane curve is absolutely irreducible. The proof needs "two
    projective plane curves meet", via resultants;
  - **integral bases:** finite basis `yⁱ` (the smooth affine ring is normal), and `(y/x)ⁱ` at ∞;
  - **places:** the distinct roots of `F(α, Y)` over `ℚ(α)`, with `e` the multiplicity. A ramified
    place has parameter `y − β`, since `F_x ≠ 0` there. **No Puiseux.**
  - **holomorphic differentials:** `xⁱyʲ dx/F_y`, `i + j ≤ d − 3`.

| Piece | Raw lines |
|---|---|
| Scope decided (smoothness by resultants + F2, complete); absolute irreducibility from smoothness | 2,000–5,000 |
| Integral bases: "smooth ⇒ normal" (DVR local rings; Mathlib support not checked) or the completeness of `checkMax` on these bases | 2,000–5,000 |
| Places: fibres via F2 with multiplicities, ramified witnesses by expansion in `y − β`, "every place found" | 2,500–6,000 |
| General Hermite (Trager pp. 43–48) with completeness; derivative matrix from `y′ = −F_x/F_y`. Residues read place by place (`readRes`), avoiding the factor-`e` trap | 4,000–10,000 |
| Residue-free path (GI-S4, reused) and an `L(D∞)` producer | 1,000–2,000 |
| The R-B chain off `superM1` | 3,000–8,000 |
| **Torsion: the plane K′.** `spike-g5general` §5 (numerical, 169 cases, unreviewed): sheets → Hensel branches; per-sheet degrees → per-closed-point norms; Lemma S′ → CRT and a degree count; the residue step → Euler's trace `Tr(b/F_y)`; check (i) with two norms; good reduction by a Nullstellensatz certificate. Plus Riemann's inequality and reduced representatives on these curves, T20′, route (a) at a root of `F(x₀, Y)`, and `ordRed` over `𝔽_p` | 12,000–30,000 |
| Run and checks | 1,500–3,000 |
| **Total** | **≈ 28,000–69,000** |

- **Reach:** 0 corpus entries.
- **Value:** P's general Hermite, place-by-place residues and plane K′ are prerequisites of the
  general class and of S6, so P is a stepping stone toward them.
- **Risks:**
  - the plane K′ (steps 1 and 3–5 are new mathematics in Lean; *our reading*, unreviewed);
  - "smooth ⇒ normal" in Mathlib;
  - Trager pp. 43–48's completeness proof in the general setting.

### Q: cyclic covers not in Kummer form over ℚ

- **Example:** `y³ − xy² − (x + 3)y − 1 = 0` (Shanks' cyclic cubic). It becomes Kummer over
  `ℚ(ζ₃)(x)` via a Lagrange resolvent.
- **Needs, on top of K1:**
  - recognizing cyclicity, a Galois group over ℚ(x);
  - inputs over `K = ℚ(ζₙ)` (M2 kept inputs over ℚ);
  - the resolvent transformation, and descent of the answers.
- **Size:** +10,000–25,000 raw.
- **Reach:** 0.
- **Recommendation:** record it; do not pick it first.

### C: general plane curves (with singularities)

- **Needs, beyond P:**
  - integral bases with completeness (W2);
  - Newton–Puiseux over number-field towers (W3; nothing in Mathlib);
  - curve irreducibility and the constant field (W4; Hilbert irreducibility missing);
  - singular good reduction: equisingular reduction, or another model (`spike-g5general` §6);
  - Riemann–Roch on general models (W6).
- **Size:** ≈ 60,000–150,000. This is ADR 0052's 65,000–160,000 less what M1/M2 built.
- **Recommendation:** not a first class.

**Order of magnitude:** K1 ~2·10⁴; K1 + K2 ~4·10⁴; P ~5·10⁴; C ~10⁵.

## 5. The mixed case's dependence (ADR 0034, ARCHITECTURE v2.2 §4.2, §3)

- **S3** (the algebraic step over constants; one dispatcher) consumes the per-class `CompleteOn` runs
  as O2, "integration in `k`" for curve levels. Each milestone class plugs in directly; there is no
  new mathematics.
- **S5** (radical curves over `eˣ`) is the first mixed target.
  - Its acceptance set C1 is `y² = P(θ)` with `deg P` 3 **or 4**.
  - Its GAP-2 (torsion over ℚ(x)) goes by specialization `x ↦ x₀` to GAP-3: torsion over a number
    field on the specialized curve, which has the same shape.
  - So the quartic half of S5 needs **K1's** torsion decision; the cubic half needs only M2's
    (`superM1`).
  - Neither P nor C is needed for S5.
- **S4** (monomials above a curve over constants) needs O3–O5 at the curve level.
  - *Our reading:*
    - **O3 (limited integration against log derivatives `uᵢ′/uᵢ`):** the unknown constants enter the
      residue divisors only through principal divisors, so the torsion question is the class's own,
      plus linear algebra.
    - **O4 (the Risch DE on the curve) is GAP-1:** B91 Thm 2 over constants, outside M1–M3.
  - So S4 runs on whichever class M3 delivers, and needs GAP-1 separately.
- **S6** (general algebraic steps over transcendental levels) needs the general stack over `K[t]`,
  with Puiseux witnesses (GAP-7) and GC reparametrized. That is class **C**'s machinery.
  - P supplies part of it: general Hermite and residues read at places.
  - K1 supplies little.
- **GAP-3** (torsion over number fields on general curves) is closed class by class by exactly these
  milestones.

## 6. Sources not yet read for these options

- **K1:** Trager's thesis pp. 56–58 (residues), for the ∞ component of `R(Z)`. G5's K′ proof at ∞
  will be re-read from ADR 0038 and `spike-tds`.
- **P:**
  - Trager pp. 43–48 (read for ADR 0052, but only as context), now for completeness.
  - The Mathlib status of "smooth ⇒ normal" and of resultants of bivariate homogeneous polynomials.
    Neither is `#check`ed yet (rule 1).
- **C:** Pohst–Zassenhaus (the Round-2 converse), Duval 1989, Walker ch. IV, and Hess 2002 for an
  in-Lean `L(D)`. All are local; none has been read for this purpose.

## 7. Decision for the lead

Which class is milestone 3:
- **K1** (recommended), optionally with (i) the `S·Qⁿ` normalization and (ii) genus 0;
- **P**, smooth plane curves, the first non-cyclic class;
- or another class.

If K1, the next step would be a 1–2 day numeric spike on the ∞ part of K′/Lemma S′ (`y² = quartic`,
`y⁴ = quadratic`), then the ADR.
