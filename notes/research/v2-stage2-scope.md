# v2 stage 2 scoping: Trager's algorithm on hyperelliptic curves (draft, for the lead's review)

Status: research and design note, 2026-11-09, branch `stage2-scope`. **No library change, nothing
proved, no definition proposed for sign-off.** Read-only research, per the lead's brief of
2026-11-09. Everything marked *our reading* is this session's interpretation, not a statement of a
source; *unverified* marks a citation not checked against a PDF; estimates are guesses (§5).

Builds on `v2-scope.md` (cited as **V2**; its §2.5 stage 2a/2b sketch, §5's certificate table and
the lead's decision 6), ADRs 0009 and 0010 (both built and merged: `Risch/G0/`, `Risch/G0/Sub/`),
`algebraic-case-bronstein-1990.md` (**B90-note**), and the sources in §0.

## Summary

1. **Stage 2a (residue-free integrands on `y² = P(x)`) is the smallest target that runs Trager's
   actual algorithm**: integral basis, Hermite reduction, and Trager's Theorem 1 (p.50) as the
   `notElementary` exit. Its mathematics is fully proved in Trager (Ch. 4) given local facts about
   places (Trager's Lemmas 3–4, p.49), which Stichtenoth §4.2 proves via Laurent expansions. It
   gives the project's first **proved** `notElementary` answers on curves, e.g. `∫ dx/√(x³+1)`.
   No torsion, no residues, no number fields.
2. **Stage 2b (genus 1, ℚ-rational residues)** adds the log part: divisors as ideals,
   principality, and the torsion decision. Over ℚ the torsion decision needs one theorem:
   Nagell–Lutz (Silverman VIII.7.2, p.240) **or** injectivity of reduction on prime-to-p torsion
   (Silverman VII.3.1, p.192). In Silverman both rest on the formal group (Ch. IV); Nagell–Lutz via
   Cassels' VII.3.4 and the formal logarithm (IV.6.4). An elementary route to Nagell–Lutz exists in
   the textbook literature (*unverified*: Silverman–Tate, *Rational Points on Elliptic Curves*,
   Ch. II), not in any local source.
3. **The good-reduction theorem (the lead's decision 6).** Serre–Tate's injectivity is their §1
   Lemma 2 (p.495), proved with **Néron minimal models**, henselian rings and étale
   multiplication-by-`m`: far beyond Mathlib, which has no abelian varieties or Néron models.
   **For elliptic curves a lighter route exists**: Silverman VII.3.1 (p.192) via the formal group
   (IV.2–3, VII.2.1–2.2), all power-series algebra; Mathlib has a 345-line start
   (`FormalGroup`, `RingTheory/FormalGroup/Basic.lean`). For genus ≥ 2 no lighter route appears
   in the sources read: it stays research-scale. Recommendation (§2): **not** stage 2's first
   item; take it inside 2b, in its elliptic form only, if Nagell–Lutz's elementary route is not
   preferred.
4. **Corpus reach of 2a and 2b in the current corpus: none.** The excluded entries (124) contain no
   genus ≥ 1 purely algebraic integrand (V2 §2.4; re-run today). The one "genus 3" entry,
   R-exp-1096, is genus 0 with `θ = e^{4x}` (§2.3; ADR 0010's front end refuses it by choosing
   `θ = eˣ`). Stage 2 needs a new corpus: Rubi's algebraic-function test files (§6).
5. **Certificates.** Positive answers need no theory (a checked identity in `ℚ(x)[y]/(y² − P)`), so
   untrusted producers (Rubi's own antiderivatives, Trager's algorithm in Python, Miller's Gröbner
   method) plus a verified checker work from day one. Negative answers need proved theorems: 2a
   Trager's Theorem 1; 2b principality (Trager's normal basis, or Hess's reduced basis, which
   needs **no Riemann–Roch**, correcting V2 §5) and Nagell–Lutz.
6. **Plan (§5).** Stage 2a in five sub-stages, 6,000–17,000 Lean lines (P10-calibrated, not
   G0-Q-calibrated), calendar guess 2–5 weeks; 2b a further 8,000–20,000. Stop triggers: general
   place theory beyond hyperelliptic curves, number-field constants, Jacobians.
7. **Corrections to V2** found while reading (§0.3): Davenport 1986 is the *transcendental* RDE,
   not the RDE on curves; Miller 2012's first algorithm is purely algebraic (stage 2), not mixed;
   Hess's `L(D)` method needs no Riemann–Roch; Mathlib has `FormalGroup` and
   `LaurentSeries.derivative`.

---

## 0. Sources

### 0.1 Read for this note (page numbers are printed pages; files in `sources/SOURCES.md`)

| Source | How read |
|---|---|
| Trager 1984 (`~/sources-local/trager1984-thesis.pdf`; the OCR text of V2's appendix) | re-read pp.13, 27–28 (normal at infinity), 48–51 (poles at infinity, Lemmas 3–4, Theorem 1), 65 (principality) |
| Silverman, *AEC*, 2nd ed. (2009) | **read** VII intro (p.185), VII.2.1–2.2 (pp.187–191), VII.3.1–3.4 (pp.192–193), VIII.7.1–7.2 (p.240), IV.1–3 (pp.115–124, the formal group and IV.3.2), statements of IV.6.4 (p.132) and III.3.4 (p.61) |
| Serre & Tate 1968 | **read** §1 (pp.492–495): Theorem 1, Lemmas 1–2, the Néron-model proof |
| Stichtenoth, 2nd ed. (2009) | **read** p.1 (standing assumptions), Cor 1.1.20 (p.8), §4.2 (pp.161–167: Thm 4.2.6, Prop 4.2.7, Def 4.2.8, Prop 4.2.9), Thm 4.3.2 and the Residue Theorem 4.3.3 (p.171), Prop 3.7.3 (Kummer, p.122); section list of Ch. 1–6 |
| Hess 2002 | **read** §§1–2 (pp.425–426), Thm 5.1 and Prop 5.3 (p.431); results list of §§4–9 |
| Miller 2012 | **read** abstract, Ch. I (pp.1–2); skimmed Ch. 4 (pp.18–22, torsion bound) |
| Bronstein 1991 (the RDE on a curve) | **read** abstract and §1 (p.241) |
| Davenport 1986 | **read** abstract and §1 (pp.903–904), the remarks on algebraic functions (pp.904, 907) |
| Masser & Zannier 2020 | grep-read §1 (pp.227–233) and the passages on Risch, Davenport and Serre–Tate |
| van Hoeij 1994 | **read** p.353 (abstract, setting) and p.363 (end of the paper), from the page images: no text layer |
| ADRs 0009, 0010 | stages, estimates and build logs; `Risch/G0/` and `Risch/G0/Sub/` line counts |
| V2, B90-note | as the basis |

### 0.2 Mathlib v4.35.0 (`#check`ed today; Appendix)

New against V2 §4: **`FormalGroup`** (structure, `IsComm`, `𝔾ₐ`, `𝔾ₘ`, `map`, `Point` as an
additive monoid; no inverse series, no elliptic-curve formal group, no torsion results) and
**`LaurentSeries.derivative`** (a linear map). Also present: `WeierstrassCurve.baseChange`,
`WeierstrassCurve.Affine.Point.map`, `.baseChange`, `WeierstrassCurve.Projective.Point`,
`WeierstrassCurve.Jacobian.Point`, `IsDedekindDomain.HeightOneSpectrum.adicCompletion`,
`PadicInt`, `Valued.v`. Absent (unknown identifier): `FormalGroupLaw`,
`WeierstrassCurve.formalGroup`, `WeierstrassCurve.Affine.Point.reduction`,
`WeierstrassCurve.nagellLutz`/`nagell_lutz`, `LaurentSeries.residue`, `HahnSeries.residue`,
`FunctionField.genus`, `FunctionField.Place`, `AlgebraicGeometry.NeronModel`, `AbelianVariety`,
`riemannRoch`, `PuiseuxSeries`.

### 0.3 Corrections to V2

- **Davenport 1986** (SIAM J. Comput. 15) solves the RDE over *transcendental* exp/log towers
  (p.904: "We note that the question of algebraic functions is treated … in Davenport [1984]").
  V2 §0.2 listed it for "the RDE on curves (mixed case)". It is a v1-side source (weakly
  normalised exponentials, natural degree bounds), not a stage 2 or 3 one. The curve RDE source it
  points to, Davenport 1984, is not local (§6).
- **Miller 2012**'s first algorithm (Ch. 3–4) computes the log part of **purely algebraic**
  integrands on curves whose minimal polynomial "has no singularities" (p.2), by Gröbner bases,
  after Kauers 2008; only the second (Ch. 6) is transcendental. V2 listed it as "an untrusted
  solver for mixed-case log parts (stage 3)". It is a candidate stage 2b producer. Its
  `not elementary` exit rests on a torsion bound (pp.21–22, Bronstein's and Davenport's), so only
  its `integral` answers are usable, through the checker.
- **Hess 2002**: V2 §5 said Coates/Hess-style principality "would need Riemann–Roch … to certify
  `dim L(D) = 0`". Hess's Theorem 5.1 (p.431) gives a `k`-basis of `L(D + r(x)∞)` for every `r`
  from a reduced basis of the pair of ideals (Prop 5.3: `L(D) = (D_S)⁻¹ ∩ (D_{S'})⁻¹`), and its
  constructive proof uses only ideals and lattice reduction (§4, Cor 4.3–4.4). Riemann–Roch is
  *derived* from it (§9, Thm 9.4), following Schmidt 1931 (p.426). It works over any computable
  constant field "and does not involve constant field extensions" (p.426). *Our reading*: a
  non-principality certificate "reduced basis with all `dᵢ < 0`" needs Thm 5.1, not Riemann–Roch;
  it is the same shape as Trager's normal-basis test (p.65).
- **Mathlib**: V2 §4 had no row for formal groups or Laurent-series derivatives; both exist
  (§0.2). Its chapter numbers for Silverman, marked *unverified*, are right: Nagell–Lutz is
  VIII.7.2 (p.240), reduction injective on torsion VII.3.1 (p.192), formal groups Ch. IV (p.115).

## 1. The mathematics of each sub-stage

Setting throughout: `F = C(x, y)`, `y² = P(x)`, `P ∈ ℚ[x]` squarefree of degree `d ≥ 3` (genus
`g = ⌈d/2⌉ − 1`; `d = 3, 4` is genus 1), `x′ = 1`, `C` the constants (statements over every
realization, as in ADRs 0009–0010). The integrand `f ∈ ℚ(x)[y]/(y² − P)`.

### 1.1 Stage 2a: residue-free integrands (Trager Ch. 4)

- **Integral basis.** For `y² = P`, `P` squarefree, `{1, y}` is an integral basis of the integral
  closure of `C[x]` (Trager p.30's radical formula; Stichtenoth Prop 3.7.3 gives the ramification:
  `e = 2` exactly over the roots of `P`, and over `∞` iff `d` is odd). It is **normal at infinity**
  (Trager p.27) after Trager's change of variable when needed (p.13).
- **Hermite reduction** (Trager Ch. 4 §2, pp.44–48): reduces `f dx` to `h′ + g` with `g`'s
  finite poles simple; linear algebra over `ℚ(x)` with the basis. Executable; the output is
  checkable by differentiation (`f = h′ + g`).
- **Theorem 1 (Trager p.50).** If `g dx` has zero residues and no poles at infinity, the
  algorithm computes `h` with `(g − h′) dx` free of finite poles, and **zero if `g dx` was
  integrable**. Its proof (pp.48–50) uses:
  - **Lemma 3** (p.49): `ν_p(u′) = ν_p(u) + r` at a place over `∞` with ramification `r`;
  - **Lemma 4**: `ν_p(du) = ν_p(u) − 1` (in a local parameter);
  - that exact differentials have zero residues everywhere;
  - normality at infinity of the basis;
  - Liouville's theorem on `F`, with the log terms excluded because all residues vanish:
    *our reading*: write the `cᵢ` ℚ-linearly independent; the residue of `Σ cᵢ dvᵢ/vᵢ` at `p` is
    `Σ cᵢ ν_p(vᵢ)`, so zero residues force `ν_p(vᵢ) = 0` everywhere, so each `vᵢ` has no zeros or
    poles and is constant. This needs "a function with no poles is constant" (Stichtenoth
    Cor 1.1.20, p.8: a transcendental element has a zero and a pole, so an element with no poles
    is algebraic over `C`, hence in `C` when `C` is the full constant field; for `y² = P` it is also
    a degree count in the basis `{1, y}`).
- **What the local facts need.** Stichtenoth §4.2 proves them at degree-one places (all places,
  over an algebraically closed `C`): the completion is `C((t))` (Thm 4.2.6, p.164), `d/dt` is
  termwise (Prop 4.2.7, p.166), the residue is the coefficient of `t⁻¹` (Def 4.2.8, p.167) and
  changes with the uniformizer by `ds/dt` (Prop 4.2.9, p.167). The **Residue Theorem**
  (Cor 4.3.3, p.171) is **not** needed for Theorem 1 (*our reading*; it uses adeles and Weil
  differentials, §1.5–1.7, "rather tedious", p.171).
- **Hyperelliptic shortcut** (*our reading*): for `y² = P` the places are explicit. Over
  `x = a` with `P(a) ≠ 0` there are two, with parameter `x − a` and `y = ±√P(a)·(1 + …)`. Over a
  root `a` of `P` there is one, with parameter `y` and `x − a = y²/P′(a) + …`. Over `∞` there are
  two (`d` even) or one (`d` odd). Each local expansion is a binomial series, so the local theory
  can be built for this family without general place theory, valuation rings, or Puiseux series.
  This is the main design choice of §5.
- **Status in the literature: proved** (Trager pp.48–50, given the local lemmas). The integrable
  case is constructive; the non-integrable case is a theorem with no deep inputs.
- **Examples.** `∫ dx/√(x³+1)`: `dx/y` is holomorphic everywhere (a first-kind differential), so
  `h = 0` and the remainder is nonzero: **not elementary** by Theorem 1. `∫ x/√(1−x³)` (Bronstein
  tutorial ex. 5, p.20, from V2) likewise.

### 1.2 Stage 2b: genus 1 with ℚ-rational residues (Trager Ch. 5–6; Silverman)

After 2a, the remainder `g dx` has only simple finite poles. Trager Ch. 5 (from V2 §1.1):
- the residues are the roots of the resultant `R(Z)`; 2b restricts to all roots in ℚ;
- for each residue, the divisor of places where `g dx` has that residue, built as an **ideal** of
  the integral closure (no splitting field needed when the residues are rational; *our reading*,
  following Hess p.426 and Trager's ideal method);
- `∫ g dx` is elementary iff each such divisor `D` is torsion in `Pic⁰`, and then
  `v = ` a generator of `kD`; the identity is checkable;
- **principality of `kD`**: Trager's normal-basis test (p.65), or Hess Thm 5.1 (§0.3). Both are
  linear algebra over `ℚ[x]` and `O_∞` with a determinant check: proved in their sources;
- **the torsion decision on an elliptic curve**: `D ~ (P) − (O)` for a unique point `P`
  (Silverman III.3.4, p.61; Mathlib has `WeierstrassCurve.Affine.Point.toClass`, injective, into
  the class group of the coordinate ring). `D` is torsion iff `P` is, in `E(ℚ)`. A Weierstrass
  model with `A, B ∈ ℤ` needs a ℚ-point (a ℚ-root of `P` for `d = 3`; for `d = 4` a ℚ-point
  found by search, as ADR 0009's conics).
  - **torsion → integral** (positive): `nP = O`, checked by the group law.
  - **non-torsion → `notElementary`**: either
    - Nagell–Lutz (Silverman VIII.7.2(a), p.240: torsion points of `y² = x³ + Ax + B`,
      `A, B ∈ ℤ`, have integer coordinates). Certificate: `k` with `kP` non-integral (Davenport
      1981 pp.97–99, LUTZ_NAGELL, from V2). In Silverman this rests on VIII.7.1, which rests on
      Cassels' VII.3.4 (p.193), whose prime-power case uses the formal logarithm (IV.6.4, p.132);
      or
    - VII.3.1 (p.192): reduction at a prime `p` of good reduction is injective on `E(ℚ)[m]`,
      `p ∤ m`. Certificate: two good primes and the orders of `P̃`. Its proof needs only VII.2.1
      (exact sequence), VII.2.2 (kernel of reduction ≅ formal group points) and IV.3.2(b) (torsion
      in `F(M)` has `p`-power order), not the formal logarithm.
- **Status: proved.** Silverman proves both (over a complete local field, VII intro p.185; a
  number field embeds in its completions, Application VII.3.2). The ideal-theoretic steps are
  proved in Trager and Hess.

### 1.3 The good-reduction theorem (decision 6), and a lighter route

- **Serre–Tate.** Theorem 1 (p.493, Néron–Ogg–Šafarevič): good reduction iff `T_ℓ(A)` is
  unramified. The injectivity used by Trager/Bronstein is **Lemma 2** (p.495): reduction is an
  isomorphism from the inertia invariants of `A_m` onto `Ã_m`, `m` prime to `char k`. Its proof
  uses the Néron minimal model (a smooth group scheme over `O_v`), henselian `O_L`, and the
  étaleness of `[m]`. Footnote (p.493): residue field perfect, as Néron assumes.
- **For elliptic curves (genus 1), a lighter route: yes.** Silverman VII.3.1 (above), all
  power-series algebra plus the Weierstrass group law. Mathlib supplies: Weierstrass curves and
  the group law, `HasGoodReduction`, `reduction` of the curve, `baseChange`/`Point.map`, ℚ_p, and
  a basic `FormalGroup`. Missing: reduction of points, the formal group of `E`, the
  `E₁(K) ≅ Ê(M)` isomorphism, IV.3.2. *Our reading*: it does not need completeness for
  injectivity if one works with the truncated filtration mod `pⁿ` (as the elementary Nagell–Lutz
  proofs do, *unverified*), but Silverman's own proof does.
- **For genus ≥ 2: no lighter route in the sources read.** What Trager needs is injectivity of
  `Pic⁰(C)[m] → Pic⁰(C̃)[m]` for a curve with good reduction. Trager cites it (p.67), and says his
  test detects good reduction of the Jacobian (p.68, asserted). Davenport 1981 calls it
  "essentially well-known" (p.108); Bronstein 1990 Props 1.16–1.17 cite Serre–Tate (V2). A proof
  needs the Jacobian (or Picard scheme) as an abelian scheme: **research-scale formalization**
  with no Mathlib base.
- **Masser–Zannier 2020** concerns families with a transcendental parameter; they use Serre–Tate's
  criterion for good reduction of a generic Jacobian (p.253) and leave single-curve decision over
  number fields as known (p.232: Risch's method "should decide if a given algebraic `f(x)` is
  elementary integrable"). Not needed for stage 2.

## 2. The smallest first target, and its corpus reach

### 2.1 Recommendation

**Stage 2a, restricted to `y² = P(x)`, `P ∈ ℚ[x]` squarefree, `deg P ≥ 3`, residue-free integrands
(after Hermite reduction, the residue resultant is `c·Zᵐ`).** Outputs:
- `integral` with a checked antiderivative (the Hermite part `h`; remainder zero);
- `notElementary` by Theorem 1 (remainder nonzero);
- a refusal (`unsupportedAlgebraic`, ADR 0009's pattern) when residues are nonzero: the log part
  is 2b.

It exercises Trager's real algorithm (integral basis, normality at infinity, Hermite reduction,
the residue test, Theorem 1) and none of the deep parts. It does **not** start with the
good-reduction theorem: that theorem is needed only once residues are nonzero (2b), and over ℚ in
genus 1 Nagell–Lutz is an alternative. Asking for the lead's decision (§7, Q1).

### 2.2 Why not start with good reduction

- In genus ≥ 2 it is research-scale (§1.3).
- In genus 1 it is formalizable (Silverman VII.3.1), 3,000–8,000 lines on our estimate, but it
  produces no integration answer on its own: it needs 2b's divisors and the `D ~ (P) − (O)` step
  to be used. As a stand-alone Mathlib-style project it is attractive (formal group of a
  Weierstrass curve, reduction of points), but it is library work, not v2 progress.

### 2.3 Corpus reach

- **Current corpus: no 2a or 2b entry.** `notes/research/v2-scope-triage.py` on
  `corpus/explog_excluded.json` (re-run today, same counts as V2 §2.4): of 79 radical entries, all
  bottom-level ones are genus 0 or composita; above exp/log, 18 are mixed and 28 genus 0.
- **R-exp-1096**, `exp(4x)/√(exp(8x)+16)`, triaged "genus 3, n = 2" with `θ = eˣ`, is genus 0
  with `θ = e^{4x}` (`∫ dθ/(4√(θ²+16))`). ADR 0010's front end refuses it ("squarefree part of
  degree 8 (genus > 0)", run today): `choose_theta0` takes `θ = eˣ` when `θ = e^{4x}` would do. A
  possible ADR 0010 follow-up (the gcd of the exponents), recorded here, not changed.
- **A stage 2 corpus is needed.** Rubi's test suite has algebraic-function chapters
  (binomial and trinomial products; *unverified* file names) where `∫ dx/√(x³+1)`-type entries
  get elliptic-integral answers (`EllipticF`, `EllipticE`, `EllipticPi`). By `make_expcorpus.py`'s
  convention these are **presumed** `notElementary`; 2a would turn the residue-free ones into
  proved answers. Rubi's elementary antiderivatives on curves become `integral` entries checked by
  2a/2b's checker. Only the two exp/log files are local (`~/scratch/exit/rubi/`), so no count is
  possible yet (§6).

## 3. Dependencies

- **Number-field constants.** Not needed for 2a (no residues) or for 2b restricted to ℚ-rational
  residues, *provided divisors are built as ideals over `ℚ[x]`* (Trager/Hess) rather than as sums
  of places (places over ℚ can have degree > 1 even when the residues are rational). Needed for
  irrational residues (Trager pp.58–59, V2 §3) and for torsion over the residue field: out of
  stage 2.
- **Mathlib gaps.**

  | gap | needed by | plan |
  |---|---|---|
  | places, valuations at places | 2a (Lemmas 3–4), 2b | hyperelliptic only: explicit places and binomial-series expansions into `LaurentSeries C` (has `derivative`) |
  | residues of differentials | 2a | coefficient of `t⁻¹`; the change-of-parameter rule (Stichtenoth 4.2.9) |
  | the Residue Theorem, Riemann–Roch, genus | — | **not needed** (§1.1; Hess §0.3). The genus is read off `deg P` |
  | integral closure, divisors | 2b (and 2a's "no poles ⇒ constant") | `{1, y}` explicitly; ideals as `ℚ[x]`-modules with bases (Mathlib's `FractionalIdeal` as the specification) |
  | Jacobians | genus ≥ 2 torsion | out of stage 2 |
  | formal groups | 2b's VII.3.1 route only | Mathlib's `FormalGroup` lacks inverse, `E`'s formal group, IV.3.2 |
  | Nagell–Lutz | 2b's other route | absent; elementary route (§6) or via VII.3.4 |
  | reduction of points | VII.3.1 route | absent (`WeierstrassCurve.reduction` is of the curve) |

- **Reused from ADRs 0009/0010** (*our reading*):
  - `Scaled` and G2 (`hasElementaryIntegral_scale_iff`, `hasElementaryIntegral_transport`): the
    change of variable that makes the basis normal at infinity (Trager p.13) is the same
    transport, with a Möbius substitution as the checked certificate (as ADR 0009's
    parametrization);
  - the pattern of a checked, stored problem with a source-fidelity check (`checkSrc`,
    `checkSrcS`), a front end in Python with the rule-3 numerical cross-check, refusals distinct
    from `unknown`, and a corpus runner;
  - `RatFunc.finrank_eq_max_natDegree` and the irreducibility argument (G1) for `y² − P`;
  - from v1: `FastResultant` (the residue resultant), rational Hermite reduction as the model,
    `Risch.liouville` (already allows algebraic steps), ConstantSystem.
  - **Not reused**: G0-Q's transport to v1. Stage 2 is the first stage that integrates *on* the
    curve; v1's `risch` does not run on `F`.

## 4. Certificates

| answer | certificate (witnesses only, rule 9c) | checker | theorem behind it |
|---|---|---|---|
| `integral` (2a, 2b) | `v₀ ∈ ℚ(x)[y]/(y²−P)`, `cᵢ ∈ ℚ`, `vᵢ` with invertibility witnesses | `f = v₀′ + Σ cᵢ vᵢ′/vᵢ` modulo `y² − P` | none (differentiation) |
| `notElementary` (2a) | the Hermite data `(h, g)` with `f = h′ + g`; `R(Z) = c·Zᵐ` (or the residue witnesses); `g ≠ 0` | identities, a resultant, a nonzero test | Trager Thm 1 (p.50), on the hyperelliptic local theory |
| refusal (2a) | — | — | none: no claim |
| `notElementary`, non-principal (2b) | a reduced (Hess) or normal (Trager) basis of the ideal of `kD` with every `dᵢ < 0` | matrices over `ℚ[x]`, a determinant at `∞` | Hess Thm 5.1 / Trager p.65 |
| `notElementary`, non-torsion (2b, genus 1) | the Weierstrass model and its map; `P`; `k` with `kP` non-integral | group law and integrality | Nagell–Lutz (VIII.7.2a) |
| … or | two primes of good reduction; the orders of `P̃` | arithmetic over `𝔽_p` | VII.3.1(b) |

- **Untrusted solver plus verified checker** works for every `integral` answer from the start:
  Rubi's own antiderivatives (translated, as ADR 0009's front end does), a Python Trager, Miller's
  Gröbner log parts, or a search for principal generators. This is the cheapest first increment
  (§5, 2a-S1).
- **Must be a proved theorem**: every `notElementary` exit. The certificate makes the instance
  check cheap; the theorem is what the formalization costs.

## 5. Staged plan

Calibration (this project's history):
- **Foundational work overran**: P10 was estimated at about 1,200 lines and grew to 7,200–12,250
  (ADR 0006).
- **Reuse-heavy work underran**: ADR 0009 estimated 1,800–5,500 Lean lines and took 1,495
  (`Risch/G0/`, excluding `Sub/`) in about two days; ADR 0010's Lean is 869 lines in about a day.
  `Risch/` is 65,401 lines after twelve calendar days (2026-10-29 to 2026-11-09).
- Stage 2 is foundational (local theory on a curve, Liouville on `F`), so the ranges below are
  widened as for P10, not as for G0-Q.

| stage | content | Lean lines | timebox (calendar) | uncertainty |
|---|---|---|---|---|
| **2a-S0** | ADR: the curve type (`y² = P`, `P` squarefree, `deg ≥ 3`), realizations, the answer type with the refusal, statements (checker soundness, Theorem 1's exit, totality); checklist; independent review; **sign-off** | 500–1,000 | 3 days | low |
| **2a-S1** | the `integral` checker on the curve (arithmetic in `ℚ(x)[y]/(y²−P)`, invertibility witnesses) and its soundness; Rubi/Python producer; first `integral` answers on curves | 800–2,000 | 4 days | low–medium |
| **2a-S2** | hyperelliptic local theory: the places, local parameters, binomial expansions into `LaurentSeries`, `ν_p`, Lemmas 3–4, residues and their change of parameter, "no poles ⇒ constant" | 2,500–7,000 | **6 days**; T2 at 3,500 lines | **high** |
| **2a-S3** | Trager's Theorem 1 for `y² = P` (normal at infinity via the G2 transport; Liouville on `F` with zero residues), and the `notElementary` exit | 1,500–5,000 | 5 days | medium–high |
| **2a-S4** | executable Hermite reduction and residue test in Lean, totality, examples (`∫ dx/√(x³+1)` not elementary through every stage); corpus from Rubi's algebraic files | 700–2,000 (+ Python 500–1,000) | 4 days | medium |
| **2a total** | | **6,000–17,000** | caps sum to 22 working days; calendar guess **2–5 weeks** | |
| 2b (sketch) | divisors as ideals, Hess/Trager principality (S5); Weierstrass model and `D ~ (P) − (O)` via `toClass` (S6); Nagell–Lutz by the elementary route, or VII.3.1 via formal groups (S7); log part producer, corpus (S8) | **8,000–20,000** | scoped at its own ADR | high |

**Stop triggers.**
- **T0.** No library code before 2a-S0's sign-off.
- **T1 (definitions).** Anything in `Risch/DifferentialAlgebra/` or a new `Differential` instance:
  stop and report (CLAUDE.md sign-off list).
- **T2 (2a-S2).** If the explicit hyperelliptic local theory passes 3,500 lines, or needs general
  place theory (valuation subrings, completions of `F`), stop and report options (general places
  via `ValuationSubring` vs. a narrower curve family).
- **T3 (scope).** Number-field constants, irrational residues, Jacobians or genus ≥ 2 torsion:
  stop; they are outside stage 2.
- **T4 (rule 14).** Corpus entries move from "presumed `notElementary`" (Rubi's elliptic answers)
  to proved; record each. Stop on any `integral` ↔ `notElementary` difference against an expected
  answer.
- **T5 (memory, time).** Kernel-side checks of curve arithmetic are heavier than v1's: measure each
  new test's time and peak memory (`/usr/bin/time -v`) before gating, against the 6,144 MB
  per-job cap; anything run under the gate lock gets `timeout 900` (CLAUDE.md rule 12).

## 6. Further sources actually needed

| work | needed for | when |
|---|---|---|
| **Rubi test suite, algebraic-function files** (MIT, same licence as the two files already used; *unverified* names: chapters "1.1 Binomial products", "1.2 Trinomial products") | the stage 2 corpus (§2.3): the only way to measure reach | **before 2a-S0** |
| Silverman & Tate, *Rational Points on Elliptic Curves* (elementary Nagell–Lutz, Ch. II; *unverified*) | 2b's lighter torsion route | before 2b's ADR |
| Chen, Kauers & Koutschan, ISSAC 2016 (Hermite reduction for algebraic functions, with proofs; from V2) | a second proof source for Theorem 1's setting | nice to have, 2a-S3 |
| Davenport 1984 (the RDE on curves, cited by Davenport 1986 p.904; *unverified* details) | the mixed case | stage 3 only |

Not needed for stage 2: Serre–Tate beyond §1 (genus ≥ 2 torsion is out), Masser–Zannier,
Bronstein 1991 (the RDE on a curve: stage 3), van Hoeij (integral bases for non-radical curves:
`{1, y}` suffices for `y² = P`).

## 7. Questions for the lead

1. **First target.** Stage 2a (residue-free on `y² = P`) first, with the good-reduction theorem
   deferred to 2b in its elliptic form? Or the good-reduction theorem first (decision 6), as
   library work, accepting that it yields no integration answer until 2b?
2. **Local theory.** Explicit hyperelliptic places (cheaper, narrower), or general places via
   `ValuationSubring` from the start (reusable for stage 3)?
3. **2b's torsion route.** Elementary Nagell–Lutz (needs Silverman–Tate) or VII.3.1 via formal
   groups (builds on Mathlib's `FormalGroup`)?
4. **Sources.** May the session fetch Rubi's algebraic test files (MIT) into `~/scratch` for the
   corpus count, as was done for the exp/log files?
5. **R-exp-1096.** Record the ADR 0010 front-end gap (`θ = e^{4x}` not tried) as a follow-up?

## Appendix: commands run (2026-11-09)

- `pdftotext -layout` (and `-raw` for Bronstein 1991) on the new local sources into
  `~/scratch/stage2/txt/`; `pdftoppm -r 80` for van Hoeij's image-only pages; page lookups with a
  small script mapping PDF pages to printed pages (offsets as in `sources/SOURCES.md`).
- `lake env lean ~/scratch/stage2/lean/Probe.lean` (in `~/scratch/wt-g0sub`, at `29e8978`, the
  Mathlib pin): **0 errors**; 3.5 s, 6.7 GB peak.
- `lake env lean ~/scratch/stage2/lean/Absent.lean`: unknown identifier for every name in §0.2's
  absent list; `FormalGroup` and `LaurentSeries.derivative` resolved (§0.2).
- `grep` in `Mathlib/RingTheory/FormalGroup/Basic.lean` (345 lines) for its declarations.
- `~/venvs/risch/bin/python -I notes/research/v2-scope-triage.py corpus/explog_excluded.json`
  (counts as V2 §2.4).
- ADR 0010's front end on R-exp-1096: `S.translate_sub('exp(4*x)/sqrt(exp(8*x) + 16)')` →
  refused, "squarefree part of degree 8 (genus > 0)".
- `find Risch -name '*.lean' | xargs wc -l` (65,401) and `Risch/G0/` per-file counts.

### Decisions (lead, 2026-11-09)

1. **Stage 2a first.**
2. **Explicit hyperelliptic places**, designed so that general places can come later.
3. **Nagell–Lutz vs formal groups** is decided at stage 2b.
4. **Rubi's algebraic test files** are fetched and committed under `sources/` with their licence
   and a SOURCES.md row (`sources/rubi-algebraic/`, commit `32b79ce`). §2.3's count is now in
   ADR 0011, "Corpus impact": 685 entries in the class, 483 residue-free (answered), 202 refused.
5. **R-exp-1096** is recorded as ADR 0010's follow-up F1.

The four corrections of §0.3 are applied to `v2-scope.md`. ADR 0011 (stage 2a) is drafted:
`notes/decisions/0011-stage2a-hyperelliptic.md`.
