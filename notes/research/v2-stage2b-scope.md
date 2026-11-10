# v2 stage 2b scoping: integrands with residues on `y² = P` (draft, for the lead's review)

Status: **reviewed; the lead's decisions are at the end (2026-11-10).** Branch `stage2b-scope`.
Follows `notes/research/v2-stage2-scope.md` (cited **S2-note**), ADR 0011 (stage 2a, built) and
ADR 0010's F2 (genus 0, done). Everything marked *our reading* is this session's interpretation,
not a statement of a source.

## Summary

- **The target.** Stage 2a refuses 202 of Rubi's 685 entries on `y² = P` (genus `≥ 1`), because
  their odd part has residues: 148 at finite places and 54 at infinity. Rubi integrates 134 of
  them elementarily, with log, atanh or atan terms. For the other 68 its answer uses a special
  function, so it presumes them non-elementary. All 68 are genus 1.
- **The mathematics** (Trager Ch. 5–6, pp.51–70):
  1. take a ℚ-basis of the residues;
  2. build one divisor `D` per basis element;
  3. `∫` is elementary iff each `D` has finite order in `Pic⁰`;
  4. then the log part is `Σ (cⱼ/m) log uⱼ`, where `div(uⱼ) = m·Dⱼ`.

  The hard step is the **torsion decision**: proving that some `D` has infinite order.
- **The two directions cost very different amounts.**
  - **`integral` needs no new theorem.** The answer carries the log part, `v` and the `uⱼ`, and
    Lean checks `f = v′ + Σ cⱼ uⱼ′/uⱼ` by differentiation, together with ADR 0011's H4.
    Positive answers cost a checker and an untrusted producer.
  - **`notElementary` needs the torsion theorem only for divisors of infinite order** (corrected
    by the ADR 0013 review, R1; see "Corrections" at the end). When the residue divisor is torsion,
    a log part plus stage 2a's inconsistency vector on the remainder decides it. For infinite
    order it means injectivity of torsion under good
    reduction (Silverman VII.3.1) or Nagell–Lutz (Silverman VIII.7.2), for genus 1. For genus 2
    and up it means the Jacobian (Serre–Tate Lemma 2), which is research-scale.
- **The constants decide the reach** (untrusted triage, §1; residue fields computed exactly):

  | residues in | Rubi elementary | Rubi special (presumed not) |
  |---|---|---|
  | **ℚ** | **72** | **2** |
  | a quadratic field `ℚ(√d)` | 50 | 8 |
  | a larger field `ℚ(α, √P(α))`, `deg α ≥ 2` | 6 | 53 |
  | not classified (the exact triage's series failed) | 6 | 5 |

  **Over ℚ, stage 2b reaches 72 `integral` answers but only 2 `notElementary` ones** (corrected:
  74 and 2, and the 2 need no torsion theorem; "Corrections"). 61 of the
  68 presumed-non-elementary entries need number-field constants, at least `ℚ(√d)`, and 53 need
  more than that. **So do the 152 conics F2 refused:** genus 0 with no rational point (27 with
  no real point), parametrizable only over a quadratic extension. The project's base field is
  `ℚ`: level 0 is `Frac ℚ` (`Risch/Tower/Level.lean`). Number-field constants mean a new base,
  shared by stage 2b, F2's conics and later work.
- **Genus 1 torsion: Nagell–Lutz versus formal groups.**
  - **Mathlib's `FormalGroup`** is only the formal group *law*: points, 𝔾ₐ, 𝔾ₘ, base change, and
    `F(X, 0) = X` (`RingTheory/FormalGroup/Basic.lean`, 345 lines). It has no formal group of an
    elliptic curve and no torsion results.
  - **Mathlib's elliptic curves** give the group law (`WeierstrassCurve.Affine.Point`, an
    `AddCommGroup`), minimal models and `IsGoodReduction` (`EllipticCurve/Reduction.lean`),
    division polynomials, and the naive height with the approximate parallelogram law. Its
    constant is existential, so it gives no computable certificate.
  - **Recommendation for genus 1 over ℚ: Nagell–Lutz by the elementary route** (Silverman–Tate
    Ch. II, *unverified*: a source to obtain). Its certificate is cheap: `k` with `kP`
    non-integral.
  - **For number fields** VII.3.1 (reduction at two good primes) is uniform. It is also the
    route for the 61 entries above. It needs the formal group of `E`, built on Mathlib's law
    (IV.1–3, VII.2).
- **Recommended order** (§6):
  1. **2b-1,** the log-part `integral` checker over ℚ: no new theorem, 72 entries.
  2. **2b-2,** number-field constants: `ℚ(√d)` first. It unlocks F2's 152 conics through
     ADR 0009's G0-Q, and 50 more `integral` answers.
  3. **2b-3,** the genus-1 torsion theorem by VII.3.1 over number fields: 2 + 8 + 53 entries
     (corrected: at most 8 + 53, those whose residue divisor has infinite order; "Corrections").
  4. **Genus `≥ 2` non-torsion stays research.**

  A ℚ-only Nagell–Lutz stage would buy 2 entries. I'd fold it into 2b-3 or skip it.

## 0. Sources

### 0.1 Read for this note

| Source | How read |
|---|---|
| Trager 1984 | **contents (p.4)**; **Ch. 6 pp.64–67** from the page images (no text layer): §1 principal divisors (pp.64–65: a degree-0 divisor with no places at infinity is principal iff a normal basis of its ideal has an element regular at infinity); §2 good reduction (pp.66–67: under good reduction the map of divisor class groups is an isomorphism on classes of order prime to `p`, "Risch [40] and Dwork and Baldassarri [4]"; two reductions of different characteristic give the order, and mismatching orders prove infinite order). Ch. 5 pp.51–55 were read for ADR 0011 (R4) |
| S2-note §§0–1 | its readings of Silverman (VII.2–3 pp.187–193, VIII.7.1–7.2 p.240, IV.1–3 pp.115–124), Serre–Tate §1 (pp.492–495), Hess (§§1–2, Thm 5.1), Davenport 1981 (pp.97–99, 108, via V2) are reused here, not repeated |
| Mathlib v4.35.0 | `RingTheory/FormalGroup/Basic.lean` (definitions and lemmas listed); `AlgebraicGeometry/EllipticCurve/` (file list; `Reduction.lean` header; `Affine/Point.lean`: the `AddCommGroup` instance at line 805, 2-torsion lemmas); `NumberTheory/Height/EllipticCurve.lean` (header) |
| ADR 0011 build | `rischHyp`, the explicit places and residues (`Risch/Hyp/`), the front end and producer |

### 0.2 The 202 entries: how they were classified (untrusted)

- `notes/research/v2-stage2b/res2b.py`: numerical residues (contour integrals, 60 digits) at
  every place where the odd part can have one, from ADR 0011's triage JSON. It gives where the
  residues are: finite only, infinity only, or both.
- `notes/research/v2-stage2b/res2b_exact.py`: the residue fields, exactly.
  - **At a place over a root `α` of an irreducible factor `q` of the denominator:** `res = s(α)/√P(α)` with
    `s(α) ∈ ℚ(α)`. `s` comes from a symbolic Laurent expansion in `t = x − α`, reduced modulo
    `q`. A linear `q` gives ℚ if `P(α)` is a rational square and `ℚ(√P(α))` otherwise; a `q` of
    degree `≥ 2` gives a field in `ℚ(α, √P(α))`.
  - **At infinity** (`deg P` even): `res = ±resInfQ/√lc`, which is rational iff `lc` is a square.
  - 11 entries could not be classified (SymPy's series failed).
- The field labels are upper bounds: a residue field may be smaller, for instance when conjugate
  places carry equal residues. Neither script is part of the build.

## 1. The 202 entries

| where the residues are | field | Rubi elementary | Rubi special | genus |
|---|---|---|---|---|
| finite places only | ℚ | 26 (20 genus 1, 6 genus ≥ 2) | 2 | |
| | quadratic | 26 (20, 6) | 8 | 1 |
| | larger | 6 (5, 1) | 53 | 1 |
| | not classified | 6 | 5 | 1 |
| infinity only | ℚ | 46 (32, 14) | 0 | |
| | quadratic | 8 (7, 1) | 0 | |
| both | quadratic | 16 | 0 | 1 |
| **total** | | **134** | **68** | |

- **Examples.**
  - ℚ, finite, elementary: `1/(x√(x³+1))`, with the log part `(1/3)·log((y−1)/(y+1))`.
  - ℚ, infinity: `x√(x⁴ − 2)`, a Pell unit.
  - Quadratic: `1/(x√(x³ − 1))`, with residues `±i`, hence Rubi's `atan`.
  - Larger field, special: `√(x⁴ + x² + 1)/(x² + 1)`, poles at `±i`.
  - ℚ, special: `x/((2 − x)√(x³ + 1))`.
- **Every entry with residues only at infinity is Rubi-elementary** (54). These are the Pell
  cases. The divisor is `∞₊ − ∞₋`, and it is torsion iff a polynomial Pell equation
  `a² − b²P = c` is solvable, which gives `log(a + b·y)`. Abel 1826 (*unverified, not read*) and Masser–Zannier 2020
  §1 treat these (*the latter grep-read for S2-note*). For these 54, an `integral` certificate
  is the Pell solution, checked by multiplication.
- **All 68 special entries have finite residues and genus 1.** No genus-2 entry needs a
  non-elementarity proof in this corpus.

## 2. The mathematics (Trager Ch. 5–6)

1. **Residues.** After Hermite reduction (stage 2a's producer, extended to leave simple poles),
   the remainder `g dx/y` has simple finite poles. Its residues are the roots of a resultant
   (Trager Ch. 5 §2, p.55), plus those at infinity. Take a ℚ-basis `β₁…β_r` of their span
   (Trager p.54, as in H5's proof).
2. **Divisors.** For each `βⱼ`, `Dⱼ = Σ_p cⱼ(p)·p`, where `res_p = Σⱼ cⱼ(p) βⱼ`. With integer
   coordinates, `Dⱼ` has degree 0 (Trager Ch. 5 §3, p.59).
   - **Over ℚ**, when every residue is rational, `Dⱼ` is defined over ℚ as a whole (Galois-stable),
     even when its places are not.
   - **For `y² = P`** a ℚ-rational degree-0 divisor class has a Mumford representation
     `(u, v)`, `u, v ∈ ℚ[x]`, with Cantor's reduction (Cantor 1987, *not local*). For even
     degree it needs the "balanced" variant at infinity (Galbraith et al., *not local*). This is
     all arithmetic over ℚ, which fits the certificate style.
3. **Principality** (Trager §6.1, pp.64–65; or Hess Thm 5.1): `m·Dⱼ` is principal iff its ideal
   has an element with no poles at infinity. The certificate is `uⱼ` itself:
   - `div(uⱼ) = m·Dⱼ`, checked at the explicit places with ADR 0011's S2 machinery
     (`Place.phi`, orders);
   - `uⱼ` has no other zeros or poles: its norm `a² − b²P` has the right factorization
     (polynomial identities).
4. **Torsion** (Trager §6.2, pp.66–67): `∫` is elementary iff every `Dⱼ` has finite order.
   - **Finite order:** the certificate is `m` and `uⱼ`. Positive.
   - **Infinite order:** this needs a theorem (§4).

## 3. `integral` answers: no new theorem

- **The certificate:** `v` and pairs `(cⱼ, uⱼ)`, with `uⱼ` and its invertibility witness.
- **The check:** `B·y = v′ + Σ cⱼ uⱼ′/uⱼ` in `ℚ(x)[y]/(y² − P)`, by arithmetic and H3's
  derivation. H4 handles the even part. Soundness is `hasElementaryIntegral_of_liouville` with
  constants `cⱼ ∈ ℚ`.
- **Reach: the 72 rational-residue entries Rubi integrates.**
  - 46 at infinity: Pell solutions, found by the continued fraction of `√P` over `ℚ((1/x))`.
  - 26 at finite places: Trager's construction, or Rubi's own antiderivative rewritten as logs.
- **Producer cost:** about 800–1,500 lines of Python (Cantor's algorithm or the continued
  fraction, plus a principal-generator search). The Lean side is 500–1,500 lines: a new answer
  kind and its check. This changes signed-off definitions (`HypResult`, `HypCert`), so it needs
  an ADR.
- **With quadratic constants** (§5), 50 more Rubi-elementary entries come within reach the same
  way, with `cⱼ ∈ ℚ(√d)`.

## 4. `notElementary` answers: the torsion theorem

### 4.1 Genus 1

`D ~ (P) − (O)` for a unique `P` on the Jacobian `E`, which is the curve itself when it has a
rational point (Silverman III.3.4, p.61, per S2-note; Mathlib's `Point.toClass`). Then `D` has
infinite order iff `P` does. Two certificates:

| route | certificate | theorem | Lean cost (*our estimate*) |
|---|---|---|---|
| **Nagell–Lutz** (Silverman VIII.7.2(a), p.240; ℚ, integral Weierstrass `y² = x³ + Ax + B`) | `k` and `kP` with a non-integral coordinate | torsion points have integer coordinates. Silverman: VIII.7.1 ← VII.3.4 (Cassels) ← the formal logarithm IV.6.4. **Silverman–Tate Ch. II**: an elementary proof by the `p`-adic denominator filtration (*unverified*: book to obtain) | elementary route: 1,500–4,000 lines over Mathlib's group law. **ℚ only** in its simple form |
| **Reduction at good primes** (Silverman VII.3.1(b), p.192; any number field) | two primes `p ≠ q` of good reduction; the orders of `P̃` in `Ẽ(𝔽_p)`, `Ẽ(𝔽_q)` (Trager p.67's test) | `E(K)[m] ↪ Ẽ(k)` for `p ∤ m`: VII.2.1 (exact sequence) and VII.2.2 (kernel ≅ formal-group points), plus IV.3.2(b) (torsion in `F(M)` is `p`-power) | 4,000–10,000 lines: the formal group of `E` on Mathlib's `FormalGroup` law (IV.1–3, the Laurent expansions of `w(z)`), reduction of points, VII.2 |

- **Recommendation.** For the corpus, the reduction route. It works over number fields (61 of
  the 63 classified special entries need them) and certifies with small finite-field
  computations.
- **Nagell–Lutz over ℚ alone reaches 2 entries.** It is worth doing only if it is much cheaper.
  It is, if Silverman–Tate's elementary proof holds up; but a ℚ-only result does not compose
  with the number-field work.
- **Mathlib's `FormalGroup`:** usable as the algebraic base for the reduction route. Everything
  specific to elliptic curves is missing:
  - the formal group of `E` and its power series `w(z)`;
  - the filtration `E₁ ⊃ E₂ ⊃ …`;
  - the reduction map on points;
  - IV.3.2's torsion lemma.
- **Mathlib's heights** (`NumberTheory/Height/EllipticCurve.lean`) suggest a third route:
  canonical height `> 0` implies infinite order. It would need an explicit parallelogram
  constant and the canonical height, neither of which is there. Not recommended.

### 4.2 Genus `≥ 2`

The Jacobian is needed (Serre–Tate Lemma 2, p.495, Néron models; S2-note §1.3). It is
research-scale, and **no corpus entry needs it**: all 68 special entries are genus 1. The
genus-`≥ 2` entries with residues (6 + 6 + 14 + 1 + 1, all Rubi-elementary) need only §3's
`integral` checker.

**Reference for any future genus-2 torsion work** (added 2026-11-10, the lead): Cassels & Flynn,
*Prolegomena to a Middlebrow Arithmetic of Curves of Genus 2* (LMS Lecture Note Series 230, CUP,
1996; local, `sources/SOURCES.md`): the jacobian and its formal group (Ch. 2 §4, Ch. 7), torsion in
the kernel of reduction (Ch. 7 §4, p. 70) and computing the torsion of a given jacobian (Ch. 8,
pp. 75–87). *Not read yet*; page references are from its contents (pp. v–viii).

### 4.3 The Weierstrass model

- **Genus 1 with `deg P = 3`:** after a translation and scaling, the curve is the Weierstrass
  model.
- **`deg P = 4`:** a ℚ-point gives the model; without one, the Jacobian is a different curve,
  given by the classical invariants of the quartic (*unverified*).
- **The check:** an explicit birational map, checked by substitution (as ADR 0009's
  parametrization), and the divisor's image `P`.

## 5. Which parts proceed over ℚ, which need number-field constants

| part | over ℚ | needs a number field |
|---|---|---|
| Hermite reduction, residues, the ℚ-basis | yes (resultants over ℚ) | — |
| the divisors and their principality (Mumford/Cantor) | when the residues are rational, even if the places are not | the residue field, when residues are irrational |
| `integral` with a log part | **72 entries** | 50 (quadratic) + 6 (larger) |
| `notElementary`, genus 1 | **2 entries** (torsion divisors: no torsion theorem; "Corrections") | 8 (quadratic) + 53 (larger), the torsion theorem only for divisors of infinite order |
| F2's genus-0 conics without a rational point | — | **152** (a quadratic extension where the conic has a point) |

**Infrastructure for number-field constants** (*our reading* of the code). `Lvl 0` is `Frac ℚ`
(`Risch/Tower/Level.lean`). ADR 0011's `HypInput` uses `Lvl 0` throughout, and ADR 0009's G0-Q
parametrizes over ℚ. A base field `K = ℚ(α)` with decidable equality and a computable field
structure (`ℚ[x]/(m)` with Bézout inverses, `CompPoly` coefficients) would need:
- `Frac K` (already generic over `K`);
- a level 0 over `K`, which reopens the tower definitions, a sign-off area; or a separate
  `Lvl0K` for the curve stages only;
- transport of the residue and place machinery (generic over `C` already; the producer's data
  would be in `K`);
- for the conics, G0-Q's parametrization over `K`.

Estimate: 3,000–9,000 Lean lines, foundational. The uncertainty is whether v1's tower must move,
or whether stages 2a and 2b and G0-Q can take `K` as a parameter while v1 stays over ℚ. *Our
reading*: the second is possible, since `Risch/Hyp/` and `Risch/G0/` only use `Lvl 0` through
`Frac ℚ`, `D0`, `iota` and `toR0`.

## 6. Staged plan (sketch; each its own ADR)

| stage | content | reach | Lean lines (*estimate*) | risk |
|---|---|---|---|---|
| **2b-1** | `integral` with a log part over ℚ: certificate and check; Pell producer (continued fractions) and Cantor/Trager producer (Python) | 72 | 500–1,500 (+ Python 800–1,500) | low (no theorem) |
| **2b-2** | number-field constants `K = ℚ(√d)`, then `ℚ(α)`: base field, `Frac K`, the curve stages over `K`; G0-Q over `K` | F2's 152 conics; 50 (+6) `integral` | 3,000–9,000 | **high** (foundational; may touch the tower) |
| **2b-3** | the genus-1 torsion theorem: Weierstrass model and `D ~ (P) − (O)`; the formal group of `E` on Mathlib's law; reduction (VII.2–3); the non-torsion certificate (two good primes) | 0 over ℚ (the 2 are 2b-1's, "Corrections"); of the 61 with 2b-2, those with a divisor of infinite order | 4,000–10,000 | **high** |
| (2b-3′) | Nagell–Lutz over ℚ by Silverman–Tate's elementary proof | 2 | 1,500–4,000 | medium |
| — | genus `≥ 2` non-torsion (Jacobians, Serre–Tate) | 0 in this corpus | research | — |

Calibration as in S2-note §5 and ADR 0011's build log: the explicit local theory came in under
its estimate (3,441 lines against 5,600–15,900), because the per-place work collapsed onto one
lift. 2b-3's formal group has no such shortcut in sight.

## 7. Sources needed

| work | for | status |
|---|---|---|
| **Silverman & Tate, *Rational Points on Elliptic Curves*** (2nd ed.), Ch. II (Nagell–Lutz, elementary) and Ch. IV (reduction mod `p`) | 2b-3′, and an elementary cross-check of 2b-3 | **to obtain** |
| **Cantor 1987**, "Computing in the Jacobian of a hyperelliptic curve" (Math. Comp. 48) | Mumford representation and reduction, for the producer and the principality certificate | **to obtain** |
| **Galbraith, Harrison & Mireles Morales 2008**, balanced divisors for even degree | divisor arithmetic with two points at infinity | **to obtain** |
| a reference for the Jacobian of a genus-1 quartic (e.g. Cremona's papers on 2-descent, or Silverman X.3) | §4.3 when `deg P = 4` without a ℚ-point | **to identify** (AEC is local; X.3 not yet read) |
| Abel 1826 / a modern account of the polynomial Pell equation (e.g. Platonov's survey) | the 54 infinity-only entries' producer | optional (Masser–Zannier is local) |
| Silverman AEC, Serre–Tate, Trager, Hess, Davenport 1981 | as in S2-note | local |
| **Cassels & Flynn 1996**, *Prolegomena to a Middlebrow Arithmetic of Curves of Genus 2* (LMS LNS 230), Ch. 7–8 | genus-2 torsion (formal group, reduction, torsion of a given jacobian), any future genus-2 work (§4.2) | **local** (added by the lead, 2026-11-10; not read yet) |

## 8. Questions for the lead

1. **Order:** 2b-1 (72 `integral`, no theorem) first, then 2b-2 (number-field constants, which
   also serves F2's 152 conics), then 2b-3 (torsion over number fields)? Or 2b-3 over ℚ first?
2. **Nagell–Lutz (2b-3′):** skip it, since it reaches 2 entries and does not extend to number
   fields, or do it as the cheaper first torsion theorem?
3. **Number fields:** may 2b-2 reopen `Lvl 0`, or must the curve stages take the base field as a
   parameter while v1 stays over ℚ?
4. **Sources:** may I ask for Silverman–Tate, Cantor 1987 and Galbraith et al. 2008 (above)?

## 9. Beyond genus 0 and `y² = P`: superelliptic and general curves (planning count, 2026-11-10)

The lead's request (2026-11-10, no library change): the entries of Rubi's algebraic files refused by
every current entry point because their curve is neither genus 0 nor `y² = P`, split into
**superelliptic** (one radical `yⁿ = T`, `n ≥ 3`, genus `≥ 1`) and **general** (several radicals,
nested radicals, constants needing a number field). Untrusted triage:
`notes/research/v2-stage2b/sup_triage.py` (self-test: 16 cases, including an irrational-residue
control that must come out "larger").

**Method** (*our reading*; a triage, not a proof):
- **One radical** when every fractional power's base is `c·Tᵐ` for one rational function `T`
  (signs folded into `T`), with `c^(p/q)` rational. The field is `ℚ(x)(y)`, `y^N = T`, with `N`
  reduced by the exponents used and by `gcd` with `T`'s multiplicities; the genus by
  Riemann–Hurwitz, `g = 1 − N + ½·Σ_P (N − gcd(N, e_P))` over the zeros and poles of `T` and `∞`.
- **Residues** of the non-rational part `Σ_{k≥1} a_k(x)·y^k dx` at every place over the poles of the
  `a_k`, the zeros and poles of `T`, and `∞`, by numerical contour integration on the curve (`y`
  continued along the loop, each place followed for its ramification index; 30 digits). A residue
  `r ≠ 0` is *rational*, *in `ℚ(ζ_N)`* (`r/ζ^j` rational for some `j`), or *larger*.
- **Control:** the quadratic entries come out as 1,266 genus 0 and 699 genus `≥ 1`, against ADR
  0011's table (1,272 and 685): the differences are ADR 0011's 14 branch-sensitive `r²·P` entries
  (counted there as "other") and F2's 6 entries with two radicands (genus 0 there, "several radical
  fields" here).

**Counts** (5,309 parameter-free entries):

| class | entries | Rubi elementary | Rubi special |
|---|---|---|---|
| rational; quadratic (genus 0: ADRs 0009/0010; genus `≥ 1`: ADRs 0011/0013) | 1,633; 1,965 | 1,627; 1,487 | 6; 478 |
| one radical, `N ≥ 3`, **genus 0** (G0-Q's class, ADR 0009, **not yet run through it**) | 57 (`N` = 3: 24, 6: 15, 4: 9, 12: 5, 5: 2, 30: 1, 33: 1) | 57 | 0 |
| one radical collapsing to `N = 1` (e.g. `(x³)^(1/3)`: branch-sensitive, as ADR 0011's `r²·P`) | 31 | 31 | 0 |
| **superelliptic** (`N ≥ 3`, genus `≥ 1`) | **215** | **108** | **107** |
| **general**: several radical fields | 1,226 | 599 | 627 |
| general: nested radicals | 74 | 72 | 2 |
| general: constant radicands (`√2·…`) or constants needing a number field | 83 | 40 | 43 |
| not algebraic | 25 | 16 | 9 |

**The 215 superelliptic entries:** genus 1: 204, genus 2: 1, genus 3: 8, genus 4: 2; `N = 3`: 98,
`N = 4`: 115, `N = 5`: 1, `N = 6`: 1. Their residues:

| residues of the non-rational part | Rubi elementary | Rubi special |
|---|---|---|
| none (residue-free) | 17 | 65 |
| in `ℚ(ζ_N)` (`ℚ(√−3)` for `N = 3`, `ℚ(i)` for `N = 4`): quadratic, ADR 0012's M1 fields | 12 | 0 |
| larger than `ℚ(ζ_N)` (e.g. `∫ dx/((1 − x²)^(1/3)·(3 + x²))`: at `x = ±i√3`, `y³ = 4`, so `ℚ(√−3, 2^(1/3))`, degree 6) | 79 | 42 |

By index: `N = 3`: 14 + 9 residue-free, 4 in `ℚ(√−3)`, 48 + 23 larger; `N = 4`: 2 + 56
residue-free, 8 in `ℚ(i)`, 31 + 18 larger.

**What this suggests for planning** (*our reading*):
- **No entry has rational residues.** Over `ℚ`, the superelliptic analogue of stage 2a (residue-free
  integrands) is the only cheap stage: 82 entries, 65 of them Rubi special (presumed
  `notElementary`, most of them `N = 4`), 17 elementary.
- **The 82 residue-free superelliptic entries are the `yⁿ = T` analogue of stage 2a** (the lead,
  2026-11-10): ADR 0011's residue-free Liouville (H5) and degree bound (H6) on `y² = P`, with the
  `n` eigen-components `a_k·y^k` (`k = 1 … n − 1`) of the automorphism `y ↦ ζ·y` in place of the odd
  part, and places of `yⁿ = T` in place of `y² = P`'s. *Our reading*: the eigen-splitting needs
  `ζ_n` in the constants, which every realization has (`C` algebraically closed), but a
  certificate over `ℚ` must state each component without `ζ_n` (it does: `a_k ∈ ℚ(x)`).
- **Log parts need number fields from the start:** 12 entries need only `ℚ(ζ_N)` (quadratic, M1's
  fields); the other 121 need degree ≥ 4 or 6 fields (2b-2's later levels).
- **The 57 genus-0 entries of index `≥ 3`** are G0-Q's class and should be run through ADR 0009's
  front end first (as F2 did for the quadratic ones); the 31 collapsing ones need a branch rule.
- **General curves (1,383 entries)** are outside every planned stage. Of the 1,226 with several
  radical fields, 1,204 use only square roots: 795 with two distinct radicands (biquadratic
  `ℚ(x)(√a, √b)`, a natural next class after M1) and 409 with three or more distinct base
  expressions (some may generate a smaller field); 22 mix indices.


## Appendix: commands run (2026-11-10)

- `~/venvs/risch/bin/python -I notes/research/v2-stage2b/res2b.py TRIAGE_JSON` (the 202
  entries' numerical residues and where they are; about 10 minutes).
- `~/venvs/risch/bin/python -I notes/research/v2-stage2b/res2b_exact.py TRIAGE_JSON` (exact
  residue fields; about 45 minutes; 11 entries unclassified).
- `~/venvs/risch/bin/python -I scripts/run_g0qrubialg.py --write` and the conic check with
  SymPy's `diop_ternary_quadratic` (F2; the 152 conics have no rational point).
- Mathlib files read: listed in §0.1.

### Decisions (lead, 2026-11-10)

1. **2b-1 first:** log-part certificates over ℚ, including the 54 Pell cases if they fit.
2. **2b-2 is not a separate design.** The constants session is drafting the number-field
   refactor: a parametric tower type `LvlK K`, with `Lvl := LvlK ℚ` as an abbreviation, and M1 =
   level 0 over quadratic fields. Stage 2b's curve code plans to take `K` the same way, rather
   than reopen `Lvl 0` itself.
3. **2b-3 after 2b-2:** torsion by reduction, with the formal group of `E` on Mathlib's law.
4. **Nagell–Lutz is not pursued** (2b-3′ dropped).

### Corrections (ADR 0013 review, 2026-11-10)

Recorded at the lead's resolution of the review (`notes/reviews/2026-11-10-adr13.md`, R1 and R2);
the text above is kept, with pointers here.

- **R1: the torsion theorem is needed only for residue divisors of infinite order.** The 2
  Rubi-special entries with rational residues (`x/((2 − x)√(x³+1))`, `x/((x + 2)√(1 − x³))`) have
  a torsion residue divisor (order 3): a `u` with norm `(x ∓ 2)⁶/36` exists, and the integrand is
  a ℚ-log part plus `∓(1/3)·dx/y`, which stage 2a proves not elementary. If the source were
  elementary, so would be the remainder (add the log terms to its Liouville form: H4,
  `liouville_anyConstants`), and H8 refutes it. ADR 0013 v2 answers them `notElementaryLog` in
  2b-1. "No `u` up to `m = 12`" in the prototype was its catch-all message, not a fact.
  Consequences: 2b-3's reach is at most the 8 + 53 number-field special entries, and only those
  whose residue divisor has infinite order (not yet tested: it needs 2b-2's constants); any with
  a torsion divisor needs only 2b-2 and ADR 0013's answer. The lead's decision 4 (Nagell–Lutz
  dropped) is unaffected.
- **R2: the ℚ row is 74 Rubi-elementary entries, not 72.** Two entries (`1.3.2 Algebraic
  functions.m` lines 424 and 425) have poles over `x² + 2` with residues `±1`; this note's triage
  labelled them by the place's field (its labels are upper bounds, as §1 says). ADR 0013's producer
  now runs on all 202 stage-2a refusals: 74 `integral`, 2 `notElementary`, and nothing with
  irrational residues.
