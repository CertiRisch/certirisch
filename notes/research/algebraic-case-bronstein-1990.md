# Algebraic case, first scoping note: Bronstein (1990)

Status: research note, no code (2026-11-05). It is the first scoping note for the algebraic phase
(v2/v3, `notes/feasibility.md` §2.2, §4).

**Source.** Bronstein, "Integration of elementary functions", *J. Symbolic Comput.* 9 (1990)
117–173, local copy `sources/bronstein-1990.pdf`.
- It is an OCR scan, so formulas were checked against the page image where they are quoted.
- Printed page = PDF page + 116. All citations below are printed pages.
- The paper is "a revised version of the author's dissertation", Berkeley, May 1987 (footnote,
  p.117).

**How it was read.**

| Pages | Content | How read |
|---|---|---|
| 117–121 | introduction, main theorems | read |
| 127–132 | integral bases, regularity, divisors and torsion, canonical representation, start of Hermite | read |
| 135–146 | residues, resultant criterion, logarithmic case | read |
| 153–155 | exponential case: Def. 2.21, Props 2.22–2.24 | read |
| 160–163 | Risch equation: bounds, Prop. 3.7, Lemma 3.8 | read |
| 170–172 | end of Part 3, conclusions, future research | read |
| 122–126, 133–134, 147–152, 156–159, 164–169 | Lemmas 1.2–1.10, the rest of Hermite, the exp case's algebraic part, linear combinations of logarithms, Part 3's reductions | **skimmed in OCR only** |

Images were checked for pp.136, 138, 153 and 160. Anything not checked is marked *unverified*.

## 1. What is claimed

- **Abstract (p.117):** "We extend a recent algorithm of Trager to a decision procedure for the
  indefinite integration of elementary functions … if the problem of integration in finite terms
  is solvable on a given elementary function field `k`, then it is solvable in any algebraic
  extension of `k(θ)`, where `θ` is a logarithm or exponential of an element of `k`."
- **Main theorems (p.120).** `k` is a differential field of characteristic 0 containing `x` with
  `x′ = 1`.
  - *Theorem 1.* If both integration in finite terms and the Risch equation are solvable on
    every finite algebraic extension of `k`, then integration in finite terms is solvable on
    every finite algebraic extension of `k(θ)`, `θ` an elementary monomial over `k`.
  - *Theorem 2.* The same hypothesis gives the Risch equation problem on every finite algebraic
    extension of `k(θ)`.
  - The paper says these "would yield a complete algorithm for integrating elementary
    functions" (p.120). The base results it cites: Risch 1969b for transcendental towers, Trager
    1984 for integration on `k_const(x, y)`, Davenport 1984 for the Risch equation there (p.120).
- **Scope of `θ`.** From p.130 on, `θ` is a *liouvillian* monomial, i.e. primitive or
  exponentially primitive (p.119), `y` is algebraic over `k(θ)`, and the field is `k(θ, y)`.
- **Problem statements (p.120).** The "Risch equation problem" is parametric: given
  `f, g₁,…,g_m`, find `h₁,…,h_r` and a linear system `A` over the constants describing all
  `(z, c)` with `z′ + fz = Σ cᵢgᵢ`. This matches the shape of the project's P9 parametric
  stages.
- **What is not claimed:** complexity (p.171) and an entirely "rational" algorithm. The second
  is open, with three obstacles listed (pp.171–172; §2).

## 2. Assumptions, sub-algorithms and deferred steps

| Item | What the paper says | Status in the paper |
|---|---|---|
| characteristic 0, `x′ = 1` | standing assumption (p.120) | assumption |
| **`θ` is a monomial** (transcendental, no new constants) | "Another problem that needs to be solved prior to using an integration algorithm is testing whether a given logarithm or exponential … is a monomial"; structure theorems, Risch (1979) (p.171) | **deferred** to other work. Same as the project's regularity caveat |
| **constants** | Richardson's undecidability "can be avoided if we require that the algorithm be given an explicit transcendence basis for the constant field over ℚ". A non-integrability result "depends on the transcendence basis being correct" (p.171) | **assumption** (explicit transcendence basis) |
| `k(θ, y)` regular over `k` | Trager 1984 finds an algebraic extension `k′` making it regular (p.128) | cited algorithm |
| integral basis, normal at `θ = ∞` | Trager 1984, for char 0 or greater than `n` (p.128). Explicit formula for `n`-th roots (Trager p.30, cited p.128) | cited algorithm |
| `y` integral over `k[θ]` | by rescaling (p.130) | proved (one line) |
| principality of a divisor | Bliss–Coates (Davenport 1981) or Trager 1984. Both need no infinite places, arranged by a Möbius change of variable when `k` is infinite (p.129) | cited algorithms |
| **torsion of a divisor** | `k` finite: Weil's bound `(√q + 1)^{2g}` (p.129). `k` finitely generated over ℚ, "the only infinite fields which we will encounter": good reduction at two primes (Props 1.16–1.17, pp.129–130). Alternatives: Davenport's Gauss–Manin technique for `k` transcendental over ℚ; Trager's one-prime variant ("Trager has reported", p.130) | **cited, not proved**: Prop. 1.16 from Serre & Tate (1968); Prop. 1.17 is "the Corollary on p.67 of (Trager 1984)" |
| **Puiseux expansions** | still needed "in the solution of Risch's equation"; in integration only Laurent expansions (exp case) and Puiseux expansions at infinity (log case). "This remains the major obstacle to an efficient implementation of a complete algorithm" (p.171) | sub-algorithm, assumed available |
| arithmetic in `k̄` | the expansion coefficients are "algebraic over `k`" (pp.143, 153). Steps (E0) are solved over `k̄` by the inductive hypothesis (pp.144–145) | implied by the hypotheses of Thms 1–2 |
| **factorization** | Hermite reduction uses squarefree factorization and gcds only (p.132). The resultant `R(z)` is computed rationally (Prop. 2.6, p.136). Irreducible factorization is never named as an assumption. *Our reading:* enumerating the infinite and special places and their Puiseux expansions (pp.143, 155) needs the places above `θ = ∞`, `θ = 0` separated, i.e. factorization over algebraic extensions of `k` | *implicit* (our reading, not stated) |
| (E0): `f = v′ + Σ dᵢ uᵢ′/uᵢ` with the `uᵢ` given | decided through the parametric Risch equation with `c₀ = 1` (p.121) | proved (short argument) |
| exp case: "`η` is not a linear combination of logarithms with constant coefficients" | additional assumption (p.153). The excluded case uses "a technique described by Risch (1969a)" (p.155). The paper does not say how the assumption is tested | **assumption**. The test is unstated (*unverified* whether Risch 1969a gives it) |
| `μ(u)`, exp case (Def. 3.2, p.160) | "If `∫u` is elementary over `k`, and `exp(∫u) = vθ^m` where `m ∈ ℤ` and `v ∈ k̄`, then let `μ(u) = m` … It can be computed by integrating `u`." Used in the special-place bound, Prop. 3.4 (iii), p.161 | **claimed, no proof**. Since `v ∈ k̄`, this is the parametric logarithmic derivative problem in the radical form with an integer `m` (`N·(u − mη) = Dw/w`, `w ∈ k*`), not the element form (corrected 2026-11-05; the two coincide only over `k̄`); the 2005 book treats it only heuristically (§7.3). See `r1-parametric-logderiv.md`, Follow-ups 2 |
| `μ(u)`, primitive case (Def. 3.1, p.160) | `u = v′ + cθ′`, `c ∈ ℚ`, "computed by integrating `u`" | claimed. Our assessment: decidable by limited integration, since `c` is unique |

**Proved, sketched, cited.** No exercises (it is a paper).

- **Proved in the paper** (as far as read):
  - Prop. 1.1 (p.119);
  - Prop. 1.14, with part (i) cited to Chevalley (p.127);
  - Lemma 1.15, via Lang (p.128);
  - Props 1.18–1.19 (p.131);
  - Def. 2.3 and Props 2.4–2.6, the residues (pp.135–137);
  - Lemma 2.7 and Props 2.8–2.9 (p.138);
  - Props 2.11–2.15, the log case (pp.140–146);
  - Lemmas 2.19–2.20 and Props 2.22–2.23 (pp.153–154);
  - Props 3.3–3.5, Lemma 3.6, Prop. 3.7, Lemma 3.8 (pp.160–163).
- **Sketched:** Prop. 2.24, "The proof is then similar to the proof of Proposition 2.13"
  (p.155).
- **Not checked:** pp.122–126, 133–134, 147–152, 156–159 and 164–169 were skimmed only. We have
  not verified that their proofs are complete.
- **Claimed without proof:** the computability of `μ` (Defs 3.1–3.2, p.160) and of the
  `τ_p(f)` at the special places by "integrating `v_p(f) − v_p̄(f)`" (Def. 2.21, p.153).
- **Open, by the paper's own list** (pp.171–172). A fully "rational" algorithm needs:
  1. a formula for the `τ_p` at the special places;
  2. solving `v′ = f` without Puiseux expansions at the special places;
  3. a rational algorithm for the Risch equation.
- **Implementation:** "We have recently completed such an implementation in the Scratchpad II
  computer algebra system" (footnote 4, p.171). This is *unverified* beyond the footnote, and
  `feasibility.md` §2.2 records later reports that the algebraic branches are incomplete.

**Bottom line.** The paper claims a decision procedure for mixed towers, relative to:
- an external monomial test;
- an explicit transcendence basis of the constants;
- cited torsion and principality algorithms (good reduction);
- Puiseux expansions over `k̄`;
- the inductive hypotheses.

One step it states as computable without proof, `μ` (Def. 3.2), is the step Bronstein's own 2005
book only solves heuristically. **It is not a turnkey algorithm.** It is a careful reduction whose
leaves are the cited algorithms and the `μ` question.

## 3. The generalized Rothstein condition

Prop. 2.9 (p.138, image checked) is "a generalization of a theorem of Rothstein (1977, theorem
1), which gives us a necessary condition for elementary integrability".
- **Prop. 2.6 (p.136).** Suppose `y` is integral over `k[θ]`.
  - Write the canonical representation of `f` as `f = f⁻ + Σ Aᵢwᵢ/D`, with `Σ Aᵢwᵢ = G/H`,
    `G ∈ k[θ, y]`, `H ∈ k[θ]`.
  - Let `F` be the defining polynomial of `k(θ, y)`, and define
    `R(z) = resultant_θ(prim_z(resultant_y(G − zHD′, F)), D)`.
  - If `f` is normal, the roots of `R` are nonzero rational multiples of the `τ_p(f)` at the
    normal places where `f` has a pole.
- **Prop. 2.9.** If `y` is integral over `k[θ]`, `f` is normal, and
  `f = v′ + Σ cᵢuᵢ′/uᵢ` (E₁) has a solution, then `R(z) = αP(z)` with `α ∈ k` and `P ∈ k[z]`
  monic with **constant coefficients**. The proof: `τ_p(f) = Σ cᵢ ν_p(uᵢ)` is constant
  (Prop. 2.8), so the roots of `R` are constants.
- **The residue substitute (Def. 2.3, p.135).** At a normal place `p` of ramification `r`,
  `τ_p(f) = v_p(r f P/P′)`, defined when `ν_p(f) > −r`. It is introduced "without having to
  introduce differentials over non-constant ground fields" (p.135).
  - Prop. 2.4: `τ_p(u′/u) = ν_p(u)`.
- **Examples (pp.138–139).** `∫ (log x + √(log x + √log x))/(1 + log x) dx` gives `R(z)` with
  non-constant coefficients (`z⁴ + 4xz³ + …`), so it is not elementary. A second example lives
  over `ℚ(x, eˣ)(log(1 + eˣ))(y)`.
- **Relation to the project.** This is the curve analogue of the residue criterion already
  formalized for monomial extensions, `Risch.residue_criterion` (`Risch/Monomial/ResidueCriterion.lean`;
  Bronstein Thm 5.6.1, with `ConstantsAlgClosed`). It is only necessary, not sufficient, and it
  gives no algorithm by itself.
  - It is the cheapest piece to formalize first: valuations, the `τ_p` map and one resultant
    identity.
  - Even so, it already needs the places of `k(θ, y)` and their ramification indices.

## 4. What formalizing it would require

**Mathematics.**
1. **Algebraic function fields of one variable over a differential base.** `K = k(θ, y)`, with
   `k` itself a differential field, not a constant field:
   - places (valuation rings containing `k`, p.119), finite and infinite places, ramification
     indices, residue fields;
   - the derivation extended to `K` and to `k̄(θ, y)`.
2. **Local expansions.**
   - The paper uses Laurent and Puiseux expansions at places, with coefficients algebraic over
     `k`, as computational objects (pp.135–144). Lemmas 1.7–1.10 relate the derivation to them.
   - In particular, `t′` for a uniformizer `t = P^{1/r}`: Lemma 1.7, used on pp.136 and 138.
3. **Integral closure and integral bases** of `k[θ]` in `K`, normal at infinity (Defs 1.11–1.13,
   Prop. 1.14, pp.127–128), with Trager's algorithms to compute them.
4. **Divisors.** The degree-0 group, principal divisors, the class group (Jacobian), torsion
   (p.129), a principality test, and a torsion-order bound.
   - Good reduction rests on Serre–Tate (Prop. 1.16), which is deep.
   - The project would either formalize it or take torsion orders as **checked witnesses**: a
     claimed order `n` plus `x` with `nD = (x)`. That certifies "torsion" but not "non-torsion",
     so negative answers would still need the bound.
5. **Regular extensions** and the constant-field extension that makes `K` regular (Lemma 1.15,
   p.128).
6. **The Risch equation on curves** (Part 3). Order bounds at every place, then reduction to a
   linear system over the constants (Lemma 3.8, p.163). The latter is the project's
   ConstantSystem.
7. The recursive hypotheses: the whole v1 pipeline, but over finite algebraic extensions of each
   level.

**Mathlib v4.35.0.** Every name here was checked with `#check` on 2026-11-05;
`~/scratch/src-b9007/lean/Checks*.lean`.
- **Function fields:**
  - `FunctionField` (a finite extension of `RatFunc F`), `FunctionField.ringOfIntegers`;
  - `RatFunc.inftyValuation` (`FunctionField.inftyValuation` is deprecated);
  - `RatFunc.intDegree`.
- **Dedekind domains, valuations, ideals:**
  - `IsDedekindDomain`, `IsDedekindDomain.HeightOneSpectrum`, `.valuation`, `.adicCompletion`;
  - `IsIntegralClosure`, `IsIntegralClosure.isDedekindDomain` (needs `Algebra.IsSeparable`),
    `integralClosure`;
  - `ClassGroup`, `FractionalIdeal`, `FractionalIdeal.count`;
  - `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `IsDedekindDomain.primesOverFinset`, and
    `Ideal.sum_ramification_inertia` (deprecated name);
  - `ValuationRing`, `IsDiscreteValuationRing`, `Valuation`, `Valuation.IsEquiv`, `Ring.ord`,
    `Ring.ordFrac`.
- **Series:** `LaurentSeries`, `HahnSeries` (a Puiseux series could be a `HahnSeries ℚ _`),
  `PowerSeries`.
- **Algebra:**
  - `AlgebraicClosure`, `IsAlgClosed`, `AdjoinRoot`, `IsAdjoinRoot`, `IntermediateField.adjoin`,
    `Field.exists_primitive_element`, `Algebra.IsSeparable`;
  - `Algebra.trace`, `Algebra.norm`, `Algebra.discr`, `Polynomial.resultant`, `Polynomial.discr`;
  - `Algebra.trdeg`, `IsTranscendenceBasis`, `KaehlerDifferential`.
- **Elliptic curves:** `WeierstrassCurve`, `WeierstrassCurve.IsElliptic`,
  `WeierstrassCurve.Affine.Point` (the group law; elliptic-curve torsion only).
- **Differential algebra:**
  - `Differential`, `Differential.logDeriv`, `IsLiouville`;
  - the unique extension of a derivation to a finite extension:
    `Differential.uniqueDifferentialAlgebraFiniteDimensional` and
    `Differential.differentialFiniteDimensional`, plus anonymous instances on
    `AdjoinRoot p` and on finite-dimensional `IntermediateField`s, in
    `Mathlib/FieldTheory/Differential/Basic.lean` (ll.95, 182). Mathlib's algebraic case of
    Liouville (`isLiouville_of_finiteDimensional`) is already used by the project.

**Not in Mathlib** (grep of `Mathlib/` for the terms):
- Puiseux expansions and Newton polygons (no hits);
- the genus of a function field and Riemann–Roch (no hits);
- the Jacobian of a curve. "Jacobian" occurs only in measure theory and étale algebras;
- Weil divisors of a function field including the infinite places. Fractional ideals of
  `ringOfIntegers` cover only the finite places;
- good reduction and the Weil bound;
- any computable integral-basis algorithm;
- places of `K` over a **non-constant** base. `FunctionField F K` carries no derivation, and
  here `F = k` is itself a differential field with nonzero derivation. That structure would be
  the project's addition.
- Also the project's own `Lvl`/`RatFn` are not Mathlib's `RatFunc`, so a transfer layer is
  needed, as the model/realization transfer is today.

**Things the project already has that carry over:**
- Rothstein–Trager and resultants (`FastResultant`);
- Hermite reduction on monomial extensions (`Risch.RatFn.hermiteReduceM`);
- the residue criterion (`Risch.residue_criterion`);
- ConstantSystem (Lemma 7.1.2);
- the parametric RDE stages;
- `Risch.liouville`.

All of these are one-variable over `k(θ)`. None works on `k(θ, y)` without integral bases and
places.

## 5. Hardest parts and a rough order

These are guesses, to be widened like every estimate in this project.

1. **Places, expansions and the derivation on `k(θ, y)`:** the foundation for everything.
   Mathlib's Dedekind and valuation API helps with finite places. Infinite places, Puiseux
   expansions and their interaction with the derivation (Lemmas 1.7–1.10) are new.
   *Rough: 5k–15k lines.*
2. **Integral bases with a computable twin** (Trager's algorithm and the normal-at-infinity
   step). *Rough: 3k–8k lines.*
3. **Divisors and principality**, at least as checked witnesses. *Rough: 2k–6k lines.*
4. **Torsion.** Witness-checked "is torsion" is cheap. A proved bound for "is not torsion"
   needs good reduction (Serre–Tate). **This is research-scale** (v3).
5. **Hermite reduction on curves and the generalized Rothstein condition** (Props 2.2, 2.9).
   *Rough: 1.5k–4k lines once 1–2 exist.*
6. **The log and exp cases and the Risch equation on curves** (Parts 2–3), including the `μ`
   question at special places. That question inherits the open PLD status (R1). *Rough:
   8k–20k lines.*

**Restricted v2 candidates** (*our suggestion, not the paper's*):
- **Pure radical extensions `yⁿ = a`.** The paper says the algorithm is "rational" when all
  algebraic extensions are `n`-th roots (p.118). The integral basis has an explicit formula
  (p.128). The (S_log) system simplifies (p.146).
- **Genus 0**, where every degree-0 divisor is principal, so torsion never arises. The paper
  does not single out genus 0.

Restricted to genus-0 radical extensions, items 2–4 shrink to explicit formulas and the torsion
item disappears. That would put a first algebraic milestone near the 5k–15k lines that
`feasibility.md` §5 assigns to v2. The general case stays v3.

**Before any of this:** the algebraic case of the *statements* (Liouville over `k(θ, y)`, what
`risch` should answer) needs its own sign-off round. Nothing here is a proposal for definitions.
