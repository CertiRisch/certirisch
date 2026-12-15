# ADR 0069: the analytic model after A6d-1a: A6e and the jump-correction stages (scoping, for the lead's choice)

**Status:** scoping v1 (2026-12-15), docs only, for the lead's choice between the stages below. Nothing is built,
no Lean in the repository changes, and no statement is proposed for sign-off yet: the chosen stage gets its own
draft (compiled Lean statements, checklist) afterwards.
**Number:** reserved in `RESERVED.md` on `main` (rule 14b): commit on `adr69-a6e`, merged docs-only at `a901f099`.
**Branch:** `adr69-a6e` (`~/scratch/wt-a6e`). **Session:** the analytic-model session.
**From:** ADR 0066 (A6c, A6d-1a; §4.3's jump formula, §5's Rioboo reading, §16's split, §19's pause), ADR 0046 (A7),
ADR 0068 (AC-2a, AC-2b, AC-2a-P), the coverage audit `notes/analytic-coverage-audit-2026-12-14.md` (rows T7, T9,
T10), and the sources cited by file and line below. Every Lean name cited was found on `main` by grep or `#check`ed
on the pin (Commands run).

## 0. The requests (the lead, 2026-12-15), verbatim

```
Thanks, AC-2a-P is great. A separate session is scoping known-debt 44.
Please draft A6e (analytic meaning for the G0/Hyp/HypB/HypK routes) for
sign-off.
```

and, while A6e's survey was under way:

```
Before drafting A6e: please also scope the jump-correction work, so I
can choose between them. Specifically: (a) A6d-1b, the explicit
floor-and-period formula for the trig route; (b) the analogous explicit
continuous antiderivative for A6c's exp/log real forms (floor terms, or a
Rioboo/Jeffrey–Rich-style rewrite with a checked certificate); and
(c) what a definite-integral statement would look like once (a)/(b) exist.
Give rough sizes and dependencies for each, next to A6e's. Scoping only,
no build.
```

A6e's survey (§2) was complete when the second request arrived; its statement design was stopped there. §2 records
what the survey found and the design it points to, so that A6e can be compared on the same footing.

## 1. Summary

| stage | what it gives | depends on | trust base / sign-off impact | size (new Lean lines, incl. tests and statement check) |
|---|---|---|---|---|
| **A6e-1** | form (b) for the Hyp, HypB, HypK routes (`routeExpr6`, normalized and unnormalized: 6 entry points; 192 corpus answers outside trig) | AC-2a's crossing machinery (on main) | new statements; `ev x = X` as sibling lemmas (ADR 0066 decision 3 (b)), `Risch/Route/` untouched | **2,000–3,700** |
| **A6e-2** | form (b) for G0 (towers with log/exp generators; 22 corpus answers) | A6e-1's core; A6d's generic `realForm_cross_gen` or A6e-1's complex core | new statements; `g0_bridge`'s sibling | **1,000–2,000** |
| **(a) A6d-1b** | the explicit floor-and-period formula for the trig route's `direct` answers; the period integral | A6d-1a (on main); a continuous `H` on `ℝ_t` (A6c's ∃ form, or (b2) for an explicit one) | new statements only | **1,400–2,400** (`P` stated as an integer combination equal to the period integral; explicit in the path test) |
| **(b0)** | a continuous antiderivative, existentially | — | — | **done** (A6c-R∃ `realForm_cross_exists_gen`, A6d-R∃ `trig_cross_exists`) |
| **(b1)** step terms | `F = G_ℝ + Σ_{z ∈ Z ∩ (x₀, x]} J_z`, explicit | on `ℚ(x)` only: certified real-root isolation and per-slot integers as a checked certificate | **trust base and certificate language** | **1,500–3,000** on `ℚ(x)`; **not recommended** on towers (no decision procedure for real zeros of exp-log functions) |
| **(b2) A6r** Rioboo | each conjugate pair's `θ` terms rewritten as arctangents of polynomials: continuous where the integrand is, no step terms (on `ℚ(x)`; on towers only at the top level) | A6b; for A6r-1/-2 a certificate | A6r-0 none; **A6r-1, A6r-2: trust base and certificate language** | A6r-0 **350–700**, A6r-1 **850–1,700**, A6r-2 **1,100–2,500** (ADR 0066 §5.3's figures at A6c's overrun factor 1.4) |
| **(c0)** definite integrals now | `∫_a^b e = G_ℝ(b) − G_ℝ(a) + λ`, `λ ∈ jumpLattice c` (A6c, A6d-1a), and the complex analogue for AC-2a/AC-2a-P | nothing new | new statements only | **250–500** |
| **(c1)/(c2)** explicit | after (a): the floor formula's difference, `∫` over a period `= P`; after (b2): the Rioboo form's difference | (a), resp. (b2) | new statements only | **150–300** each |
| **(c3)** improper `∫_ℝ` | `∫_ℝ e = H(+∞) − H(−∞)` | (a)'s limit lemmas | new statements only | **200–400** |
| **(c4)** certified numeric value | an interval enclosing a definite integral | (c1) or (c2); `arctan`/`arg` enclosures, which ADR 0026's interval layer lacks | new checks (interval layer) | **600–1,200** (optional) |

**Dependencies.** A6e is independent of (a), (b) and (c). A6d-2 (the trig route's 83 routed answers; audit row T7)
needs A6e and A6d-1a, and its floor formula would reuse (a)'s machinery. (a)'s `P` is explicit in general only with
a root-location witness, which (b2)'s chain provides (leading-coefficient signs). (c1)–(c3) need (a) or (b2); (c0)
needs nothing new.

**Recommendation.** The choice is the lead's; the trade-off as I see it:
- **Coverage first: A6e-1, then A6e-2.** Closes audit row T9, unblocks T7 (A6d-2), and A6e-1's generic complex core
  makes the six AC-2b routes' form (b) (audit row T10) cost about 150–300 each afterwards.
- **Explicit answers first: (c0) now, then A6r-0 + A6r-1, then A6d-1b.** (c0) is cheap and already says what a
  definite integral is up to a lattice element. A6r makes rational log parts continuous with no step terms, and
  gives A6d-1b's `P` explicitly.
- I would not do (b1) (step terms with certified roots): it costs as much as A6r-1 and its trust-base change buys
  less (the formula keeps the jumps instead of removing them), and on towers it has no decision procedure.

## 2. A6e: what the survey found, and the design it points to

### 2.1 What exists

- **A7 (ADR 0046, `Risch/Analytic/Algebraic.lean`)**, pointwise (form (a)) for every family, through
  `routeExpr3` and lifted to `routeExpr5` (`hyp_germ5`, `g0_germ5` in `TrigGerm2.lean`):
  - structure forms `hyp_germ_struct`, `hypB_germ_struct`, `hypK_germ_struct` (`Algebraic.lean:347`, `:359`, `:383`):
    **for every realization** `R` in a differential field `K` embedded in `M z₀`, the complete certificate's
    antiderivative germ differentiates to `ι R.srcVal`;
  - route headlines `hyp_germ3`, `hypB_germ3`, `hypK_germ3`, their `_base` forms, `g0_germ`, `g0_germ3`.
- **AC-2b (ADR 0068, `Coverage2b.lean`)**: the uniform log form `logFormGerm`/`logFormVal` with `certTerms` and
  `certVal_logForm` (`:62`, `:68`); `g0_germ6` and five other routes at `routeExpr6`; `holds6_at` (`:98`).
  `routeExpr6_base_eq` (`GCRoute/Sound.lean:24`) lifts `routeExpr5` statements.
- **AC-2a (ADR 0068, `Coverage2.lean`)**, form (b) in complex form for `AlgResult2`: `cross_complex` (`:265`),
  `cross_globalC` (`:143`), `contLog_hasDerivAt` (`:385`), and since AC-2a-P the core `algAnti_core`, which needs
  only "analytic at every point of `J`" and "a branch at every point of `J`".
- **A6c/A6d-1a (ADR 0066)**, form (b) in real form for `TowerIntegralCert`: `realForm_cross_gen` and
  `realForm_cross_exists_gen` (`TrigCross.lean:341`, `:459`) for **any** coherent family of tower maps (`CohF`).
- **The bridges** (`Route/BridgeHyp.lean:161` `hyp_bridge`, `Route/Run3.lean:126` `hyp_bridge_norm`, `:152`
  `hypK_bridge_norm`, `Route/BridgeHypK.lean:39` `hypK_bridge`, `Route/Bridge.lean:258` `g0_bridge`): each builds
  its realization with `ev` from `exists_base X hX` (`Build/Embed.lean:151`), which gives `ev (Lvl.x 0) = X`, but
  states only `R.srcVal = e.eval S X` (ADR 0048 L-2). The normalized and `ℚ(√d)` bridges reuse `hyp_bridge`'s
  realization.
- **Realizations** (`Hyp/Defs.lean:216` `HypRealization`; `HypK/LogCert.lean:100` `HypRealizationK`;
  `G0/Defs.lean:213` `OrigRealization`): `ev`, `y` with `y² = ev P`, `x′ = 1`, constants exactly `C`, and
  `gen : C(range ev ∪ {y}) = ⊤`. G0's also carries `ρ : Lvl m →+* L` and the source's exp/log steps for the tower
  generators.

### 2.2 The findings that shape the design

1. **A6e needs no `ev x = X` for its core statements.** The structure forms hold for **every** realization. On an
   interval, the proof can build its own realization at each `t ∈ J` in `K_t = ℂ(X, Y_t) ⊆ M t` (as A8-R's
   `germReal` does for `AlgInput`), with `ev` the evaluation at `X t` and `y` the germ of a branch `Y` of
   `y² = P` continued along `J`. Its `srcVal` is the source integrand evaluated along `(t, Y(t))`, so the
   statement is about that function, for every continued branch (the ∀-choice form over branches, as AC-2a-P).
2. **`ev x = X` (ADR 0066 decision 3 (b)) is needed only to tie the source integrand to `e`.** The e-level
   corollary takes a branch `Y` with `srcFn inp Y t = realValAt t e` on `J` (pointwise on the reals), which makes
   the antiderivative one of `realValAt · e`. Its non-vacuity (such a branch exists where ADR 0026's conditions
   hold and `P` has no zero or pole on `J`) needs, at one point `t₀`, a realization with `ev x = X` and source value
   `e`'s germ: the sibling of the bridge. From there, the identity theorem carries the matching along `J`.
   - The siblings restate the bridges' existence half with `R.ev (Lvl.x 0) = X` added. They can be proved in
     `Risch/Analytic/` by repeating the bridges' construction without the transport half (about 60–100 lines for
     `hyp_bridge`; the normalized and `ℚ(√d)` forms reuse it), so `Risch/Route/` stays untouched: no `routecheck`,
     no full `run_route5_corpus.py` run (rule 12).
3. **One generic complex core serves every algebraic route.** AC-2a's argument does not depend on `AlgResult2`. Its
   generic form: for functions `V` and `(cᵢ, Uᵢ)` meromorphic at every point of `J`, `g` analytic on `J`, and the
   germ identity `(mk V)′ + Σ cᵢ·logDeriv (mk Uᵢ) = mk g` at every point, the excluded set is closed and discrete,
   some `F` has `F′ = g` on `J`, and for every continuous logarithm `ℓᵢ` of `Uᵢ` off the excluded set,
   `F − (V + Σ cᵢ·ℓᵢ)` is locally constant with changes in `span_ℤ {2πi·cᵢ}`. AC-2b's `logFormVal`/`certTerms`
   already put every route certificate in this shape, so after A6e-1 each AC-2b route's form (b) is an instance
   (150–300 each: its realization along a branch and its germ identity).
4. **Complex form, with the real form as a corollary.** The integrand is real on `J`, so `Re F` is a real
   antiderivative and `Re (V + Σ cᵢ·ℓᵢ)` changes by `Re` of the lattice. The real form proper (ADR 0066's phrase
   "real forms of A7's certificates") would need, for HypK with `d < 0`, D-G's `Re α·log|S| − Im α·θ` per pair: more
   definitions for the same content. Recommended: complex form, as AC-2a (signed off).
5. **G0 is a different stage.** Its 22 corpus answers come from ADR 0008's `rootOverLog` reports, so its towers have
   log generators (`m > 0`). An interval reading needs a coherent family of tower maps along `J`
   (`OrigRealization.ρ`), which A6c builds for `integrateExpr` from the run's maps (`run_coherent`). For G0 it comes
   from the route's own realization at each point, pinned by the `g0_bridge` sibling, with coherence from `e`'s
   coherent values; then A6d's `realForm_cross_gen` (real form) or A6e-1's core (complex form) applies. Hence
   A6e-2.

### 2.3 A6e-1's statements (shapes; the draft would state them in Lean)

- **D-HB** `HypAlong P J Y`: `∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, Y z ^ 2 = evalAt ℂ z P` (as A8-B′'s D-BA).
- **D-HS** `srcFn inp Y z := inp.src.eval z (Y z) (fun _ => 0)`; **D-HF** the antiderivative functions for Hyp,
  HypB, HypK (value `V` and terms `(cᵢ, Uᵢ)` as functions of `z` along `Y`; HypK through an embedding
  `σ : ℚ(√d) →+* ℂ`, both embeddings covered), with the root-sum arguments `S_α(z)` as functions.
- **A6e-C** the generic core of §2.2 item 3 (no definitions beyond D-HF's shape).
- **A6e-H/B/K** for each family: for a complete certificate of `rischHyp`/`rischHypB`/`rischHypK`, any open
  preconnected `J` free of `den`'s zeros, and any `Y` with `HypAlong P J Y`: AC-2a-P's conclusion for `srcFn inp Y`.
- **A6e-R** the six route headlines at `routeExpr6` (normalized `.hyp`, `.hypB`, `.hypK`; unnormalized ADR 0014 `.hyp`,
  ADR 0017 `.hypB`, `.hypK`), through `routeExpr3_hyp`-style provenance and `routeExpr6_base_eq`.
- **A6e-X** the `ev x = X` siblings (`hyp_bridge_evX`, `hyp_bridge_norm_evX`, `hypK_bridge_evX`,
  `hypK_bridge_norm_evX`), in `Risch/Analytic/`.
- **A6e-E** existence: continuous logarithms (non-vacuity), a branch along `J` where `P` has no zero or pole, and
  the e-level corollary: on `J` with ADR 0026's conditions for `e`, a branch with `srcFn inp Y = realValAt · e` on
  `J` exists, so `realValAt · e` has an antiderivative on `J` equal to `Re` of the certificate's form up to
  locally constant jumps.
- Path tests: one corpus entry per family (Hyp, HypB, HypK), answers pinned by `#guard` as stand-ins (A7's kernel
  measurements: the three families' entry points fit `Test/Kernel/` together at 68 s, 9.2 GB).

### 2.4 Size

| piece | lines |
|---|---|
| A6e-C, the generic core (AC-2a's argument generalized) | 250–450 |
| D-HB, D-HS, D-HF, root-sum argument functions | 200–350 |
| the realization in `ℂ(X, Y_t)` and the germ-of-function lemmas (rational functions, `S_α`, `srcFn`) | 250–450 |
| A6e-H/B/K and the six route headlines | 150–300 |
| A6e-X, the siblings (in `Risch/Analytic/`) | 150–400 |
| A6e-E, existence and the e-level corollary | 200–400 |
| tests and path tests | 400–800 |
| statement check and script rows | 450–600 |
| **A6e-1** | **2,050–3,750** |
| **A6e-2** (G0: the coherent family from the route's realization, the `g0_bridge` sibling, instance, tests, statement check) | **1,000–2,000** |

ADR 0066 §6 estimated A6e at 1,650–3,300 before any survey of A7's statements; the difference is the e-level
corollary, the siblings and the statement checks, priced here on A6c/A6d-1a's actuals (A6c ≈ 3,460, A6d-1a 2,221).
A narrower A6e-1 without the e-level corollary (meaning stated along the route's own source integrand only) saves
350–800, at the cost of saying nothing about `e` itself.

## 3. (a) A6d-1b: the explicit floor-and-period formula

**Content** (ADR 0066 §4.3, §16). For a `direct` trig answer on `ℚ(x)` (A6d-1a's class) with `q > 0` and `e`'s
conditions on all of `ℝ`, with `H` a continuous real antiderivative of `e_t` on `ℝ_t`:

    ∃ P : ℝ, (∃ k, P = −2π·Σ k·Im α) ∧ P = ∫ x in −π/q..π/q, e x ∧
      let F x := H (tan (q x / 2)) + P * ⌊(q x + π) / (2π)⌋      -- at chart points: the limit
      ∀ x, HasDerivAt F (e x) x

On an interval `J` where `e` is defined but not on all of `ℝ`, the same with the chart points inside `J` only.

**What it needs, beyond A6d-1a:**
1. **`H(±∞)` exist** (`e_t = O(t⁻²)`; the `log|t|` terms cancel; each continuous argument has a limit): limits at
   infinity of the real form's pieces. 300–600.
2. **The floor assembly** at the chart points: one-sided limits of `H ∘ tan` (`tan → ±∞`), the step `P` per period,
   `HasDerivAt` at chart points from continuity and the derivative on both sides. 250–400.
3. **The period integral**: `intervalIntegral.integral_eq_sub_of_hasDerivAt` with `F` an antiderivative everywhere
   gives `∫_{−π/q}^{π/q} e = F(π/q) − F(−π/q) = P`; no change of variables is needed. 100–200.
4. **`P` explicit.** `P = −2π·Σ k_α·Im α`, where `k_α` comes from the winding of `S_α` along `ℝ`, which is
   `π·(#roots in the upper half-plane − #roots in the lower)` (ADR 0066 §4.3): explicit only with a root-location
   witness. Without one, the statement gives `P` as an integer
   combination equal to the period integral; the path test computes it in closed form. With A6r (b2), `P` is read
   from the chain's leading-coefficient signs.
5. **Which `H`.** A6c's ∃ form gives a continuous `H` existentially; then `F` is explicit relative to `H`. With A6r,
   `H` itself is explicit (arctangents of polynomials).
6. **Path test** `∫ dx/(2 + cos x)`: `F(x) = (2/√3)·arctan(tan(x/2)/√3) + (2π/√3)·⌊(x + π)/(2π)⌋ − π/√3`; controls:
   `H ∘ tan` alone is not differentiable at `π`; `∫_0^{2π} e = 2π/√3` against the naive `0`. A6d-1a's kernel run
   (`Test/Kernel/Adr66Trig.lean`, 37 s, 9.2 GB) is reused. 300–600.
7. Statement check 450–600.

**Size 1,400–2,400.** **Depends on** A6d-1a (on main). Scope as A6d-1a: `direct` answers, `n = 0`; the routed
answers' formula is A6d-2's. **Alternative presentation:** Jeffrey–Rich-style rectification (`arctan(a·tan(x/2) + b)`
rewritten as `x/2 + arctan(…)`, continuous). **Unverified:** the papers are not in `sources/` and were not read
(Bronstein p. 70 and Exercise 2.8, p. 73 describe them); scoping it needs them added first.

## 4. (b) An explicit continuous antiderivative for A6c's exp/log real forms

A6c's real form `G_ℝ = Re v + Σ cᵢ·log|uᵢ| + Σ (Re α·log|S_α| − Im α·θ_α)` jumps only through the continuous
arguments `θ_α` of non-real root-sum terms (ADR 0066 §3.3: the jump at an excluded point is `−2π·Σ k_slot·Im α`
with explicit integers per slot). Three readings of "explicit continuous antiderivative":

- **(b0) Existential: done.** A6c-R∃ (`realForm_cross_exists_gen`) and A6d-R∃ (`trig_cross_exists`): some continuous
  arguments make `G_ℝ` one antiderivative on all of `J`.
- **(b1) Step terms.** `F(x) = G_ℝ(x) + Σ_{z ∈ Z ∩ (x₀, x]} J_z` with `J_z = −2π·Σ k_slot·Im α`. Making it explicit
  needs the excluded points and their integers:
  - a canonical `θ` (A6c-R∀ allows any continuous argument on each component of `J \ Z`; the principal `arg`
    adds branch-cut crossings, also excluded points);
  - on `ℚ(x)` (`n = 0`), the points are real roots of polynomials over `ℚ(α)`: certified isolation (Sturm
    sequences or interval refinement) and the per-slot integers from orders and side signs, **as a checked
    certificate: trust base and certificate language (sign-off)**. 1,500–3,000;
  - on towers (`n > 0`) the points are real zeros of exp-log functions: no decision procedure. Only per-instance
    numeric certificates on bounded intervals are possible. **Not recommended.**
- **(b2) Rioboo (A6r; ADR 0066 §5, Bronstein §2.8, Theorem 2.8.1, p. 62, pages checked in ADR 0066).** Each conjugate
  pair's `i·log((A + iB)/(A − iB))` becomes a sum of arctangents of polynomials, continuous on `ℝ`. With
  Lazard–Rioboo–Trager's coprime `S_α`, a real zero of `S_α` in `J` would be a pole of the integrand, so on any `J`
  where a rational integrand is continuous the Rioboo form is a continuous antiderivative with **no step terms**.
  On towers, the chain is in the top monomial with coefficients in the lower field: continuous where those
  coefficients are, so it removes the top level's `θ` jumps only. Stages (ADR 0066 §5.3; sizes here ×1.4, A6c's
  overrun):
  - **A6r-0** the analytic lemma (a checked `LogToAtan` chain over `ℝ[x]` gives a continuous argument of `A + iB`,
    up to a constant, on intervals free of `gcd(A, B)`'s zeros): no trust base. 350–700;
  - **A6r-1** the chain as a certificate with rational `(a, b)` (9 of the 19 non-real-pair `integrateExpr` answers,
    roots in `ℚ(i)`), its checker, an untrusted producer: **trust base and certificate language**. 850–1,700;
  - **A6r-2** algebraic `(a, b)` (10 of the 19 need `√3`): number fields (ADR 0033's `NF P`) or Bronstein's generic
    form with a Nullstellensatz witness. 1,100–2,500.
- **Jeffrey–Rich.** As in (a): unverified, sources not in the repository; relevant mainly to the trig chart (a).

**Recommended for (b):** (b2), A6r-0 then A6r-1. It removes the jumps instead of tabulating them, and also makes
A6d-1b's `H` and `P` explicit.

## 5. (c) Definite integrals

**(c0) Available now, with no new mathematics.** For `[a, b] ⊆ J` (`J` open, ADR 0026's conditions on `J`):

    ∫ x in a..b, realValAt x e = (G_ℝ b − G_ℝ a) + λ   with λ ∈ jumpLattice c        -- A6c-R∀, a, b ∉ Z
    ∫ x in a..b, realValAt x e = F b − F a             for A6c-R∃'s F (existential)

and the same for the trig `direct` answers (A6d-1a's `trig_cross`) and, in complex form, for AC-2a/AC-2a-P
(`λ ∈ algJumpLattice a`). Proof: `intervalIntegral.integral_eq_sub_of_hasDerivAt` with interval integrability from
continuity. The statement fixes the value up to one lattice element, which is the honest content today. **250–500**
(four instances: A6c, A6d-1a, AC-2a, AC-2a-P).

**(c1) After (a).** For the trig route: `∫_a^b e = H(tan(qb/2)) − H(tan(qa/2)) + P·(⌊(qb + π)/2π⌋ − ⌊(qa + π)/2π⌋)`
(chart-point endpoints by limits), and `∫` over any period `= P`. **150–300.**

**(c2) After (b2).** On `ℚ(x)`: `∫_a^b e = R(b) − R(a)` with `R` the Rioboo form, no lattice term. **150–300.**

**(c3) Improper integrals.** `∫_ℝ e = H(+∞) − H(−∞)` by `MeasureTheory.integral_of_hasDerivAt_of_tendsto`, with
(a)'s limit lemmas and integrability (`e_t = O(t⁻²)`). **200–400.**

**(c4) A certified numeric value (optional).** An interval enclosing `∫_a^b e`, evaluating the closed form at `a`, `b`.
ADR 0026's interval layer (`Risch/Interval/`, `evalI`) encloses `Expr` values (÷, exp, log, √, π) but has no
`arctan` or `arg`, which every real form with a non-real pair needs. **600–1,200.**

Out of scope throughout: integrals across poles of `e` (principal values), and endpoints outside the conditions.

## 6. Decisions for the lead

1. **Which stage next:** A6e-1 (then A6e-2); or the jump-correction line ((c0), A6r-0/-1, A6d-1b, (c1)–(c3)); or
   (c0) alone first (cheap, independent of both).
2. **If A6e:** complex form with the real form as a corollary (recommended, §2.2 item 4), or real form proper;
   with the e-level corollary (recommended) or without (§2.4).
3. **If the jump-correction line:** (b2) Rioboo (recommended) or (b1) step terms; whether A6d-1b waits for A6r-1
   (explicit `P` and `H`) or goes first with `P` as an integer combination and `H` from A6c's ∃ form.
4. **Jeffrey–Rich:** add the papers to `sources/` before any rectification stage is scoped, or drop it.

## 7. Commands run (2026-12-15)

1. `grep` on `main` (`a901f099`) for every Lean name cited (declarations found at the file:line given).
2. `lake env lean ~/scratch/a6e/chk.lean` (Mathlib, the pin): `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
   `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, `Real.continuous_arctan`, `HasDerivAt.arctan`,
   `Real.tendsto_arctan_atTop`, `Real.tendsto_arctan_atBot`, `Int.floor`, `intervalIntegral.integral_comp_mul_deriv`,
   `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, `MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto`,
   `MeasureTheory.integral_of_hasDerivAt_of_tendsto` exist; `MeasureTheory.integral_comp_mul_deriv` does not (not
   cited).
3. Corpus counts read from `corpus/ROUTE_RESULTS.md` (G0 22), `ROUTE_HYP_RESULTS.md` (Hyp 73),
   `ROUTE2_HYPB_RESULTS.md` (HypB 74), `ROUTE2_HYPK_RESULTS.md` (HypK 45), `ROUTE_NORM_RESULTS.md` (the trig route's
   83 routed answers).
