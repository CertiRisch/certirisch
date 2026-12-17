# ADR 0069: the analytic model after A6d-1a: A6e and the jump-correction stages (scoping, for the lead's choice)

**Status:** scoping v1 (2026-12-15); the lead chose the jump-correction line (§8). **Stage R1 draft v1 (§9) and Rioboo step 2's certificate design (§10), for sign-off.** Earlier text: scoping v1, docs only, for the lead's choice between the stages below. Nothing is built,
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

## 8. The lead's choice (2026-12-15), verbatim

```
Jump-correction line first. Draft as one stage: Rioboo step 1 plus the
definite-integral statements (as the statement framework, noting the
unknown-λ form is a stepping stone). Then scope Rioboo step 2's
certificate (certified real roots) as a separate design for my sign-off,
since it touches the trust base. A6d-1b and exact definite integrals
after that; A6e-1 follows the jump line. Skip step terms. If Jeffrey–Rich
becomes relevant, list the papers needed in sources/ and I'll add them.
```

**Recorded:** stage **R1** = Rioboo step 1 (§1's A6r-0) + the definite-integral statements (§5's (c0)), drafted in §9.
Rioboo step 2's certificate is designed in §10, separately. Then A6d-1b and the exact definite integrals; then
A6e-1. (b1) step terms: dropped. Jeffrey–Rich: §10.6 lists the papers, should the lead want them.

## 9. Stage R1: draft v1 (2026-12-15), for sign-off

Draft: `notes/research/analytic-model/adr69/DraftR1.lean` (branch `adr69-r1`). It type-checks with
`lake env lean -DautoImplicit=false` against `main`'s Lean tree (`53ee84b8`; no Lean change on `main` since) in about
3 s. Its only `sorry`s are the ten library statements; the tests are proved from them, and its `#guard` on the run
passes.

### 9.1 What the survey changed (read before the statements)

- **A6c already has definite integrals for `integrateExpr`.** A6c-DI `cross_integral` (`Cross.lean:1464`: an
  antiderivative of a continuous integrand on a preconnected `J` gives `∫_a^b`) and A6c-DIR `realForm_cross_integral`
  (`:1475`: `∫_a^b realValAt · e = G_ℝ(θ′)(b) − G_ℝ(θ′)(a)` for **some** re-chosen continuous arguments `θ′`,
  across excluded points). R1 does not restate them. It adds the **∀-arguments** form (any `θ`, with the unknown
  `λ ∈ jumpLattice c`), the same for the trig route and the algebraic interval readings (AC-2a, AC-2a-P), which have
  none, and the explicit Rioboo form.
- **Where `λ = 0` already.** A real form with any continuous argument changes only across excluded points (A6c-R∀:
  `F − G_ℝ` is locally constant on `J \ Z`). So between two points with no excluded point between them, the
  definite integral is already exact. The unknown `λ` is there only when `Z` meets `[a, b]`: the stepping stone the
  lead named, removed by the exact-definite-integral stage. What Rioboo adds in R1 is **explicitness**: A6b's
  `θ` is existential (`contArg_exists`); Rioboo's is `c − Σ arctan P(x)`, a closed form.
- **The run matches Bronstein's example.** `integrateExpr` on `(x⁴ − 3x² + 6)/(x⁶ − 5x⁴ + 5x² + 4)` (Bronstein
  (2.14), p. 60) answers `integral` over `ℚ(x)` (`o.n = 0`), `v = 0`, no log term, one root sum
  `R = Z² + 1/4`, `S = (x³ − 3x) + 2Z·(x² − 2)` (checked by `#eval`, pinned by the draft's `#guard`). So
  `S(i/2) = A + iB` with Bronstein's `A = x³ − 3x`, `B = x² − 2`, and Example 2.8.1's chain (p. 64's table) is the
  chain for the run's certificate.

### 9.2 Definitions for sign-off

- **D-RC `RiobooChain A B Ps`** (inductive `Prop` over `ℝ[X]`): a `LogToAtan` derivation (Bronstein p. 63) with its
  witnesses:
  - `div`: `B ≠ 0`, `A = P·B` gives `[P]` (the case `B ∣ A`);
  - `swap`: a chain for `(−B, A)` is one for `(A, B)` (Theorem 2.8.1's first identity, p. 62);
  - `step`: `G ≠ 0`, `G ∣ A`, `G ∣ B`, `B·D − A·C = G`, `A·D + B·C = P·G`, and a chain for `(D, C)` give `P :: Ps`
    (Theorem 2.8.1's second identity). `G` need not be the gcd; `G ∣ A`, `G ∣ B` make a zero of `G` a common zero of
    `A`, `B`, which is what the argument needs.
  - No gcd is computed: every condition is a ring identity or a divisibility (CLAUDE.md, kernel checks). Step 2's
    checker decides the same conditions over `ℚ[x]` with quotient witnesses.
- **D-AS `atanSum Ps x = Σ arctan(P(x))`.** A plain sum, defined because the signed statements use it.

No other definition is new. `ContArg` (D-θ), `realForm` (D-G), `jumpLattice` (D-Λ), `RealRep` (D-V), A6c's
hypotheses, `gFn`, `algAntiFn`, `ContLogAlg`, `exclAlg`, `algJumpLattice` are signed off (ADRs 0050, 0066, 0068).

### 9.3 Statements for sign-off

**DI, the definite-integral framework** (the unknown-`λ` form is the stepping stone; the `λ = 0` clause is exact):
- **DI-G `integral_eq_lattice`** (real) and **DI-GC `integral_eq_latticeC`** (complex): for `f` continuous on a
  preconnected `J`, `F′ = f` on `J`, `F − G` locally constant on `J \ Z` with changes in `Λ`, and `a, b ∈ J \ Z`:
  `∃ λ ∈ Λ, ∫_a^b f = G b − G a + λ`, and `uIcc a b ∩ Z = ∅ → ∫_a^b f = G b − G a`.
- **DI-A6c `realForm_integral_all`:** A6c-R∀'s hypotheses (any continuous arguments `θ`) give DI-G's conclusion for
  `realValAt · e` and `G_ℝ(θ)`, `Λ = jumpLattice c`.
- **DI-T `trig_integral_all`:** the same from `trig_cross` (A6d-1a) for `Re (cvalL L e)`.
- **DI-A `algAnti_along_integral`** (AC-2a-P) and **DI-A′ `algAnti_interval_integral`** (AC-2a): DI-GC's conclusion
  for `gFn inp Y` and `algAntiFn a Y ℓ`, `Λ = algJumpLattice a`, for any continuous logarithms `ℓ`.

**R, Rioboo step 1:**
- **R-D `RiobooChain.hasDerivAt`** (Theorem 2.8.1's content, derivative form): at every `x` with `A(x) ≠ 0 ∨ B(x) ≠ 0`,
  `(atanSum Ps)′(x) = (B·A′ − A·B′)/(A² + B²)(x)`.
- **R-A `RiobooChain.contArg`:** on a preconnected `J`, through any `g` continuous on `J`, with no common zero of
  `A ∘ g`, `B ∘ g` on `J`: `∃ c, ContArg J (A ∘ g + i·B ∘ g) (c − atanSum Ps ∘ g)`. The inner map is for the trig chart
  (`g = tan(q·/2)` between chart points, A6d-1b); A6c uses `g = id`.
- **R-E `riobooChain_exists`:** every `(A, B)` with `B ≠ 0` has a chain (`LogToAtan` terminates; non-vacuity of R-D,
  R-A).
- **R-F `realForm_rioboo_integral`:** A6c-R∀'s hypotheses with the continuous arguments replaced by chains
  (`S_α = A + iB` on `J \ Z` for every non-real `α`): between two points of `J \ Z` with no point of `Z` between
  them, `∫_a^b realValAt · e = G_ℝ(θ_R)(b) − G_ℝ(θ_R)(a)` with `θ_R = −atanSum Ps`, explicitly.

### 9.4 Proof plan

- DI-G/GC: `uIcc a b ⊆ J` (preconnected); `intervalIntegral.integral_eq_sub_of_hasDerivAt` gives
  `∫ = F b − F a`; then `λ := (F b − G b) − (F a − G a) ∈ Λ`. For `λ = 0`: `uIcc a b ⊆ J \ Z` is preconnected and
  `F − G` is locally constant there, so constant (`IsPreconnected.constant`-style, as `cross_global`). 60–120.
- DI-A6c, DI-T, DI-A, DI-A′: the interval readings plus DI-G/GC; continuity of the integrand from
  `integrand_continuousOn` (A6c), `hF` (trig), `gFn_analytic` (AC-2a). 40–80 each.
- R-D: induction on the chain. `div`: `A + iB = B·(P + i)`; `swap`: `A + iB = −i·(−B + iA)`; `step`:
  `(A + iB)(D − iC) = G·(P + i)` and `(A + iB)(C² + D²) = G·(P + i)(D + iC)`. Take the logarithmic derivative's
  imaginary part, with `Im((P + i)′/(P + i)) = −P′/(1 + P²)` (`HasDerivAt.arctan`). A zero of `G`, or a common zero
  of `C`, `D`, is a common zero of `A`, `B` (from `G ∣ A`, `G ∣ B` and `B·D − A·C = G`). 120–250.
- R-A: the same induction on arguments. `arg(P + i) = π/2 − arctan P`, and a real continuous nonvanishing function on
  a preconnected set has a constant argument (`0` or `π`). Arguments add under products of nonvanishing continuous
  functions. 150–300.
- R-E: strong induction on `max(deg A, deg B)` with Mathlib's extended Euclid on `ℝ[X]` (`EuclideanDomain.gcdA`,
  `gcdB`), following p. 63's termination argument. 120–250.
- R-F: take `J′ = connectedComponentIn (J \ Z) a` (open, preconnected, contains `uIcc a b`). On `J′`, R-A with
  `g = id` gives continuous arguments `θ_R + c_α`; A6c-R∀ on `J′` with `Z = ∅` gives `F − G_ℝ(θ_R + c)` constant; the
  constants `c_α` shift `G_ℝ` by a constant, which cancels in `G b − G a`. 100–200.

### 9.5 Tests and path tests (in the draft)

- **`chainB`** (proved): p. 64's table as a `RiobooChain` for `(x³ − 3x, x² − 2)` with `P = (x⁵ − 3x³ + x)/2, x³, x`
  (two `step`s with `G = 1`, then `div`).
- **`fB_eq`** (proved): the integrand is `(B·A′ − A·B′)/(A² + B²)` for this pair.
- **`bronstein_integral`** (proved from R-D and A6c's `cross_integral`): `∫₁² f = arctan 5 + arctan 8`, Bronstein's
  value (p. 64), via `atanSum` at `2` and `1` and `arctan 2 + arctan(1/2) = π/2`.
- **`naive_wrong`** (proved; control): (2.18)'s classical `arctan((x³ − 3x)/(x² − 2))` read by the fundamental theorem
  gives `π/4 − arctan 2`, which is negative, so it is not the integral.
- **`#guard`** on `integrateExpr eB`: the run's certificate is the one above.
- **At the build** (recorded stand-in, checklist item 6): the composed run-level path test, R-F applied to the run's
  certificate on `[1, 2]` (`J = ℝ`, `Z = ∅`). Its kernel run of `integrateExpr eB` is measured under the lock at the
  build (ADR 0050's `1/(x² + 1)` kernel run is about 7.8 GB). If it does not fit `Test/Kernel/`'s limits, the
  certificate's shape stays a `#guard`-pinned hypothesis.
- Statement-check controls (at the build): R-A without `h0` (false for `A = B = X` on `(−1, 1)`: the argument of
  `(1 + i)x` jumps by `π` at `0`, while `c − arctan 1` is constant); R-D with the sign flipped (false at `x = 1` for
  `chainB`); DI-G's `λ = 0` clause without `uIcc a b ∩ Z = ∅` (false for A6c's vacuous-pair control across its
  excluded point); R-F with `S_α = A − iB` (false for `chainB`: the sign of the result flips, and `∫₁² f > 0`).

### 9.6 Pre-sign-off checklist

1. **Rule 9c.** Chains are witnesses (Bézout data, quotients); `A`, `B` are tied to the certificate's own `S_α`
   (`S rs α s = A + iB`, with `S` a representative of the run's `rootArg`). No problem data is supplied.
2. **Degenerate settings.** `A = 0`: `div` with `P = 0`, `arg(iB)` is constant ✓. `B = 0`, `A ≠ 0`: `swap` then
   `div` with `P = 0` ✓. `A = B = 0`: no chain exists (`div` needs `B ≠ 0`; `step` would need `0 = G ≠ 0`), and R-A's
   `h0` is false everywhere ✓. `G` a negative constant: `arg G = π`, constant ✓. `J = ∅`: vacuous. `a = b`: both
   sides `0`. `a` or `b` in `Z`: excluded by `ha`, `hb` (A6c's real form is junk there). Chains not from Euclid
   (any `G` with the divisibilities): covered, since R-D/R-A need only the identities.
3. **Honest inputs.** `bronstein_integral` (a positive integral, exact), the run's `#guard`.
4. **No unstated signatures.** The ten statements above; helpers are proof-internal.
5. **Path coverage.** The definite integral of `integrateExpr`'s `integral` answers between points of `J \ Z`
   (unknown `λ`), exact with no excluded point between, explicit with chains for every non-real pair. Across
   excluded points exactly: later (the exact-definite-integral stage). The run's path: `chainB` is the run's
   certificate's chain (`#guard`).
6. **Stand-ins.** The run's certificate shape (`#guard`); the composed run-level R-F test is built at the build.
7. **Failure sites** (`check_failure_sites.py`, §9.7).
8. **Mutation** (§9.8).
10. **Non-vacuity.** R-E (chains exist); the hypotheses of DI-A6c are met by A6c's `realForm_cross_unconditional`
    and `cross_reps_exist`; `bronstein_integral` meets R-D's.
12. **Controls non-vacuous.** Each control in §9.5 is a false statement, with the reason given.

### 9.7 Failure-site table

| failure site | excluded by |
|---|---|
| a common zero of `A` and `B` in `J` (no argument) | `RiobooChain.contArg` (hypothesis h0), `RiobooChain.hasDerivAt` (hypothesis hx) |
| an excluded point between `a` and `b` (the unknown jump) | `integral_eq_lattice` (the `uIcc a b ∩ Z = ∅` clause), `realForm_rioboo_integral` (hypothesis hab) |
| an endpoint in `Z` (junk real form) | `integral_eq_lattice` (hypotheses ha, hb) |
| the integrand discontinuous on `[a, b]` | `integral_eq_lattice` (hypothesis hf), `realForm_integral_all` (hypothesis hcond) |
| no chain for a pair | `riobooChain_exists` |
| a chain for the wrong pair (`S_α ≠ A + iB`) | `realForm_rioboo_integral` (hypothesis hch) |
| `B = 0` at the top | `riobooChain_exists` (hypothesis hB) |

### 9.8 Mutation

`scripts/heavy_run.sh --light python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-r1.json --root .`
(run from a worktree with `main`'s build): exit 0, BASE clean (5.1 s), proofs-on summary **5 caught**, 0 survivors
(`mut-r1.out`). M1 R-D's sign flipped and M2 `atanSum` without `arctan` are caught by `bronstein_integral`; M3 `step`
continuing with `(C, D)`, M4 `div` with `A = P + B`, M5 `step` with `B·D + A·C = G` are caught by `chainB`'s proof
(M4, M5 make p. 64's identities false; M3 changes the goal's shape, so its catch is partly proof breakage). The
library statements are `sorry` in a draft, so mutants of DI and R-F's statements are caught only at the build.

### 9.9 Size and stop rule

| piece | lines |
|---|---|
| DI-G, DI-GC | 60–120 |
| DI-A6c, DI-T, DI-A, DI-A′ | 160–320 |
| D-RC, D-AS, R-D | 150–300 |
| R-A | 150–300 |
| R-E | 120–250 |
| R-F | 100–200 |
| tests (Bronstein, controls) and the run-level path test (kernel or stand-in) | 350–800 |
| statement check and script rows | 450–600 |
| **R1** | **1,540–2,890** |

This is above §1's figure for A6r-0 + (c0) (600–1,200). The difference: R-E (existence, for non-vacuity), R-F (the
A6c instance), the four DI instances instead of one, the run-level path test, and the statement check, which §1's
rows did not price separately. **Stop rule (upper + 15%): 3,320.**

## 10. Rioboo step 2's certificate: design (2026-12-15), for sign-off (trust base)

**What it is for.** R1 states the explicit definite integral given chains and given that no excluded point lies in
`[a, b]`. Step 2 makes both **checked**: a certificate the run's answer can carry, so that an exact definite
integral `∫_a^b e = G_ℝ(θ_R)(b) − G_ℝ(θ_R)(a)` follows from a checker's `true`, for rational endpoints `a`, `b`. It
touches the trust base (a checker and its certificate language), so it is designed here for sign-off before any draft.

### 10.1 Scope

`integrateExpr`'s `integral` answers on `ℚ(x)` (`o.n = 0`) whose non-real roots lie in `ℚ(i)`: 9 of the 19
non-real-pair `integrateExpr` answers (the A6 scoping report's count, ADR 0066 §5.3), and Bronstein's example. Roots
in other number fields (10 of the 19 need `√3`) are A6r-2, later. Towers (`n > 0`): out of scope (a chain in the top
monomial; §4).

### 10.2 The certificate (witnesses only, rule 9c)

For each root sum `rs` and each non-real root:
1. **The root** `α = a + ib` with `a, b ∈ ℚ`, `b ≠ 0`. The checker verifies `R(a + ib) = 0` in `ℚ(i)` (exact
   arithmetic) and that the listed roots are all of `R`'s roots with multiplicity (`R` squarefree from the run: the
   degree equals the number of listed roots, the listed roots are distinct, and real roots are listed too, as
   rationals). The run gives `R` and `S`; `A`, `B` are **computed** by the checker as the real and imaginary parts of
   `S(a + ib, x)` (problem data from the run, not supplied).
2. **The chain**: per step `(C, D, G, P)` and the quotients `A/G`, `B/G` (and `A/B` at `div`), all in `ℚ[x]`. The
   checker multiplies and compares: no gcd (CLAUDE.md). Soundness: accepted ⇒ `RiobooChain` of the images in `ℝ[X]`.
3. **Certified absence of excluded points and poles on `[a, b]`** (the "certified real roots" part): for each
   polynomial whose real zeros could be excluded points or poles (the integrand's denominator; each `A`, `B` pair's
   common zeros; the real log arguments): a witness that it has no root in `[a, b]`. Options:
   - **(i) ADR 0026's interval layer, recommended.** A subdivision of `[a, b]` into rational subintervals, with
     a precision; on each, `evalIAt` (`Risch/Interval/Eval.lean`, `evalIAt_mem`) encloses the polynomial's values in
     an interval excluding `0` (`posB`/`negB`, `posB_spec`). The checker is existing, proved code plus a covering
     check. Kernel cost grows with the number of subintervals; it fails only on a root in `[a, b]` (or one very
     close, needing finer subdivision).
   - (ii) Bernstein coefficients on subintervals (all of one sign ⇒ no root): multiplication only; new code.
   - (iii) Sturm sequences with witnesses (the remainder sequence supplied, the checker verifying each division
     identity): exact counting, needed later to **locate** roots for exact integrals across excluded points; more
     code.
   - (iv) Sums-of-squares positivity on `[a, b]` (Lukács-type `p = σ₀ + (x − a)(b − x)σ₁`): exact rational SOS may
     not exist without perturbation; not recommended.
4. **The conditions**: ADR 0026's conditions for `e` on `[a, b]` by `checkRealAt` on the same subdivision
   (`checkRealAt_sound`), so `realValAt · e` is the integrand there.

### 10.3 Statements (shapes; drafted after sign-off of this design)

- **S2-C `checkRioboo_sound`:** the checker accepts ⇒ for every non-real `α ∈ rootsC rs`, a `RiobooChain` for the
  computed `(A_α, B_α)` with `S_α = A_α + iB_α` (as functions of real `x`).
- **S2-R `checkNoRoot_sound`:** the subdivision witness accepted ⇒ the polynomial has no zero on `[a, b]`.
- **S2-I `integrateExpr_definite`:** `integrateExpr e = integral c`, `checkRioboo c w = true`,
  `checkNoRoot … = true` (for `a < b` rational) ⇒ `∫_a^b realValAt x e = G_ℝ(θ_R)(b) − G_ℝ(θ_R)(a)` with
  `θ_R = −atanSum` of the checked chains, a closed form. From R-F with `Z ∩ [a, b] = ∅` from S2-R and A6c's
  excluded-set description.
- **Completeness (for the class):** the producer's certificate exists for every such answer and every `[a, b]` free
  of the polynomials' roots; stated in the ∀-choice form (any accepted witness; the chain is not unique). Whether to
  state it, or only soundness plus corpus measurements, is decision 10.7 (3).

### 10.4 Trust base and certificate language (what needs sign-off)

- A new certificate type (`RiobooCert`: roots, chains, subdivisions) and its checker (`checkRioboo`,
  `checkNoRoot`), with statement checks and negative controls (rules 9, 9b): adversarial forgeries such as a root
  of `R` listed twice, a non-root, `b = 0` listed as non-real, a chain step with `G = 0` or a failing identity, a
  quotient witness off by a constant, a subdivision with a gap or overlap at an endpoint, and an interval touching a
  root.
- An untrusted producer (Python: sympy's `gcdex` for the chain, root isolation for the subdivision), outside the
  trust base.
- No change to existing checkers or signed-off definitions.

### 10.5 Size

| piece | lines |
|---|---|
| certificate type, root checks in `ℚ(i)`, `A`/`B` computation | 300–600 |
| chain checker over `ℚ[x]` and its soundness (map to `ℝ[X]`) | 300–600 |
| no-root checker on the interval layer, covering check, soundness | 250–500 |
| S2-I composition | 200–400 |
| producer (Python, untrusted) | 150–300 |
| tests: Bronstein's run, controls, forgeries; kernel measurement | 400–800 |
| statement check and script | 450–600 |
| **step 2** | **2,050–3,800** |

This is above §1's A6r-1 (850–1,700): §1's row had neither the certified real roots nor the run-level composition.

### 10.6 Jeffrey–Rich: papers to add to `sources/` if it becomes relevant

From Bronstein's bibliography (entries as printed there, read in the text layer):
- [46] D. J. Jeffrey, *Integration to obtain expressions valid on domains of maximum extent*, Proc. ISSAC'93, ACM
  Press, 1993, pp. 34–41.
- [47] D. J. Jeffrey, *Rectifying transformations for the integration of rational trigonometric functions*, J.
  Symbolic Computation 24(5), 1997, pp. 563–574.
- [49] D. J. Jeffrey and A. D. Rich, *The evaluation of trigonometric integrals avoiding spurious discontinuities*,
  ACM Trans. Math. Software 20, 1994, pp. 124–135.
- Possibly [48] D. J. Jeffrey, G. Labahn, M. von Mohrenschildt, A. D. Rich, *Integration of the signum, piecewise
  and related functions*, Proc. ISSAC'97, pp. 324–330, if piecewise (floor/signum) answers are wanted.
- Rioboo's thesis ([72] R. Rioboo, *Quelques aspects du calcul exact avec des nombres réels*, Université de Paris 6,
  1991) is not needed: R1 and step 2 use Bronstein's statements, whose pages were checked.

None is needed for R1, step 2 or A6d-1b as designed (A6d-1b keeps the floor term).

### 10.7 Decisions for the lead (step 2)

1. **Certified absence of roots:** (i) ADR 0026's interval layer with a subdivision witness (recommended); (ii)
   Bernstein; (iii) Sturm with witnesses (more code, but it also locates roots, which the exact integral across
   excluded points will need).
2. **Scope:** roots in `ℚ(i)` first (recommended), number fields (A6r-2) later.
3. **Completeness:** soundness plus corpus measurements (recommended), or a stated completeness for the class.
4. **Where the checker lives:** `Risch/Analytic/` (recommended: it certifies analytic meaning, not antiderivatives)
   or `Risch/Certificate/` (the certificate language proper; any change there needs sign-off anyway).

## 11. Sign-off of R1 and the step 2 decisions (the lead, 2026-12-15), and R1's build log

### 11.1 The lead's decisions, verbatim

```
R1 signed off: RiobooChain and atanSum, the definite-integral statements
and instances, and R-D/R-A/R-E/R-F as in ADR 0069 §9.2–§9.3; stop rule
3,320. Build it.
Step 2 design (§10.7): (1) interval code with a subdivision witness; record
that integrals across excluded points will need root location (Sturm) as a
later item; (2) roots in ℚ(i) first; (3) soundness plus corpus
measurements; (4) Risch/Analytic/. Build step 2 after R1; bring the
checker's diff for sign-off before merging, since it's trust base.
```

**Recorded later item (decision (1)):** exact definite integrals **across** excluded points need the excluded points
located, not only excluded: root location (Sturm sequences with witnesses, §10.2 (iii)). That belongs with the
exact-definite-integral stage, after step 2. §11.4 notes that, with chains, R-F's statement is expected to extend
across excluded points (the reason it is not a control).

### 11.2 What was built (branch `adr69-r1-build`, from `main` `4d7bfab8`)

- **`Risch/Analytic/Rioboo.lean`** (635 lines, imported from `Risch.lean`): D-RC, D-AS and the ten statements of
  §9.3, **verbatim** (compared text for text with the signed draft); all proved, no `sorry`.
  - DI: a generic `integral_eq_lattice_gen` (any complete normed space) and `locConst_eq` (locally constant on a
    preconnected set ⇒ constant); the instances follow from `realForm_cross`, `trig_cross`, `algAnti_along`,
    `algAnti_interval`.
  - R-D by induction on the chain; the `step` case is two polynomial identities, each closed by `linear_combination`:
    `(B·A′ − A·B′)(C² + D²) = G²·P′ + (C·D′ − D·C′)(A² + B²)` (the imaginary part of
    `((A + iB)(D − iC))′·conj = (G(P + i))′·conj`) and `(A² + B²)(C² + D²) = G²(1 + P²)`.
  - R-A through a helper `ArgU` (`s = ‖s‖·u·exp(iθ)` with one unit `u`), closed under products, unit factors and
    positive factors; `p + i = ‖p + i‖·i·exp(−i·arctan p)`; a real nonvanishing continuous function on a preconnected
    set has constant sign.
  - R-E by strong induction on `deg B` (simpler than p. 63's measure): `B ∣ A` gives `div`; otherwise Mathlib's
    `EuclideanDomain.gcd`, `gcdA`, `gcdB`, with `t` reduced mod `A/G`, give a `step` whose `C = −s` is nonzero
    (`s = 0` would give `B ∣ G ∣ A`) and of degree `< deg B` (degree count on `A·s = G − B·t`). `swap` is not needed.
  - R-F on the connected component `J′` of `J \ Z` containing `[a, b]`: R-A gives arguments `θ_R + K_α` there,
    A6c-R∀ on `J′` with `Z = ∅` makes `F − G_ℝ` constant, and `realForm_shift` cancels the constants.
- **`Test/Adr69.lean`** (343 lines): `chainB` (p. 64's table), `chainBm` (for `−i/2`), `fB_eq`,
  `bronstein_integral` (`∫₁² = arctan 5 + arctan 8`, from R-D), `naive_wrong` ((2.18)'s control), degenerate chains
  (`chain_A_zero`, `chain_B_zero`, `no_chain_zero`), R-A's control without `h0` proved false (`contArg_XX_false`),
  the run's `#guard`, and the run-level path test **`path_rioboo_of`**: from the run's certificate shape, R-F on
  `integrateExpr`'s own certificate gives `∫₁² realValAt · eB = G_ℝ(θ_R)(2) − G_ℝ(θ_R)(1) = arctan 5 + arctan 8`.
- **Stand-in (checklist item 6):** the certificate's shape is pinned by the `#guard` and enters `path_rioboo_of` as
  hypotheses. The kernel check of the run (`decide +kernel` on the shape) **passed** but measured **100.4 s,
  25.1 GB** under the lock (`/usr/bin/time`), over `Test/Kernel/`'s limits (120 s, 12 GB), so no kernel file was
  added.
- **Statement check** (new, trust base, on ADR 0068's pattern): `Test/Adr69Statements.lean` (the ten statements in
  `∀`-form, `type_of%` and `#same_binders`; pins of `RiobooChain`'s three constructors and recursor, and of
  `atanSum`'s body); `scripts/test_adr69_statements.py` (2 positive, 14 negative controls, each a false statement with
  its reason or a binder change; 8 path pins with 3 controls). Added to `fullsuite.sh` and `ci.yml`'s statement step
  in the same merge (rule 14): list entries and a comment, no logic change to any existing script.
- **Lemma map:** RISCH-0069-1, RISCH-0069-2.

### 11.3 Checks (as run)

| check | command | result |
|---|---|---|
| full build | `lake build` | Build completed successfully (6267 jobs) |
| axioms | `#print axioms` on the ten statements and the tests | all `[propext, Classical.choice, Quot.sound]` |
| tests | `lake env lean -DautoImplicit=false Test/Adr69.lean` | 3.4 s, no errors or warnings |
| statement check | `python3 scripts/test_adr69_statements.py` | "2 positive, 14 negative controls; path-test statement check passed (8 statements and #guards), 3 negative controls", rc 0, 43 s |
| binder control | the perturbed copy compiled by hand | `binders differ: … (g) … {g}`: `#same_binders` compares the copy, not the repository theorem |
| mutation | `heavy_run.sh --light python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-r1-build.json --root .` | exit 0; BASE clean; proofs-on **7 caught**, 0 survivors |
| lemma map | `python3 scripts/check_lemma_map.py` | passed (453 proved rows, 0 warnings) |
| imports | `python3 scripts/check_imports.py` | passed (2219 files) |
| axiom audit | `scripts/check_axioms.sh` | passed (45727 declarations) |
| CI self-tests (rule 12, `ci.yml` changed) | `scripts/test_ci_local.sh`, `test_docs_only.sh`, `test_gate_merge.sh`, `test_preflight.sh` | §11.5 |

### 11.4 A control that is not one

R-F without `hab` (no excluded point between `a` and `b`) was planned as a statement-check control (§9.5 said "false
across an excluded point"). It is not used: with chains for every non-real pair, Rioboo's `θ_R` is continuous through
excluded points, and at an excluded point where the integrand is analytic the log terms combine analytically
(A6c-K's `Σ c·ord = 0`), so `F − G_ℝ(θ_R)` should not jump. The statement is then expected to be **true**: it is the
exact-definite-integral stage's content, not a false perturbation (checklist item 12). The script's docstring records
this. §9.5's other planned controls are in the script.

### 11.5 CI self-tests (rule 12: `ci.yml` changed)

`scripts/test_ci_local.sh` ("test_ci_local: all cases ok", 8 min 59 s), `scripts/test_docs_only.sh` (1.6 s),
`scripts/test_gate_merge.sh` (6 min 13 s), `scripts/test_preflight.sh` (3 min 11 s): all exit 0.

### 11.6 Size

1,414 lines added (`Risch` 635, `Test` 599, script 173, `ci.yml`/`fullsuite.sh` 5, lemma map 2), against the estimate
1,540–2,890 and the stop rule 3,320.

## 12. Rioboo step 2 (R2): built on branch `adr69-r2-build`, not merged; a scope correction

**Status:** built (no `sorry`), **not merged**: the checker is trust base, and the lead asked for its diff before any
merge. One finding changes the design's §10.1 and needs a decision first (§12.3).

### 12.1 What is built (`Risch/Analytic/RiobooCheck.lean`, 671 lines; `Test/Adr69R2.lean`, 101 lines)

- **Certificate language:** `ChainW` (a `LogToAtan` derivation with its data), `RootW` (`S`'s coefficients as
  polynomials in `x`, `R`'s roots in `ℚ(i)` as pairs, one chain per root), `RiobooCert` (`v` and the log arguments as
  quotients of polynomials, the root sums' witnesses, an open interval `(l, u)`, a subdivision of `[l, u]`, a
  precision).
- **Checkers:** `checkChain` (products compared, no gcd), `checkRoots` (exact `ℚ(i)` evaluation, distinct, as many as
  `deg R`), `noRootOn` (ADR 0026's `evalIAt` on `[pᵢ, pᵢ₊₁]`), `checkRootW`, `checkRioboo` (witnesses equal the run's
  own elements in `Lvl n`, roots and chains, `l < a, b < u`, the subdivision, and on every piece: no listed polynomial
  vanishes and `e`'s conditions hold, by `checkRealAt`).
- **Soundness, all proved:** `checkChain_sound` (accepted ⇒ `RiobooChain` of the images in `ℝ[X]`),
  `checkRoots_sound` (accepted ⇒ `rootsC rs` is exactly the listed `a + bi`), `noRootOn_sound`, and **R2-I
  `integrateExpr_definite`**: `integrateExpr e = integral c`, `checkRioboo e c cert a b = true` ⇒
  `∫_a^b realValAt · e = G_ℝ(θ_R)(b) − G_ℝ(θ_R)(a)`, with every representative and `θ_R = −Σ arctan P` read off the
  certificate (via R1's `realForm_rioboo_integral` with `J = (l, u)`, `Z = ∅`).
- **Tests:** the honest certificate for Bronstein's (2.14) on `integrateExpr`'s own answer is accepted (512 uniform
  pieces of `[1/2, 5/2]`; the interval evaluator's overestimation near the denominator's minimum, about 0.7 at
  `x ≈ 1.65`, needs pieces of width about 1/256); 10 forgeries are refused (a root listed twice, a non-root, a wrong
  coefficient witness, a chain step with `G = 0`, a broken chain identity, a quotient witness off by a constant, a
  subdivision with a gap, points not increasing, an endpoint outside `(l, u)`, and `v = 0/x`, honest as an element,
  whose denominator vanishes at `0 ∈ [l, u]`, with the same interval accepted for the honest `v`); `bronstein_definite`
  (R2-I on the run, the checker's answer pinned by `#guard`).

### 12.2 Not yet done

Mutation (meaningful here: the forgeries' `#guard`s can catch checker mutants), statement-check rows and pins for the
checker, lemma-map rows, the producer and the corpus measurement (decision (3)), preflight and the gate. These wait for
§12.3.

### 12.3 The scope correction (for the lead)

§10.1 said the scope (`o.n = 0`, roots in `ℚ(i)`) covers "9 of the 19 non-real-pair `integrateExpr` answers". **That
was wrong.** The 9 (R-exp-81, -1048, -1066, -1076, -1085, -1095, -1128, -1202; R-log-274) are towers with `n = 1`
(`corpus/explog_expr_results.json`; e.g. `eˣ/(e²ˣ + 1)` and `1/(x·(log²x + 1))`): their `S` is a polynomial in the
generator `t = eˣ` or `log x`, not in `x`. The checker as built requires `S`'s coefficients to be polynomials in `x`, so
its corpus reach is **0 of 19**; it reaches rational integrands such as Bronstein's example only.

**The natural extension** (R-A already takes a continuous inner map `g`): witnesses that are polynomials in **one
element `θ` of the tower** named by its index in the run's `o.vals` (e.g. `θ = eˣ`), with `g(x) = realValAt x` of the
corresponding subterm. `IsRep` gives `φ θ` = that subterm's germ; the no-root checks become interval evaluations of
`Σ cₖ·(subterm)ᵏ`, which ADR 0026's evaluator encloses (`exp`, `log`); the chain is checked over `ℚ[T]` unchanged.
Estimate 400–700 more lines (library 250–450, tests 150–250). It changes the certificate language beyond §10 as
signed off, so it is the lead's decision.

## 13. Amendment to §10 (the lead, 2026-12-15): one tower generator; R2 finished; the checker's diff for sign-off

### 13.1 The lead's decision, verbatim

```
Extend step 2's certificate to polynomials in one tower generator (named
by index, read as that subterm's real function), as an amendment to §10
(+400–700). The checker must verify the generator's real function is
defined and continuous on [a, b] (e.g. x > 0 for log x), not assume it.
Also report why the other 10 of the 19 complex-pair answers are out of
reach (roots outside ℚ(i)? algebraic?), and what the number-field
extension would add. Then finish step 2 and bring the checker's diff for
sign-off.
```

### 13.2 The amendment as built

- **The generator** (`RiobooCert.gen : Option ℕ`): `none` is `x`; `some k` names the `k`-th entry of the run's
  representation `o.vals`, whose element `θ` (`genElt`) the witnesses are read at and whose subterm `genExpr` is
  read as the real function `g(t) = realValAt t (genExpr …)`. `checkGen` checks `k < vals.length` and that the entry's
  subterm index is in range.
- **Defined and continuous, verified:** on every piece of the subdivision of `[l, u]` (`l < a, b < u`) the checker
  runs `checkRealAt` on the **generator's own conditions** (`genExpr`'s, e.g. `0 < x` for `log x`), as well as `e`'s.
  The proof uses this check: `gen_germ` gets from it, by `cval_toK_real`, an analytic `G` with `G = g` near every
  point of `(l, u)`, hence `g`'s continuity there. (Since the generator is a subterm of `e`, its conditions are among
  `e`'s, so no forgery separates the two checks; mutant C12 is caught by the proof.)
- **Witnesses** are polynomials in `θ` (`polyIn`), checked against the run's own `S` coefficients, `v` and log
  arguments; the no-root checks are interval evaluations of `Σ cₖ·(genExpr)ᵏ` (`polyE q s`), which ADR 0026's
  evaluator encloses (`exp`, `log`).
- **R-F′ `realForm_rioboo_integral_comp`** (new library statement, in the diff): R-F with `S_α = A(g t) + iB(g t)` for a
  map `g` continuous on `J`, arguments `−Σ arctan P(g t)`. Proved as R-F, through R-A with the inner map. R1's signed
  R-F is unchanged.
- **R2-I `integrateExpr_definite`** now takes `o.vals` and reads every representative and argument at `g`.

### 13.3 The checker's diff (for sign-off before merging)

`git diff origin/main..origin/adr69-r2-build` (after R1's merge; until then `origin/adr69-r1-build..`): **1,207 lines
added**, 1 deleted.

| file | lines | what |
|---|---|---|
| `Risch/Analytic/RiobooCheck.lean` | 832 (new) | certificate language (`ChainW`, `RootW`, `RiobooCert`), checkers (`checkChain`, `checkRoots`, `noRootOn`, `checkGen`, `checkSubdiv`, `checkRootW`, `checkRioboo`), their soundness (`checkChain_sound`, `checkRoots_sound`, `noRootOn_sound`), R-F′, R2-I, helpers |
| `Risch.lean` | +1 | import |
| `Test/Adr69R2.lean` | 178 (new) | honest certificates (Bronstein's (2.14), `eˣ/(e²ˣ + 1)`, `1/(x(log²x + 1))`); 18 forgeries refused; `bronstein_definite`, `exp_definite` |
| `Test/Adr69Statements.lean` | +158 | the checker's definitions pinned by body; copies of the five R2 statements |
| `scripts/test_adr69_statements.py` | +38 −1 | 11 rows, 9 path pins (rows only; logic unchanged) |
| `notes/lemma-map.md` | +1 | RISCH-0069-3 |

**Trust base**: `RiobooCheck.lean`'s checker and certificate language (new; no existing checker or signed-off
definition changes), and the new statement-check rows.

### 13.4 Checks (as run)

| check | result |
|---|---|
| `lake env lean` on `RiobooCheck.lean`, `Test/Adr69R2.lean` | no errors, no warnings, no `sorry`; every `#guard` passes; `#print axioms`: R2-I, R-F′, the three soundness theorems and both path tests `[propext, Classical.choice, Quot.sound]` |
| statement check `python3 scripts/test_adr69_statements.py` | "2 positive, 25 negative controls; path-test statement check passed (17 statements and #guards), 3 negative controls", rc 0 |
| mutation (`mutants-r2.json`, the checker, tests `Test/Adr69R2.lean`) | exit 0; **14 of 14 caught**, 10 by the forgeries' `#guard`s (C2 Bézout, C4 distinctness, C5 root test, C6 coefficient witnesses, C7 `v`'s witness, C8 `l < a, b < u`, C9 subdivision, C10 no-root checks, C11 `checkGen`, C13 `noRootOn`); 4 by proofs only, each for a stated reason: C1 (`div` without `B ≠ 0`) and C3 (`step` without `G ≠ 0`) are not exploitable given the other identities; C12 (the generator's conditions) is implied by `e`'s; C14 (strictly increasing points) is needed by the proof, not for soundness (any path from `l` to `u` covers `[l, u]`) |
| `lake build`, imports, lemma map, axiom audit, preflight | §13.7 |

Four forgeries were sharpened during the mutation run so that each is refused by one check alone (checklist item 12):
a root listed twice **with valid chains**, a non-root (`i`) **with a valid chain**, a chain step with every identity
but Bézout's (`C = 0`, `D = 1`, `G = 1`, `P = A`: a wrong closed form), and a generator index out of range on the
rational example (which would read `θ = x` and `subterms[0]`). The first versions were refused by other checks.

### 13.5 Corpus measurement (decision (3); `CorpusR2.lean`, `corpus-r2.out`)

The 19 non-real-pair `integrateExpr` answers, each run through `integrateExpr`, an untrusted producer (generator
search over `o.vals`, witnesses in the top generator, roots of `R` in `ℚ(i)`, chains by extended Euclid, uniform
subdivisions tried at 16, 64, 256, 1024 pieces) and `checkRioboo`:

- **Accepted: 9 of 19**, all at 16 pieces: R-exp-81, -1048, -1066, -1076, -1085 (`x·e^{x²}/(e^{2x²} + 1)`: the `x` factor does
  not enter `S`), -1095, -1128 (a two-level tower, generator `e^{eˣ}`), -1202, R-log-274. These are exactly the 9 the A6
  scoping report listed with roots in `ℚ(i)`.
- **Out of reach: 10**, from the runs' own certificates (not sympy's):

| entry | integrand | run's `R` | roots | other obstacle |
|---|---|---|---|---|
| R-exp-803 | `1/(e^{2x} + 3eˣ + 3)` | `Z² + Z/3 + 1/9` | `ℚ(√−3)` | `v` mixes `x` and `eˣ` |
| R-log-166 | `log(x² + x + 1)` | `Z² − Z + 1` | `ℚ(√−3)` | `v`, `S` mix `x` and the log |
| R-log-278 | `1/(x(3 log³(6x) + 2))` | `Z³ − 1/324` | one real cube root, two complex: degree-6 splitting field | — |
| R-log-484 | `log(x³ + x)` | `Z² + 1` | `ℚ(i)` | `v`, `S` mix `x` and the log |
| R-log-511 | `1/(x log²(7x) + x log(7x) + x)` | `Z² + 1/3` | `ℚ(√−3)` | — |
| R-log-513 | (see `CorpusR2.lean`) | `Z² − Z + 1/3` | `ℚ(√−3)` | — |
| R-log-514 | | `Z² − Z + 1/3` | `ℚ(√−3)` | — |
| R-log-515 | | `Z² + Z + 1` | `ℚ(√−3)` | a log argument mixes `x` and the log |
| R-log-532 | `log((1 − (x−1)²)/((x−1)² + 1))/x²` | `Z² + Z + 1/2` | `ℚ(i)` | `v`, `S`, log arguments mix `x` and the log |
| R-log-537 | `log((1 − x²)/(x² + 1))/(x + 1)²` | `Z² + Z + 1/2` | `ℚ(i)` | the same |

  The A6 scoping report had classified R-log-484, -532, -537 as roots outside `ℚ(i)` from sympy's `atan` output; the runs'
  own `R` have roots in `ℚ(i)`. Their obstacle is two variables, not the number field.

### 13.6 What further extensions would add

| extension | adds | entries | size (rough) |
|---|---|---|---|
| **quadratic number fields** `ℚ(√−d)` for roots (`d = 3` here): roots as `a + b√d·i`, `A + iB = S(α)` with `B = √d·B′`, chains over `ℚ(√d)[T]` mapped into `ℝ[X]` (a pair arithmetic with one real embedding, or ADR 0033's `NF P`); trust base | roots outside `ℚ(i)` with one generator | +3 (R-log-511, -513, -514) | 500–900 |
| **several generators** (witnesses in `x` and the named generators, multivariate; the no-root checks on the composed expressions): trust base | two-variable `v`, `S`, log arguments | +3 (R-log-484, -532, -537) | 400–800 |
| both | | +3 more (R-exp-803, R-log-166, -515): **18 of 19** | 900–1,700 |
| cubic and higher fields (R-log-278: a real irrational root and a complex pair in a degree-6 field) | real algebraic `α` (enclosures of `α` in the interval checks) and non-quadratic fields | +1 | not estimated |

### 13.7 Final checks before the sign-off request

| check | result |
|---|---|
| `lake build` | Build completed successfully (6268 jobs) |
| `python3 scripts/check_imports.py` | passed (2220 files) |
| `python3 scripts/check_lemma_map.py` | passed (454 proved rows, 0 warnings) |
| `scripts/check_axioms.sh` | passed (45903 declarations) |
| `scripts/ci_local/preflight.sh` | passed |

**Not merged.** R2's branch is `adr69-r2-build` (from `adr69-r1-build`); after the lead's sign-off of the checker's diff,
it is merged into `main` (after R1) and gated.

## 14. Sign-off of R2 (the lead, 2026-12-15), and the later list

```
Checker diff on adr69-r2-build signed off (ADR 0069 §13.3: certificate
language, checker, R-F′, integrateExpr_definite). Merge through the gate
after R1 lands. Record the extensions (quadratic fields, several
generators, the cubic case) with their sizes in ADR 0069's later list;
not now. After that, A6d-1b next as planned.
```

**Recorded:** R1 landed (`b7f1099c`, record `69efcd3f`); R2 goes through the gate next. Then A6d-1b (§3).

### 14.1 Later (not scheduled; each needs the lead's decision and its own design)

| item | what | adds (corpus, §13.5) | size (rough) | notes |
|---|---|---|---|---|
| R2-Q | roots in quadratic number fields `ℚ(√−d)`: roots `a + b√d·i`, chains over `ℚ(√d)[T]` mapped into `ℝ[X]`; trust base | +3 (R-log-511, -513, -514) | 500–900 | ADR 0033's `NF P`, or a pair arithmetic with one real embedding |
| R2-G | witnesses in several generators (`x` and the named generators; multivariate no-root checks on the composed expressions); trust base | +3 (R-log-484, -532, -537) | 400–800 | |
| R2-Q + R2-G | both | +3 more (R-exp-803, R-log-166, -515): 18 of 19 | 900–1,700 | |
| R2-C | cubic and higher fields (R-log-278: a real irrational root and a complex pair in a degree-6 field); real algebraic `α` in the interval checks | +1 | not estimated | needs its own design |
| exact definite integrals across excluded points | R-F without the no-excluded-point clause (§11.4: expected true with chains), and root location (Sturm with witnesses, §10.2 (iii)) to locate the excluded points | — | not estimated | after A6d-1b (§8) |

## 15. Stage A6d-1b: draft v1 (2026-12-15), for sign-off

Draft: `notes/research/analytic-model/adr69/DraftA6d1b.lean` (branch `adr69-a6d1b`). It type-checks against `main`'s Lean
tree (with R1); its `sorry`s are the four library statements and one control; the path tests `cos_floor`,
`cos_period`, `cos_chart_value` and the `oddSign` tests are proved from the statements.

### 15.1 What changed since §3

- **`P` is now explicit through R1.** §3 said `P` needs a root-location witness unless Rioboo's chains are available.
  With R1's chains, `θ_R = −Σ arctan Pₖ` has limits at `±∞` read off each `Pₖ`'s degree parity and leading coefficient
  (`arctan → ±π/2`), so `P = π·Σ_α Im α·Σ_k oddSign Pₖ`. The log and `v` terms contribute nothing to `P`: their
  `log|t|` parts must cancel (the total converges) and their constant parts agree at `±∞`.
- **The definite integral is exact for every `a`, `b`.** `F` is one antiderivative on all of `ℝ`, so
  `∫_a^b e = F b − F a` with no lattice term and no excluded point: §5's (c1), here, not later.
- **`H` is any antiderivative of `e_t` on `ℝ_t`.** It exists by the fundamental theorem (`e_t` is continuous on `ℝ` when
  its conditions hold), and A6c-R∃ or R1's real form gives one in closed form; A6d-1b-T takes it as a hypothesis.

### 15.2 Definitions for sign-off

- **D-FF `floorForm H Lm P q x`** `= (if cos(qx/2) = 0 then Lm else H(tan(qx/2))) + P·⌊(qx + π)/(2π)⌋`: at a chart point
  the value is `Lm + P·⌊…⌋`, the limit from both sides (`H(tan) → H(−∞)` from the right; the floor steps there).
- **D-OS `oddSign P`** `= if Odd (natDegree P) then sign(leadingCoeff P) else 0`.

### 15.3 Statements for sign-off

- **A6d-1b-G `floorForm_hasDerivAt`** (real analysis only): for `q > 0`, `H′ = h` on `ℝ`, `H → Lm` at `−∞` and `→ Lp` at
  `+∞`, `f` continuous with `f x = h(tan(qx/2))·(q/2)(1 + tan²(qx/2))` off the chart points:
  `HasDerivAt (floorForm H Lm (Lp − Lm) q) (f x) x` for **every** `x`.
- **A6d-1b-L `tendsto_of_bound`**: `H′ = h`, `h` continuous, `|h t| ≤ M/(1 + t²)` ⇒ limits at `±∞` exist.
- **A6d-1b-T `trig_floor`** (A6d-1a's class: `direct`, `o.n = 0`): with `q > 0`, `KHypsK` at every real point,
  `e_t`'s conditions on all of `ℝ_t`, and any `H` with `H′ = realValAt · p.et` on `ℝ_t`: limits `Lm`, `Lp` exist;
  `floorForm H Lm (Lp − Lm) q` is an antiderivative of `Re e` on all of `ℝ`; `∫_a^b Re e = F b − F a` for all `a`, `b`;
  the integral over any period `[x₀, x₀ + 2π/q]` is `Lp − Lm`.
- **A6d-1b-P `trig_period_rioboo`**: with R-F's hypotheses on `J = ℝ`, no excluded point, and
  `|realValAt t e| ≤ M/(1 + t²)`: the real form with Rioboo's arguments has limits, and
  `Lp − Lm = π·Σ_rs Σ_{α ∈ rootsC rs} Im α·Σ_{P ∈ Ps} oddSign P`.

### 15.4 Proof plan

- A6d-1b-G: off the chart points the chain rule (`tauq_real`'s derivative, `HasDerivAt.comp`) and `hpull`, the floor
  being locally constant there; at a chart point `x_k = (2k + 1)π/q`, `hasDerivAt_of_hasDerivAt_of_ne` (Mathlib) from the
  derivative on both sides and the continuity of `F` at `x_k`: `tan(qx/2) → +∞` from the left (`H → Lp`, floor `k`) and
  `→ −∞` from the right (`H → Lm`, floor `k + 1`), with `Lp + P·k = Lm + P·(k + 1)`; `f` continuous gives the derivative's
  continuity. 250–450.
- A6d-1b-L: `MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi` and `…_Iic`, with integrability from the
  bound (`1/(1 + t²)` integrable). 100–200.
- A6d-1b-T: the bound `|e_t(t)| ≤ (2/q)·sup|Re e|/(1 + t²)` from A6d-1a's `trig_pullback` and the periodicity and
  continuity of `Re e` (`e` analytic at every real point); then G and L; the definite integral by
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`; the period by evaluating `F` at `x₀` and `x₀ + 2π/q` (the floor
  steps by exactly 1). 250–450.
- A6d-1b-P: R-F's representatives on `ℝ`; limits of `log|U|`, `log|S|` and `Re V` at `±∞` (rational functions; the
  `log|t|` coefficients cancel because the total converges); `arctan(Pₖ(t)) → ±π/2` by `Polynomial.tendsto_atTop_of_leadingCoeff_nonneg`
  and its siblings. 300–600.

### 15.5 Tests and path tests

- **In the draft, proved from the statements:** `cos_floor` (`∫ dx/(2 + cos x)`: `H(t) = (2/√3)·arctan(t/√3)`,
  `Lm = −π/√3`, `Lp = π/√3`: `floorForm` is an antiderivative of `1/(2 + cos x)` on all of `ℝ`, via A6d-1b-G),
  `cos_period` (`∫_0^{2π} 1/(2 + cos x) = 2π/√3`, against the naive `H(tan 2π/2) − H(tan 0) = 0`), `cos_chart_value`
  (`F(π) = π/√3`, the two-sided limit), `oddSign_X`, `oddSign_neg_X`, `oddSign_X_sq`.
- **At the build:** `cos_naive_jump` (`H ∘ tan` alone is not continuous at `π`: the classical wrong answer); the
  composed path test on the run (A6d-1a's kernel run of `1/(2 + cos x)` in `Test/Kernel/Adr66Trig.lean`, 37 s, 9.2 GB,
  fits) with `H` the run's real form with Rioboo's arguments (chain over `ℝ`: `(t, √3)`, `div`), and A6d-1b-P's `P` on it;
  the statement check and controls.

### 15.6 Pre-sign-off checklist

1. **Rule 9c.** No new witness: `H` is any antiderivative (∀), the chains are R1's hypotheses; `q`, `p.et` come from the
   run (`toTrig`).
2. **Degenerate settings.** `q < 0`: excluded (`hq`; the floor reverses; a row of §3). `e` not defined somewhere on `ℝ`:
   outside A6d-1b-T's hypotheses (A6d-1a's interval form applies). `P = 0` (an integrand with zero mean over a period, e.g.
   `cos x/(2 + sin x)`): the floor term vanishes, `F = H ∘ tan` extended continuously; fine. `H` constant: `e = 0`. A chart point
   at `x = 0`: impossible (`cos 0 = 1`). Constant `Pₖ`: `oddSign = 0` (degree 0 is even), `arctan` constant.
3. **Honest inputs.** `cos_floor`, `cos_period`, `cos_chart_value`.
4. **No unstated signatures.** The four statements; helpers proof-internal.
5. **Path coverage.** The trig `direct` answers with `e` defined on `ℝ` (A6d-1a's class); the routed trig answers are
   A6d-2 (after A6e).
6. **Stand-ins.** The run-level path test's answer pinned by A6d-1a's kernel run (not a stand-in if it fits, as there).
7. **Failure sites** (§15.7).
8. **Mutation** (§15.8).
10. **Non-vacuity.** `H` exists (FTC); `cos_floor` meets A6d-1b-G's hypotheses.
12. **Controls non-vacuous.** `cos_period`'s naive value `0 ≠ 2π/√3`; `cos_naive_jump` is a false continuity claim.

### 15.7 Failure-site table

| failure site | excluded by |
|---|---|
| a chart point (`tan` undefined; `H ∘ tan` jumps) | `floorForm_hasDerivAt` (the floor term and the chart value) |
| `H` without limits at `±∞` | `tendsto_of_bound` |
| `e` undefined somewhere on `ℝ` | `trig_floor` (hypotheses hk, hcond) |
| `q ≤ 0` | `trig_floor` (hypothesis hq) |
| the period not read from the certificate | `trig_period_rioboo` |
| an even-degree `arctan` argument counted | `trig_period_rioboo` (`oddSign`) |

### 15.8 Mutation

`mutate_common.py notes/research/analytic-model/adr69/mutants-a6d1b.json` (proofs on): exit 0, **5 of 5 caught**: F1 floor
offset `−π`, F2 chart value `Lm + P`, F3 half the step, F4 period `π`, F5 `oddSign` counting even degrees (F5 survived
the first run; the `oddSign` tests were added and catch it).

### 15.9 Size and stop rule

| piece | lines |
|---|---|
| D-FF, D-OS, A6d-1b-G | 300–500 |
| A6d-1b-L | 100–200 |
| A6d-1b-T | 250–450 |
| A6d-1b-P | 300–600 |
| tests (closed forms, controls, the kernel path test) | 400–700 |
| statement check and script rows | 350–500 |
| **A6d-1b** | **1,700–2,950** |

§3's 1,400–2,400 did not include A6d-1b-P (the explicit period through R1). **Stop rule (upper + 15%): 3,390.**

### 15.10 Sign-off

Lead, 2026-12-15, verbatim: "A6d-1b signed off: floorForm and oddSign, and the four statements as in the draft; stop
rule 3,390. Build it after R2 lands (docs-merge §15 first as planned)."

## 16. Stage A6d-1b: build log (2026-12-15)

Built on branch `adr69-a6d1b-build` as signed off (§15.10): D-FF `floorForm`, D-OS `oddSign` and the four statements
A6d-1b-G/L/T/P, verbatim from the draft (compared by script: the six texts match). No `sorry`.

### 16.1 Files and sizes

| file | lines | content |
|---|---|---|
| `Risch/Analytic/FloorForm.lean` | 768 | D-FF, D-OS; A6d-1b-G, L, T, P and their helpers |
| `Test/Adr69A6d1b.lean` | 148 | `cos_floor`, `cos_naive_jump`, `cos_period`, `cos_chart_value`, `oddSign_X`, `oddSign_neg_X`, `oddSign_X_sq` |
| `Test/Kernel/Adr66Trig.lean` | +154 | the composed path test `path_floor_period` on the run |
| `Test/Adr69Statements.lean`, `scripts/test_adr69_statements.py` | +114 | pins, copies, 12 controls, 8 path pins |
| `Risch.lean`, `notes/lemma-map.md` | +2 | the import; RISCH-0069-4 |
| **total** | **1,186** (1,356 with the notes: mutation spec and output, statement-check output, the row script) | stop rule 3,390 (§15.9) |

### 16.2 Proofs, and where they differ from the plan (§15.4)

- **A6d-1b-G.** As planned. Mathlib's `hasDerivAt_of_hasDerivAt_of_ne` asks for the derivative on a whole punctured
  neighbourhood in its own form; a local version `hasDerivAt_of_eventually_ne` (from
  `hasDerivWithinAt_Ici_of_tendsto_deriv` and `…_Iic_…`) takes `∀ᶠ y in 𝓝[≠] x`. Chart points are where
  `(qx + π)/(2π) ∈ ℤ` (`cos_eq_zero_iff_floorArg`); off them the floor is locally constant (`floor_eventually`); at one,
  the one-sided limits come from `Real.tendsto_tan_pi_div_two` / `…_neg_…` and `Real.tan_periodic`.
- **A6d-1b-L.** As planned (`integrable_inv_one_add_sq`, `MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`
  / `…_Iic`).
- **A6d-1b-T.** As planned; the bound `|e_t(t)| ≤ (2/q)·C/(1 + t²)` uses `C = sup |Re e|` on `[−π/q, π/q]` and the point
  `x = 2·arctan(t)/q` (so no periodicity argument is needed). The period step uses `floorForm_period` (the floor steps by
  exactly 1 over `2π/q`).
- **A6d-1b-P.** Different route from §15.4, same statement. The limits exist because R-F on `ℝ` (no excluded point)
  makes `G_ℝ(b) − G_ℝ(a) = ∫_a^b e_t`, and `e_t` is integrable by the bound; so `Lp − Lm = lim (G_ℝ(t) − G_ℝ(−t))`.
  In that symmetric difference: each `log‖U(t)‖ − log‖U(−t)‖` and `log‖S(t)‖ − log‖S(−t)‖` tends to `0` (on `ℚ(x)` every
  representative is a rational function off finitely many points: `lvl0_rat`, `rootArg_rat`, `realRep_ratC`; and
  `‖N(t)‖/‖N(−t)‖ → 1` for a polynomial, `tendsto_log_norm_sub`); each `arctan Pₖ(t) − arctan Pₖ(−t)` tends to
  `π·oddSign Pₖ` (`tendsto_arctan_sub`); so `Re V(t) − Re V(−t)` converges, and for a rational `V` that limit is `0`
  (`rat_re_odd_limit`: the polynomial part's odd real part is a polynomial with a limit, hence constant, hence `0`).
  This replaces the plan's "the `log|t|` coefficients cancel" by a cancellation that needs no coefficient bookkeeping.
- **Helpers.** Untrusted, used only inside proofs; no statement depends on them: `hasDerivAt_of_eventually_ne`,
  `floorArg`, `cos_eq_zero_iff_floorArg`, `floor_eventually`, `floorForm_period`, `tendsto_eval_div_pow`,
  `eventually_eval_ne(_top/_neg)`, `tendsto_log_norm_sub`, `tendsto_log_norm_rat`, `tendsto_arctan_poly`,
  `tendsto_arctan_sub`, `tendsto_list_sum_sub`, `tendsto_finset_sum_sub`, `RatC` (with `ratC_const`, `RatC.add`,
  `RatC.mul`, `ratC_sum`, `ratC_ratFnC`), `lvl0_rat`, `rootArg_rat`, `realRep_ratC`, `rePoly`, `eval_rePoly`,
  `tendsto_mod_div`, `rat_re_odd_limit`. `RatC` and `rePoly` are definitions, but only proof-internal ones (none
  appears in a signed statement).

### 16.3 Tests

- `Test/Adr69A6d1b.lean`: the draft's tests unchanged, and `cos_naive_jump` (the draft's `sorry`) proved: `H ∘ tan` alone
  has one-sided limits `±π/√3` at `π`, so it is not continuous there.
- **Composed path test** `path_floor_period` (§15.5), appended to `Test/Kernel/Adr66Trig.lean` so that it reuses that
  file's kernel run (`ctlT_ok`) instead of adding a second 9 GB one: on `routeTrig3`'s certificate for `1/(2 + cos x)`,
  with R1's chains for `S(α) = t + 3α` (one `div` step each), A6d-1b-P gives `Lp − Lm = π·Σ Im α·Σ oddSign Pₖ`, which is
  `2π/√3` (`period_val`); A6d-1b-T, with `H = G_ℝ` (an antiderivative by R-F on `ℝ` and the fundamental theorem), gives
  `floorForm G_ℝ Lm (Lp − Lm) 1` as an antiderivative of `1/(2 + cos x)` on all of `ℝ` and every period integral
  `2π/√3`. No stand-in. The file: 36 s, 9.97 GB (`/usr/bin/time`, unlocked; its budgets are 300 s and 12,000 MB).
  ADR 0066's statement check, which pins that file's statements, re-run: passed (2 positive, 29 negative; path check
  55 statements and definitions, 4 negative).

### 16.4 Checks

All on the merged tree (`4cf9544b`, `main` with R2 and §15 merged in), 2026-12-15:

| command | output |
|---|---|
| `lake build` | `Build completed successfully (6279 jobs).` |
| `python3 scripts/check_imports.py` | `import check passed (2221 files under Risch/, all imported, none imports all of Mathlib)` |
| `python3 scripts/check_lemma_map.py` | `lemma-map check passed (455 proved rows, …, 1476 signed-off statements checked (2 exempt), 0 warnings, …)` |
| `scripts/check_axioms.sh` | `axiom audit passed (45988 declarations, 25 CompPoly bridge declarations)` |
| `python3 scripts/test_adr69_statements.py` | `passed (2 positive, 37 negative controls; path-test statement check passed (25 statements and #guards), 3 negative controls)` (R2's 25 controls and 17 path pins, and A6d-1b's 12 and 8) |
| `python3 scripts/test_adr66_statements.py` | `passed (2 positive, 29 negative controls; path-test statement check passed (55 statements and definitions), 4 negative controls)` |
| `lake env lean Test/Adr69A6d1b.lean`, `… Test/Kernel/Adr66Trig.lean` | exit 0; every `#print axioms` `[propext, Classical.choice, Quot.sound]` |
| `python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-a6d1b-build.json` | exit 0, proofs on: **9 of 9 caught** (F1–F5 of §15.8 on the library, and S1 G with `Lp` at the chart points, S2 P with `2π`, S3 T over half a period, S4 L with one limit) |
| `scripts/ci_local/preflight.sh` | `preflight: passed` |

No path under `Risch/Route/`, `Risch/Build/`, `Risch/Sqrt/` or `Risch/G0F/` changes (no route corpus run, `routecheck` skipped).

### 16.5 Trust base

Rows only, in the established pattern (logic unchanged; CLAUDE.md, "Checker scripts"), reported here:
`Test/Adr69Statements.lean` gains the pins of D-FF and D-OS and copies of the four statements;
`scripts/test_adr69_statements.py` gains 12 negative controls (3 pin perturbations, 8 false statements, 1 binder
change; each reason in the script) and 8 path pins (`Test/Adr69A6d1b.lean`'s seven tests, `path_floor_period`). The
rows are applied by `notes/research/analytic-model/adr69/stmt_a6d1b_apply.py`, so they were re-applied on top of R2's
rows at the merge.

## 17. The lead's plan after A6d-1b (2026-12-15), item 1 for sign-off, and item 2's measurement

### 17.1 The lead's plan, verbatim

```
Plan: (1) build item 1, improper ∫_ℝ in statement form, now (after
A6d-1b lands); alongside it, run the corpus measurement for item 2 (how
many intervals R2 currently refuses only because of points the extension
would allow) and report. (2) Then draft A6e-1 for sign-off. Item 2 only if
the measurement shows real reach; items 3–5 later (record them as such).
```

Items as proposed (chat, 2026-12-15): (1) improper `∫_ℝ`, statement form, 150–300; (1′) the same checked, +300–500,
trust base; (2) exact integrals across excluded points, 950–1,800; (3) R2-Q; (4) R2-G; (5) A6r-2 (ADR 0066 §5.3:
`(a, b)` algebraic, by number-field chains or Bronstein's generic form over `ℚ(u, v)` with a Nullstellensatz
witness; 1,100–2,500); (6) A6e-1.

### 17.2 Item 1: built on branch `adr69-impr`; statements for sign-off before merging

No new definitions. Three statements, in `Risch/Analytic/Improper.lean` (141 lines), all proved:

```lean
theorem integral_of_bound {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) (hc : Continuous h) {M : ℝ}
    (hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)) {Lm Lp : ℝ} (hm : Tendsto H atBot (𝓝 Lm)) (hp : Tendsto H atTop (𝓝 Lp)) :
    MeasureTheory.Integrable h ∧ ∫ t, h t = Lp - Lm

theorem integral_rioboo (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (ho : o.n = 0)
    (hcond : ∀ s : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (hbound : ∃ M, ∀ t, |realValAt t e| ≤ M / (1 + t ^ 2))
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ Set.univ), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ Set.univ), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (hV : RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (Set.univ \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s, U cu.2 s ≠ 0) (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s, S rs α s ≠ 0)
    (A B : RootSumX o.n → ℂ → ℝ[X]) (Ps : RootSumX o.n → ℂ → List ℝ[X])
    (hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (Ps rs α) ∧
      ∀ s, S rs α s = (((A rs α).eval s : ℝ) : ℂ) + (((B rs α).eval s : ℝ) : ℂ) * Complex.I) :
    MeasureTheory.Integrable (fun t => realValAt t e) ∧
      ∫ t, realValAt t e = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        α.im * ((Ps rs α).map oddSign).sum).sum

theorem trig_period_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (hcond : ∀ t : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t)
 :
    MeasureTheory.Integrable (fun t => realValAt t p.et) ∧
      ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et
```

- **Proofs.** I-G: integrability from the bound (`integrable_inv_one_add_sq`), then
  `MeasureTheory.integral_of_hasDerivAt_of_tendsto`. I-R: A6d-1b-P gives the limits and the value; `G_ℝ` is an
  antiderivative on `ℝ` (R-F with `Z = ∅` and the fundamental theorem); then I-G. I-T: `H = ∫₀ᵗ e_t`, A6d-1b-T for
  the period, the bound `|e_t| ≤ (2/q)·C/(1 + t²)` (A6d-1b-T's argument), then I-G.
- **Tests** (`Test/Adr69Improper.lean`): `arctan_improper` (`∫_ℝ 1/(1 + t²) = π` through I-G; Mathlib's
  `integral_univ_inv_one_add_sq` beside it), `cos_et_improper` (`∫_ℝ 2/(t² + 3) = 2π/√3`), `zero_bound` (the
  degenerate `M = 0`). **Composed path test** `path_improper` in `Test/Kernel/Adr66Trig.lean`, on `routeTrig3`'s run
  of `1/(2 + cos x)`: I-R gives `∫_ℝ e_t = 2π/√3` from R1's chains, I-T gives every period integral `= ∫_ℝ e_t`
  (file: 33 s, 9.99 GB; budgets 300 s, 12,000 MB).
- **Statement check** (rows only, logic unchanged; reported): copies of I-G, I-R, I-T; 6 negative controls (I-G
  without the bound: false by Fresnel's `H(t) = ∫₀ᵗ sin(s²) ds`, which has limits while `sin(t²)` has no Lebesgue
  integral, so the Bochner integral is `0`; I-G with `Lm − Lp`; I-R with `2π`; I-R counting every `arctan`; I-T over
  half a period; I-T with `pr` implicit); 4 path pins. Applied by
  `notes/research/analytic-model/adr69/stmt_impr_apply.py`. Result: 2 positive, 43 negative; path check 29, 3
  negative.
- **Mutation** (`mutants-impr.json`): exit 0, 4 of 4 caught (I-G with `Lm − Lp`, with `2·(Lp − Lm)`; I-R with `2π`;
  I-T over half a period).
- Lemma map: RISCH-0069-5.

### 17.3 Item 2: corpus measurement: no reach

The extension would stop checking for roots, on `[a, b]`, the polynomials whose zeros involve no argument term
(`V`'s denominator, the log arguments, `S_α` for real `α`), keeping `A_α² + B_α²` for non-real `α`. Measured on the
19 complex-pair answers (`notes/research/analytic-model/adr69/item2/`: `DumpItem2.lean` and its output; correctness
run):

| entries | the polynomials the extension drops | effect |
|---|---|---|
| R2's 9 accepted | none can vanish: `V`'s denominator is `1`, no logs, no real roots; the checked polynomials are `θ² + c`, `c > 0` | R2 already accepts every interval in the integrand's domain |
| R-exp-803, R-log-166, -278, -484, -511, -513, -514 (refused by the producer) | none can vanish (`V`'s denominator `1`, no logs) | none, even after R2-Q/R2-G |
| R-log-532, -537 | `V`'s denominator and the log argument vanish at `x = 0, 2` (resp. `±1`): the ends of the integrand's domain, where it is undefined | none |
| R-log-515 | the log argument `θ = log 3x` vanishes at `x = 1/3`, inside the domain, where the integrand is analytic | none: by the order count (the roots of `z² + z + 1` sum to `−1`, cancelling `log θ`'s order) both `S_α` vanish there too, a common zero of `A` and `B`, which the extension keeps excluded (inferred, not checked against the certificate's `S`) |

**Reach 0 of 19.** The reading behind item 2 is confirmed: in these answers, zeros of log arguments and poles of `V`
are where the integrand is singular; Rioboo's form breaks only at common zeros of `A_α` and `B_α` (ADR 0066 §5.2),
which stay excluded. Item 2 is not built (the lead's rule).

### 17.4 Later list (additions to §14.1)

| item | status |
|---|---|
| (1′) improper `∫_ℝ`, checked (a root bound plus R2's interval check on `[−R, R]`; trust base) | later; +300–500 |
| (2) exact integrals across excluded points | measured, no reach on the corpus (§17.3); not scheduled |
| (3) R2-Q, (4) R2-G | later (§14.1) |
| (5) A6r-2 (generic form over `ℚ(u, v)` with a Nullstellensatz witness; reaches R2-C's cubic case) | later; 1,100–2,500 |
| (6) A6e-1 | next: draft for sign-off after item 1 |

### 17.5 Sign-off of item 1 (the lead, 2026-12-15), verbatim

```
I-G, I-R and I-T signed off as in ADR 0069 §17.2. Run the gate, then
draft A6e-1 for sign-off.
```

## 18. Stage A6e-1: draft v1 (2026-12-15), for sign-off

Draft: `notes/research/analytic-model/adr69/DraftA6e1.lean` (branch `adr69-a6e1`). It type-checks against `main`
with item 1 (`adr69-impr`); its `sorry`s are the fifteen statements below; its ten tests are proved.

### 18.1 What the survey changed since §2

- **The generic core is not on `main` yet.** AC-2a-P's `algAnti_core` (`Coverage2.lean:768`) is specialized to
  `AlgInput`/`AlgAntider2` (`exclAlg`, `ContLogAlg`, `algAntiFn`, `algJumpLattice`). Its two ingredients are generic
  already: `cross_complex` (`:265`, the local crossing) and `cross_globalC` (`:143`, the gluing). So A6e-C states the
  generic core with its own definitions (D-L), and is proved from those two.
- **Log arguments can vanish identically.** A checked base certificate's log arguments are nonzero (`checkTowerIntegral`
  checks `cu.2 ≠ 0`), but a root-sum term `S_rs(α)` may be the zero element, and a HypB/HypK pair term `a ± b·Y` is
  zero when `P` is a constant square and `a = ∓b·√P`. A6c's statements carried the same issue as hypotheses
  (`hU0`, `hS0`). So the family statements take `hnz` (every log argument not identically zero near each point of
  `J`); the control `exclLF_zero_term` shows the excluded set is then all of `J`, so the core's discreteness fails
  without it.
- **The realization along a branch** is built at each `t ∈ J` in `ℂ(X, Y_t) ⊆ M t`, with `ev` the evaluation at `X`
  (AC-1's `Φ` through `Frac.toRFHom`) and `y` the germ of `Y`, as A8-R's `germReal` does for `AlgInput`
  (`BranchReal.lean:159`); for HypK, `evK` is the evaluation with coefficients through `σ`. Its `srcVal` is the germ of
  `hypSrcFn inp Y` (field operations commute with germs; division by an identically zero germ is `0` on both sides).
  Then A7's structure forms (`hyp_germ_struct` and its siblings, every realization) give the germ identity at every
  point of `J` off a discrete set, and the identity theorem gives `hid` at every point of `J`.

### 18.2 Definitions for sign-off

| name | definition |
|---|---|
| D-LT `LTerms` | `List (ℂ × (ℂ → ℂ))`: log terms `(c, U)` |
| D-LZ `exclLF V T J` | `{t ∈ J \| ¬ AnalyticAt V t ∨ ∃ (c, U) ∈ T, ¬ AnalyticAt U t ∨ U t = 0}` |
| D-LL `ContLogLF T J Z ℓ` | for each position `i`, `ℓ i` is continuous on `J \ Z` with `exp (ℓ i t) = Uᵢ t` there |
| D-LA `antiLF V T ℓ t` | `V t + Σᵢ cᵢ·ℓ i t` |
| D-LΛ `jumpLF T` | `AddSubgroup.closure {2πi·c \| (c, U) ∈ T}` |
| D-F0 `lvlFn a` | AC-1's `ratFnC` of a level-0 element (numerator over denominator of its `RatFunc`) |
| D-FK `lvlKFn σ a` | a level-0 element over `k`, numerator over denominator, coefficients through `σ : k →+* ℂ` |
| D-FR `rootFn rs α` | `Σ_k lvlFn(S_k)·α^k` (A5a's `rootArg` along `z`) |
| D-FB `baseTerms c` | the base certificate's log terms and root-sum terms as functions (AC-2b's `certTerms` along `z`) |
| D-HB `HypAlong P J Y` | `∀ t ∈ J, AnalyticAt Y t ∧ ∀ᶠ z in 𝓝 t, Y z² = lvlFn P z` |
| D-HS `hypSrcFn inp Y z` | `inp.src.eval z (Y z) (fun _ => 0)` (`srcVal` along `Y`) |
| D-HF `hypV`, `hypTerms`; `hypBV`, `hypBTerms`; `hypKV σ`, `hypKTerms σ` | A7's D-AH, D-AB, D-AK as log forms: `V = v + odd·Y` (resp. `w·Y`, `σ(w)·Y`), terms = `baseTerms` and, for HypB/HypK, each nonzero log term `l` as two terms `(c, a + bY)` and `(−c, a − bY)` |
| `FormB J g V T` | A6e-C's conclusion as one proposition (shortens the six headlines) |

### 18.3 Statements for sign-off

- **A6e-C `logForm_along`** (the generic core): `J` open preconnected; `g` analytic on `J`; `V` and the log arguments
  meromorphic at every point of `J`, the log arguments of order `≠ ⊤`; `g = V′ + Σ cᵢ·Uᵢ′/Uᵢ` on a punctured
  neighbourhood of every point. Then `exclLF V T J` is closed and discrete in `J`; some `F` is an antiderivative of `g` on
  all of `J`; for every `ℓ` with `ContLogLF`, `F − antiLF V T ℓ` is locally constant on `J \ Z` with changes in
  `jumpLF T`.
- **A6e-CE `contLogLF_exists`** (non-vacuity): on an open `J`, continuous logarithms exist for any `V`, `T`.
- **A6e-H/B/K `hyp_along`, `hypB_along`, `hypK_along`**: for the family's complete certificate `f`
  (`(rischHyp prod inp).fullCert = some f`, and alike), any open preconnected `J`, any `Y` with
  `HypAlong inp.P J Y`, the source integrand analytic on `J` (`hsrc`), and `hnz`: A6e-C's conclusion for
  `hypSrcFn inp Y` and the family's log form. HypK: **every** embedding `σ : ℚ(√d) →+* ℂ` (A7-K-S holds in every
  realization, so for both embeddings).
- **A6e-R** the six route headlines at `routeExpr6`, `FormB` for the route's input `nq.q.toHyp s` (normalized) or
  `p.toHyp s` (unnormalized): `hyp_along6`, `hypB_along6`, `hypK_along6`, `hyp_along6_base`, `hypB_along6_base`,
  `hypK_along6_base`; each from `routeExpr6_base_eq`, `routeExpr5_base_base_eq` and the routes' provenance
  (`routeExpr3_hyp` and its siblings), which give `r = rischHyp …`.
- **A6e-X** the siblings `hyp_bridge_evX`, `hyp_bridge_norm_evX`, `hypK_bridge_evX`, `hypK_bridge_norm_evX`: the
  bridges' existence halves with `R.ev (Lvl.x 0) = X` added (in `Risch/Analytic/`, by repeating the construction;
  `Risch/Route/` untouched: no `routecheck`, no route corpus run).
- **A6e-E `hyp_e_along`** (normalized Hyp): for `routeExpr6`'s `.hyp` answer, `J` open preconnected nonempty with
  ADR 0026's conditions for `e` at every point and `P` analytic and nonzero on `J`: some `Y` with `HypAlong` has the
  source integrand analytic on `J` and equal to `realValAt · e` there. With A6e-R this makes `realValAt · e`'s
  antiderivative the certificate's log form up to jumps in `jumpLF`.

### 18.4 Proof plan

- A6e-C: AC-2a's proof of `algAnti_core` with its data replaced by `(V, T)`: discreteness from meromorphy
  (non-analytic points and zeros are isolated, `meromorphicOrderAt ≠ ⊤`); `F` from `cross_globalC`, with
  `cross_complex` at each excluded point giving one-sided limits differing by `2πi·Σ kᵢ·cᵢ`; the derivative of
  `antiLF` off `Z` from `contLog_hasDerivAt`. A6e-CE: on each component of the open set `J \ Z` (an interval), a
  continuous logarithm of a continuous nonvanishing function (lifting through `exp`; AC-2a's `algLogs_core`).
- The realization along `Y` (D-HB): `hypGermReal` at each `t`, about 150–250 lines on `germReal`'s pattern; `y′ =
  P′/(2y)` keeps `ℂ(X, Y_t)` closed under the derivation; constants exactly `ℂ` (`M t`'s constants).
- A6e-H/B/K: at each `t ∈ J`, the structure form in `hypGermReal` at points `s` near `t` where every log argument is
  analytic and nonzero (log branches exist there; `hnz` makes these points cofinite near `t`), read as functions by
  `deriv_mk`, `logDeriv_mk`; the identity theorem extends it to a punctured neighbourhood of `t`; then A6e-C.
- A6e-R: provenance as in A7's `hyp_germ3`/`hyp_germ3_base`, lifted by `routeExpr6_base_eq`.
- A6e-X: the bridges' constructions with `exists_base`'s `ev (Lvl.x 0) = X` kept (60–100 lines each for the
  unnormalized ones; the normalized and HypK forms reuse them).
- A6e-E: at `t₀ ∈ J`, the sibling in the germ field at `t₀` (A6c's `valField_germ` and `KHyps`-free conditions) gives `y`
  with `y² = P` and `srcVal = e`'s germ; continue `y` along `J` (`P` analytic and nonzero on the interval, square
  roots continue); the identity theorem carries the equality along `J`; `realValAt t e` is the germ's value at real
  `t` (A6c's `integrand_continuousOn` and its germ reading).

### 18.5 Tests (in the draft, proved) and path tests (at the build)

- **Proved in the draft:** `jumpLF_nil` (no terms, `⊥`), `jumpLF_one` (`2πi·c` is in), `exclLF_id` (`log z` excludes
  `0`), `exclLF_pole` (`1/z` excludes `0`), `exclLF_none` (nothing excluded without a reason), `lvlFn_one`, `hypAlong_one` (`P = 1`, `Y = 1`),
  `hypAlong_zero_false` (`Y = 0` is no branch of `y² = 1`), and the control `exclLF_zero_term` (an identically zero log
  argument excludes all of `J`: why `hnz`).
- **At the build:** a closed-form test of A6e-C on `1/(1 + z²)` and `1/z` (lattice elements `2πi·(±i/2)` and `2πi`);
  A6e-H on `1/√(x² + 1)` with its explicit `log(x + √(x² + 1))`; the three families' **path tests** on A7's kernel runs
  (`Test/Kernel/Adr46Hyp.lean`, `…HypB.lean`, `…HypK.lean`: 17–29 s, 7–9 GB each), appended to those files (as
  A6d-1b's path test reused A6d-1a's run), with A7's recorded stand-ins (the router's dispatch and the literal input's
  agreement, pinned by `#guard`); statement-check rows (Test/Adr69Statements.lean, rows only).

### 18.6 Pre-sign-off checklist

1. **Rule 9c.** No witness is added. Every input is a run output (`f` from `fullCert`, the route's input), a
   universally quantified choice (`Y`, `σ`, `ℓ`), or problem data (`J`). The six headlines tie `f` to the run by
   provenance.
2. **Degenerate settings.** `J = ∅`: every clause vacuous (A6e-C holds; checked at the build as AC-2a-P did).
   Identically zero log argument: `hnz`; control `exclLF_zero_term`. `P` a constant square (HypB pair terms can
   vanish): `hnz`. `Y = 0`: not a branch (`hypAlong_zero_false`). No terms, entire `V`: nothing excluded
   (`exclLF_none`), lattice `⊥` (`jumpLF_nil`). A zero integrand: `F = V + const`. Characteristic `p`, zero
   derivation: not applicable (functions on `ℂ`). Witness degeneracy: none (no witnesses).
3. **Honest-input controls.** `exclLF_none`, `hypAlong_one`; at the build, the closed forms and the path tests.
4. **No unstated signatures.** Every stage has a statement above.
5. **Path coverage.** The six entry points are the six headlines; each family's path test flows through the run, the
   family statement and A6e-C.
6. **Stand-ins.** The path tests' dispatch and literal-input agreement, as A7's (recorded there); no new stand-in.
7. **Failure-site table** (§18.7): `python3 scripts/check_failure_sites.py notes/decisions/0069-analytic-a6e-and-jumps.md
   --section "18.7 Failure-site table" --draft notes/research/analytic-model/adr69/DraftA6e1.lean`: `failure-site check
   passed (8 rows, …)`.
8. **Mutation** (§18.8).
9. **Corpus reach.** 192 corpus answers outside trig go through these six entry points (A7's count, ADR 0046); A6e-1
   gives each a form-(b) statement under its hypotheses; the path tests cover one per family. No new answers.
10. **Non-vacuity.** A6e-CE (continuous logarithms exist) and A6e-E (a branch matching `e` exists); failure-site row
    "no realization exists".
11. **Routing.** No change.
12. **Negative controls non-vacuous.** `exclLF_zero_term`, `hypAlong_zero_false`: each fails for its own reason.
13. **ImplSound.** Not applicable (no implementations of questions).
14. **Statement check.** Rows in the existing `Test/Adr69Statements.lean` (no new script, `ci.yml` unchanged).

### 18.7 Failure-site table

| failure site | excluded by |
|---|---|
| a pole of `V` or of a log argument in `J` | `logForm_along` (the excluded set `exclLF`) |
| a log argument vanishing identically | `hyp_along` (hypothesis hnz), `exclLF_zero_term` |
| the source integrand singular in `J` | `hyp_along` (hypothesis hsrc) |
| `Y` not a branch of `y² = P` | `hyp_along` (hypothesis hY), `hypAlong_zero_false` |
| a log branch jumping across an excluded point | `logForm_along` (the lattice jumpLF) |
| one embedding of `ℚ(√d)` only | `hypK_along` (σ universally quantified) |
| the answer not tied to the run | `hyp_along6` (provenance) |
| no realization exists (non-vacuity) | `hyp_e_along`, `contLogLF_exists` |

### 18.8 Mutation

`python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-a6e1.json` (proofs on): exit 0, **6 of 6
caught**: E1 D-LZ without the zero clause (`exclLF_id`), E2 D-LZ ignoring `V` (`exclLF_pole`, added for it), E3 D-LΛ
without `2πi` and E6 D-LΛ always `⊥` (`jumpLF_one`), E4 D-HB with `Y² = −P` and E5 D-HB without the square
(`hypAlong_one`). Output: `mut-a6e1.out`.

### 18.9 Size and stop rule

| piece | lines |
|---|---|
| D-L and A6e-C, A6e-CE (AC-2a's argument generalized) | 300–550 |
| D-F, D-H (functions, branches, log forms) | 150–250 |
| `hypGermReal` (the realization along a branch; HypK's `evK`) | 250–450 |
| A6e-H/B/K (structure forms read as functions; identity theorem) | 250–450 |
| A6e-R, the six headlines | 100–200 |
| A6e-X, the four siblings | 150–400 |
| A6e-E | 200–400 |
| tests, closed forms, three path tests | 400–700 |
| statement check rows | 250–400 |
| **A6e-1** | **2,050–3,800** |

§2.4's 2,050–3,750; the core's own definitions (§18.1) add about 50. **Stop rule (upper + 15%): 4,370.**

### 18.10 Decisions for the lead

1. **`hnz` as a hypothesis** (as A6c's `hU0`/`hS0`), or (b) filter identically zero terms inside the log form (a
   noncomputable filter, more definitions, the same content). Recommended: (a).
2. **A6e-E for all six entry points** (+150–300; the five others are the same proof through their siblings), or (b)
   normalized Hyp only, the others recorded as later. Recommended: (a).

### 18.11 Sign-off (the lead, 2026-12-15)

Verbatim:

> A6e-1 signed off: definitions D-L, D-F, D-H and the 15 statements as in
> ADR 0069 §18.2–§18.3; stop rule 4,370. §18.10: (1) keep hnz as a
> hypothesis, but show it holds on the path tests' actual route outputs
> and, if feasible, add a decidable check or lemma discharging it for run
> answers (as UnitScales was for AC-3); report if that's not possible.
> (2) State A6e-E for all six entry points. Docs-merge §18, then build.

So: decision 1 is (a) with an obligation, hnz discharged on the path tests' route outputs, and a check or lemma
discharging it for run answers if feasible (else reported); decision 2 is (a). The build goes on branch
`adr69-a6e1-build`; its log will be §19.

## 19. Stage A6e-1: build log (2026-12-15), and an amendment to A6e-E for sign-off

Branch `adr69-a6e1-build` (worktree `wt-a6e1b`), from `adr69-a6e1` after §18's docs merge.

### 19.1 Built (proved, no `sorry`)

- `Risch/Analytic/LogForm.lean`: D-L, **A6e-C** `logForm_along` and **A6e-CE** `contLogLF_exists`, AC-2a's argument
  with its data replaced by any `(V, T)` (`cross_complex`, `cross_globalC`, `contLog_hasDerivAt`, `contArg_exists_open`).
- `Risch/Analytic/HypAlong.lean`: D-F, D-H; **A6e-H/B/K** `hyp_along`, `hypB_along`, `hypK_along`; the six
  **A6e-R** headlines; the four **A6e-X** siblings. The proof reads S-E7d (`rischHyp_fullCert` and its siblings) in a
  realization along the branch: `hypReal_of` (the bridge's construction `C(X, y)`, generic) at the germ field `M z`
  (`hypReal_germ`; HypK's `evK = psi ∘ ρS ℂ σ`, `hypRealK_germ`), and a small germ calculus (`GermOf`) turns the germ
  identity into `g = V′ + Σ c·U′/U` on a punctured neighbourhood of every point of `J`. No log branches are needed for
  it (`certVal` is read directly), so the identity holds at every point of `J`, excluded or not.
- The A6e-X siblings are proved from `hypReal_of` and `hypRealization_norm` (which keeps `ev`); `Risch/Route/` is
  untouched.

### 19.2 `hnz` (§18.11 item 1): discharged for every run answer

§18.1's survey claim was wrong: a root-sum term `S_rs(α)` is never the zero element for a checked certificate
(`rootArg_ne_zero`, from `rootOkG`'s `S·A − B = R·Q` with `B ≠ 0`), and a HypB/HypK pair term `a ± b·Y` is never
identically zero for a run answer (`hypB_pair_ne_zero`, `hypK_pair_ne_zero`: `checkCurve` makes `P` a non-square, so
`P` constant square is impossible for an `integral` answer). Both were already on `main` (A7, ADR 0046's A7-B-X/A7-K-X
and L-3(c)). So `hnz` is discharged by lemmas, no decidable check needed:

| lemma | statement |
|---|---|
| `base_hnz A` | every `baseTerms (baseInt A)` function is not identically zero near **any** `z : ℂ` |
| `hyp_hnz` | for `(rischHyp prod inp).fullCert = some f`: `∀ cu ∈ hypTerms f, ∀ z, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0` |
| `hypB_hnz` | for a HypB run answer, at every `z` where `Y` is analytic with `Y² = P` nearby, every `hypBTerms f Y` function |
| `hypK_hnz` | the same for HypK, every embedding `σ` |
| `hyp_along'`, `hypB_along'`, `hypK_along'` | A6e-H/B/K without `hnz` |

These are new statements (requested by §18.11 item 1); they are in the statement check (copies), and come to the lead
for sign-off with this log. The path tests show them on the actual run outputs (§19.4).

### 19.3 A6e-E: not built; an amendment for sign-off

A6e-E as signed concludes `∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t` and `hypSrcFn inp Y t = realValAt t e`
**pointwise**. The plan (§18.4) proved it through germs, which give only the equality on a **punctured** neighbourhood
of each `t`. At `t` itself, `hypSrcFn` evaluates the routed source expression `nq.q.src.f` pointwise, with `0⁻¹ = 0`;
it is not `e`. `toXY` rewrites `e`'s structure, and normalization substitutes `y := y·lvlXY g` with
`lvlXY g = num(g)·(den g)⁻¹` (`normXY`, `Route/Norm.lean:63`). So nothing in the proof plan rules out a removable singularity of `hypSrcFn` at a
point of `J` where `e`'s conditions hold (there it would be neither analytic nor equal to `realValAt`). I have neither a
counterexample nor a proof that it cannot happen. Excluding it needs a
pointwise correspondence between `toXY`'s source and `e` under `e`'s conditions, which the library does not have; it is
not in §18.9's 200–400 lines. Stop rule: none fired (built so far, §19.6).

**Amendment (for sign-off).** A6e-E's content is what A6e-C needs, and A6e-C needs `g` only up to punctured
equality (`hid`). So state it for the analytic integrand `cval (toK e)` instead of `hypSrcFn` at points:

- **A6e-E′** (each entry point): on `J` (open, preconnected, nonempty) with `e`'s real conditions at every point and
  `P` analytic and nonzero on `J`: some `Y` with `HypAlong P J Y` has, at every `t ∈ J`,
  `AnalyticAt ℂ (cval (toK e)) t`, `hypSrcFn inp Y =ᶠ[𝓝[≠] t] cval (toK e)`, and `cval (toK e) t = realValAt t e`.
- **A6e-RE** (each entry point, the e-level form (b)): with `g := cval (toK e)` (analytic on `J`, equal to
  `realValAt · e` on `J`), A6e-C's conclusion `FormB J (cval (toK e)) V T` for the family's log form along that `Y`,
  with `hnz` discharged: one antiderivative of the real integrand's analytic continuation on all of `J`, equal to the
  certificate's log form up to jumps in `jumpLF`.

Proof plan: `Y = c·exp(log(P z/P t₀)/2)` (`P` real on `ℝ`, nonzero on `J`, so `P/P(t₀) > 0` on `J`: AC-2a's
`ratio_slit` for `lvlFn`); at each `t`, A6e-X's sibling in `valField` at `M t` (with `kbridge`, A6c's real principal
hypotheses) gives a realization reading `x` as `X` with source value `e`'s germ, whose `y` is `±Y`'s germ; the set of
`t` where `hypSrcFn Y` and `hypSrcFn (−Y)` have equal germs is open and closed in `J` (meromorphic germs: zero or
eventually nonzero), so one sign works on all of `J` (replace `Y` by `−Y` if needed). Estimate 250–450 lines for all
six entry points (the five others through their siblings), within the stop rule.

### 19.4 Tests

- `Test/Adr69A6e1.lean`: the draft's nine tests and control; A6e-C closed forms `arctan_formB` (`1/(1 + z²)` on `ℝ`,
  nothing excluded, `−π = 2πi·(i/2)` in the lattice), `inv_formB` (`1/z` on `(0, ∞)`, `2πi` in the lattice),
  `log_cancel_formB` (`log z − log z` on `ℝ`, `0` excluded); `contLogLF_id` (A6e-CE).
- Path tests appended to A7's kernel files, at `routeExpr6` (dispatch and literal agreement the recorded stand-ins,
  the entry point's run the existing `kernel_isEntryLit`): `path_hyp_along`, `path_hypB_along`, `path_hypK_along`.
  Each gives the run's complete certificate, `hnz` for it (Hyp: at every point; HypB, HypK: along every branch, every
  `σ`; their pair-term lists are nonempty, `nzB f.logs ≠ []`), and `FormB` on every open preconnected `J` and branch
  `Y`. Measured 17.1 s / 8.0 GB, 18.3 s / 8.1 GB, 26.6 s / 9.5 GB (budgets 300 s / 12,000 MB unchanged).
- Statement check: rows in `Test/Adr69Statements.lean` and `scripts/test_adr69_statements.py` (rows only, logic
  unchanged; applied by `notes/research/analytic-model/adr69/stmt_a6e1_apply.py`).

### 19.5 Sign-off of the amendment and the `hnz` statements (the lead, 2026-12-15)

Verbatim:

> (1) A6e-E amendment approved: A6e-E′ and A6e-RE for all six entry
> points, replacing the signed A6e-E. Record in the ADR that the signed
> text over-claimed pointwise equality and why. Include a non-vacuity path
> test of A6e-E′ on a real route output. (2) The six hnz statements
> approved (hyp_hnz, hypB_hnz, hypK_hnz, hyp_along', hypB_along',
> hypK_along'). (3) Build A6e-E′ and A6e-RE, then gate all of A6e-1
> together. R2-Q after that, as planned.

**The over-claim, recorded.** §18.3's A6e-E (signed off in §18.11) claimed that along some branch `Y` the source
integrand `hypSrcFn inp Y` is analytic at every point of `J` and **equal** there to `realValAt · e`. The proof plan
(§18.4) supported only equality on punctured neighbourhoods: it reads `e`'s value and the realization's source value
as germs, and germs determine a function only off the point. `hypSrcFn` evaluates the routed source expression
pointwise (`XYExpr.eval`, with `0⁻¹ = 0`); that expression is not `e` (`toXY` rewrites `e`, and `normXY` substitutes
`y := y·num(g)·den(g)⁻¹`), so its value at a point of `J` is not tied to `realValAt` by anything in the plan, and a
removable singularity there was not excluded. The draft's checklist (§18.6 item 2, degenerate settings) tested the
definitions but not the A6e-E statement against the routed source's pointwise semantics; this is the miss. A6e-E′ and
A6e-RE (§19.3) state the claim for the analytic integrand `cval (toK e)`, which needs only the punctured equality, and
A6e-C needs no more. A6e-E as signed is withdrawn (never built).

### 19.6 A6e-E′ and A6e-RE: built

In `Risch/Analytic/HypAlong.lean`, at all six entry points: A6e-E′ `hyp_e_along`, `hypB_e_along`, `hypK_e_along`,
`hyp_e_along_base`, `hypB_e_along_base`, `hypK_e_along_base` (conclusion `EAlong inp e J`), and A6e-RE `hyp_e_formB`,
`hypB_e_formB`, `hypK_e_formB` (every `σ`), `hyp_e_formB_base`, `hypB_e_formB_base`, `hypK_e_formB_base` (conclusion
`RAlong inp e J (V, T)`: a branch along `J`, `cval (toK e) = realValAt · e` on `J`, and `FormB J (cval (toK e)) V T`
with `hnz` discharged). Pieces: `real_facts` (A5a's `kbridge` at the principal branches, `cval_toK_real`),
`germ_y_of_sib` (an A6e-X sibling in `valField` at `M t`), `branch_exists` (`Y = c·exp(log(P/P(t₀))/2)`; `lvlFn_real`),
`e_along_core` (the sign argument: `isOpen_punct`, the meromorphic dichotomy for `hypSrcFn Y − hypSrcFn (−Y)`, two
applications of `IsPreconnected.subset_left_of_subset_union`), `formB_of_eAlong`.

**Non-vacuity path test** (`Test/Kernel/Adr46Hyp.lean`, `path_hyp_e_along`): on the Hyp run's answer (stand-ins as in
`path_hyp_along`), `e = 2/(x² + 1)·√(4x²/(1 − x⁴))`, `J = (1/4, 1/2)`: `e`'s conditions on `[1/4, 1/2]` by ADR 0026's
`checkRealAt` (kernel, `kernel_condsOK`), `lvlFn PLit = 4 − 4z⁴` (`lvlFn_PLit`) nonzero there; A6e-E′ and A6e-RE hold.
The file now takes 51.4 s / 8.5 GB (was 17.1 s / 8.0 GB; budget 300 s / 12,000 MB unchanged).

Statement check: pins of `EAlong`, `RAlong`, copies of the twelve statements, 3 controls (the withdrawn pointwise
claim as a pin perturbation, `RAlong` without its real-value clause, a binder change), path pins
(`stmt_a6e1e_apply.py`).

## 20. R2-Q: Rioboo certificates over quadratic fields: design (2026-12-16), for sign-off (trust base)

The lead (2026-12-15): "After A6e-1: build R2-Q (quadratic fields, roots in ℚ(i, √d)) from ADR 0069's later list.
It's now wanted for release: the friendly tool's flagship example 1/(2+cos x) has roots ±i/√3, and R2-Q lets its
continuous form and definite integrals print as checked output. Bring the certificate extension for sign-off as usual
(trust base)." A6e-1 landed (`9816dcef`, record `d1957b65`).

### 20.1 What the survey found

- **Every target is in `ℚ(√−3)`.** The three corpus entries §14.1 lists (R-log-511: `R = z² + 1/3`; -513:
  `z² − z + 1/3`; -514) and the two that also need R2-G (R-exp-803: `z² + z/3 + 1/9`; R-log-166: `z² − z + 1`) have
  their non-real roots in `ℚ(√−3)` (`corpus-r2.out`). So does the flagship: `toTrig` turns `1/(2 + cos x)` into
  `e_t = 2/(t² + 3)` on `ℚ(t)`, whose run answers `v = 0`, no logs, one root sum `R = z² + 1/3`, `S = x + 3z`
  (`Test/Kernel/Adr66Trig.lean`, `ctlT_ok`).
- **The roots are `a + b·√−d` with `a, b ∈ ℚ`.** Then `S(α, x) = A + i·√d·B′` with `A, B′ ∈ ℚ[x]` (even powers of
  `b√d·i` are rational, odd ones `√d·i` times a rational), so the checker can **compute** `A` and `B′` as R2 computes
  `A`, `B` (rule 9c), and `A² + B² = A² + d·B′² ∈ ℚ[x]`: R2's interval check is unchanged.
- **The chain needs `√d` in its polynomials.** For the flagship, `LogToAtan(A, √3·B′)` divides at once:
  `P = A/(√3·B′) = (x + 3a)/(3√3·b)`, so `arctan` arguments lie in `ℚ(√d)[x]`. A chain witness over `ℚ(√d)[x]`, with
  polynomials as pairs `(p, q) ↦ p + q√d` and the checker comparing products of pairs, keeps "multiply and compare"
  (no gcd).
- **The flagship needs the whole line, not an interval.** Its continuous form `floorForm H Lm (Lp − Lm) q` (A6d-1b,
  `trig_floor`) needs `H` an antiderivative of `realValAt · e_t` on **all of `ℝ`**; its definite integrals over any
  `[a, b]` and its period integral `2π/√3` follow from `trig_floor` and I-R. Today `path_floor_period` supplies the
  chain by hand (`Psr`, `chain_r`) and the conditions by hand (`etCos_cond`): a stand-in. R2's certificate covers a
  rational interval `[l, u]` only, and a trig substitution's endpoints `tan(a/2)` are not rational, so the flagship
  needs a whole-line variant.

### 20.2 Proposed certificate language and checkers (additive: R2's signed checker unchanged)

**(Q1) `ℚ(√−d)` arithmetic.** A pair `(a, b)` denotes `a + b√d·i` (`d > 0` rational; `d = 1` is R2's `ℚ(i)`).
`dmul d`, `dpow d`, `dEval d R u` (R2's `gmul`, `gpow`, `gEval` with `i² = −1` replaced by `(√d·i)² = −d`).
`checkRootsQ d R rts`: R2's `checkRoots` with `dEval d`: the listed pairs are distinct, `deg R` many, roots of `R`.
Soundness: `rootsC rs = (rts.map (toCd d)).toFinset` (distinct pairs give distinct complex numbers because `√d ≠ 0`).

**(Q2) Chains over `ℚ(√d)[x]`.** `ChainWQ` as R2's `ChainW` with every polynomial a pair `(p, q)` of `Poly ℚ`;
`checkChainQ d` compares products in `ℚ(√d)[x]` (pair arithmetic, `√d² = d`). Soundness: `RiobooChain (toRd d A)
(toRd d B) (Ps.map (toRd d))` with `toRd d (p, q) = toR p + √d·toR q` (R-C's shape, over `ℝ[X]`).

**(Q3) The interval certificate `RiobooCertQ`.** R2's `RiobooCert` with `d : ℚ`, roots in `ℚ(√−d)`, chains
`ChainWQ`, and `A`, `B′` computed (`partAQ`, `partBQ`); the nonvanishing polynomials are `A² + d·B′²` (non-real `α`,
`b ≠ 0`), `A` (real `α`), `v`'s denominator and the log arguments, checked on R2's subdivision of `[l, u]` with
`l < a, b < u`, together with `e`'s conditions (`checkRealAt`): R2's interval layer, unchanged. Checker
`checkRiobooQ`, statement **R2Q-I** `integrateExpr_definiteQ` (R2-I's shape: `∫_a^b realValAt · e` = the real form
with `θ_α = −Σ arctan P(g t)`, `P` read in `ℝ[X]` through `toRd d`).

**(Q4) The whole-line certificate `RiobooCertQL`** (the flagship). Instead of a subdivision, for `o.n = 0` answers
with `x` as the generator:
- for every polynomial that must not vanish, a **positivity witness on `ℝ`**: `p = c + Σ wᵢ·sᵢ²` with `c > 0`,
  `wᵢ ≥ 0` rationals and `sᵢ ∈ ℚ[x]` (checked by multiplying out and comparing; exists for every polynomial positive on
  `ℝ` (that a weighted sum of squares over `ℚ` always exists is Pourchet's theorem, 1971: cited from memory, unverified; the checker does not depend on it, only the producer's completeness does); up to sign for negative ones;
- for `e`'s conditions on `ℝ`: each condition's expression is read as a polynomial by a small evaluator
  `polyOf : Expr → Option (Poly ℚ)` (`x`, rationals, `+`, `·`, `−`, natural powers; `none` otherwise), with
  `realValAt t a = evalR (polyOf a) t`, and that polynomial gets a positivity witness (`nonzero`); a condition the
  evaluator cannot read is a refusal (no claim).
Statements: **R2Q-L** `integrateExpr_lineQ`: an accepted `RiobooCertQL` gives `H = realForm …` with
`HasDerivAt H (realValAt t e) t` for **every** `t : ℝ` (R-F on `ℝ`, no excluded point), its limits `Lm`, `Lp` at
`∓∞` with `Lp − Lm` = I-R's value; **R2Q-T** `trig_floor_checked` (composition with A6d-1b and item 1, statements
only, no new trust): for `routeTrig3`'s `direct` answer and an accepted `RiobooCertQL` on `e_t`, the continuous form
`floorForm H Lm (Lp − Lm) q` is an antiderivative of the trig integrand on `ℝ`, every `∫_a^b` is its difference, and
every period integral is `π·Σ Im α·Σ oddSign` (I-T, I-R), all with `H` read off the certificate.

### 20.3 Rule 9c, forgeries, controls (trust base)

Witnesses only: `d`, the roots, the chains, the subdivision, the positivity witnesses. Problem data computed by the
checker: `R`, `S`, `A`, `B′`, the nonvanishing polynomials, `e`'s conditions and their polynomials. Planned adversarial
forgeries (rule 9b), each a permanent test: `d ≤ 0`; a root listed twice; a non-root; a real root listed as non-real
(`b ≠ 0` with `b√d` real part); `d` a perfect square with roots written two ways; a chain step over `ℚ(√d)` with
`G = 0`, or correct over `ℚ` but wrong in the `√d` part; a positivity witness with `c = 0`, a negative weight, or an
identity off in one coefficient; `polyOf` on an expression with an inverse (refused); the flagship's honest certificate
with `d = 1` (its roots are not in `ℚ(i)`: rejected). Honest-input controls: Bronstein's example (R2's, `d = 1`),
the flagship, R-log-511/-513/-514.

### 20.4 Size

| piece | lines |
|---|---|
| (Q1) `ℚ(√−d)` arithmetic, `checkRootsQ`, soundness | 250–450 |
| (Q2) `ChainWQ`, `checkChainQ`, soundness | 250–450 |
| (Q3) `RiobooCertQ`, `checkRiobooQ`, R2Q-I (R2-I's proof generalized) | 350–650 |
| (Q4) positivity witnesses, `polyOf`, `RiobooCertQL`, R2Q-L | 400–750 |
| R2Q-T (composition with A6d-1b, item 1) | 150–300 |
| producer (Python, untrusted): roots in `ℚ(√−d)`, chains over `ℚ(√d)`, SOS by completing squares | 200–400 |
| tests: forgeries, controls, the flagship and corpus runs, kernel measurement | 500–900 |
| statement check and script rows | 400–600 |
| **R2-Q** | **2,500–4,500** |

§14.1's 500–900 was (Q1)–(Q3) without tests, statement check or the whole line; the flagship needs (Q4) and R2Q-T.
Corpus reach (checklist 9) is measured at the build through `checkRiobooQ` itself, not claimed here: expected +3
(R-log-511, -513, -514).

### 20.5 Decisions for the lead

1. **Additive (recommended) or generalizing.** New types and checkers beside R2's (R2's signed checker and R2-I
   untouched; R2 is the `d = 1` case and could later be retired by a separate change), or generalize R2's `RiobooCert`
   in place (one checker, but a change to signed trust-base code and R2-I's statement).
2. **The whole line (Q4).** Include it (recommended: the flagship's continuous form and period need `H` on all of
   `ℝ`; without it only interval integrals of `e_t` in `t` are checked, not the flagship's `floorForm` in `x`), or
   defer it.
3. **Positivity on `ℝ`:** weighted sums of squares (recommended: multiplication only, kernel-cheap, an existence
   theorem behind the producer), or Sturm sequences with witnesses (also locates roots; more code, §10.2 (iii)).
4. **Scope of `polyOf`:** polynomial expressions only (recommended; the flagship's and the trig route's rational
   `e_t` have polynomial denominators), refusing anything else.
5. **Stop rule:** upper + 15% = 5,175.

### 20.6 Sign-off (the lead, 2026-12-16)

Verbatim:

> R2-Q design (§20) signed off: (1) new checkers beside R2's, signed checker
> untouched; (2) include the whole-line certificate (R2Q-L, R2Q-T); (3)
> weighted sums of squares for positivity; (4) polynomial-only reader;
> (5) stop rule 5,175. Build it; bring the checker diff for sign-off before
> merging (trust base). Tell the main session when the flagship
> 1/(2+cos x) can print as checked output (U4).

The build goes on branch `adr69-r2q-build`; its log will be §21.

## 21. Stage R2-Q: build log (2026-12-16), and the checker diff for sign-off (trust base)

Branch `adr69-r2q-build` (worktree `wt-r2qb`), from `main` after §20's docs merge (`1bb81d04`). Nothing merged.

### 21.1 Built (proved, no `sorry`)

`Risch/Analytic/RiobooCheckQ.lean` (new; R2's `RiobooCheck.lean` untouched, decision 1):
- **(Q2)** `QPoly`, `qmul`, `qnorm`, `toRd`; `ChainWQ`, `checkChainQ`; **R2Q-C** `checkChainQ_sound` (accepted ⇒
  `RiobooChain` of the images in `ℝ[X]`, for `d ≥ 0`). Nonvanishing of a divisor is checked by its norm `p² − d·q²`,
  so a perfect-square `d` cannot pass a divisor whose pair is nonzero but whose image is `0`.
- **(Q1)** `dmul`, `dpow`, `dEval`, `toCd`; `checkRootsQ` (with `0 < d`); **R2Q-R** `checkRootsQ_sound`.
- **(Q3)** `partAQ`, `partBQ`, `RootWQ`, `RiobooCertQ`, `nonzeroPolysQ` (`A² + d·B′²` for non-real roots),
  `checkRootWQ`, `checkRiobooQ`; `definiteQ_data`, `definiteQ_core` (R2-I's proof generalized to any open preconnected
  `J`); **R2Q-I** `integrateExpr_definiteQ`.
- **(Q4)** `PosW`, `checkPos` (**R2Q-P** `checkPos_sound`: positive on `ℝ`), `NzW`, `checkNz`; `polyOf` (**R2Q-O**
  `polyOf_sound`), `checkCondL` (`checkCondL_sound`); `RiobooCertQL`, `RiobooCertQL.toQ`, `checkRiobooQL`,
  `checkRiobooQL_spec`; **R2Q-L** `integrateExpr_lineQ` (conditions on `ℝ`, `∫_a^b = H b − H a` for all reals,
  `HasDerivAt H` everywhere).

`Risch/Analytic/RiobooTrigQ.lean` (new, no new trust): `trig_bound` (A6d-1b's bound argument, extracted);
**R2Q-T** `trig_floor_checked` (`trig_floor` and `trig_period_rioboo` on the certificate's `H`: limits with
`Lp − Lm = π·Σ Im α·Σ oddSign`, the continuous form `floorForm`, every `∫_a^b`, every period integral).

`Risch/Analytic/RiobooProduceQ.lean` (new, **untrusted**): `produceQL`, `checkedQL` (roots in `ℚ(√−d)`, one `div`
step when `B′` is a nonzero constant, positivity by completing the square; refuses otherwise; `checkedQL` returns a
certificate only if `checkRiobooQL` accepts it). For the friendly tool (U4).

### 21.2 The flagship (U4)

`Test/Kernel/Adr66Trig.lean`, `path_floor_checked`: on `routeTrig3`'s answer for `1/(2 + cos x)` the whole-line
certificate `certCos` is accepted by the kernel (`chkQL_ok`), and with `H` the real form read off the certificate
(`arctan(x/√3)` from `P = x/√3` and its sign twin), `floorForm H Lm (Lp − Lm) 1` is an antiderivative of
`1/(2 + cos x)` on all of `ℝ`, every definite integral is its difference, `Lp − Lm = 2π/√3`, and every period
integral is `2π/√3`. The hand-supplied chain (`Psr`) and conditions (`etCos_cond`) of `path_floor_period` are not
used. File: 74.8 s / 10.3 GB (budget 300 s / 12,000 MB, unchanged). The producer's certificate for the flagship is
accepted (`Test/Adr69R2Q.lean`: `(prodQL etCos).isSome`).

### 21.3 Corpus reach (checklist 9: through the Lean checker)

`notes/research/analytic-model/adr69/r2q/CorpusR2Q.lean` (untrusted producer, every certificate re-checked by
`checkRiobooQ`; correctness run, 11 s): **12 of the 19** complex-pair `integrateExpr` answers accepted, R2's 9 and
R-log-511 (`d = 4/3`), -513 (`d = 1/3`), -514 (`d = 1/3`): the +3 §20.4 expected. Refused, with reasons:
R-exp-803, R-log-166, -484, -532, -537 (`v` not rational in the generator: R2-G), R-log-278 (cubic `R`: R2-C),
R-log-515 (a log argument not rational in the generator: R2-G). Output: `corpus-r2q.out`.

### 21.4 Tests, forgeries, controls (rules 9, 9b)

`Test/Adr69R2Q.lean` (`#guard`s, 4 s). Honest: `eˣ/(e²ˣ + 1)` with `d = 1` and with `d = 4` (perfect square); the
flagship on the whole line; Bronstein's `LogToAtan` chain (two steps) lifted to `ℚ(√1)[x]`; the producer on the
flagship. Forgeries refused, each near an honest certificate: `d = 0`, `d = −1`; **real roots disguised as
non-real** (`forgeNeg`: `1/(x² − 2)`'s `R = z² − 1/8` with `d = −1/8` and roots `(0, ±1)`: the root equation, the
chains and the interval checks all pass; only `0 < d` refuses it); a root listed twice; a non-root; the `d = 4`
roots read with `d = 1`; the flagship read with `d = 1`; a chain in the wrong `√d` component; a step with `G = 0`; a
step's Bézout identity broken; a **zero-image divisor** (`d = 4`, `2 − √4`, `A = P = 0`: only the norm check refuses
it); a **step with `A = B = G = 0`** and an honest inner chain (only the step's norm check refuses it;
`RiobooChain 0 0` is false by R1's `no_chain_zero`); `c = 0` for `x²`; a negative weight for `1 − x²`; a positivity
identity off in one coefficient; a condition witness for the wrong polynomial; a missing condition witness; `polyOf`
on an inverse; a negated witness for a `logArg` condition; a whole-line certificate for a tower answer.

### 21.5 Statement check, mutation

Statement check (rows only, logic unchanged; `stmt_r2q_apply.py`): pins of every checker definition, copies of
R2Q-C, R2Q-R, R2Q-P, R2Q-N (`checkNz_sound`), R2Q-O, `checkCondL_sound`, R2Q-I, R2Q-L, R2Q-T; 10 controls; path pins
on `Test/Adr69R2Q.lean`'s `#guard`s, `path_floor_checked` and `chkQL_ok`; `python3 scripts/test_adr69_statements.py`:
2 positive, 65 negative controls, path check 74 statements and `#guard`s, 3 controls. Mutation (`python3
scripts/mutate_common.py notes/research/analytic-model/adr69/r2q/mutants-r2q.json --strict-listings`, the
`#guard`s counting): **12 of 12 caught, exit 0** (`mut-r2q.out`): the norm checks of a divisor and of a step's `G`,
`0 < d`, `dmul`'s sign, `c > 0`, the weights' signs, `polyOf` on an inverse, a negated `logArg` witness, `A² + d·B′²`,
the conditions' count, the chains in `checkRootWQ`, a step's Bézout identity. The first run had one survivor
(Q7: the `logArg` forgery used `x² + 1`, which the mutant also refused); the forgery now uses `−(x² + 1)`.

### 21.6 Size

About 2,000 lines (library 1,042; tests 268 + 92 kernel; statement rows 251; corpus producer 149; row script 233),
under §20.4's 2,500–4,500 and the stop rule 5,175.

### 21.7 The checker diff for sign-off (trust base)

New files, no change to any existing checker: `Risch/Analytic/RiobooCheckQ.lean` (the checkers `checkChainQ`,
`checkRootsQ`, `checkRiobooQ`, `checkPos`, `checkNz`, `polyOf`, `checkCondL`, `checkRiobooQL`, their certificate
types, and the statements R2Q-C/R/P/O, R2Q-I, R2Q-L); `Risch/Analytic/RiobooTrigQ.lean` (R2Q-T, composition only);
statement-check rows in `Test/Adr69Statements.lean` and `scripts/test_adr69_statements.py` (rows only). The
producer `RiobooProduceQ.lean` is outside the trust base (its output is re-checked).

### 21.8 Sign-off (lead, 2026-12-16, verbatim)

> R2-Q checker diff (ADR 0069 §21.7) signed off. Run the gate and merge;
> then tell the main session the flagship can print as checked output (U4).
> Note the flagship test's memory (10.3 of 12 GB) as a watch item.

**Watch item.** `Test/Kernel/Adr66Trig.lean` (which holds `path_floor_checked`) measured 74.8 s and 10.3 GB
against its budget of 300 s and 12,000 MB. Memory is the tight side (about 86% of budget). If a later change
pushes it near the limit, split `path_floor_checked` into its own kernel file rather than raising the budget.

**Measurements and decision (lead, 2026-12-16).** At the R2-Q gate (merge `9792ac94`, record `709f03a3`), the CI
container measured `Test/Kernel/Adr66Trig.lean` at 86.2 s and 11,125 MB, which is 93% of its 12,000 MB budget. The
lead asked for `path_floor_checked` to be split into its own kernel file. Measured with `lake env lean` on a quiet
machine (2026-12-16):

| file | time | peak |
|---|---|---|
| imports alone (`TrigCross`, `FloorForm`, `RiobooTrigQ`) | 2.1 s | 4.98 GB |
| main's `Adr66Trig.lean` (two kernel runs of the route) | 65.8 s | 10.29 GB |
| split: `Adr66Trig.lean` without the R2-Q section | 33.5 s | 10.13 GB |
| split: new `Adr69TrigQ.lean` | 33.3 s | 10.18 GB |
| `Adr66Trig.lean` with `period_valQ` (this change) | 66.9 s | 10.30 GB |

The peak is the imports (about 5.0 GB) plus one kernel run of the route (about 5 GB). A second run in the same file
adds about 0.1 GB, so splitting does not reduce the peak. The CI container adds about 1 GB (11,125 MB at the gate
against 10.3 GB outside it).

The lead's decision (2026-12-16) was option (c): raise the budget to 13,000 MB (`scripts/run_tests.py`, signed off)
and drop the split. The split's branch `adr69-trig-split` (`2f34290a`) is not merged.

The split contributed `period_valQ`, which is kept in `Adr66Trig.lean` because it does not raise the peak (10.30 GB
against 10.30 GB). It computes R2Q-T's `π·Σ Im α·Σ oddSign` as `2π/√3` from `certCos`'s own roots and chains for any
answer the whole-line checker accepts. `path_floor_checked` now takes its value from `period_valQ` and no longer from
`path_floor_period`. The certificate is the same, with its root witnesses named `rwCos`.


## 22. A6d-2: interval meaning for the trig route's routed answers (draft for sign-off, 2026-12-16)

The lead's request (2026-12-16): "Next: A6d-2 (interval meaning for the trig route's 83 routed answers), then
A6e-2 (G0); draft A6d-2 for sign-off." This section is the draft. Nothing is built.

### 22.1 Scope, and what the corpus says

The 83 routed answers (`corpus/ROUTE_NORM_RESULTS.md`, ADR 0024 N4) are:
- 5 `base base g0 integral`;
- 30 `norm hyp integral`;
- 11 `norm hypB integralLog`;
- 37 `norm hypK integralLogK`.

**G0's 5 wait for A6e-2.** A6e-1 has no G0 statement. A6d-2 states G0 in A6e-2's ADR, in the shape of §22.4, at about
100–200 lines more. The rest of this section covers the 78 normalized Hyp-family answers: `routeExpr3`'s
`.hyp`/`.hypB`/`.hypK` constructors, which A6e-1 covered at `routeExpr6`. No corpus entry reaches the unnormalized
Run/Run2 constructors through `routeTrig3`. Decision D3 asks whether to state them anyway.

**Measured on the corpus (2026-12-16).** For each of the 78 answers I computed the normalized radicand `P = nq.q.a`
from `route_norm_results.json` with sympy, outside the Lean entry points. The chart points of `x ↦ tan(qx/2)` are
`t = ∞`, and `P`'s behaviour there decides what an interval in `x` can cross.

| radicand `P` | Hyp | HypB | HypK | total | at a chart point `x₀` |
|---|---|---|---|---|---|
| even degree, leading coefficient `> 0` | 8 | 5 | 24 | **37** | `P ∘ tan > 0` on both sides; `x₀` is **inside** the integrand's real domain |
| odd degree | 14 | 4 | 6 | **24** | `x₀` is a branch point (e.g. `√(sin x)` at `x = π`); the real domain stops there |
| even degree, leading coefficient `< 0` | 8 | 2 | 7 | **17** | `P ∘ tan < 0` near `x₀`; `x₀` is outside the real domain. 3 of the 17 have `P < 0` everywhere: **no real domain at all** (e.g. `1/√(−1 − csc² x)`) |

Examples: `Sin[x]/Sqrt[1 + Sin[x]^2]` (HypK, `P = t⁴ + 6t² + 1`, even and positive), `Cos[x]^3*Sqrt[Sin[x]]` (Hyp,
`P = 2t³ + 2t`, odd), `1/Sqrt[1 - Cot[x]^2]` (HypK, `P = −t⁴/4 + 3t²/2 − 1/4`, even and negative).

So:
- An interval statement that stops at chart points gives the 41 answers in the last two rows their full real domain
  components. The 3 answers with no real domain give only vacuous real meaning (their complex meaning is A5b's).
- The 37 answers in the first row need chart-point crossing for their whole domain components. For example,
  `∫ sin x/√(1 + sin² x)` over `[0, 2π]` crosses `x = π`.

### 22.2 What A6d-1 and A6e-1 give, and what is missing

- **A6e-RE** (`hyp_e_formB` and the other two): at the `t` level, on an open preconnected `J ⊆ ℝ` where `e_t`'s
  conditions hold and `P ≠ 0`, a branch `Y` with `HypAlong P J Y`, and `FormB J (cval (toK e_t)) V T` with the
  family's log form (`hypV f Y`, `hypTerms f`, …).
  - Two adjustments are needed. A6e-RE is stated at `routeExpr6`, and the trig route runs `routeExpr3`. The proofs do
    not use `hr` beyond provenance, so `routeExpr3` siblings cost about 30 lines each.
  - A6e-RE says nothing at `t = ∞`.
- **A6d-1a's trig gluing** (`trig_cross` and the others) uses the **direct** answer's tower representation:
  `trig_pullback` reads `e_t` through `rep_exists p.et rc o h`.
  - **Routed answers are reports** (`ExprResult.report w o h`, `o : ReportOut`) with no tower representation, so
    `trig_pullback` does not carry over.
  - The pullback identity `e(x) = e_t(tan(qx/2))·(q/2)(1 + tan²(qx/2))` is a fact about `toTrig`, not about the answer.
    It needs its own proof: **A6d-2-P**.
- **A5b's trig reads** (`trig_hyp_germ` and the others, D-TH/TB/TK) read the realization's `x` as `tGerm + c` with an
  unknown constant `c` (`ev_x_offset`). A6d-2 does not use them; it works from A6e-RE and A6d-2-P.

### 22.3 Decisions for the lead

- **D1, scope.**
  - (a) **A6d-2a only.** Intervals between chart points. Every answer's full domain component in the 24 + 17 rows;
    the 37 even-positive answers piecewise, between consecutive chart points.
  - (b) **A6d-2a + A6d-2b.** Adds chart-point crossing for even-degree radicands, giving whole domain components for
    all 75 answers that have a real domain. A6d-2b needs new definitions (D-HX, §22.5).
  - **I recommend (b).** The 37 answers in the first row are the commonest shape (`√(a + b·sin² x)`), and without
    crossing their definite integrals over a period need hand gluing.
- **D2, the pullback A6d-2-P.**
  - (a) **Answer-independent: one lemma for `toTrig`.** Proved by structural induction on `e_t`'s evaluation against
    `cval ∘ tauq`, under `KHypsK e x` and `e_t`'s real conditions at `tan(qx/2)`. It is reused by G0 (A6e-2) and could
    restate `trig_pullback` without the representation.
  - (b) Per family, through A5b's trig reads and an exact-`x` sibling (`c = 0`) of each.
  - **I recommend (a).** It is one proof, it is independent of the families, and (b) needs three new siblings of
    signed reads.
- **D3, the unnormalized constructors** (Run's `.hyp`, Run2's `.hypB`/`.hypK` under `routeExpr3`).
  - (a) State them too, at about 30 lines each, as A6e-1 did.
  - (b) Leave them out: no corpus entry reaches them through `routeTrig3`.
  - I lean to (a), for symmetry with A6e-1's six entries.

### 22.4 Statements (A6d-2a; no new definitions)

`tauq q z` is `tan(qz/2)` (TrigCross, D-T); `KHypsK` is A5b's. The headlines are shown for Hyp; HypB and HypK follow
the same pattern with `hypBV f Y`/`hypBTerms f Y` and, for HypK, `hypKV σ f Y`/`hypKTerms σ f Y` for every
embedding `σ`.

**A6d-2-P (the pullback, answer-independent).**
```lean
theorem trig_pullback_gen (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {x : ℝ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2))) :
    cvalL L e =ᶠ[𝓝 (x : ℂ)] fun z => cval (toK p.et) (tauq p.q z) * deriv (tauq p.q) z
```
The germ form gives the value form (`trig_pullback`'s conclusion) by evaluation at `x`.

**A6d-2a-H (Hyp, between chart points).** For `routeTrig3`'s normalized Hyp answer with a complete certificate:
```lean
theorem trig_hyp_formB (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r) {f : HypFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0) :
    ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P (Real.tan ∘ (fun x => p.q * x / 2) '' I) Y ∧
      FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) ((hypTerms f).map fun cu => (cu.1, cu.2 ∘ tauq p.q))
```
- `FormB I …` unfolds to the following: the excluded set (log arguments' zeros and poles, composed) is closed and
  discrete in `I`; `e` has an antiderivative `F` on all of `I`; `F − antiLF` is locally constant off the excluded
  set, and its changes lie in `jumpLF`, the lattice of `2πi·c` over the log terms.
- **Proof.**
  - `J := tan(q·I/2)` is open and preconnected, because `tan(q·/2)` is continuous and strictly monotone on `I`.
  - The `routeExpr3` sibling of A6e-RE gives `Y` and the `t`-level identity on `J`.
  - Compose with `tauq` (analytic near each `x ∈ I`) and A6d-2-P. Then A6e-C (`logForm_along`, generic) at the `x`
    level.
- The `hnz` obligations transfer: if `u` is not locally zero at `tan(qx/2)`, then `u ∘ tauq` is not locally zero at
  `x`, because `tauq` is open there.

**A6d-2a-R (realness).** On `I`, `cvalL L e x = realValAt (tan(qx/2)) p.et · (q/2)(1 + tan²(qx/2))`, a real number
(A6d-2-P at `x`). With A6e-E′'s `cval (toK e_t) t = realValAt t e_t`, `Re F` is a real antiderivative, as
`trig_real` gives for the direct answers.

### 22.5 A6d-2b: crossing chart points (only if D1 (b))

At a chart point `x₀`, `t = tauq z → ∞`. For `deg P = 2k`:
- `Ph q P z := cos(qz/2)^{2k} · P(tauq z) = Σ pᵢ sin^i(qz/2) cos^{2k−i}(qz/2)` (homogenized) is **entire**;
- `Ph(x₀) = p_{2k}·sin^{2k}(qx₀/2) = lc(P) ≠ 0`.

So `W := cos^k · (Y ∘ tauq)` continues analytically through `x₀`, with `W² = Ph`.

**New definitions (sign-off needed).** The text below elaborates against main's tree (`DraftA6d2.lean`, with the proofs
left as `sorry`, kept in `~/scratch/a6e1b/`, not in the repository). Two changes from the first draft:
- **D-HX is no longer a signed definition.** D-HXA states the square identity only on a punctured neighbourhood,
  where `tan` is defined, so no definition of `Ph` at chart points is needed. The homogenized radicand
  `Σ pᵢ sinⁱ cos^{d−i}` stays proof-internal: it shows that `W` exists and is analytic and nonzero at chart points.
- **`radDeg`** names the degree that `cos`'s exponent uses.

```lean
/-- The radicand's degree (numerator degree; `P` is a polynomial for the families, `checkCurve`). -/
noncomputable def radDeg (P : Lvl 0) : ℕ := (CompPoly.CPolynomial.toPoly (show Frac ℚ from P).1.num).natDegree

/-- **D-HXA.** `W` is a branch along `I` (in `x`) of `w² = cos(qz/2)^{deg P}·P(tan(qz/2))`: analytic at every point
of `I`, chart points included, with the square identity on a punctured neighbourhood (where `tan` is defined). -/
def HypAlongX (q : ℚ) (P : Lvl 0) (I : Set ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ x ∈ I, AnalyticAt ℂ W x ∧
    ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z)

/-- **D-FX0.** The `t`-level `Y` read in `x`: `W / cos^{deg P / 2}`. -/
noncomputable def yX (q : ℚ) (P : Lvl 0) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  W z / Complex.cos (q * z / 2) ^ (radDeg P / 2)

/-- **D-FX0′.** A log-term list read in `x` through `tan(qz/2)`. -/
noncomputable def termsX (q : ℚ) (T : LTerms) : LTerms := T.map fun cu => (cu.1, cu.2 ∘ tauq q)

/-- **D-FX (Hyp).** -/
noncomputable def hypVX {inp : HypInput} (f : HypFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v (tauq q z) + lvlFn f.odd (tauq q z) * yX q inp.P W z
noncomputable def hypTermsX {inp : HypInput} (f : HypFull inp) (q : ℚ) : LTerms := termsX q (hypTerms f)

/-- **D-FX (HypB).** -/
noncomputable def hypBVX {inp : HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v (tauq q z) + lvlFn f.w (tauq q z) * yX q inp.P W z
noncomputable def hypBTermsX {inp : HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) : LTerms :=
  termsX q (baseTerms f.base) ++ (nzB f.logs).flatMap fun l =>
    [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) + lvlFn l.b (tauq q z) * yX q inp.P W z),
     (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) - lvlFn l.b (tauq q z) * yX q inp.P W z)]

/-- **D-FX (HypK).** -/
noncomputable def hypKVX {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v (tauq q z) + lvlKFn σ f.w (tauq q z) * yX q inp.P W z
noncomputable def hypKTermsX {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) : LTerms :=
  termsX q (baseTerms f.base) ++ (nzK f.logs).flatMap fun l =>
    [(σ l.c, fun z => lvlKFn σ l.a (tauq q z) + lvlKFn σ l.b (tauq q z) * yX q inp.P W z),
     (-σ l.c, fun z => lvlKFn σ l.a (tauq q z) - lvlKFn σ l.b (tauq q z) * yX q inp.P W z)]
```

Each D-FX form is D-H's form, with `lvlFn a` read at `tan(qz/2)` and `Y` read as `W/cos^k`. A planned lemma states
this: off chart points, `hypVX f q W z = hypV f Y (tauq q z)` for any `Y` with `Y (tauq q z) = yX q P W z`, and
likewise for the terms.

**Sanity tests (planned, in `Test/`; they fail if the definitions are vacuous or wrong).**
- `radDeg (t⁴ + 6t² + 1) = 4` and `radDeg (2t³ + 2t) = 3`.
- `HypAlongX 1 (t² + 1) ℝ (fun _ => 1)` holds, chart points included, because `cos²(z/2)·(1 + tan²(z/2)) = 1`.
  `HypAlongX 1 (t² + 1) ℝ (fun _ => 2)` fails.
- `yX 1 (t² + 1) (fun _ => 1) = sec(z/2)`, which is `√(1 + tan²)`'s positive branch on `(−π, π)`, and `−sec` past
  `π`. So `yX` is a function of `x`, not of `t`, and the sign follows the branch along `I`.
- `hypVX` on a hand-made `HypFull` (`v = 0`, `odd = 1`, `P = t² + 1`): `hypVX f 1 1 = sec(z/2)` off chart points.

**A6d-2b-H (Hyp, across chart points).**
```lean
theorem trig_hyp_formBX … (hEven : Even (nq.q.toHyp s).P.natDegree) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Ph p.q (nq.q.toHyp s).P x ≠ 0) :
    ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
      FormB I (cvalL L e) (hypVX f p.q W) (hypTermsX f p.q W)
```
- **Proof.**
  - `branch_exists`, generalized from `lvlFn P` to any function real-analytic and non-vanishing on `I`, gives `W`.
    The function is the homogenized radicand `Σ pᵢ sinⁱ cos^{d−i}` (proof-internal, entire, equal to `lc(P)` at chart
    points).
  - On each chart-free subinterval, A6d-2a with `Y := W/cos^k ∘ (local inverse)`.
  - At a chart point `x₀`: every piece is meromorphic. The identity holds on real points on both sides, hence on a
    punctured complex neighbourhood by the identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` on
    a punctured disc). `logForm_along` at the `x` level then crosses `x₀`, with its change in `jumpLF`.
- **The branch's sign.** It is chosen once on `I`, as in A6e-E′'s `e_along_core`, and fixed on every subinterval by
  matching `cvalL L e`.
- **Odd degree needs nothing here.** For odd `deg P`, a chart point is a branch point and is excluded by `hP`. The
  odd-degree homogenization has a factor `cos^{1/2}`, so `Ph` would be stated for even degree only, and `hEven` says
  so. The 24 odd answers are A6d-2a's.

### 22.6 Path tests (checklist 5, 6)

- **2a:** `Cos[x]^3*Sqrt[Sin[x]]` (Hyp, `q = 1`, `P = 2t³ + 2t`) on `I = (0, π)`. This is the whole real domain
  component, between chart points.
- **2b:** `Sin[x]/Sqrt[1 + Sin[x]^2]` (HypK, `P = t⁴ + 6t² + 1`) on `I = ℝ`, crossing every `x = π + 2πm`. With
  `FormB`, `∫₀^{2π}` is the antiderivative's difference.
- **HypB:** `Cos[x]/Sqrt[4 - Cos[x]^2]` (`P = 3t⁴ + 10t² + 3`, even and positive) on `I = ℝ`.
- **Kernel cost is unmeasured.** Each test runs `routeTrig3` in the kernel. A7's `t`-level kernel files take 7–9 GB
  (`run_tests.py` BUDGET), and `Adr66Trig.lean` takes 10.3 GB. If a run exceeds a 13,000 MB budget, the test falls
  back to the `t`-level route output with `toTrig` checked separately, recorded as a stand-in (checklist 6) and
  reported.

### 22.7 Pre-sign-off checklist (draft)

1. **Rule 9c.** There is no new witness or certificate. `I`, `L`, `D`, `W` are ∀ or ∃, and every function is computed
   from the run's `f` (`r.fullCert`) and `p` (`toTrig`).
2. **Degenerate settings.**
   - `q = 0`: `toTrig` never gives it. A6d-P's proof derives `q ≠ 0` from `w ≠ 0`, and A6d-2-P needs the same, from
     `KHypsK`.
   - `P` constant: excluded by `checkCurve` (degree ≥ 1).
   - `I` empty: vacuous, and true.
   - `I` containing a branch point: excluded by `hP`.
   - No real domain (3 answers): every `I` violates `hcond` or `hP`, so the statement is vacuous for them. The ADR
     says so, and a test shows `hP` fails at every real `x` for `1/√(−1 − csc² x)`.
   - Odd degree with an interval crossing a chart point: refused by `hP` (a test).
   - `W` with the wrong sign: `FormB` fails. A negative control in `Test/`.
3. **Honest inputs.** The three path tests, and a 2a test on an even-positive answer between chart points
   (2a ⊂ 2b agree).
4. **Signatures.** §22.4, §22.5. Helpers stay proof-internal.
5. **Path coverage.** By the corpus table:
   - the 24 odd answers and the 17 even-negative answers are 2a's;
   - the 37 even-positive answers are 2b's;
   - the 5 G0 answers are A6e-2's;
   - the 3 answers with no real domain are vacuous, and stated as such.
6. **Stand-ins.** Only the possible kernel fallback in §22.6.
7. **Failure sites.** Rows: no branch (`branch_exists`); `tauq` not open (its analytic non-constancy); identity at a
   chart point (identity theorem); a chart point that is a branch point (`hEven`/`hP`); no realization (non-vacuity,
   below).
8. **Mutation.** A `mutants.json` beside the draft: drop `hcos`; drop `hEven`; `cos^k` → `cos^{k+1}`; swap `tauq`'s
   `q/2` → `q`; drop the `hP` disjunct at chart points.
10. **Non-vacuity.** The 2a and 2b path tests are real route outputs with nonempty `I`, and `FormB`'s `∃ F` is
    witnessed there.
12. **Controls non-vacuous.** The wrong-sign `W` and the odd-degree crossing are near the honest data.

### 22.8 Estimate and stop rule

| piece | lines |
|---|---|
| A6d-2-P (structural induction on `e_t`'s evaluation, D2 (a)) | 250–500 |
| `routeExpr3` siblings of A6e-RE (3, or 6 with D3 (a)) | 90–180 |
| A6d-2a (3 or 6 headlines, composition, realness) | 250–450 |
| A6d-2b: D-HXA/D-FX, the homogenized radicand (proof-internal) and their lemmas | 250–450 |
| A6d-2b: chart-point crossing (identity theorem, sign, 3 or 6 headlines) | 300–600 |
| tests, path tests, statement check rows, mutation | 250–450 |
| **total, D1 (b)** | **1,390–2,630** |
| total, D1 (a) (no 2b rows) | 840–1,580 |

- **Above ADR 0066 §4.4's 700–1,300.** That figure assumed the trig reads would serve routed answers as they serve
  direct ones. They don't: routed answers are reports, with no tower representation (A6d-2-P), and the chart-point
  behaviour of `Y` was left open (2b).
- **Stop rule:** 3,150 for D1 (b), 1,900 for D1 (a) (the upper estimate × 1.2, as for A6e-1 and R2-Q).

### 22.9 Questions for sign-off

- D1 (scope), D2 (pullback), D3 (unnormalized constructors);
- the new definitions `radDeg`, D-HXA (`HypAlongX`), D-FX0 (`yX`, `termsX`) and D-FX (six forms);
- the statements §22.4–§22.5;
- the stop rule.

### 22.10 Decisions in principle (lead, 2026-12-16, verbatim)

> A6d-2 in principle: D1 (b) including crossing chart points for even-degree radicands; D2 (a) one answer-independent
> pullback lemma reusable for G0; D3 state the unnormalized constructors if cheap. After the budget gate lands, merge
> §22 and bring D-HX, D-HXA, D-FX and the statements for formal sign-off. If a path test exceeds 13,000 MB, use a
> recorded stand-in as planned.

**Since then.** D-HX became proof-internal (§22.5); the definitions for formal sign-off are `radDeg`, D-HXA, D-FX0 and
D-FX. D3: the unnormalized constructors cost about 30 lines per headline (the proofs share every lemma), so the build
states all six entries for A6d-2a and A6d-2b; the stop rule stays 3,150, since the estimate already allowed for six.

### 22.11 The signed A6d-2-P was false; amendment `hbr` (2026-12-16)

**Formal sign-off (lead, 2026-12-16, verbatim).**

> A6d-2 signed off: radDeg, D-HXA (HypAlongX), D-FX0 (yX, termsX), D-FX (the six x-level log forms), the statements
> in ADR 0069 §22.4–§22.5 (A6d-2-P, A6d-2a, A6d-2b, all six entry points), stop rule 3,150. Build it, including the
> non-vacuity sanity pair.

**The error (found at the start of the build, before any proof).**
- `cvalL L e` reads every `log` node through the given `L`. `KHypsK` asks only that `L a` be analytic at `x`, with
  `exp (L a) = cvalL L a` near `x` and its germ in `D.A`. It does not ask for the principal log.
- A6d-2-P's right side, `cval (toK p.et) (tauq z) · tauq′ z`, uses the principal `Complex.log`.
- **Counterexample** (by hand, not machine-checked): `e = Cos[x]^3*Sqrt[Sin[x]]` at `x = 1`, with
  `L A := Log ∘ sin + 2πi` on the radicand and `D.A` the additive group generated by `i·x` and `½·L A`. `exp` is
  injective on `D.A`, since `n·i·x + (m/2)·Log sin x` is constant only for `n = m = 0`. `KHypsK e 1 L D` holds, and
  `cvalL L e = −(cval (toK p.et) ∘ tauq)·tauq′` near `1`, which is nonzero there.
- A6d-P (`trig_pullback`, the direct answers over `ℚ(x)`) is not affected: those integrands have no radical.
- A6d-2a and A6d-2b stayed true (on a connected `I` the sign is constant, and `∃ Y` absorbs it), but not through
  A6d-2-P as stated.

**Decision (lead, 2026-12-16, verbatim).**

> Option 2 signed off: add hbr (principal-branch hypothesis) to A6d-2-P, A6d-2a and A6d-2b; stop rule 3,150. Record
> the error and decision in §22.11. The path tests must show hbr holds on actual route outputs (non-vacuity). Also add
> to the statement-drafting checklist (ADR 0069 and the general procedure): for each hypothesis quantifying over a
> structure (branches, exp/log structures, run parameters), try an adversarial instance before sign-off.

**The amendment.**
- A6d-2-P gains
  ```lean
  (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)
  ```
  and A6d-2a (all six entries) and A6d-2b (all six entries) gain
  ```lean
  (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0)
  ```
- `hbr` is enough on its own: with `exp (L a x) = cvalL L a x`, a real `L a x` makes the argument positive, so
  `L a = Log ∘ cvalL L a` near `x` (both are analytic logarithms of the same function, equal at `x`).
- So the x-level statements are about the principal reading, as A6e-1's t-level statements are.
- **Non-vacuity:** the path tests (§22.6) show `KHypsK` and `hbr` together hold on the route outputs, with
  `L a := Log ∘ cval a`, on the stated `I`.

**Checklist.** Item 16 of the pre-sign-off checklist (`CLAUDE.md`), added in this branch: for each hypothesis that
quantifies over a structure (branches, exp/log structures and domains, realizations, run parameters), try an
adversarial instance before sign-off, and record it. For A6d-2 as amended:

| hypothesis | adversarial instance | outcome |
|---|---|---|
| `KHypsK`'s `L` | `Log + 2πi` on the radicand | refused by `hbr` (`L a x` is not real) |
| `KHypsK`'s `L` | `L` principal at `x` but not near it | impossible: two analytic logs equal at `x` agree near it |
| `KHypsK`'s `D` | `D.A` generated by only the required germs | A6d-2-P does not use `D` beyond `KHypsK`'s membership facts |
| `I` | an interval holding a branch point (odd degree) | refused by `hP` |
| `I` | an interval holding a chart point, even degree with leading coefficient `< 0` | the radicand is negative at the chart point, so no `L` meets `hbr` there |
| `W` (∃, A6d-2b) | `−W` | also a branch; `FormB` holds for at most one of `±W` with a fixed `L` (negative control) |
| `pr`, `pr2` | any producers | `hr` fixes the route's output; the statements hold for every producer pair whose run gives it |

### 22.12 A6d-2: build log (2026-12-16)

**Built** (branch `adr69-a6d2-build`), all statements proved, axioms `propext`, `Classical.choice`, `Quot.sound` only
(`#print axioms` on the thirteen headlines):
- `Risch/Analytic/TrigRouted.lean` (664 lines): A6d-2-P `trig_pullback_gen`; D-FX0′ `termsX`; A6d-2a at all six
  entry points: `trig_hyp_formB`, `trig_hypB_formB`, `trig_hypK_formB` (every `σ`), `trig_hyp_formB_base`,
  `trig_hypB_formB_base`, `trig_hypK_formB_base`.
- `Risch/Analytic/TrigRoutedX.lean` (1,086 lines): `radDeg`, D-HXA `HypAlongX`, D-FX0 `yX`, D-FX (`hypVX`/`hypTermsX`,
  `hypBVX`/`hypBTermsX`, `hypKVX`/`hypKTermsX`); A6d-2b at all six entry points: `trig_hyp_formBX`,
  `trig_hypB_formBX`, `trig_hypK_formBX`, `trig_hyp_formBX_base`, `trig_hypB_formBX_base`, `trig_hypK_formBX_base`;
  and `khyps_prin` (non-vacuity of `hbr`: the principal branch meets `KHypsK` and `hbr` where `log` arguments are
  positive and real near the point).
- All thirteen statements carry `hbr` (§22.11). The definitions are the signed text verbatim.

**The Lean statements against §22.4–§22.5's prose.** The signed text is the elaborated draft
(`~/scratch/a6e1b/DraftA6d2.lean`, §22.5); three spellings in the ADR's prose blocks differ from it, and the build
follows the draft:
- A6d-2b: `hEven : Even (radDeg P)` (the prose: `Even P.natDegree`, not a field of `Lvl 0`), and `hP` only off chart
  points, `cos(qx/2) ≠ 0 → lvlFn P (tan(qx/2)) ≠ 0` (the prose: `Ph … x ≠ 0`, `Ph` no longer a definition, §22.5).
- A6d-2b-H's terms are `hypTermsX f p.q` (Hyp's terms do not involve `y`; the prose passed `W`).
- A6d-2a's conclusion spells the terms `termsX p.q (hypTerms f)` (the signed D-FX0′; the prose wrote the `map`).

**Proof structure.**
- *A6d-2-P.* `kbridge` reads `e` at `x`; `toTrig_sound` (re-proved as `toTrig_sound_rad`, which also returns the
  radicand identity `(lvlExpr aT)(t) = A(x)` and `p.et = etOf aT terms`) gives `e = t′·e_t(t)` in `D`'s structure;
  `eval_along` evaluates `e_t` along `τ_q` as the germ of `cval (toK e_t) ∘ τ_q`, given that `D`'s logarithm of
  `e_t`'s only `log` argument is the principal one. That is where `hbr` enters: `log_principal` (an analytic log real
  at `x` is `Log` near `x`) and the radicand identity tie `D.Lg` of `aT(τ)` to `L A = Log ∘ A`.
- *A6d-2a.* `formB_trig`: A6d-2-P near each point, the chain rule for `V ∘ τ` and `logDeriv (U ∘ τ)`, the `t`-level
  identity (A6e's `*_hid` along A6e-E′'s branch, through `eAlong_of_sib` with the sibling bridge), and A6e-C
  (`logForm_along`) on `I`. `routeExpr3` provenance from `routeExpr3_hyp`/`_hypB`/`_hypK` and, unnormalized,
  `routeExpr3_base_eq` → `routeExpr2_*`/`routeExpr_hyp`.
- *A6d-2b.* The homogenized radicand `homRad q N = Σ Nᵢ sinⁱ cos^{d−i}` (`d = deg N`; entire, `= cos^d·N(tan)` off
  chart points, `= lc N` at them for even `d`); `branch_exists_gen` (a branch `W` of any analytic, real, nonvanishing
  function along `I`). At non-chart points, `nonchart_step`: a local inverse of `τ_q` (`tauq_local_inv`, from
  `Complex.arctan`; `arctan_analytic` at real points) reads `W` as a `t`-level branch `Y = yX W ∘ g`, so the family's
  `t`-level identity and `hnz` pull back (`rhs_pull`), and the sign (`sign_at`, A6e-E′'s argument at one point)
  gives `W` or `−W`. At chart points, `fill`: a meromorphic function vanishing near real points accumulating at `x₀`
  vanishes near `x₀`; `hnz` likewise. `sign_choice` fixes the sign once on `I` (A6e-E′'s `e_along_core`, for any
  two candidates). Each family's log form is packaged in `(t, y)` (`FamOK`; `famOK_hyp`, `famOK_hypB`, `famOK_hypK`);
  `checkCurve`'s `isPoly P` and `3 ≤ deg P` come from the complete certificate (`*.curve_of_full`).

**Tests.**
- `Test/Adr69A6d2.lean` (sanity, §22.5): `radDeg` on `t⁴ + 6t² + 1`, `2t³ + 2t`, `t² + 1`; **the non-vacuity pair**
  `hypAlongX_one` (`1` is a branch for `t² + 1` along `ℝ`, chart points included) and `hypAlongX_two_false`; `yX_one`
  (`sec(z/2)`) and `yX_sign_change` (opposite signs at `π/2` and `3π/2`, across the chart point `π`); `hypVX_sec`;
  the amendment: `hbr_refuses` (`Log a + 2πi` is not real) and `branch_flips` (it flips `√a`'s sign).
- Path tests (checklist 5, 10), each the headline on a corpus entry's route output with every hypothesis discharged
  for the principal branch, **`hbr` included** (the lead's requirement, §22.11):
  - `Test/Kernel/Adr69A6d2.lean`: `path_hypK` (2b, `Sin[x]/Sqrt[1 + Sin[x]^2]`, `I = ℝ`, every chart point crossed),
    `path_hypB` (2b, `Cos[x]/Sqrt[4 - Cos[x]^2]`, `I = ℝ`), and the control `odd_refused` (`Cos[x]^3*Sqrt[Sin[x]]`'s
    radicand `2t³ + 2t` has odd degree: A6d-2b does not apply). 64 s, 7.8 GB (`/usr/bin/time`, unlocked).
  - `Test/Kernel/Adr69A6d2Hyp.lean`: `path_hyp` (2a, `Sqrt[Cos[x]]*Sin[x]`, `I = (−π/2, π/2)`, a whole real domain
    component). 21 s, 6.8 GB.
  - In the kernel: `toTrig`'s output (`q = 1`, the literal `e_t`; `ctl*_ok`), the normalized radicand (`toXY`,
    `normXY`; `lit*_ok`), `e_t`'s conditions' shape, the integrands' subterm structure. By hand: `e_t`'s real
    conditions, `P ≠ 0`, `KHypsK` and `hbr` (`khyps_prin`).
  - **Stand-in (checklist 6), recorded:** the dispatch `hr` (`routeExpr3 … = .hypK …`). The kernel does not reduce
    `routeExpr3` on these radical `e_t` (probe 2026-12-16: stuck after 59 s at 9.8 GB on the HypK entry, while `toTrig`
    alone reduces in 21 s at 7.0 GB). The corpus producers' compiled run gives the tags (`Test/RouteNorm02.lean`,
    `Test/RouteNorm03.lean`: `norm hypK integralLogK`, `norm hypB integralLog`, `norm hyp integral`). This is §22.6's
    fallback for a run that does not fit; here it does not reduce at all, which I report.
  - **Changed from §22.6:** the 2a path test is `Sqrt[Cos[x]]*Sin[x]` on `(−π/2, π/2)` instead of
    `Cos[x]^3*Sqrt[Sin[x]]` on `(0, π)`. With the latter, the kernel's `toTrig` (degree-8 denominator) takes the file
    to 10.1 GB, at `run_tests.py`'s default cap (11,008 MB) once the container's ~1 GB is added; adding a budget row
    is a trust-base change, so I changed the entry instead. Both are A6d-2a's class (Hyp, normalized); the new one has
    even degree with negative leading coefficient (`P = 1 − t⁴`), the old one odd degree (kept as `odd_refused`).
  - The two kernel files were one; split for the same cap (together 10.2 GB).
- Statement check (`Test/Adr69Statements.lean`, `scripts/test_adr69_statements.py`; rows only, logic unchanged,
  applied by `notes/research/analytic-model/adr69/stmt_a6d2_apply.py`): pins of `radDeg`, `HypAlongX`, `yX`,
  `termsX`, the six D-FX forms; copies of the thirteen statements (`type_of%` and `#same_binders`); 6 controls (the
  `HypAlongX` pin on a full neighbourhood, `yX` with `cos^{deg P}`, `termsX` without `τ`, **A6d-2-P without `hbr`**
  (false: §22.11's counterexample), two binder changes); path pins on the three test files.
  `python3 scripts/test_adr69_statements.py`: "Adr69Statements negative control passed (2 positive, 71 negative
  controls; path-test statement check passed (89 statements and #guards), 3 negative controls)".
- Mutation (checklist 8; `mutants-a6d2-build.json`, proofs-on mode, the library files and `Test/Adr69A6d2.lean`):
  `python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-a6d2-build.json` (output
  `mut-a6d2-build.out`): BASE clean (helpers `sorry`'d: 0 errors; proofs on: 0 errors, 5.9 s, 6.1 GB); **8 of 8
  caught**, exit 0: P1 A6d-2-P without `hcos`; P2 A6d-2-P without `hbr` (the §22.11 error); P3 `formBX_gen` without
  `hEven`; P4 `yX` with `cos^{k+1}`; P5 `HypAlongX` with `cos(qz)`; P6 `hP` required at chart points too; P7 `termsX`
  without `τ`; P8 `HypAlongX` on a full neighbourhood.

**Size.** 2,816 lines added (Risch 1,750; tests 763, of which ~110 are the helpers copied into the second kernel
file; statement-check rows 279; script rows 24), against the estimate 1,390–2,630 and the stop rule 3,150. Over the
upper estimate by 186: the local inverse of `τ_q` and the meromorphic fill at chart points (A6d-2b) were not in the
estimate's pieces, and `khyps_prin` (non-vacuity of `hbr`) is new with §22.11.

**Checklist item 16 (adversarial instances; §22.11's table)** applies to the statements as built: every row stands.

**Not done here.** G0's 5 answers (A6e-2, as planned). The route's dispatch in the kernel for radical `e_t` (the
stand-in above).

## 23. U3's two library extensions: half-line certificates and roots in `ℚ(√d, i)` (scope for sign-off, 2026-12-16)

The lead's request (2026-12-16): "Before A6e-2: two small library extensions wanted by the tool (U3), in this order:
(1) half-line certificates: extend checkRiobooQ/QL to unbounded intervals (−∞, a) and (b, ∞), so answers for
rational integrands with real poles can say "Proved in Lean" on each interval between poles; (2) roots in
biquadratic fields (e.g. ℚ(√2, i), roots (±1 ± i)/(4√2)), so ∫ 1/(x⁴+1) is certified. Scope both with sizes and
trust-base impact for sign-off (adversarial-instance check included). Then A6e-2."

Nothing is built. Both extensions add checkers and certificate types (trust base, sign-off needed). Neither changes an
existing checker, definition or statement.

### 23.1 What the run gives (measured, 2026-12-16, compiled `#eval` on main)

- `∫ 1/(x² − 1)`: `n = 0`, two logs, `−½·log(x + 1) + ½·log(x − 1)`, no root sum. `produceQL` refuses it (no
  whole-line witness: `x − 1` and `x + 1` vanish on `ℝ`). An interval certificate (`checkRiobooQ`) covers bounded
  `[a, b]` between the poles only.
- `∫ 1/(x⁴ + 1)`: `n = 0`, no logs, one root sum `R = z⁴ + 1/256`, `S = x + 4z`. `R`'s roots are `±√2/8 ± (√2/8)·i`:
  real **and** imaginary parts in `ℚ(√2)`. R2-Q's roots are `a + b√d·i` with `a ∈ ℚ`, so `checkRootsQ` cannot list
  them.

### 23.2 (1) Half-line certificates (R2-H)

**Design.**
- **D-PH (certificate language): a positivity witness on a closed half-line, with a zero allowed at the endpoint.**
  For `p ∈ ℚ[x]`, an endpoint `b ∈ ℚ` and a side (`(b, ∞)` or `(−∞, b)`), write `s = x − b` (or `b − x`) and
  witness `p(b ± s) = s^m · (σ₀(s) + s·σ₁(s))`, with `σ₀ = c + Σ wᵢ·sᵢ²` (`c > 0`, `wᵢ ≥ 0`, R2-Q's `PosW`) and
  `σ₁ = Σ w′ⱼ·tⱼ²` (`w′ⱼ ≥ 0`). For `s > 0` every factor is positive, so `p > 0` on the open half-line. `m` lets
  `p` vanish at a **rational** endpoint: a pole of `e` there (`x − 1` at `b = 1` for `1/(x² − 1)`) leaves the open
  half-line exact.
  - *Completeness (not needed for soundness, stated for the producer):* a polynomial positive on `(0, ∞)` whose
    root at `0` has multiplicity `m` is `s^m·q` with `q > 0` on `[0, ∞)`, and `q − c` for small `c > 0` is
    nonnegative on `[0, ∞)`, hence `σ₀′ + s·σ₁` (Pólya–Szegő; **unverified** citation, not used by any proof).
- **D-NH / D-CH:** nonvanishing (`p` or `−p`) and conditions (`nonzero` by D-NH, `logArg` by D-PH only, `expArg`
  always), as R2-Q's `checkNz` and `checkCondL`.
- **D-RCH / D-RKH (certificate, checker):** `RiobooCertQL`'s fields plus the side and `b`. `checkRiobooQH` checks as
  `checkRiobooQL`, with the half-line witnesses in place of the whole-line ones. The shift `p(b ± s)` is computed by
  the checker (CompPoly `eval₂` into `CPolynomial ℚ`), never supplied (rule 9c).
- **R2Q-H (statement), the shape of R2Q-L on `J`:** if `integrateExpr e` answers `integral` and `checkRiobooQH`
  accepts, then with `J = (b, ∞)` (or `(−∞, b)`): `e`'s conditions hold on `J`, and the real form `H` read off the
  certificate (Rioboo's arguments, as R2Q-L) has `HasDerivAt H (realValAt t e) t` for every `t ∈ J`, and
  `∫_a^{a′} realValAt · e = H a′ − H a` for `a, a′ ∈ J`. Proof: R2Q-L's, through `definiteQ_core` (any open
  preconnected `J`), with the half-line facts in place of the whole-line ones.
- **Producer (untrusted, the tool's):** it factors `p(b ± s)` over `ℚ` into `s^m`, linear factors `s + r` with
  `r > 0` (witness `σ₀ = r`, `σ₁ = 1`), positive constants, and quadratics positive on `ℝ` (R2-Q's completing the
  square). Witnesses of this form multiply, since a product of sums of squares is one: the constant part becomes
  `c·c′ > 0`. It refuses any other factor.

**Limitation (decision H1).** The endpoint is rational. At a rational pole the half-line is exact. At an
irrational pole (`1/(x² − 2)` at `√2`) the certificate covers `(b, ∞)` for a rational `b > √2`. R2-Q's interval
certificates have rational endpoints too, so `(√2, b]` is covered only up to rational points.
- *Option (a):* rational endpoints, as above. I recommend (a).
- *Option (b):* endpoints at algebraic poles. The witness would carry an isolating interval and a sign argument at
  the root (a Sturm-type certificate). That is a separate stage (+600–1,000), together with exact interval endpoints
  for R2-Q.

**Size.** Checker and soundness 250–400 lines (the shift lemma `evalR (shift p b) s = evalR p (b + s)`, D-PH's
soundness, the spec); R2Q-H 60–100; producer 60–120; tests (`1/(x² − 1)` on `(1, ∞)` and `(−∞, −1)`; `1/(x² − 2)`
on `(3/2, ∞)`; forgeries) 150–250; statement rows and controls 80–120. **Total 600–990; stop rule 1,190.**

### 23.3 (2) Roots in `ℚ(√d, i)` (R2-K)

**Design.**
- **Roots in `ℚ(√d)(i)`**, as four rationals `(x₀, x₁, y₀, y₁)`, read as `(x₀ + x₁√d) + (y₀ + y₁√d)·i`.
  - This contains R2-Q's roots (`x₁ = y₀ = 0`: `a + b√d·i`) and `ℚ(√2, i)`'s (`x⁴ + 1`).
  - Arithmetic is that of `ℚ(√d)[i]`: products of `ℚ(√d)` pairs, as `dmul`.
  - `S(α, x) = A + i·B` with `A, B ∈ ℚ(√d)[x]`, both `QPoly`. R2-Q has `A ∈ ℚ[x]` and `B ∈ √d·ℚ[x]`, so R2-Q's chain
    checker `checkChainQ d A B` (unchanged, already over `ℚ(√d)[x]`) takes them as they are.
- **The field is `ℚ(√d, i)` only (decision K2), not a general `ℚ(√d, √−e)`.**
  - For a general `e`, `α^k = P + Q·√−e` with `P, Q ∈ ℚ(√d)`, so `B = √e·Σ qₖQₖ`. The chains would run over
    `ℚ(√d, √e)[x]`, a new field layer.
  - `e = 1` covers `x⁴ + 1` and `x⁴ + 4`. `e = d` is R2-Q.
- **`d` must not be a square (new check).** With `√d ∈ ℚ`, two different listed roots can be the same complex
  number: for `d = 4`, `(1, 0, 0, 0)` and `(0, ½, 0, 0)` are both `1`. The count `#roots = deg R` would then pass
  while a root is missing.
  - The checker decides `0 < d` and that `d` is not a rational square, from `Nat.sqrt` of numerator and denominator.
  - A lemma proves that this gives `√d ∉ ℚ`, hence that the reading into `ℂ` is injective.
  - R2-Q needed only `0 < d`: there the irrational part sits on `i`.
- **Nonvanishing polynomials by norms.** For a real root, `A ≠ 0` is checked as `N(A) = A·Ā ≠ 0` (`Ā` the conjugate
  over `ℚ(√d)`), a polynomial over `ℚ`. For a non-real root, `A² + B²` is checked through `N(A² + B²) ≠ 0`.
  - This is sufficient (`N(u)(t) ≠ 0 ⇒ u(t) ≠ 0`) but not necessary: a certificate can be refused when only the
    conjugate vanishes. That is a completeness loss, not a soundness risk.
  - For `x⁴ + 1`: `|S|² = x² ± √2·x + 1` and `N = x⁴ + 1 > 0`, so it passes.
  - The domain layer (interval subdivision, whole line, half line) then works on `ℚ[x]` polynomials as now. So R2-K
    gets interval, whole-line and half-line certificates by reusing (1)'s and R2-Q's domain checks.
- **Statements R2K-I, R2K-L, R2K-H:** R2Q-I, R2Q-L and R2Q-H (§23.2) with roots in `ℚ(√d, i)`; the same
  conclusions.
  - Proof: R2-Q's, with `definiteQ_data`'s root half rewritten for the new reading (`sum_gaussK`: the expansion of
    `Σ qₖ(t)·αᵏ` into `A + iB` over `ℚ(√d)`).
  - `realForm_rioboo_integral_comp` and chain soundness are reused as they are.
- **Decision K1, parallel or in place.**
  - *Option (a), parallel:* a parallel checker `checkRiobooK*` (new file), leaving R2-Q unchanged. R2-K's root sets
    contain R2-Q's, so the tool can move to R2-K at its own pace. **I recommend (a).**
  - *Option (b), in place:* generalize R2-Q. That changes signed checker bodies (`checkRootsQ`, `partAQ`, `partBQ`,
    `nonzeroPolysQ`, `RootWQ`), their statement-check pins, the flagship's certificate in `Test/Kernel/Adr66Trig.lean`
    (13,000 MB budget) and every R2-Q certificate the tool emits.
- **Producer (untrusted).** It finds roots for these `R`:
  - linear and quadratic `R`, as R2-Q;
  - `R = a(z⁴ + κ)` with `κ = μ⁴` or `κ = 4μ⁴` (`μ ∈ ℚ`), whose roots `μ(±1 ± i)/√2` or `μ(±1 ± i)` lie in
    `ℚ(√2, i)` or `ℚ(i)`. For `x⁴ + 1`, `κ = 1/256` and `μ = 1/4`.

  It refuses any other `R`. It writes one `div` chain step when `B` is a nonzero constant in `ℚ(√d)`: for `x + 4α`,
  `B = 4·Im α`.

**Size.** Field layer (arithmetic, reading into `ℂ`, injectivity from the non-square check) 150–250 lines; roots
and witnesses (`checkRootsK`, `partAK`/`partBK`, `nonzeroPolysK`, `checkRootWK`) and their soundness 250–400; the
three checkers and R2K-I/L/H, reusing R2-Q's and (1)'s domain lemmas, 250–400; producer 80–150; tests (`∫ 1/(x⁴ + 1)`
whole line, an interval, and an R2-Q certificate re-expressed; forgeries) 200–300; statement rows and controls
100–150. **Total 1,030–1,650; stop rule 1,980.**

### 23.4 Trust-base impact

| item | new trust base (sign-off) | existing trust base changed |
|---|---|---|
| (1) R2-H | D-PH `PosWH`, `checkPosH`, the shift; D-NH `checkNzH`; D-CH `checkCondH`; D-RCH `RiobooCertQH`; D-RKH `checkRiobooQH`; statement R2Q-H | none |
| (2) R2-K, K1 (a) | the `ℚ(√d, i)` reading and the non-square check; `checkRootsK`, `partAK`, `partBK`, `nonzeroPolysK`, `checkRootWK`, `RootWK`; `RiobooCertK`/`KL`/`KH` and their checkers; statements R2K-I/L/H | none (R2-Q's `checkChainQ` reused unchanged) |
| (2) R2-K, K1 (b) | the same | R2-Q's signed checker bodies, their pins, the flagship's certificate |

Statement checks for both join `Test/Adr69Statements.lean` and `scripts/test_adr69_statements.py`: pins of the new
checkers' bodies, copies of the statements, controls. These are rows only; the logic is unchanged.

### 23.5 Adversarial instances (checklist item 16)

For each hypothesis that quantifies over a structure, a certificate built to pass as many checks as possible while
the claim is false. In R2-H and R2-K that structure is the certificate: both statements quantify over **every**
accepted certificate. The run (`integrateExpr e`'s answer) is fixed by `hr`.

| statement | adversarial certificate | caught by |
|---|---|---|
| R2Q-H | endpoint `b` at a pole with `m = 0` (claims `p > 0` from `b` on) | `p(b) = 0` but `σ₀(0) ≥ c > 0`: the identity fails |
| R2Q-H | `c = 0` in `σ₀` (a square sum vanishing inside `J`) | `0 < c` decided |
| R2Q-H | a negative weight in `σ₁` | `0 ≤ w′ⱼ` decided |
| R2Q-H | the side flipped (a witness for `(b, ∞)` claimed on `(−∞, b)`) | the checker shifts by the certificate's own side, and the statement's `J` is that side |
| R2Q-H | `logArg` by a witness for `−p` | the `neg` flag refused for `logArg` (as `checkCondL`) |
| R2Q-H | an endpoint `b` where `e` has a pole, the open half-line claimed closed | `J` open: `b ∉ J` |
| R2K-* | `d = 4` with roots `(1,0,0,0)` and `(0,½,0,0)` (both `1`) | the non-square check |
| R2K-* | `d = 0` or `d < 0` (`√d` read as `0`) | `0 < d` decided |
| R2K-* | roots of `R` listed with one doubled under another spelling | injectivity (non-square), then `Nodup` and the count |
| R2K-* | a chain dividing by an element whose real image is `0` (R2-Q's `d = 4` forgery) | `checkChainQ`'s norm check (unchanged) and the non-square check |
| R2K-* | a nonzero polynomial whose conjugate vanishes (`A = x − √2`, `Ā = x + √2`) | sound either way: the norm check refuses it (completeness loss only) |
| R2K-* | `im = 0` but the root not real | `im = (0, 0)` reads as `0` exactly |

Each becomes a forgery test (rule 9b).

### 23.6 Order, and questions for sign-off

- **Order.** (1) then (2), as asked. (2) gets the half-line by reusing (1)'s domain layer, so its size above assumes
  (1) is built. Then A6e-2.
- **Questions:**
  - H1: rational endpoints (a) or algebraic ones (b)?
  - K1: parallel checker (a) or R2-Q generalized in place (b)?
  - K2: the field `ℚ(√d, i)` only?
  - The new trust-base items of §23.4.
  - Stop rules 1,190 for (1) and 1,980 for (2).

### 23.7 Sign-off (lead, 2026-12-16, verbatim)

> Signed off: H1(a) rational endpoints, K1(a) separate R2-K checker (R2-Q untouched), K2 ℚ(√d, i) only; the new
> trust-base items in §23.4; stop rules 1,190 for R2-H and 1,980 for R2-K; all 12 forgeries as tests. Order: R2-H,
> then R2-K, then A6e-2. Bring each checker diff for sign-off before merging, and tell the main session when each
> lands so the tool's "Proved in Lean" path switches on.
### 23.8 R2-H: build log and the checker diff for sign-off (2026-12-16)

**Built** (branch `adr69-r2h`), proved, axioms `propext`, `Classical.choice`, `Quot.sound` only:
- `Risch/Analytic/RiobooHalfQ.lean` (233 lines), the new trust base:
  - D-PH `PosWH` and its checker `checkPosH`, with D-SH `shiftP` (the computed shift) and `wsos`;
  - `halfLine`;
  - D-NWH `NzWH` and `checkNzH`;
  - D-CH `checkCondH`;
  - D-RCH `RiobooCertQH` and `RiobooCertQH.toQ`;
  - D-RKH `checkRiobooQH`.

  Its lemmas:
  - `evalR_shiftP`: the shift's value, `p(b ± s)`;
  - R2H-P `checkPosH_sound`: `p > 0` on the open half-line;
  - `checkNzH_sound`, `checkCondH_sound`, `checkRiobooQH_spec`;
  - **R2Q-H `integrateExpr_halfQ`**.
- `Risch/Analytic/RiobooProduceH.lean` (83 lines), untrusted: `produceQH`, `checkedQH`. The witnesses are read off the
  shift: after `s^m`, nonnegative coefficients (even powers into `σ₀`, odd into `s·σ₁`) or a quadratic positive on `ℝ`.
- No existing checker, definition or statement changed. R2Q-H's proof reuses `definiteQ_core`.

**The checker (verbatim, the diff for sign-off).**
```lean
structure PosWH where
  m : ℕ
  w0 : PosW
  w1 : List (ℚ × Poly ℚ)

def shiftP (p : Poly ℚ) (b : ℚ) (up : Bool) : Poly ℚ :=
  CompPoly.CPolynomial.eval₂Hom CompPoly.CPolynomial.CHom
    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p

def wsos (l : List (ℚ × Poly ℚ)) : Poly ℚ := (l.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum

def checkPosH (p : Poly ℚ) (b : ℚ) (up : Bool) (w : PosWH) : Bool :=
  decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&
    decide (shiftP p b up = CompPoly.CPolynomial.X ^ w.m *
      (CompPoly.CPolynomial.C w.w0.c + wsos w.w0.sq + CompPoly.CPolynomial.X * wsos w.w1))

def halfLine (b : ℚ) (up : Bool) : Set ℝ := if up then Set.Ioi (b : ℝ) else Set.Iio (b : ℝ)

structure NzWH where
  neg : Bool
  w : PosWH

def checkNzH (p : Poly ℚ) (b : ℚ) (up : Bool) (w : NzWH) : Bool := checkPosH (if w.neg then -p else p) b up w.w

def checkCondH (cd : Expr.Cond) (b : ℚ) (up : Bool) (w : NzWH) : Bool :=
  match cd with
  | .nonzero a => match polyOf a with
    | some p => checkNzH p b up w
    | none => false
  | .logArg a => match polyOf a with
    | some p => !w.neg && checkPosH p b up w.w
    | none => false
  | .expArg _ => true

structure RiobooCertQH where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWQ
  up : Bool
  b : ℚ
  nzW : List NzWH
  condW : List NzWH

def RiobooCertQH.toQ (cert : RiobooCertQH) : RiobooCertQ := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

def checkRiobooQH (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQH) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
  e.conditions.length == cert.condW.length &&
  (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)
```
`checkRiobooQH` is `checkRiobooQL` (R2-Q, signed) with `checkNz`/`checkCondL` replaced by `checkNzH`/`checkCondH`. The
generator is `x`, as R2-Q's whole-line checker.

**R2Q-H (as signed, §23.2).**
```lean
theorem integrateExpr_halfQ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQH)
    (hk : checkRiobooQH e c cert = true) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    let J := halfLine cert.b cert.up
    (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
      (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
      ∀ t ∈ J, HasDerivAt H (realValAt t e) t
```

**Tests** (`Test/Adr69R2H.lean`, compiled `#guard`s as R2-Q's, and two theorems):
- **Honest certificates accepted** (the producer's, checked):
  - `1/(x² − 1)` on `(1, ∞)` and `(−∞, −1)`, a pole at each endpoint (`m = 1`);
  - `1/((x − 1)(x² + 1))` on `(1, ∞)`, with a root sum whose roots are in `ℚ(i)`.
- **Controls refused:**
  - `1/(x² − 1)` on `(0, ∞)` (it contains the pole `1`);
  - `1/(x² − 2)`, whose real roots `±√2/4` lie outside `ℚ`, so it is R2-K's case.
- **The six forgeries of §23.5**, each near an honest witness:
  - F1: an endpoint at a pole with `m = 0`.
  - F2: `(x − 2)²` on `(1, ∞)`. The identity `p(1 + s) = 0 + 1·(s − 1)²` holds (a `#guard` shows it); only `0 < c`
    refuses it.
  - F2′ (found by the mutation run): a negative weight in `σ₀`.
  - F3: `s² − s + 1/8`. The identity with `σ₁ = −1` holds; only the signs refuse it.
  - F4: the side flipped.
  - F5: `logArg (−(x + 1))` by a `neg` witness, which is accepted as a nonvanishing witness and refused for `logArg`.
  - F6: the endpoint is not in `J` (`endpoint_not_mem`).
- `lin_pos`: R2H-P on the honest witness. 

**Statement check** (rows only, logic unchanged; `notes/research/analytic-model/adr69/stmt_r2h_apply.py`):
- pins of the checker bodies above;
- copies of `evalR_shiftP`, the three soundness lemmas and R2Q-H;
- 6 controls: the `checkPosH` pin without `0 < c` (accepts F2), without the `σ₁` signs (accepts F3), `shiftP`
  shifting the wrong way (accepts F4), `checkCondH` accepting `neg` for `logArg` (accepts F5), **R2Q-H on the closed
  half-line** (false: the honest certificate for `1/(x² − 1)` at `b = 1`, where `x² − 1 ≠ 0` fails), and a binder
  change;
- path pins on `Test/Adr69R2H.lean`.

`python3 scripts/test_adr69_statements.py`: "Adr69Statements negative control passed (2 positive, 77 negative
controls; path-test statement check passed (108 statements and #guards), 3 negative controls)" (before the two
F2′ pins were added; re-run in the gate).

**Mutation** (`mutants-r2h.json`, executable mode, the checker's file and the producer with `Test/Adr69R2H.lean`):
- **First run:** 5 of 6 caught. M6 (`checkPosH` without the `σ₀` signs) survived: no test gave `σ₀` a negative
  weight.
- **The fix:** forgery F2′, `1 − (x − 1)² = 1 + (−1)·s²` on `(1, ∞)`. The identity holds and only the `σ₀` signs
  refuse it. It is added to the tests and pinned.
- **Re-run: 6 of 6 caught, exit 0.**

**Size.** ~540 lines (Risch 316, tests 101, statement rows 95, script rows 23), against the estimate 600–990 and the stop
rule 1,190.

**Checker sign-off (lead, 2026-12-16, verbatim).**

> R2-H checker signed off (shiftP, wsos, checkPosH, halfLine, checkNzH, checkCondH, RiobooCertQH, checkRiobooQH, as in
> §23.8). Run the gate (it re-runs the statement check with the F2′ pins), tell the main session when it lands, then
> start R2-K.

### 23.9 R2-K: build log and the checker diff for sign-off (2026-12-16)

**Built** (branch `adr69-r2k`, on `adr69-r2h`), proved, axioms `propext`, `Classical.choice`, `Quot.sound` only:
- `Risch/Analytic/RiobooCheckK.lean` (765 lines), the new trust base. The field layer: `smul`, `kmul`, `kpow`,
  `kEval`, D-NS `nonSq`, D-KC `toS`/`toCK`. Then `checkRootsK`, `partAK`, `partBK`, `RootWK`, `checkRootWK`,
  `nonzeroPolysK`, and the certificates `RiobooCertK`/`KL`/`KH` with their checkers `checkRiobooK`/`KL`/`KH`.
  - Lemmas: `nonSq_irrational`; `toCK_injective`; **R2K-R `checkRootsK_sound`**; `sum_gaussK` (`Σ qₖ(t)·αᵏ = A(t) +
    i·B(t)`); `evalR_qnorm`; `svalK_ne_zero`.
  - The data and core (`definiteK_data`, `definiteK_core`): R2-Q's, with the new reading.
  - Headlines: **R2K-I `integrateExpr_definiteK`**, **R2K-L `integrateExpr_lineK`**, **R2K-H `integrateExpr_halfK`**.
- `Risch/Analytic/RiobooProduceK.lean`, untrusted: `produceKL`, `checkedKL`. Roots of linear and quadratic `R`, and
  of `a(z⁴ + κ)` with `κ = μ⁴` or `4μ⁴`; `div` chains for constant `B`; positivity for constants, definite
  quadratics, and even polynomials with nonnegative coefficients.
- Reused unchanged: R2-Q's `checkChainQ` (chains on `(A, B)` directly), `vFnQ`/`uFnQ` (through `RiobooCertK.vq`, which
  carries only `v` and the logs), R2-Q's and R2-H's domain checks. R2-Q is untouched (K1 (a)).

**The checker (verbatim, the diff for sign-off; 127 lines).**
```lean
abbrev KE := (ℚ × ℚ) × (ℚ × ℚ)

def smul (d : ℚ) (u v : ℚ × ℚ) : ℚ × ℚ := (u.1 * v.1 + d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

def kmul (d : ℚ) (u v : KE) : KE := (smul d u.1 v.1 - smul d u.2 v.2, smul d u.1 v.2 + smul d u.2 v.1)

def kpow (d : ℚ) (u : KE) : ℕ → KE
  | 0 => ((1, 0), (0, 0))
  | k + 1 => kmul d (kpow d u k) u

def kEval (d : ℚ) (R : Poly ℚ) (u : KE) : KE :=
  ((List.range (R.natDegree + 1)).map fun k => (R.coeff k • (kpow d u k).1, R.coeff k • (kpow d u k).2)).sum

def nonSq (d : ℚ) : Bool := decide (0 < d) && !decide (Rat.sqrt d * Rat.sqrt d = d)

noncomputable def toS (d : ℚ) (u : ℚ × ℚ) : ℝ := u.1 + u.2 * Real.sqrt d

noncomputable def toCK (d : ℚ) (u : KE) : ℂ := (toS d u.1 : ℂ) + (toS d u.2 : ℂ) * Complex.I

def checkRootsK (d : ℚ) (R : Poly ℚ) (rts : List KE) : Bool :=
  nonSq d && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => kEval d R u == ((0, 0), (0, 0))

def partAK (d : ℚ) (qs : List (Poly ℚ)) (r : KE) : QPoly :=
  ((List.range qs.length).map fun k =>
    (CompPoly.CPolynomial.C (kpow d r k).1.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).1.2 * qs.getD k 0)).sum

def partBK (d : ℚ) (qs : List (Poly ℚ)) (r : KE) : QPoly :=
  ((List.range qs.length).map fun k =>
    (CompPoly.CPolynomial.C (kpow d r k).2.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).2.2 * qs.getD k 0)).sum

structure RootWK where
  qs : List (Poly ℚ)
  roots : List KE
  chains : List ChainWQ

def checkRootWK {n : ℕ} (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWK) : Bool :=
  w.qs.length == rs.S.natDegree + 1 &&
    (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
    checkRootsK d rs.R w.roots && w.chains.length == w.roots.length &&
    (w.roots.zip w.chains).all fun rc => rc.1.2 == (0, 0) ||
      (checkChainQ d (partAK d w.qs rc.1) (partBK d w.qs rc.1) rc.2).isSome

def nonzeroPolysK (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWK) :
    List (Poly ℚ) :=
  [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
    rootW.flatMap fun w => w.roots.map fun r =>
      if r.2 = (0, 0) then qnorm d (partAK d w.qs r)
      else qnorm d (qmul d (partAK d w.qs r) (partAK d w.qs r) + qmul d (partBK d w.qs r) (partBK d w.qs r))

structure RiobooCertK where
  d : ℚ
  gen : Option ℕ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWK
  l : ℚ
  u : ℚ
  pts : List ℚ
  prec : ℕ

abbrev RiobooCertK.vq (cert : RiobooCertK) : RiobooCertQ :=
  ⟨cert.d, cert.gen, cert.v, cert.logs, [], cert.l, cert.u, cert.pts, cert.prec⟩

def checkRiobooK (e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n}
    (c : TowerIntegralCert T f) (cert : RiobooCertK) (a b : ℚ) : Bool :=
  let θ := genElt vals cert.gen
  let s := genExpr e vals cert.gen
  checkGen e vals cert.gen &&
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
  decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
  checkSubdiv cert.pts cert.l cert.u &&
  (pairs cert.pts).all (fun p =>
    let I := Inclusion.Interval.Icc (Risch.Interval.dDown p.1 cert.prec) (Risch.Interval.dUp p.2 cert.prec)
    (nonzeroPolysK cert.d cert.v cert.logs cert.rootW).all (fun q => noRootOn cert.prec q s p.1 p.2) &&
    e.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd) &&
    s.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd))

structure RiobooCertKL where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWK
  nzW : List NzW
  condW : List NzW

def RiobooCertKL.toK (cert : RiobooCertKL) : RiobooCertK := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

def checkRiobooKL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKL) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
  e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)

structure RiobooCertKH where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWK
  up : Bool
  b : ℚ
  nzW : List NzWH
  condW : List NzWH

def RiobooCertKH.toK (cert : RiobooCertKH) : RiobooCertK := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

def checkRiobooKH (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKH) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
  e.conditions.length == cert.condW.length &&
  (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)
```

**Tests** (`Test/Adr69R2K.lean`):
- **Accepted:**
  - **`∫ 1/(x⁴ + 1)` on all of `ℝ`** (the producer's certificate, `d = 2`, accepted by `checkRiobooKL`);
  - `2/(x² + 3)` re-expressed (`d = 3`);
  - `eˣ/(e²ˣ + 1)` through the interval checker (`d = 2`, roots `((0, 0), (±1/2, 0))`), refused with `d = 1`;
  - `z² − 1/8`'s real irrational roots `±√2/4` with `d = 2`, refused with `d = 3`.
- **The six forgeries of §23.5**, each near an honest certificate:
  - K1, `d = 4`. §23.5's example `(0, ½, 0, 0)` is not a formal root of `(z − 1)(z − 2)` in `ℚ[t]/(t² − 4)`. The test
    uses that ring's zero divisors instead: `1` and `3/2 − t/4` are both formal roots, distinct, and as many as the
    degree, yet both read as `1`. The `#guard` shows every other conjunct passes; only `nonSq` refuses.
  - K2: `d = 0`, and `d = −1/8` with real roots disguised as imaginary (the exact root check passes).
  - K3: a root listed twice.
  - K3′ (found by the mutation run): a root left out.
  - K4: the honest `x⁴ + 1` certificate with `d := 4`.
  - K4′ (found by the mutation run): a wrong chain.
  - K5: a polynomial whose conjugate vanishes, refused by the norm check (a completeness loss only).
  - K6: an imaginary part `(0, 0)` reads as real (`im_zero_real`).

**Statement check** (rows only, logic unchanged; `stmt_r2k_apply.py`, which extracts the pins verbatim from the
source):
- pins of every checker body above;
- copies of `toCK_injective`, R2K-R, `svalK_ne_zero` and R2K-I/L/H;
- 7 controls: `nonSq` without the square test (accepts K1), `nonSq` without `0 < d` (accepts K2), `checkRootsK`
  without `Nodup` (accepts K3), `kmul` with `i² = +1`, `nonzeroPolysK` checking only `A`'s norm for a non-real root,
  R2K-I with the endpoints swapped (false on `certK81`), and a binder change;
- path pins on `Test/Adr69R2K.lean`.

`python3 scripts/test_adr69_statements.py`: "Adr69Statements negative control passed (2 positive, 84 negative
controls; path-test statement check passed (130 statements and #guards), 3 negative controls)" (before the two
forgeries below were pinned).

**Mutation** (`mutants-r2k.json`, executable mode): 
- **First run:** 5 of 7 caught. M4 (`checkRootsK` without the count) and M7 (`checkRootWK` without the chain check)
  survived: no test left a root out, and none gave a wrong chain.
- **The fix:** two forgeries, both added to the tests and pinned:
  - K3′: a root left out. `Nodup` and the root check pass; only the count refuses it.
  - K4′: a wrong chain for `−i/2` (`θ/1` instead of `θ/−1`).
- **Re-run: 7 of 7 caught, exit 0.**

**Size.** RiobooCheckK 765, RiobooProduceK ~120, tests ~120, statement rows ~200, script rows ~30: about 1,240,
against the estimate 1,030–1,650 and the stop rule 1,980.

**Checker sign-off (lead, 2026-12-16, verbatim).**

> R2-K checker signed off (field layer, nonSq, checkRootsK, partAK, partBK, checkRootWK, nonzeroPolysK, the three
> certificate types and checkRiobooK/KL/KH, as in §23.9). Gate and merge after R2-H lands, then tell the main session
> so the tool's 1/(x⁴+1) line flips to "Proved in Lean". Then A6e-2.

## 24. A6e-2: the interval meaning of the G0 route's answers (draft for sign-off, 2026-12-16)

The lead's request (2026-12-16): "Go ahead: draft A6e-2 (G0 route interval meaning, 22 + 5 answers) for sign-off,
with the adversarial-instance check on every statement." This is the draft. Nothing is built.

### 24.1 Scope

- **22 answers** of `routeExpr6`'s ADR 0014 `.g0` constructor (`corpus/ROUTE_RESULTS.md`: `report rootOverLog → g0
  integral`). Their towers have log generators (`m > 0`).
- **5 answers** of the trig route, `routeExpr3`'s `.g0` (§22.1):
  - `Cos[x]·√(1+Csc x)`;
  - `Sec[2x]·Tan[2x]/(1+Sec[2x])^{3/2}`;
  - `Sec x·√(Sec x+Tan x)`;
  - `Sec x·√(1+Sec x)·Tan³x`;
  - `Csc x·√(1+Csc x)·Cot³x`.
- Not in scope (decision D1): the sibling routes `g0x`, `g0f`, `g0k` (ADR 0031, 0028F; AC-2b has their germ forms).
  No corpus answer reaches them through these constructors' interval questions yet.

### 24.2 What is there, and the plan (ADR 0069 §2.2 item 5)

**What exists:**
- **G0's realization** (`OrigRealization`): a tower `Lvl m` over `ℚ(t)` (the curve's parameter), with `ρ` into a
  differential field. `ρ`'s coordinate is pinned: `ρ t = Σ coordᵢ(x)·yⁱ`. But its generators are pinned only through
  their derivatives (`θᵢ′ = u′/u` or `u′·θᵢ`). A realization chosen independently at each point can therefore shift
  a log generator by a constant from point to point, and the readings along `J` would not be one function.
- **The fix.** `toXY_sound`'s proof sets the generators to `e`'s own values (`thetaOf S X nodes off t0`: the first
  `off` are `E(q₀X)`, the rest the values of `e`'s exp and log nodes), and `y` to `e`'s radical node's value. A
  sibling that exports this (as `toTrig_sound_rad` did for `toTrig_sound`, §22.12) pins the realization. Read in `D`'s
  structure, every generator is then the germ of a global function (`cvalL L` of a subterm, or `exp(q₀ z)`), so the
  family of tower maps along `J` is **coherent** (A6c's `CohF`, through `coherent_of_gens_mero`).
- **The generic real form** (A6c and A6d-1a: `exclSet_discrete_gen`, `cross_reps_exist_gen`,
  `realForm_cross_exists_gen`) needs only a coherent family and the certificate identity
  `mk (e) = certRHS ic (φ s)`. The identity comes from G0's `integral_identity` at every realization.
- **Regularity** of the stored tower (needed by `g0_bridge`) comes from the answer itself: `integral` is not
  `invalidTower` (`isRegularTower_of_ne_invalid`, as `Route/Sound.lean` uses).

**The trig route's 5:**
- The run is at `t` (`e_t`). A t-level family on `J_t = tan(q·J/2)` is read at `x` by composition with `τ_q`: each
  element's germ is that of `A ∘ τ_q` for its t-level function `A`, through a ring hom by the subfield argument of
  `comp_all`.
- The identity transfers by A6d-2-P (`e = e_t(τ_q)·τ_q′`, which needs `hbr`, §22.11) and the chain rule for
  `certRHS`'s derivative and `logDeriv` terms (as `rhs_pull`).
- Only between chart points (decision D3).

### 24.3 Decisions for the lead

- **D1, entry points:** (a) `.g0` only (routeExpr6 and routeExpr3; the 22 + 5), or (b) also `g0x`/`g0f`/`g0k`
  (+400–700). **I recommend (a).**
- **D2, the form:**
  - (a) the **real form** (A6d-1a's: `F` with `F′ = Re e` on `J`, equal to `realForm` off the excluded set), reusing
    the generic lemmas, or
  - (b) the complex form `FormB` (A6e-1's). That needs global functions for tower elements, which coherence gives
    only locally: a new tower reading (+300–600).
  - **I recommend (a).** Tower answers in A6c/A6d-1a are in this form.
- **D3, the trig route:** (a) between chart points only, or (b) also across them (A6d-2b's argument for G0 towers; I
  have not estimated it). **I recommend (a).** The 5 entries' radicands and their behaviour at chart points are not
  yet measured; crossing would be a later stage.

### 24.4 Statements (elaborated against main, proofs `sorry`; `~/scratch/a6e2/DraftA6e2.lean`)

**A6e-2-F (the G0 family).** For `routeExpr6`'s `.g0` `integral` answer, any `J`, branches `L` and domains `D` with
`KHypsK (toK e) x L (D x)` at every `x ∈ J`:
```lean
    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,
    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),
      (∀ a, CohF J fun x hx => φ x hx a) ∧
      ∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx)
```

**A6e-2-R (the G0 real form on `J`).** For `J` open and preconnected, A6e-2-F's family, and then the shape of
`trig_cross_of_hyps` (A6d-C):
- the excluded set is closed and discrete in `J`;
- real representatives `V`, `U`, `S` and continuous arguments `θ` exist;
- one `F : ℝ → ℝ` has `HasDerivAt F (cvalL L (toK e) t).re t` on all of `J`, with `F = realForm ic V U S θ` on
  `J \ exclSet`.

**A6e-2-T (the trig route's G0 answers, between chart points).** As A6e-2-R for `routeExpr3`'s `.g0` answer on `e_t`.
The reading is `cvalL L e`, and the hypotheses are A6d-2a's: `hkh`, `hcos`, `hcond`, and `hbr` (§22.11).

**A6e-2-X (proof-internal sibling, not a headline).** It is `toXY_sound` with the generators and `y` named:
`θ = thetaOf S X (nodes e) off t0`, `y = (radical node).eval S X`. And the `g0_bridge` sibling: the realization's
generators are those values.

No new definitions: everything is A6c's (`CohF`, `RealRep`, `ContArg`, `realForm`, `exclSet`, `certRHS`), A5b's
(`KHypsK`) or §22's (`tauq`).

### 24.5 Adversarial instances (checklist item 16)

| statement | quantified structure | adversarial instance | outcome |
|---|---|---|---|
| A6e-2-F/R | `L` | `Log + 2πi` on a log node | **true**: the generators are read through `L` itself. A shifted log is still a logarithm with the right derivative, so the realization is valid and the identity holds (no principal branch is involved, unlike A6d-2-P) |
| A6e-2-F/R | `L` | different branches of `y` (`n`-th roots) | true: `y = exp(γ·L a)` for the given `L` satisfies `yⁿ = a` |
| A6e-2-F/R | the realization (inside the proof) | a log generator shifted by a different constant at each point | **excluded by construction**: the sibling pins every generator to `e`'s own node value. Without the pin, `CohF` fails; this is the reason for A6e-2-X |
| A6e-2-F/R | `D` | `D.A` generated by only the required germs | fine: `kbridge` uses only `KHypsK`'s memberships |
| A6e-2-F/R | `J` | `J` holding a point where `e` is undefined | excluded by `hkh` (`KHypsK` gives definedness there) |
| A6e-2-F/R | producers | any | `hr` fixes the answer; regularity from `integral` |
| A6e-2-T | `L` | `Log + 2πi` on the radicand | refused by `hbr` (A6d-2-P needs the principal branch; §22.11's lesson) |
| A6e-2-T | `J` | a chart point in `J` | refused by `hcos` (D3 (a)) |
| A6e-2-T | `q` | `q < 0` (`τ_q` decreasing) | fine: composition with `τ_q` needs no orientation |
| A6e-2-T | `e_t`'s t-level hypotheses | at `tan(qx/2)` | from `hcond`, through `real_principal_hyps` (as `trig_pullback`) |

### 24.6 Checklist

1. **Rule 9c.** No new witness or certificate.
2. **Degenerate settings:**
   - `m = 0` (no generators): the family is the base field's; covered.
   - `J` empty: vacuous.
   - `ic` with no logs or roots: the real form is `V`.
3. **Honest inputs:** path tests below.
4. **Signatures:** §24.4.
5. **Path coverage:**
   - the 22: A6e-2-R;
   - the 5: A6e-2-T on their real domain components between chart points.
6. **Stand-ins:** as A6d-2's path tests, the route's dispatch (`hr`), if the kernel does not reduce `routeExpr6` on
   these inputs. A7 recorded G0's corpus entries as large (stand-in A7-Q3); the input's literal agreement is checked in
   the kernel where it reduces.
7. **Failure sites:**
   - incoherent generators: the sibling;
   - non-regular tower: `isRegularTower_of_ne_invalid`;
   - a chart point (T): `hcos`;
   - a non-principal branch (T): `hbr`;
   - no realization (non-vacuity): path tests.
8. **Mutation (at the build):** drop the generator pin (the coherence proof must fail); drop `hbr` from A6e-2-T; drop
   `hcos`.
10. **Non-vacuity:** a path test on one of the 22 (the smallest, `R-log-434`, 0.09 s) with principal `L` on an
    interval, and on one of the 5 (`Cos[x]·√(1+Csc x)` on a component of its domain), with `hkh` and `hbr` discharged
    by `khyps_prin`.

### 24.7 Estimate and stop rule

| piece | lines |
|---|---|
| A6e-2-X: `toXY_sound`'s sibling with named generators (a copy with one more conjunct, as §22.12) | 200–300 |
| the `g0_bridge` sibling (generators pinned) | 100–200 |
| A6e-2-F: the family at every `x ∈ J`, coherence | 200–350 |
| A6e-2-R from the generic lemmas | 60–120 |
| A6e-2-T: the t-level family composed with `τ_q`, the identity's chain rule | 300–500 |
| A6e-2-T assembly | 80–150 |
| tests and path tests | 250–450 |
| statement check rows and controls | 120–200 |
| **total** | **1,310–2,270** |

Stop rule **2,720** (the upper estimate × 1.2). ADR 0069 §1 estimated 1,000–2,000. The difference is the trig route's
composition (A6e-2-T) and the pinned sibling.

### 24.8 Questions for sign-off

D1, D2, D3; the statements of §24.4 (A6e-2-F, A6e-2-R, A6e-2-T); the stop rule 2,720.

## 25. U4: trig answers certified on intervals between singular points (scope for sign-off, 2026-12-16)

The lead's request (2026-12-16): "scope the trig-interval certificates the tool's U4 wants: pull back R2-Q/R2-H's
interval and half-line certificates through tan(qx/2), as R2Q-T did for the whole line, so answers like ∫ tan x and
∫ sec x are proved on each interval between singular points." Nothing is built.

### 25.1 What the run gives (measured, compiled `#eval` on main, `routeTrig3` with empty producers)

| integrand | `q` | answer (direct, `ℚ(t)`) | singular `t` | at the chart point `x = π` (`t → ±∞`) |
|---|---|---|---|---|
| `tan x` | 1 | `log(1 + t²) − log(t² − 1)` | `±1` (`x = ±π/2`) | `→ 0` on both sides |
| `sec x` | 1 | `log(t + 1) − log(t − 1)` | `±1` | `→ 0` on both sides |
| `1/(1 + sin x)` | 1 | `−2/(t + 1)` | `−1` (`x = −π/2`) | `→ 0` on both sides |

All three are R2Q-T's class (`direct`, `o.n = 0`), with rational poles in `t`. The x-intervals between singular points
are of two kinds:
- **inside one chart cell**, e.g. `tan x` on `(−π/2, π/2)`, whose `t`-image is `(−1, 1)`: a bounded open interval
  with a pole at each end;
- **across a chart point**, e.g. `tan x` on `(π/2, 3π/2)`, whose `t`-image is `(1, ∞) ∪ (−∞, −1)`, glued at
  `t = ±∞`.

### 25.2 Design

- **(1) R2-B: bounded open intervals with rational endpoints.** R2-Q's interval certificate needs `[l, u]` strictly
  inside the domain, so it cannot reach a pole at an endpoint. R2-B reduces to R2-H:
  - With `u = (s − b₁)/(b₂ − s)` mapping `(b₁, b₂)` onto `(0, ∞)`, the checker computes
    `p̃(u) = (1 + u)^{deg p}·p((b₁ + b₂u)/(1 + u))`.
  - It checks R2-H's D-PH witness for `p̃` on `(0, ∞)`, and checks `b₁ < b₂`.
  - Zeros at the endpoints are allowed: `b₁` is `u = 0` (R2-H's `s^m`), and `b₂` is `u = ∞` (a degree drop in `p̃`).
  - Certificate `RiobooCertQB` and checker `checkRiobooQB`, as R2-H's.
  - Statement R2Q-B: R2Q-H's shape on `(b₁, b₂)`.
- **(2) T-I: the pullback inside a chart cell.** For a `direct` trig answer on `ℚ(x)` (`o.n = 0`) with `q > 0`:
  - Hypotheses: an accepted `t`-certificate (R2Q-L, R2Q-H or R2Q-B) with domain `J_t`; an x-interval `I` with no
    chart point and `tan(q·I/2) ⊆ J_t`; and `KHypsK` on `I`.
  - Conclusion: `x ↦ H(tan(qx/2))` is an antiderivative of `Re e` on `I`, and
    `∫_a^b e = H(tan(qb/2)) − H(tan(qa/2))` for `a, b ∈ I`.
  - Proof: A6d-P (`trig_pullback`; direct answers have no radical, so no branch condition is needed) and the chain
    rule, on the certificate's `t`-domain.
- **(3) T-X: across chart points.** For an x-interval `I` containing chart points where `e` is defined (`KHypsK`
  there):
  - Hypotheses: two half-line certificates, on `(b, ∞)` and `(−∞, b′)`, with `tan(q·I/2)` minus the chart points
    inside their union. The two `H` are the same expression, R2-Q's real form of the same answer.
  - Limits `Lp = lim_{t→+∞} H` and `Lm = lim_{t→−∞} H`: `e` is analytic at the chart point, so
    `e_t = e(x(t))·x′(t) = O(1/t²)` and `H` converges at both ends. R2Q-T's limit lemmas (`tendsto_of_bound`),
    restricted to half-lines.
  - Conclusion: the antiderivative on `I` is `H(tan(qx/2)) + k(x)·(Lp − Lm)`, with `k(x)` the number of chart points
    in `I` left of `x`: R2Q-T's `floorForm`, restricted to `I`. Every `∫_a^b` follows.
  - For the table's three integrands, `Lp − Lm = 0`.
- **Producer (untrusted):** R2-H's witnesses through the Möbius map, and the cell decomposition of an x-interval
  computed from the singular `t`.

### 25.3 Decisions for the lead

- **U1:** (a) T-I and T-X, or (b) T-I only (intervals inside one chart cell). `tan x` and `sec x` on `(π/2, 3π/2)`
  need T-X. **I recommend (a).**
- **U2:** only R2Q-T's class (`direct` answers on `ℚ(x)`), not the routed answers (A6d-2's). Their certificates
  would be algebraic (A8-style), a separate stage. **I recommend U2 as stated.**
- **U3:** `q > 0` only, as R2Q-T (`hq : 0 < p.q`); `q < 0` reverses the cells' orientation. The corpus's `q` are
  positive.

### 25.4 Trust-base impact

New checker items: the Möbius map (computed), `checkPosB`, `checkNzB`, `checkCondB`, `RiobooCertQB`,
`checkRiobooQB`. New statements: R2Q-B, T-I, T-X. No existing checker or statement changes. The R2-K analogues
(`ℚ(√d, i)` roots on bounded intervals) are not included; they would add ~150 lines if wanted.

### 25.5 Adversarial instances (checklist item 16)

| statement | adversarial instance | caught by |
|---|---|---|
| R2Q-B | `b₁ ≥ b₂` | `b₁ < b₂` decided |
| R2Q-B | a zero inside `(b₁, b₂)` hidden by the degree drop at `b₂` | the degree drop gives a zero only at `u = ∞` (`s = b₂`); an interior zero is a zero of `p̃` at some `u > 0`, refused by D-PH |
| R2Q-B | the endpoint `b₁` at a pole with `m = 0` | D-PH's identity fails (as R2-H's F1) |
| T-I | `I` containing a singular point (`tan(q·I/2)` meeting a pole) | `tan(q·I/2) ⊆ J_t` fails (`J_t` open, the pole outside) |
| T-I | `I` containing a chart point | `cos(qx/2) ≠ 0` on `I` (T-X's case) |
| T-I | `q < 0` | `0 < q` (U3) |
| T-I | `L` arbitrary | no radical in a direct answer on `ℚ(x)`: A6d-P holds for any `L` (as R2Q-T) |
| T-X | two half-line certificates for different `H` | both read the same run's answer `c` (the statement's `H` is built from `c` and the certificates' `v`/logs, checked equal to `c`'s) |
| T-X | a chart point where `e` is undefined (`tan x` at `x = π/2` is not a chart point; `1/(1 + cos x)` at `x = π` is) | `KHypsK` at the chart point (`e` analytic there) |
| T-X | limits that do not exist | excluded: `e` analytic at the chart point forces `e_t = O(1/t²)` |

### 25.6 Estimate and stop rule

| piece | lines |
|---|---|
| R2-B: the Möbius map, `checkPosB` and its soundness, the certificate, R2Q-B | 200–350 |
| producer (R2-B; cell decomposition) | 80–150 |
| T-I (three certificate kinds, one proof) | 200–350 |
| T-X: half-line limits from analyticity at the chart point, the floor form on `I` | 350–650 |
| tests (`tan x`, `sec x`, `1/(1 + sin x)` on each cell kind; forgeries) | 250–400 |
| statement check rows and controls | 120–200 |
| **total** | **1,200–2,100** |

Stop rule **2,520**. Order after A6e-2 (or before it, if the tool's need comes first: the two are independent).

### 25.7 Questions for sign-off

U1, U2, U3; the new trust-base items of §25.4; the statements R2Q-B, T-I, T-X; the stop rule 2,520; and the order
relative to A6e-2.

### 25.8 Sign-off of §24 and §25 (lead, 2026-12-16, verbatim)

> §25 first, then §24.
> §25 signed off: U1 (include T-X), U2 (direct answers only), U3 (q > 0); trust-base items in §25.4 (Möbius map,
> checkPosB, checkNzB, checkCondB, RiobooCertQB, checkRiobooQB); statements R2Q-B, T-I, T-X; stop rule 2,520. Bring the
> checker diff before merging; tell the main session when it lands (U4).
> §24 signed off: D1 (.g0 only; record siblings g0x/g0f/g0k as later), D2 (real form), D3 (between chart points);
> statements A6e-2-F, -R, -T; stop rule 2,720.

**Recorded as later (D1):** A6e-2 for the sibling routes `g0x`, `g0f`, `g0k` (AC-2b has their germ forms).

## 25.9 Stage U4: build log (2026-12-16), and the checker diff for sign-off (trust base)

Branch `adr69-u4` (worktree `~/scratch/wt-u4`). Built in the signed order (§25 before §24).

### 25.9.1 What was built

| piece | file | status |
|---|---|---|
| R2-B: `moebP`, `checkPosB` (+ `evalR_moebP`, `checkPosB_sound`), `checkNzB`, `checkCondB` (+ soundness), `RiobooCertQB`, `checkRiobooQB` (+ `checkRiobooQB_spec`), R2Q-B `integrateExpr_boundedQ` | `Risch/Analytic/RiobooBoundedQ.lean` | proved |
| T-I: `trig_cell_gen` (one proof), `trig_cell_lineQ`, `trig_cell_halfQ`, `trig_cell_boundedQ` | `Risch/Analytic/TrigCellQ.lean` | proved |
| T-X: `tendsto_tan_left/right`, `limit_atTop/atBot_of_bound`, `trig_chart_cross` | `Risch/Analytic/TrigCellQ.lean` | proved |
| producer (untrusted): `produceQB`, `checkedQB` | `Risch/Analytic/RiobooProduceB.lean` | built |
| tests: certificates for `tan x`, `sec x`, `1/(1 + sin x)` on every cell kind; 2 controls; 4 R2-B forgeries; path tests `path_tan_cell` (T-I) and `path_tan_cross` (T-X) | `Test/Adr69U4.lean` | 18 `#guard`s, 2 path theorems |
| statement rows: 7 pins, 9 copies, 5 controls, path pins | `Test/Adr69Statements.lean`, `scripts/test_adr69_statements.py` | rows only, logic unchanged |

`#print axioms` on `trig_chart_cross`, `trig_cell_boundedQ`, `integrateExpr_boundedQ`: `[propext, Classical.choice,
Quot.sound]`. Size: 1,090 lines (`git diff --stat origin/main...HEAD -- Risch Test scripts Risch.lean`), against
the stop rule 2,520 and the estimate 1,200–2,100.

### 25.9.2 Differences from §25.2 (for sign-off)

- **T-X crosses one chart point per interval, and glues two certificates.** §25.2 described T-X on an `I` with any
  number of chart points, with the floor form `H(tan(qx/2)) + k(x)·(Lp − Lm)` from one `H`. As built,
  `trig_chart_cross` takes `x₁ < x₀ < x₂` with `x₀` the only chart point in `(x₁, x₂)`, and two half-line
  certificates `cp` (on `(b, ∞)`, left of `x₀`) and `cm` (on `(−∞, b′)`, right of `x₀`). Both are checked against
  the same run's answer `c`; their real forms `Hp`, `Hm` may differ by the choice of `d` and witnesses. Its
  antiderivative is `Hp(tan(qx/2)) − Lp` left of `x₀`, `0` at `x₀`, `Hm(tan(qx/2)) − Lm` right of it: the floor form
  normalized to vanish at `x₀`, with `Hp`, `Hm` in place of one `H`. Intervals with several chart points are covered
  by applying it on overlapping pieces and adding the integrals; no single statement for them was built. The tool's
  cases (`tan x`, `sec x` on `(π/2, 3π/2)`; `1/(1 + sin x)` on `(−π/2, 3π/2)`) have one chart point.
  **This suffices for the tool:** an interval between consecutive singular points of the tool's integrands contains
  at most one chart point. `tan x`, `sec x` (`q = 1`): singular points `π/2 + kπ`, chart points `π + 2kπ`, so each
  `(π/2 + kπ, 3π/2 + kπ)` has one (`k` even) or none (`k` odd). `1/(1 + sin x)` (`q = 1`): singular points
  `−π/2 + 2kπ`, chart points `π + 2kπ`, so each `(−π/2 + 2kπ, 3π/2 + 2kπ)` has exactly one. (Checked for these three;
  an integrand whose singular points are farther apart than `2π/q` would need the several-point form.)
- **The limits come from continuity, not analyticity.** `Re e` is continuous on a compact neighbourhood
  `[x₀ − δ, x₀ + δ] ⊆ I` (from `KHypsK` on `I`, via `trig_family_exists`), bounded by `C`; at `t = tan(qx/2)` with
  `x` in it, `|e_t(t)| ≤ (2C/q)/(1 + t²)` (the pullback). So `H` has limits at `±∞` (Mathlib's
  `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`/`_Iic`).
- **No cell decomposition in the producer.** The statements take the x-interval and the certificates' `t`-domains
  as hypotheses; which intervals to certify is the caller's (the tool's) choice. Every statement holds for any
  choice.

### 25.9.3 The checker diff (trust base, `Risch/Analytic/RiobooBoundedQ.lean`, new file; nothing existing changed)

```lean
def moebP (p : Poly ℚ) (b1 b2 : ℚ) : Poly ℚ :=
  ((List.range (p.natDegree + 1)).map fun k => CompPoly.CPolynomial.C (p.coeff k) *
    (CompPoly.CPolynomial.C b1 + CompPoly.CPolynomial.C b2 * CompPoly.CPolynomial.X) ^ k *
    (CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X) ^ (p.natDegree - k)).sum

def checkPosB (p : Poly ℚ) (b1 b2 : ℚ) (w : PosWH) : Bool :=
  decide (b1 < b2) && checkPosH (moebP p b1 b2) 0 true w

def checkNzB (p : Poly ℚ) (b1 b2 : ℚ) (w : NzWH) : Bool := checkPosB (if w.neg then -p else p) b1 b2 w.w

def checkCondB (cd : Expr.Cond) (b1 b2 : ℚ) (w : NzWH) : Bool :=
  match cd with
  | .nonzero a => match polyOf a with
    | some p => checkNzB p b1 b2 w
    | none => false
  | .logArg a => match polyOf a with
    | some p => !w.neg && checkPosB p b1 b2 w.w
    | none => false
  | .expArg _ => true

structure RiobooCertQB where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWQ
  b1 : ℚ
  b2 : ℚ
  nzW : List NzWH
  condW : List NzWH

def RiobooCertQB.toQ (cert : RiobooCertQB) : RiobooCertQ := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

def checkRiobooQB (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQB) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzB p.1 cert.b1 cert.b2 p.2) &&
  e.conditions.length == cert.condW.length &&
  (e.conditions.zip cert.condW).all (fun p => checkCondB p.1 cert.b1 cert.b2 p.2)
```

It reuses R2-H's `checkPosH` (signed, §23.8) on `(0, ∞)` and R2-Q's root and chain checks unchanged; R2-B only adds
the Möbius map and `b₁ < b₂`.

### 25.9.4 Forgeries and controls (`Test/Adr69U4.lean`)

| # | forgery or control | result |
|---|---|---|
| B1 | `b₁ = b₂ = 1` for the constant `1` (R2-H's part passes) | refused (`b₁ < b₂`) |
| B2 | `x − 1/2` on `(0, 1)`: the identity `p̃ = u^0·(c + …)` holds with `c = −1/2` | refused (`0 < c`) |
| B3 | `x` on `(0, 1)` with `m = 0` (zero at the endpoint `b₁`) | refused; `m = 1` accepted |
| B4 | `logArg (−1)` on `(0, 1)` by a witness for `1` with `neg` | refused; `logArg 1` accepted |
| C1 | `tan x` on `t ∈ (−2, 1)`, containing the pole `−1` | no certificate |
| C2 | `tan x` on `t ∈ (0, ∞)`, containing the pole `1` | no certificate |

Each forgery is near an honest certificate: B1–B3 pass R2-H's identity, and B4 passes `checkNzB`.

### 25.9.5 Statement check, mutation run

- `python3 scripts/test_adr69_statements.py`: `Adr69Statements negative control passed (2 positive, 89 negative
  controls; path-test statement check passed (147 statements and #guards), 3 negative controls)`, exit 0 (before the
  B4 and `path_tan_cross` pins). Re-run after them (`63c55b57`): `... passed (2 positive, 89 negative controls;
  path-test statement check passed (150 statements and #guards), 3 negative controls)`, exit 0. (An intermediate
  run failed, correctly: B4's block repeated B1's `#guard checkPosB (c' 1) 0 1 w1`, and a pinned line must occur
  once; the copy was dropped.) The 5 new controls: `checkPosB` without `b₁ < b₂`;
  `moebP` with `(1 + u)^k`; T-I (line) without the chart-point hypothesis (false: `1/(2 + cos x)` with the flagship
  certificate on `(0, 2π)`, whose `H(tan(x/2))` jumps at `π`); T-X subtracting `Lm` on the left (false: for
  `1/(2 + cos x)`, `Lp − Lm ≠ 0` makes `F` discontinuous at `x₀`); a binder change.
- `python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-u4.json` (output
  `mut-u4.out`), exit 0:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (4.5 s, peak 5742 MB)
M1 checkPosB without b₁ < b₂: 1 #guard failures, 0 other errors -> caught
M2 moebP with (1 + u)^k: 4 #guard failures, 0 other errors -> caught
M3 moebP with b₂ + b₁u: 3 #guard failures, 0 other errors -> caught
M4 checkCondB accepting neg for logArg: 1 #guard failures, 0 other errors -> caught
summary: 4 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], ...
```

  M4 survived the first run's spec (no test had a `logArg` condition); forgery B4 was added for it. (The first
  attempt was refused as a spec error: `TrigCellQ.lean`, imported by the tests, was missing from the draft list.)

### 25.9.6 Sign-off (lead, 2026-12-16, verbatim)

> U4 checker diff (§25.9.3: moebP, checkPosB, checkNzB, checkCondB, RiobooCertQB with toQ, checkRiobooQB) and the
> one-chart-point form of T-X (§25.9.2) signed off; note in §25.9.2 that intervals between consecutive singular
> points of the tool's integrands contain at most one chart point, so this suffices. Run the gate, merge, and tell
> the main session U4's certificates are available. Then A6e-2.

The note is in §25.9.2.
## 26. Stage A6e-2: build log (2026-12-16)

Branch `adr69-a6e2` (worktree `~/scratch/wt-a6e2`), built after U4 per the lead's order (§25.8). The statements are
the signed ones (§24.4), checked textually identical to the draft (`~/scratch/a6e2/DraftA6e2.lean`).

### 26.1 What was built

| piece | file | status |
|---|---|---|
| A6e-2-X: `assemble_kind`, `k1_pin` (`k1_of_assemble` with `y`, `θ` named), `toXY_sound_g0`, `g0_bridge_pin` | `Risch/Analytic/G0Pin.lean` | proved |
| A6e-2-F at a point: `sub_germ`, `g0_point` (the pinned realization on the values field, the identity, the generators as germs of `g0Gen`) | `Risch/Analytic/G0Cross.lean` | proved |
| provenance: `g0_reg`, `g0_reg3`, `g0_reg6` (the stored tower is regular) | same | proved |
| **A6e-2-F** `g0_family_exists`, **A6e-2-R** `g0_cross_of_hyps` | same | proved |
| composition with `τ`: `germCompG`, `germComp`, `germComp_mk`, `germComp_deriv` (the chain rule), `germComp_logDeriv`, `certRHS_comp` | same | proved |
| **A6e-2-T** `trig_g0_point`, `trig_g0_cross` | same | proved |
| path tests: `path_g0_cross` (`log(x)/√x` on `(0, ∞)`), `path_trig_g0_cross` (`Cos[x]·√(1 + Csc x)` on `(0, π)`, kernel `toTrig` 19.7 s, 6.8 GB) | `Test/Adr69A6e2.lean`, `Test/Kernel/Adr69A6e2T.lean` | every hypothesis discharged; `hr` a stand-in |
| statement rows: 3 copies, 5 controls, 7 path pins | `Test/Adr69Statements.lean`, `scripts/test_adr69_statements.py` | rows only, logic unchanged |

`#print axioms` on the three headlines: `[propext, Classical.choice, Quot.sound]`. Size: 1,116 lines (Risch,
Test, scripts), against the stop rule 2,720 and the estimate 1,310–2,270.

### 26.2 Notes for the lead

- **Proof-internal definitions** (no statement mentions them; listed for review, not for sign-off unless the lead
  wants it): `g0Y`, `g0Nodes`, `g0Gen` (the generators' functions on `ℂ`), `germCompG`, `germComp` (composition with an
  analytic map on meromorphic germs, `[f] ↦ [f ∘ τ]`, built on Mathlib's `Filter.Germ.compTendsto`).
- **The pin is exact, not up to choice.** A first version of A6e-2-X said "each generator is `0` or *some* subterm's
  value"; that lets the subterm depend on the point, and coherence needs one function per generator. The built pin
  names them: `(a, n)` from `radicand e`, `θ = thetaOf … (stepNodes e (radAtoms e a n) (some (log a))) 0 0`.
- **A6e-2-T's route.** §24.2 planned to transfer the t-level family by `comp_all`. That lemma relates two given
  maps; the x-level map is built instead as `germComp ∘ φ_t` (φ_t A6e-2-F's map at `t = tan(qx/2)`, principal
  branches), whose identity is `certRHS_comp` and A6d-2-P (`trig_pullback_gen`, which uses `hbr`). `q ≠ 0` comes
  from `toTrig_q_ne_zero`; no new hypothesis.
- **Stand-ins (checklist 6):** the dispatch `hr` in both path tests, as A7's `path_g0`/`path_trig_g0` (A7-Q3).
  Pinned by the corpus producers' compiled runs (`#guard tagR (routeExpr pr e) == "g0 integral"` in the test;
  `Test/RouteTrig01.lean` for the trig entry). `toTrig`'s output and `toXY`'s kind are checked in the kernel.

### 26.3 Adversarial instances (checklist item 16), as built

§24.5's table holds. Added: the per-point choice of the generator's subterm (above; excluded by the exact pin).
The controls: A6e-2-T without `hbr` and without `hcos` are recorded as **different statements** (their falsity is
not claimed: the conclusion is existential in the family, and a family through the other branch of `y` may exist);
A6e-2-R with the integrand negated and A6e-2-F without `KHypsK` are **false** (argued in the rows: `log(x)/√x ≠ 0` at
`x = 4`; `Log` not analytic at `0`).

### 26.4 Checks

- `python3 scripts/test_adr69_statements.py`: `Adr69Statements negative control passed (2 positive, 89 negative
  controls; path-test statement check passed (139 statements and #guards), 3 negative controls)`, exit 0.
- `python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-a6e2.json` (`mut-a6e2.out`), exit 0,
  proofs-on mode:

```
BASE (proofs on): 0 #guard failures, 0 other errors (7.0 s, peak 5692 MB)
P1 g0_bridge_pin without the generator pin: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 g0Gen reading node i instead of i - 1: 0 #guard failures, 1 other errors -> caught (proofs on)
P3 g0Y with exponent n instead of 1/n: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 A6e-2-T without hbr: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 A6e-2-T without hcos: 0 #guard failures, 1 other errors -> caught (proofs on)
P6 the chain rule without the factor τ′: 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 6 caught, 0 listed survivors, 0 unexplained survivors [], ...
```

- `python3 scripts/check_lemma_map.py --text-only`: passed (row RISCH-0069-12). `python3 scripts/check_imports.py`:
  passed.

### 26.5 Status

No trust-base change (no checker, no checker script logic). Ready to gate after U4 lands (§25.9); the branch then
merges `origin/main` first (the ADR, `Risch.lean`, the statement files and the lemma map are touched by both).

## 27. Scoping: interval meaning for the sq route (and the hyp family), compared with g0k + bounded R2-K (2026-12-16, for sign-off)

The lead (2026-12-16), verbatim:

> Decision: yes, rank sq and the hyp family against the siblings. sq's
> 552 answers are the textbook cases (arcsin, asinh, log(x+√…)) users will
> try first. Next step: a scoping note, not a build. For sq, and for hyp
> briefly: what an interval meaning would require (branch behaviour of √
> and log on real intervals, which existing A6e/R2 machinery carries over),
> the statements you'd pin, and a size estimate. Compare it with g0k +
> bounded R2-K. Send the note for sign-off; no shared-input run needed.

### 27.1 Where the traffic actually is (recorded corpus results on `main` 9cefcc3c; no new runs)

| route | integral answers (recorded) | what the integrands are | interval meaning today |
|---|---|---|---|
| `.g0` (ADR 0009, `routeExpr`) | 22 of 297 (exp/log corpus); standalone G0-Q answers 1114 of 1272 Rubi genus-0 algebraic entries (`G0Q_RUBIALG_RESULTS.md`), not yet measured through the router | one root of a rational function with a rational point: `√(1−x²)`, `1/√(x²+1)`, `x·√(x+1)` | **A6e-2** (real form, merged 78d560cd) |
| sq (ADR 0016/0017, `routeExpr2`) | 552 of 1147 (`route2_sq_results.json`) | two or more independent square roots of polynomials: 547 of 552 have two (Rubi 1.1.1.3: 404, 1.1.1.2: 93), e.g. `√x/√(1−x)`, `(1−x)^(9/2)·√(x+1)`; 5 have one (`x^(3/2)/√(x⁵+1)`) | none |
| hyp, hypB, hypK | 73 + 11 + 37 | one square root of a polynomial of degree ≥ 3 with a log/pseudo-elliptic answer (`x²/√(x³+1)`) | **A6e-1** (complex form `FormB` and the e-level A6e-RE, all six entry points; §18–§19) |
| g0k (ADR 0017 T2) | 122 of 122 (a corpus chosen in advance) | one square root of a quadratic polynomial without a rational point, so a ℚ(√d) parametrization: `√(−3x²+4x+2)`, `x/√(3x²+4x−2)` | none |

**A correction to the premise.** The textbook cases (`arcsin`, `asinh`, `log(x+√…)`: one square root of a quadratic
polynomial) do not reach sq. `routeExpr2` runs Sq only when `toXY e = none` (`Route/Run2.lean`, E6), and a single root
gives `toXY e = some p` with `p.kind = .g0`. That goes to G0 first (`Route/Run.lean:84`), then G0K, then
Hyp/HypB/HypK. The tool reports these three textbook inputs as `rootOverLog` (`Tool/Run.lean:105`), which is a
routable report. So they would go to `.g0`, which A6e-2 now covers. I have not run them through the router (the tool
does not call it, §26 and the traffic note), so "`.g0` answers them" is a reading of the dispatch, not a measurement.
Quadratics without a rational point go to g0k.

Sq's own cases are integrands with two roots of linear factors, such as `∫ √x/√(1−x) dx = arcsin √x − √x·√(1−x)`.
They appear in tables and are common, but they are not the first textbook cases.

**None of these routes reaches a user yet.** The tool calls only `integrateExpr` (its `route` is always
`"integrateExpr"`, `Tool/Run.lean:398`). So every route's interval meaning becomes visible only once routing is
wired into the tool (U6/C7).

### 27.2 sq: what an interval meaning needs

**The answer's content.** `SqResult.Holds` for `integral` says that, in any realization (`ev`, `y` with
`yᵢ² = ev Pᵢ`, and `y_S = ∏_{i∈S} yᵢ`), `srcVal = Σ_S compVal S`. Each component has one of four certificate kinds
(`Sqrt/Defs.lean`, D5):
- `zero`;
- `rat`: v1's certificate in `x` (A6e-1's `baseTerms`);
- `log`: `(w·y_S)′ + Σ c·(logDeriv(a + b·y_S) − logDeriv(a − b·y_S))`, HypB's pair shape;
- `g0`: v1's certificate in `t`, read at the coordinate `τ = Σ coordᵢ·y_Sⁱ` (`certValAt`). This is where arcsin-type
  terms come from: a log with complex coefficient of an argument that is complex on the interval.

**Branch behaviour on a real interval `J`.**
- e's real conditions (ADR 0026) need every radicand `Pᵢ > 0` on `J`. Zeros of `Pᵢ` are branch points, so `J` ends
  there. An integrable endpoint singularity, such as `1/√(1−x²)` at `±1`, is the improper-endpoint question (§17),
  not this stage.
- On `J` each `√Pᵢ` is real analytic. The realization's `yᵢ` is `εᵢ·√Pᵢ` for one sign vector `ε ∈ {±1}^k`, and
  the source integrand pins `ε` (as A6e-E′ pins one sign for Hyp).
- The log arguments `a ± b·y_S` (in `log` components), and the composed arguments `u(τ(x))` (in `g0` components), can
  be negative or complex on `J`. So the principal-log reading jumps by `2πi·c`. With an imaginary `c`, as for
  arcsin, `Re` of such a jump is a real jump of `−2π·Im c`.
- A6e-1's complex form handles exactly this. Its generic core A6e-C (`logForm_along`, `LogForm.lean`) takes any
  `(V, T)` with the germ identity on punctured neighbourhoods. It gives one analytic antiderivative on all of `J`, and
  says the log form with continuous logarithms (`ContLogLF`) differs from it by locally constant jumps in
  `jumpLF T = span_ℤ{2πi·c}`.
- The real antiderivative is `Re F`, because the integrand is real on `J`. This is the same decision as for Hyp
  (§2.2 item 4).

**What carries over unchanged.**
- A6e-C, A6e-CE (`contLogLF_exists`) and `formB_of_eAlong`.
- The germ calculus (`GermOf`, `hypReal_of`'s pattern at `M z`).
- A6e-1's sign argument (`e_along_core`: open-closed sets of `J`, the meromorphic dichotomy), generalized from 2 signs
  to `2^k` sign vectors. The cover of `J` by `2^k` relatively clopen sets has one nonempty member, so one `ε` works on
  all of `J`.
- `base_hnz` for `rat` components, and HypB's pair argument (`hypB_pair_ne_zero`) for `log` components: `R_S` is
  squarefree and non-constant by `checkIndep`, so it is never a constant square.
- `toXYk_sound_explicit` and `sq_bridge`'s construction for the e-level sibling (ev x = X), in `Risch/Analytic/`, so
  `Risch/Route/` is untouched.

**What is new.**
1. **A realization along `k` branches in `M t`**: `sqReal_germ`, `SqRealization` at the germ field with `ev` the
   evaluation at `X` and `y i` the germ of `Yᵢ`. `gen` and the constants come as in `hypReal_of`, with `k`
   generators.
2. **The log form of a `g0` component through `τ`**: `V = v∘τ`, terms `(c, u∘τ)` and `(α, S_α∘τ)`. This needs:
   - `τ` meromorphic at every point of `J`, and the composition `lvlFn u ∘ τ` meromorphic, with `τ` not locally
     constant. That follows from `checkParam`'s identity `X(τ) = x`: a locally constant `τ` would make `x` locally
     constant.
   - `hnz` for the composed terms.

   This is the one piece without a precedent in A6e-1. **The same piece serves g0k** (G0K's answer is v1's
   certificate in `t` over ℚ(√d), read at `τ`; §27.4).
3. **The `2^k` sign argument and the e-level sibling** (A6e-E′/RE's analogue).
4. **The route headline at `routeExpr6`** (sq sits in `Routed2`; lifted by the existing `_base_eq` lemmas, as
   A6e-R).

### 27.3 Statements I would pin (shapes; elaborated against `main` in the draft)

| id | statement |
|---|---|
| S-A `SqAlong P J Y` (def) | `∀ i < k, ∀ t ∈ J, AnalyticAt Y i t ∧ ∀ᶠ z in 𝓝 t, Y i z ^ 2 = lvlFn (Pᵢ) z` |
| S-F `sqSrcFn inp Y`, `sqV`, `sqTerms` (defs) | the source along `Y`, and the log form of a checked `SqCert`: per component `rat` → `baseTerms`; `log` → `w·y_S` and the pair terms; `g0` → `v∘τ_S` and `baseTerms` composed with `τ_S` |
| **Sq-H `sq_along`** | for `rischSq prod inp = .integral c h`, any open preconnected `J`, any `Y` with `SqAlong`, the source integrand analytic on `J`: `FormB J (sqSrcFn inp Y) (sqV c Y) (sqTerms c Y)` |
| **Sq-Z `sq_hnz`** | for a run answer, every `sqTerms` function is not identically zero near any point where the `Yᵢ` are branches (discharges `hnz`, as §19.2) |
| **Sq-X `sq_bridge_evX`** | `sq_bridge`'s existence half with `R.ev (Lvl.x 0) = X` |
| **Sq-E′ `sq_e_along`** | on `J` open, preconnected, nonempty, with e's real conditions at every point and every `Pᵢ` analytic and nonzero on `J`: some `Y` with `SqAlong` has `cval (toK e)` analytic on `J`, `sqSrcFn inp Y =ᶠ[𝓝[≠] t] cval (toK e)` and `cval (toK e) t = realValAt t e` at every `t ∈ J` (A6e-E′'s form: punctured equality only; §19.3's lesson) |
| **Sq-RE `sq_e_formB`** | `RAlong`'s analogue at `routeExpr6`'s sq answer: one antiderivative of `realValAt · e`'s continuation on `J`, equal to the certificate's log form up to jumps in `jumpLF` |
| Sq-Re (corollary) | `Re F` is a real antiderivative of `realValAt · e` on `J` (`HasDerivAt` on reals) |

Controls (rule 9, checklist 12):
- Sq-H without `SqAlong`'s radicand clause: false, because a wrong branch function breaks the identity.
- Sq-E′ with pointwise equality of `sqSrcFn` (§19.3's withdrawn form), labelled a different statement.
- Sq-Z without `checkIndep` (`P = [x², …]`, so `R_S` is a square and a pair term vanishes): false.
- A binder change.

Adversarial instances (item 16):
- `k = 2` with a sign vector `(+, −)`.
- A `g0` component whose `τ` has a pole in `J`.
- `R_S` of degree 2 with no real zero, `a − b·y_S` negative on all of `J` (a constant `πi` jump inside `jumpLF`).

**Standing probes (the lead's condition on §27.3, 2026-12-16).** Each is a machine-checked test or a statement-check
row in the build. The ones marked *new* were missing from the first version of §27.3.

| probe | how §27.3 covers it |
|---|---|
| `k = 1`: overlap with `.g0`, answers must agree (*new*) | the router never sends one `e` to both (Sq only when `toXY e = none`), so the probe runs the entry points directly: one integrand with one radicand (e.g. `1/√(1−x²)`), answered by G0 (A6e-2) and by Sq (`k = 1`) on the same `J`. Test: the two antiderivatives differ by a constant on `J` (both are antiderivatives of `realValAt · e` on a preconnected `J`; a lemma `antideriv_unique_on` plus the two `FormB`s). Plus a `#guard` that both runs answer `integral` |
| radicand identically zero or a perfect square (*new*) | `checkIndep` refuses: `P = [0]` and `P = [x²]` fail `gcd(P, P′) = 1` (no Bézout pair exists). Tests: forgeries with the nearest Bézout data `= false` (kernel), and Sq-Z's control (without `checkIndep`, a pair term `a − b·y_S` vanishes identically: false) |
| repeated roots (*new*) | inside one radicand (`(x−1)²·(x+1)`: not squarefree) and across radicands (`P = [x, x]` or `[x, x·(x+1)]`: not coprime). Tests: forgeries `= false`; the second also as the `2^k` sign argument's degenerate case (`y₀ = ±y₁` would make the sign vector ambiguous; `checkIndep` excludes it) |
| an interval touching a radicand's zero (*new*) | an open `J` with a zero at an end (`(0, 1)` for `√x/√(1−x)`) is the path test. A zero inside `J` (`(−1, 1)`) fails Sq-E′'s hypothesis "every `Pᵢ` analytic and nonzero on `J`" and e's real conditions at `0`. Control: Sq-E′ without the nonzero clause on `(−1, 1)` (false: no branch of `√x` is analytic at `0`) |
| a zero-length interval (*new*) | an open `J` of length zero is `∅`. Sq-H and Sq-RE hold vacuously there, Sq-E′ needs `J` nonempty (already in its statement). Test: `FormB ∅ g V T` holds for every data (records that the empty case says nothing); the path tests use nonempty `J` |
| trivial-witness control (*new*) | (a) forgeries: an `SqCert` with every component `zero` for a nonzero source, and the empty list, must be refused (`#guard` on `rischSq`); (b) mutation: `checkComp` replaced by `true` (accept everything) must be caught by a `#guard` (the forgery in (a) is then answered `integral`). Also `k = 0` (`P = []`): `checkIndep` refuses (`1 ≤ P.length`) |

Path test: `√x/√(1−x)` on `(0, 1)`. Kernel feasibility of Sq's checks is unmeasured; if it doesn't fit
`Test/Kernel/`, it uses the stand-in pattern (§24, recorded).

### 27.4 hyp, briefly

Already covered: A6e-1 gives `FormB` and the e-level A6e-RE at all six entry points (hyp, hypB, hypK, normalized and
not; HypK for every embedding), with `hnz` discharged.

The only gap is the real reading, as a corollary: `Re F` for the six A6e-RE headlines, about 60–120 lines. A real
form with continuous arctangents (R2-style, instead of `Re` of complex logs) is not proposed, as decided in §2.2
item 4.

### 27.5 g0k + bounded R2-K, for comparison

`G0KResult.integral` carries a parametrization `x = X(t)`, `y = Y(t)` over ℚ(√d) (`checkParamK`) and v1's
`IntegralCert` over ℚ(√d) for `g(t)`. It has no tower: unlike `.g0`, there are no log generators, so A6e-2's
coherence machinery is not needed.

Its interval meaning is A6e-1's pattern (a realization along one branch `Y`) plus §27.2's new piece 2 (`τ`
composition), for each embedding `σ` of ℚ(√d).

Bounded R2-K gives the real form (A6e-2's D2) on the `t`-image of each subinterval. The pull-back to `x` is T-I's
pattern through `τ` instead of `tan`. Without it the route still gets the complex form, as sq and hyp do.

### 27.6 Sizes and comparison

| stage | new pieces | estimate (lines) | stop rule |
|---|---|---|---|
| sq alone | S-A/S-F, realization along `k` branches, `τ` composition, Sq-Z, `2^k` signs, Sq-X, Sq-E′/RE, routeExpr6 lift, tests, rows | 1,300–2,100 | 2,500 |
| sq after g0k (τ composition already built) | as above, without piece 2 | 1,050–1,750 | 2,100 |
| g0k, complex form | realization along `Y` (per `σ`), `τ` composition, hnz, e-level, routeExpr6 headline, tests | 800–1,250 | 1,500 |
| + bounded R2-K and the real form through `τ` | R2-K bounded (~150), pull-back, real-form headline | +350–600 | +700 |
| hyp `Re` corollary | six corollaries | 60–120 | 200 |

Calibration (as built): A6e-1, `HypAlong.lean` 1,488 + `LogForm.lean` 231; A6e-2, 1,116 lines in all.

**Recommendation.**
1. **sq before g0k by traffic** (552 vs 122). Build it in complex form with the `Re` corollary, as Hyp.
2. **The `τ` composition first, as its own small stage.** It is the one unprecedented piece, and both sq (`g0`
   components) and g0k need it, so whichever comes second reuses it. Its risk is the meromorphy of compositions
   through a meromorphic nonconstant `τ`. If Mathlib on our pin lacks it, that piece grows.
3. **The hyp `Re` corollary folded into sq's stage** (same file pattern).
4. **g0k next**, complex form first. Bounded R2-K and the real form come with it only if the lead wants a real form
   for g0k, as A6e-2 has for `.g0`. Otherwise R2-K bounded stays on the later list.

The premise correction (§27.1) does not change this order, but it changes the reason. `.g0`, which A6e-2 covers, is
the textbook route. sq leads on recorded traffic, not on being the first cases users try.

### 27.7 Questions for sign-off

1. Order: sq (with the `τ` piece first and the hyp `Re` corollary), then g0k? Or g0k first because it is smaller?
2. sq's form: complex `FormB` plus `Re` (as Hyp), or a real form proper?
3. g0k's form: complex plus `Re`, or the real form with bounded R2-K (as `.g0`)?
4. The statements of §27.3, the controls and the stop rules of §27.6.

Commands run (read-only, on `main` 9cefcc3c): the recorded results `corpus/route*_results.json`,
`corpus/*RESULTS.md`, read with `python3` (counts by the `routed` field; radical counts by pattern); `Route/Run.lean`,
`Route/Run2.lean`, `Sqrt/Defs.lean`, `G0K/Defs.lean`, `Tool/Run.lean`, and §2, §18–§19 of this ADR.

### 27.8 Sign-off (lead, 2026-12-16, verbatim)

> Decisions on §27:
> 1. Order: the τ step first, as its own small stage (it de-risks both
>    routes, and the Mathlib composition question is the main unknown;
>    report early if support is missing). Then sq with the hyp real-part
>    corollary folded in, then g0k.
> 2/3. Form: complex form plus real-part corollary for both sq and g0k,
>    as for hyp. Bounded R2-K and real forms proper stay on the later list.
> 4. §27.3 and §27.6 approved on one condition: confirm that §27.3 covers
>    the standing probes: k = 1 (overlap with .g0, answers must agree),
>    a radicand identically zero or a perfect square, repeated roots, an
>    interval touching a radicand's zero, a zero-length interval, and a
>    trivial-witness control (a checker that accepts everything must fail
>    a test). Add any that are missing, then proceed.
>
> Yes, merge §27 to main as docs-only. Then design the τ step for
> sign-off.

All six probes were missing from §27.3 as first written; they are added there (the probes table), with how each is
tested.

## 28. The τ step: certificates read through a meromorphic coordinate (design, 2026-12-16, for sign-off)

Draft: `notes/research/analytic-model/adr69/DraftTau.lean`. It elaborates against `main` (checked with
`lake env lean -DautoImplicit=false` on the A6e-2 merge tree). Its `sorry`s are the fifteen statements below. Its three
controls and two probes are proved, or are instances of the statements.

### 28.1 What it is for, and the composition question

`sq`'s `g0` components (`CompCert.g0`, read by `certValAt ℂ z …` at `z = Σ coordᵢ·y_Sⁱ`) and G0K's answers
(`G0KResult.Holds`, read through `R.ρ : LvlK K 0 →+* L`, which reads the parameter `t` as the coordinate) both give
v1's certificate **in `t`**, read at a coordinate `τ(x)`. A6e-1 reads certificates **in `x`** (`germ_lvlFn`, with `φ x
= X`). The τ step is the same reading with `x` replaced by `τ`:
- `V = lvlFn v ∘ τ`;
- the terms `(c, lvlFn u ∘ τ)` and `(α, rootFn rs α ∘ τ)`;
- the germ identity, from which A6e-C (`logForm_along`) gives `FormB` downstream, in the sq and g0k stages.

**Composition (the lead's main unknown): supported, and not needed in general.**
- Mathlib on our pin has `MeromorphicAt.comp_analyticAt` (meromorphic after analytic, `Analysis/Meromorphic/Basic.lean:442`)
  and `meromorphicAt_comp_iff_of_deriv_ne_zero`.
- It does not have meromorphic after meromorphic, which is false in general: at a pole of `τ`, `f ∘ τ` needs `f`
  meromorphic at `∞`.
- Every function composed here is **rational** (`lvlFn`, `lvlKFn σ`, `rootFn`): a ratio of polynomial evaluations.
  So `f ∘ τ = p(τ)/q(τ)` is meromorphic by field operations on meromorphic functions alone (`MeromorphicAt.mul`,
  `.add`, `.div`, `.const`). That holds at poles of `τ` too.
- No new Mathlib-level analysis is needed. This is the main de-risking result: no report of missing support.

**The one place non-constancy matters.**
- Through a ring hom `φ : Lvl 0 →+* M s` with `φ x = [τ]`, every reading is a composition (τ-H). No hypothesis on
  `τ` is needed, since such a hom exists only for a non-constant germ.
- Sq's `evalAt` is not a hom. It divides the stored numerator by the stored denominator, with `0⁻¹ = 0`. It agrees
  with a hom exactly when `[τ]` is not a constant germ (τ-E), because then no nonzero polynomial vanishes at `[τ]`
  (`ℂ` is algebraically closed).
- The parametrization identity `X(τ) = x` (checked by `checkParam` / `checkParamK`) makes `[τ]` non-constant (τ-T).
- Non-constancy also discharges `hnz` for composed terms (τ-N): a rational `U` not identically zero, composed with a
  non-constant meromorphic `τ`, is eventually nonzero near every point.

### 28.2 Definitions for sign-off

| name | definition |
|---|---|
| D-τN `NonConstAt s τ` | `∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c` |
| D-τT `termsComp T τ` | `T.map fun (c, U) => (c, U ∘ τ)` |

### 28.3 Statements for sign-off (as in the draft)

| id | statement |
|---|---|
| τ-M `lvlFn_comp_mero`, `rootFn_comp_mero`, `lvlKFn_comp_mero`, `baseTerms_comp_mero` | `MeromorphicAt τ s` → the composition is meromorphic at `s` (every term of `termsComp (baseTerms c) τ`) |
| τ-H `germ_lvlFn_comp`, `germ_rootFn_comp` | `φ : Lvl 0 →+* M s` with `GermOf s τ (φ x)` → `GermOf s (lvlFn a ∘ τ) (φ a)`; `GermOf s (rootFn rs α ∘ τ) (rootArg s φ rs α)` |
| τ-HK `germ_lvlKFn_comp` | `ψ : LvlK k 0 →+* M s` with `ψ (const c) = σ c` and `GermOf s τ (ψ x)` → `GermOf s (lvlKFn σ a ∘ τ) (ψ a)` (G0K's reading) |
| τ-E `evalAt_eq_hom` | `t ∉ range ℂ` → some `φ : Lvl 0 →+* M s` has `φ x = t` and `evalAt ℂ t g = φ g` for every `g` |
| τ-T `not_const_of_param` | `evalAt ℂ t X = Analytic.X s` → `t ∉ range ℂ` |
| τ-NC `nonConst_of_germ` | `GermOf s τ t`, `t ∉ range ℂ` → `NonConstAt s τ` |
| τ-C `germ_certValAt_comp` | `GermOf s τ t`, `t ∉ range ℂ` → `certValAt ℂ t v logs roots` is the germ of `w ↦ (lvlFn v ∘ τ)′(w) + Σ_{(c,U) ∈ termsComp (baseTerms ⟨v, logs, roots⟩) τ} c·U′(w)/U(w)` |
| τ-N `comp_eventually_ne`, `comp_hnz`, `lvlFn_rational`, `rootFn_rational` | `MeromorphicAt τ s`, `NonConstAt s τ`, `p, q ≠ 0` → `∀ᶠ w in 𝓝[≠] s, p(τ w)/q(τ w) ≠ 0`; for `U = p/q` (`q ≠ 0`) not identically zero near some point, `U ∘ τ` is eventually nonzero near `s`; `lvlFn a` and `rootFn rs α` are such ratios |

τ-C's derivative is of the composed function, so the chain-rule factor `τ′` is inside it. A mutant that drops it,
`deriv (lvlFn v) (τ w)`, is planned (§28.6).

### 28.4 Controls and probes (rules 9, 9b; checklist items 2, 12, 16; the standing probes)

| item | kind | status in the draft |
|---|---|---|
| C1: τ-N without `NonConstAt` (`τ ≡ 0`, `p = X`, `q = 1`) | genuinely false | proved (`ctl_comp_without_nonconst`) |
| C2: τ-E without `t ∉ range ℂ` (`t = 0`: no hom out of `ℚ(x)` sends `x` to `0`) | genuinely false | proved (`ctl_evalAt_without_ht`) |
| C3: τ-NC without `t ∉ range ℂ` (constant germ) | genuinely false | proved (`ctl_nonConst_without_ht`) |
| probe: a pole of `τ` at `s` (`τ = 1/z` at `0`) | degenerate input | instance of τ-M (proved from it) |
| probe: trivial witness (`v = 0`, no logs, no roots) | degenerate witness | instance of τ-C (reads as `0`) |
| probe: a critical point of `τ` (`τ = z²` at `0`, `τ′(0) = 0`) | degenerate input | added at the build: τ-H and τ-N hold (no `τ′ ≠ 0` hypothesis; Mathlib's `meromorphicAt_comp_iff_of_deriv_ne_zero` is not used) |
| probe: a denominator vanishing at `[τ]` is impossible for non-constant `τ` (`evalAt` with stored `(t−1)/(t−1)`, `τ` non-constant) | non-canonical encoding | added at the build: τ-E gives `1`, the hom value |
| standing probes `k = 1`, a radicand zero or square, repeated roots, an interval touching a zero, a zero-length interval | route-level | not applicable to the τ step (no radicands, no interval). Each is in §27.3's probes table, for the sq stage |
| trivial-witness control (an accept-everything checker must fail a test) | route-level | no checker in the τ step. The sq stage's mutation (`checkComp := true`) covers it (§27.3) |

**Adversarial instances (item 16) on the statements quantifying over structures.**
- τ-H: a hom `φ` with `φ x` a constant germ does not exist, so the case is vacuous, not false.
- τ-HK: a `ψ` incompatible with `σ` on constants is excluded by `hc`. Without `hc`, `ψ` could read `√d` as `−σ(√d)`
  and the statement is false. A control for that is added at the build.
- τ-E: a non-canonical stored fraction is handled, since the denominator is nonzero at a non-constant germ.

### 28.5 Size and stop rule

| part | estimate (lines) |
|---|---|
| τ-M | 40–80 |
| τ-H, τ-HK (polynomial composition germs; homs out of `ℚ(x)` and `ℚ(√d)(x)` agreeing on `x` and constants) | 100–180 |
| τ-E, τ-T, τ-NC | 100–180 |
| τ-C | 60–120 |
| τ-N | 80–150 |
| tests, controls, probes, statement rows, mutants | 120–200 |
| **total** | **500–910**; stop rule **1,100** |

Calibration: A6e-1's germ layer (`GermOf`, `germ_lvlFn`, `germ_certVal`, `germ_rootFn`) is about 180 lines of
`HypAlong.lean`. τ-H generalizes it from `X` to `τ`.

### 28.6 Checklist (draft)

1. **Rule 9c.** No checker and no witnesses: every statement is about functions and germs.
2. **Degenerate settings.**
   - A constant `τ`: C1–C3, false without the hypothesis.
   - A pole of `τ`, a critical point of `τ`, the empty certificate, a non-canonical fraction: probes (§28.4).
   - Characteristic `p` and the zero derivation: not applicable (`M s` over `ℂ`, the germ derivative).
3. **Honest inputs.** τ-C on a real `g0` component comes with the sq stage's path test. τ-H on `τ = z²` is added at
   the build.
4. **Signatures.** Every piece is stated (§28.3).
5. **Path coverage.** The τ step is a library stage with no route. Its use is in sq (`g0` components) and g0k; their
   path tests exercise it.
6. **Stand-ins.** None.
7. **Failure sites.**
   - Composition not meromorphic: τ-M.
   - `evalAt` differs from the hom reading: τ-E with τ-T.
   - A composed log argument identically zero: τ-N with τ-NC.
8. **Mutation** (`mutate_common.py`, proofs-on mode, as A6e-2). Planned mutants:
   - `termsComp` drops `τ`;
   - τ-C without the chain rule (`deriv (lvlFn v) (τ w)`);
   - `NonConstAt` with `∃ c` for `∀ c`;
   - τ-H reading `a` at `w` instead of `τ w`.
9. **Corpus reach.** Not applicable (no route).
10. **Non-vacuity.** τ-E's hypothesis holds for every `g0` component's coordinate (τ-T from `checkParam`). τ-H's hom
    exists for every non-constant germ (τ-E). Shown on `τ = z²` at the build.
11. **Routing.** None changed.
12. **Controls non-vacuous.** C1–C3 are genuinely false, each at the hypothesis removed.

### 28.7 Questions for sign-off

1. D-τN and D-τT.
2. The statements of §28.3, the controls and probes of §28.4, and the stop rule of 1,100 lines.
3. Scope: τ-HK (G0K's reading over ℚ(√d)) is in this step, so g0k needs no germ-layer work of its own. Keep it here?

### 28.8 Sign-off (lead, 2026-12-16), verbatim

> Signed off: ADR 0069 §28 (ae4300d5).
> 1. Both definitions approved.
> 2. §28.3's fifteen statements, §28.4's controls, probes and mutants,
>    and the 1,100-line stop rule approved.
> 3. Yes, keep the ℚ(√d) version in this step, as long as the stage
>    stays within the stop rule; if it threatens to exceed it, split the
>    ℚ(√d) part out and report rather than pushing through.
>
> Nice work on the composition question: identifying non-constancy as the
> real hypothesis, and routing everything through rational functions of τ
> instead of general composition, was exactly right. Build it.

### 28.9 Build log (2026-12-16)

Branch `adr69-tau`. `Risch/Analytic/Tau.lean` (398 lines, imported from `Risch.lean`), `Test/Adr69Tau.lean` (184),
statement-check rows (173, `Test/Adr69Statements.lean` namespace `Adr69CheckTau` and
`scripts/test_adr69_statements.py`). About 755 lines in total, against the 500–910 estimate and the 1,100-line stop
rule. The ℚ(√d) part (τ-HK) is in, so no split was needed (§28.8 item 3). No `sorry`. `#print axioms` on the
statements gives `propext`, `Classical.choice` and `Quot.sound` only.

**Proved as signed (14 of 15):** τ-M (`lvlFn_comp_mero`, `rootFn_comp_mero`, `lvlKFn_comp_mero`, `baseTerms_comp_mero`),
τ-H (`germ_lvlFn_comp`, `germ_rootFn_comp`), τ-HK (`germ_lvlKFn_comp`), τ-E (`evalAt_eq_hom`), τ-T
(`not_const_of_param`), τ-NC (`nonConst_of_germ`), τ-C (`germ_certValAt_comp`), τ-N (`comp_eventually_ne`,
`comp_hnz`, `lvlFn_rational`). A script compared each statement with the signed draft (`ae4300d5`), whitespace
normalized: all identical. The statement check copies them from the draft text.

How the proofs go:
- Every reading goes through `hom_eq_eval₂`: a ring hom out of `ℚ(x)` is `num(φ x)/den(φ x)` on the reduced form.
- `germ_polyC_comp` reads a polynomial of `τ` as the same polynomial of `τ`'s germ.
- τ-E builds the hom as `RatFunc.liftRingHom` (`homAt`). Its hypothesis (no nonzero polynomial vanishes at a
  non-constant germ) is `eval₂_ne_zero`, by splitting over `ℂ`.
- τ-N uses the meromorphic dichotomy (`eventually_eq_zero_or_eventually_ne_zero`) at each root.
- No composition of meromorphic functions is used anywhere (§28.1).

**Finding 1 (stop and report): `rootFn_rational` as signed is false.**
- `rootFn rs α z` sums `lvlFn (coeff k) z · αᵏ` pointwise.
- At a pole of one coefficient, that coefficient's `lvlFn` reads `0` (Lean's `x/0 = 0`). The sum's reduced form has a
  pole there and also reads `0`. The two disagree.
- Machine-checked as C5 (`ctl_rootFn_rational_false`): `S = (1/x)·T + 1`, `α = 1` gives `rootFn = 1 + z⁻¹`
  (`rootFn_rsC5`), and `1 + z⁻¹` equals no `p/q` everywhere.
  - Any such `p/q` satisfies `z·p = (z+1)·q` off a finite set, so `q(0) = 0`.
  - Then `p/q` reads `0` at `0`, where `1 + z⁻¹` reads `1`.
- It is not added to the library. Proposed in its place (proved; **awaiting sign-off**):

| id | statement |
|---|---|
| τ-N′ `rootFn_rational'` | `∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → rootFn rs α z = p.eval z / q.eval z` (agreement off the zeros of `q`) |
| τ-N′ `comp_hnz'` | `comp_hnz` with `hU` in that weaker form: `∃ p q, q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U z = p.eval z / q.eval z` |

- `comp_hnz'` is strictly more general. The signed `comp_hnz` is proved as its corollary and stays.
- What τ-N is for (discharging `hnz` for the composed root terms) goes through `comp_hnz'` with `rootFn_rational'`.
- The sq stage will use that pair.

**Finding 2 (ADR text only): §28.4's note on τ-H is wrong; the statement is unaffected.**
- §28.4 says a hom `φ` with `φ x` a constant germ does not exist. It does exist when the constant is transcendental
  over `ℚ`: `x ↦ π` is a ring hom `ℚ(x) → ℂ ⊂ M s`.
- τ-H still holds there. `lvlFn a ∘ (const π)` is the constant `a(π)`, whose germ is `φ a`. The proof never uses
  non-constancy.
- So the case is true, not vacuous.

**Finding 3 (probe not constructible): the non-canonical fraction probe of §28.4.**
- Elements of `Lvl 0` are reduced by type (`Frac ℚ = {f : RatFn ℚ // f.IsReduced}`), so `evalAt` never meets a stored
  `(x−1)/(x−1)`.
- τ-E's proof does not depend on reducedness: it reads the stored `num/den` through
  `RatFunc.liftRingHom_apply_div`, valid for any nonzero denominator. It would therefore cover such a fraction.
- Recorded instead of a test.

**Controls, probes, non-vacuity** (`Test/Adr69Tau.lean`; all proved):

| item | kind | Lean |
|---|---|---|
| C1 τ-N without `NonConstAt` | genuinely false | `ctl_comp_without_nonconst` |
| C2 τ-E without `t ∉ range ℂ` | genuinely false | `ctl_evalAt_without_ht` |
| C3 τ-NC without `t ∉ range ℂ` | genuinely false | `ctl_nonConst_without_ht` |
| C4 τ-HK without `hc` (ℚ(i): `ψ` honest for `σC`, read against `conj ∘ σC`: `I = −I`) | genuinely false | `ctl_lvlKFn_without_hc` |
| C5 the signed `rootFn_rational` | genuinely false (Finding 1) | `ctl_rootFn_rational_false` |
| probe: a pole of `τ` (`1/z` at `0`) | degenerate input | instance of τ-M |
| probe: a critical point (`z²` at `0`) | degenerate input | τ-H, τ-NC, τ-N, τ-HK instances (`sq_not_const`, `germ_sq`) |
| probe: the trivial witness | degenerate witness | `certValAt ℂ t 0 [] [] = 0`, from τ-C |
| non-vacuity: `homAt`, `homAtK` exist for every non-constant germ | checklist 10 | `homAt`, `homAtK`, `homAtK_x`, `homAtK_const`; shown at `z²` |

**Statement check.** The τ block's nine new negative controls, the unchanged copy and a whitespace-only copy were run
through the script's own functions (`~/scratch/tau/run_new_rows.py`). Both honest copies compile, and all nine
perturbations are rejected. The full script runs in the gate.

**Mutation** (`python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-tau.json --root
~/scratch/wt-tau --strict-listings`, proofs-on mode, the four mutants planned in §28.6; output in
`notes/research/analytic-model/adr69/mut-tau.out`; exit 0):

| mutant | result |
|---|---|
| P1 `termsComp` drops `τ` | caught (proofs on) |
| P2 τ-C without the chain rule | caught (proofs on) |
| P3 `NonConstAt` with `∃ c` for `∀ c` | caught (proofs on) |
| P4 τ-H reading `a` at `w` | caught (proofs on) |

**Awaiting:** the lead's sign-off on τ-N′ (`rootFn_rational'`, `comp_hnz'`) in place of `rootFn_rational` (Finding 1),
before the gate. (Given in §28.10.)

### 28.10 Sign-off of τ-N′ (lead, 2026-12-16), verbatim, and its two conditions

> Approved: rootFn_rational' and comp_hnz' in place of the false
> rootFn_rational, with two conditions:
> 1. State in §28.9/§28.10 exactly which q is meant. I expect the
>    unreduced common denominator of the coefficients. Add a probe: the
>    coefficients (1+z)/z and −1/z with α = 1 sum to 1, whose reduced
>    fraction is 1/1, yet the pointwise sum at 0 is 0. Check that this case
>    is consistent with the statement as proved (it would be false if q
>    were the reduced denominator).
> 2. Confirm the statement requires q ≠ 0 as a polynomial, so only
>    finitely many points are excluded. If it doesn't, add that hypothesis
>    or a control showing the vacuous case.
> The two §28 text corrections (x ↦ π; the non-canonical-fraction probe)
> are accepted. Keep C5 as a permanent test. With those done, record this
> sign-off in §28.10 and start the gate. Good catch on the junk value.

**Condition 1: which `q`.**
- `rootFn_rational'` is existential in `p` and `q`.
- The `q` it is meant with, and the one its proof builds, is the **unreduced common denominator**
  `Q = ∏_{k ≤ deg S} den(cₖ)`: the product of the reduced denominators of `S`'s coefficients `cₖ`, mapped to `ℂ[X]`.
- New lemma (also pinned in the statement check): `rootFn_rational_den` states `Q ≠ 0` and
  `∃ p, ∀ z, Q.eval z ≠ 0 → rootFn rs α z = p.eval z / Q.eval z`, with `Q` written out.
- Its zeros are exactly the coefficients' poles, the points where a coefficient's `lvlFn` reads the junk value `0`.

The lead's probe, in `Test/Adr69Tau.lean`, all proved: `rsP`, with `S = (−1/x)·T + (1+x)/x` and `α = 1`.

| fact | Lean |
|---|---|
| `rootFn = 1` off `0` | `rootFn_rsP_ne` |
| `rootFn(0) = 0`: each coefficient reads `0` at its pole, through `lvlFn_simplePole` | `rootFn_rsP_zero` |
| with `q` the **reduced** denominator of the sum (`1`, `p = 1`), the identity is false at `0` | `probe_reduced_den_false` |
| with the unreduced `Q = x·x` the identity holds | `probe_unreduced_den`; `rootFn_rational' rsP 1` itself |

So the statement as proved is consistent with the probe. A reading with the reduced denominator would be false.

**Condition 2: `q ≠ 0`.**
- Confirmed. Both statements require it: `rootFn_rational'` concludes `q ≠ 0 ∧ …`, and `comp_hnz'`'s `hU` assumes it.
- So only the finitely many roots of `q` are excluded.
- Control `ctl_ratOff_without_q_ne_zero`: without `q ≠ 0`, the form holds for **every** `U : ℂ → ℂ`, `exp` included,
  with `p = q = 0`. The hypothesis is what makes it say something.
- Statement-check rows (two more, 11 for the τ block):
  - `rootFn_rational'` without `q ≠ 0` is rejected as a different statement.
  - `rootFn_rational_den` with its denominator dropped is rejected as false: on `rsC5`, `1 + z⁻¹` off `0` is no
    polynomial.

**Re-runs after the conditions:** the eleven τ rows and both honest copies pass (11 rejected, 2 compile); the mutation table is unchanged (4/4 caught, exit 0; `mut-tau.out` refreshed).

**Also:**
- C5 (`ctl_rootFn_rational_false`, with `rootFn_rsC5`) stays as a permanent test, path-pinned in
  `scripts/test_adr69_statements.py`.
- The two §28.4 text corrections are accepted as recorded in §28.9 (Findings 2 and 3).
- RISCH-0069-14 is now marked signed.

### 28.11 Merged

`adr69-tau` merged as `9b5cb6b9`, with CI record `33c5b794` (local CI passed, 0h48m, 2026-12-17).

## 29. The sq stage: form (b) for the Sq route, with the hyp real-part corollary (design, 2026-12-17, for sign-off)

The lead (2026-12-17), verbatim:

> Next: the sq stage design, with the hyp real-part corollary folded in,
> per §27. Design first, with pinned statements, controls and §27.3's
> probes table carried over; send it for sign-off before building.

The draft, with every statement elaborated against `main` (proofs `sorry`):
`notes/research/analytic-model/adr69/DraftSq.lean`. Command:
`lake env lean -DautoImplicit=false DraftSq.lean`, run in the τ build (`adr69-tau`, now merged). Output: only
`declaration uses 'sorry'` warnings. `hyp_e_formRe` is already proved there, as `rAlong_re` applied to
`hyp_e_formB`.

### 29.1 What the stage builds

The pieces follow §27.2 items 1–4. Two of them are simpler than §27.2 said (29.6, corrections 1 and 2).

1. **Branches.** `k` branches `Y i`, each a `HypAlong` branch of `yᵢ² = Pᵢ` (Hyp's definition, reused per radicand).
2. **The log form of a checked certificate along the branches**, one piece per component kind:

   | kind | `V` | terms |
   |---|---|---|
   | `rat` | `lvlFn v` | `baseTerms` |
   | `log` | `lvlFn w · y_S` | HypB's pairs on `y_S`, nondegenerate ones only (`nzB`) |
   | `g0` | `lvlFn v ∘ τ_S` | `termsComp (baseTerms …) τ_S` (the τ step) |

3. **The identity at each point.**
   - A realization `ℂ(X, Y₀, …, Y_{k−1}) ⊆ M t` (`hypReal_of` with `k` generators, the construction of `sq_bridge`).
   - `rischSq_integral_holds` read through it.
   - AC-2b's `compVal_logForm` pattern per component; τ-C for `g0`.
4. **`hnz`** for the log terms:
   - `rat`: `logArg_ne_zero` and `rootArg_ne_zero`.
   - `log`: `SqRealization.norm_ne_zero`, which uses `checkIndep`.
   - `g0`: τ-N (`comp_hnz'`). The needed non-constancy of `τ_S` comes from `checkParam`: a hom `ψ` with
     `ψ x = τ`'s germ and `ψ X = X`. The construction is in `g0_identity`'s proof; I would restate it as a lemma in
     `Risch/Analytic`, leaving `Risch/Sqrt` untouched. If `τ` were a constant `c`, then `ψ X` would be the constant
     `X(c)` (`hom_eq_eval₂`), not the germ `X`.
5. **The e-level sibling and the sign choice.** `sq_bridge`'s construction exposing `R.ev x = X`, and a one-point sign
   argument (29.6, correction 1).
6. **The route headline** at `routeExpr6`'s Sq answer (`.base (.base (.base (.base (.sq …))))`, as AC-2b's `sq_germ6`).
7. **The real part.** One generic lemma from `FormB` to its real reading. It gives Sq-Re and the six Hyp corollaries,
   each one line.

New file `Risch/Analytic/SqAlong.lean`, imported from `Risch.lean`. No change under `Risch/Route`, `Risch/Sqrt` or
`Risch/G0F`.

### 29.2 Definitions for sign-off (as in the draft)

| id | definition |
|---|---|
| D-SA `SqAlong P J Y` | `∀ i < P.length, HypAlong (P.getD i 1) J (Y i)` |
| D-SS `sqSrcFn inp Y z` | `inp.src.eval z (fun i => Y i z)` |
| D-SY `ySFn P Y n z` | `∏_{i < P.length} (if n.testBit i then Y i z else 1)` (as `SqRealization.yS`) |
| D-ST `tauFn P Y n coord z` | `Σ_{(a, j) ∈ coord.zipIdx} lvlFn a z · ySFn P Y n z ^ j` (as AC-2b's `sqCoord`) |
| D-SV `compV`, D-SL `compT` | per component: the table of 29.1 item 2 (`zero`: `0`, `[]`) |
| D-SF `sqV inp c Y`, `sqTerms inp c Y` | the sum of `compV`, the concatenation of `compT`, over `c.comps.zipIdx` |
| D-RE `FormRe J G V T` | `FormB` with `F : ℝ → ℝ`: `F′ = G` on `J`; `F − Re antiLF` locally constant off `Z`; its differences are `Re j` for some `j ∈ jumpLF T` |
| D-SE `SqEAlong`, D-SR `SqRAlong` | `EAlong` and `RAlong` with `SqAlong` and `sqSrcFn` |
| D-RR `RAlongRe inp e J VT` | `∃ Y, HypAlong inp.P J Y ∧ FormRe J (realValAt · e) (VT Y).1 (VT Y).2` |
| D-SX `SibSq inp e` | `SibHyp` with `SqRealization` |

The jump clause of `FormRe`: `jumpLF T = span_ℤ{2πi·c}`, so a real jump is `−2π·Im c` times an integer. This is the
arcsin jump of §27.2.

### 29.3 Statements for sign-off

| id | statement (in full in the draft) |
|---|---|
| **Sq-Z `sq_hnz`** | `h` (the checks of an `integral` answer: `checkIndep && checkSrcQ && checkAllComps`), and at `t` every `Y i` analytic with `Y i ² = lvlFn Pᵢ` near `t`: every term of `sqTerms inp c Y` is meromorphic at `t` and not identically zero near `t` |
| **Sq-H `sq_along`** | `h`, `J` open and preconnected, `SqAlong inp.P J Y`, the source analytic on `J`: `FormB J (sqSrcFn inp Y) (sqV inp c Y) (sqTerms inp c Y)` (`hnz` discharged by Sq-Z) |
| **Sq-X `sq_bridge_evX`** | `toXYk e = some p`: `SibSq (p.toSq s) e` |
| **Sq-E′ `sq_e_along`** | at `routeExpr6`'s `.sq p hp s r` (any `r`), `J` preconnected, `e`'s real conditions on `J`, every `Pᵢ` analytic and nonzero on `J`: `SqEAlong (p.toSq s) e J` |
| **Sq-RE `sq_e_formB`** | at `routeExpr6`'s `.sq p hp s (.integral c hc)`, `J` open and preconnected, the same hypotheses: `SqRAlong (p.toSq s) e J c` |
| **Re-B `formRe_of_formB`** | `FormB J g V T` and `g t = G t` on `J`: `FormRe J G V T` |
| **Sq-Re `sq_e_formRe`** | Sq-RE's hypotheses: `∃ Y, SqAlong ∧ FormRe J (realValAt · e) (sqV …) (sqTerms …)` |
| **Hyp-Re `rAlong_re`**, then `hyp_e_formRe`, `hypB_e_formRe`, `hypK_e_formRe` (every `σ`), and the three `_base` forms | `RAlong inp e J VT → RAlongRe inp e J VT`; each corollary has its A6e-RE headline's hypotheses |

Where these differ from §27.3's shapes:
- **Sq-H and Sq-Z take the checks `h`,** not `rischSq prod inp = .integral c h`. Every `integral` answer carries `h`,
  so this form is stronger, and it is the form the route lemma has (`hc`).
- **Sq-H has `hnz` discharged in its statement.** Hyp has two forms, `hyp_along` and `hyp_along'`; Sq gets only the
  discharged one, with Sq-Z also stated on its own.
- **Sq-E′ does not require `J` nonempty.** With `J = ∅` it picks the branches of `branch_exists`.

### 29.4 Controls (rule 9, checklist 12)

Statement-check rows. Each perturbed copy must be rejected, and each is non-vacuous for the reason given:

| control | why it is a genuine change |
|---|---|
| Sq-H with `SqAlong`'s radicand clause dropped (`AnalyticAt` only) | false. `P = [x]`, `src = y₀`, `comps = [0, 1]`, component 1 a `log` with `w = 2x/3` and no log terms (`w′ + w·P′/(2P) = 1`): the checks pass. With the analytic non-branch `Y₀ = 1` on `(0, 1)`: the source is `1`, `V = 2z/3`, `T = []`, and `FormB` would need `F′ = 1` with `F − 2t/3` locally constant. A test proves the `FormB` false and `#guard`s the checks |
| Sq-Z without `checkIndep` (the checks `checkSrcQ && checkAllComps` only) | false. `P = [x²]`, `src = 0`, `comps = [0, 0]`, component 1 a `log` with `w = 0` and the one log term `(c, a, b) = (1, x, 1)`. `checkLog` passes: `logOdd`'s norm `x² − x²` is `0`, so `logOdd = 0`. `nzB` keeps the term, and along `Y = id` the term `a − b·Y = 0` is identically zero. A `#guard` shows the checks pass without `checkIndep` and fail with it |
| Sq-E′ with pointwise equality (`sqSrcFn inp Y t = cval (toK e) t`) | a different statement: §19.3's withdrawn form |
| `SqRAlong` without its real-value clause | a different statement (as for `RAlong`) |
| `formRe_of_formB` without `hg` | false. `g = 0`, `V = 0`, `T = []`, `G = 1` on `J = (0, 1)`: `FormB` holds with `F = 0`, but `FormRe` would need `F′ = 1` with `F` locally constant on `J` |
| a binder change (Sq-H with `Y` implicit) | the usual row |
| `FormRe` pinned with `F : ℝ → ℂ` (the complex reading) | a different definition |

Tests (machine-checked, `Test/Adr69Sq.lean`):
- **Sanity tests for the definitions:**
  - `ySFn … 0 = 1`, and `ySFn … 3 = Y₀·Y₁`.
  - `SqAlong` holds on `(0, 1)` for the path input's branches and fails for `Y = 0`.
  - `FormRe (0,1) (fun _ => 1) (fun z => z) []` holds, and `FormRe (0,1) (fun _ => 1) 0 []` is false, so `FormRe`
    is not vacuous.
- **Honest-input controls (checklist 3):** the path test (29.5) discharges every hypothesis of Sq-RE and Sq-Re on a
  real corpus answer.

### 29.5 Probes (§27.3's table, carried over and updated)

| probe | test in the build |
|---|---|
| `k = 1`: overlap with `.g0`, answers agree | The router never sends one `e` to both (Sq only when `toXY e = none`; `toXYk` needs `k ≥ 2`), so the probe runs the entry points. `1/√(1−x²)` on `(−1, 1)`: Sq at `k = 1` (certificate built by the corpus tests' computable `g0c`, `X = 2t/(1+t²)`, `Y = (1−t²)/(1+t²)`, `τ = (1−y)/x`) gives `FormB` through Sq-H, and A6e-2-R (`g0_cross_of_hyps`) gives a real `F` with `F′ = Re(integrand)`. A lemma `antideriv_unique_on` (two real antiderivatives on an open preconnected `J` differ by a constant) shows `Re F_Sq − F_G0` is constant on `(−1, 1)`. `#guard`s show both runs answer `integral`. A6e-2-R's `hr` is a stand-in, as in A6e-2's path tests. If discharging A6e-2-R's hypotheses on this input takes more than about 250 lines, I stop and report before going on |
| a radicand identically zero or a perfect square | `checkIndep` refuses `P = [0]` and `P = [x²]`: the forgeries with the nearest Bézout data are refused (kernel `= false`). Also the Sq-Z control above (`P = [x²]`) |
| repeated roots | inside one radicand (`(x−1)²·(x+1)`) and across radicands (`[x, x]`, `[x, x·(x+1)]`): forgeries `= false`. The second case is where a sign vector would be ambiguous (`y₀ = ±y₁`); `checkIndep` excludes it |
| an interval touching a radicand's zero | the path test's `J = (0, 1)` for `√x/√(1−x)`, with both ends zeros. A zero inside `J`: a lemma `no_branch_at_zero` (no `Y` analytic at `0` with `Y² = z` near `0`, by orders) makes `SqAlong [x] (−1, 1)` empty, so Sq-H says nothing there. And `e`'s real conditions fail at `0` (`realValAt 0 x = 0`, not `> 0`). **Correction to §27.3** in 29.6 |
| a zero-length interval | `FormB ∅ g V T` and `FormRe ∅ G V T` hold for all data (a test records that the empty case says nothing); Sq-E′ holds for `J = ∅`; the path tests use nonempty `J` |
| trivial-witness control | (a) `SqCert`s with every component `zero` for a nonzero source, and the empty component list, are refused (`#guard` on `rischSq`); (b) the mutation `checkComp := true` is caught by a `#guard` (the forgery in (a) is then answered `integral`); `k = 0` (`P = []`) is refused by `checkIndep` (`1 ≤ P.length`). Plus the trivial witness of the form: `sqV`, `sqTerms` of the all-`zero` certificate are `0`, `[]`, and Sq-H then claims `F′ = 0`; the checks refuse it for a nonzero source, which is (a) |

**Path test** (non-vacuity, checklist 10): `√x/√(1−x)` on `J = (0, 1)` (corpus entry `m:953`, `Test/Route2Sq01.lean`).
- Its certificate has one `g0` component (`n = 3`, `coord = [0, 1/x]`, so `τ = y₀y₁/x`), so the τ step is exercised.
- Branches: `Y₀ = √z` and `Y₁ = √(1−z)`, by `branch_exists`.
- `e`'s conditions on `(0, 1)`: by hand (`realValAt t x = t > 0`, `realValAt t (1 − x) > 0`). Kernel interval
  checks can't reach the open ends, where the values are `0`.
- `hr` is a stand-in (the `#guard` on `routeExpr2`'s answer, as recorded in A7 and A6e-2).
- Sq's checks `hc`: by `decide +kernel` in `Test/Kernel/` if that fits the 300 s / 12 GB budget (unmeasured). If not,
  `hc` is a stand-in too, recorded.
- Sq-E′, Sq-RE and Sq-Re are applied. `Re F` is a real antiderivative of `√t/√(1−t)` on `(0, 1)`, with jumps
  `−2π·Im c` across `Z`.

### 29.6 Corrections to §27 (for the record)

1. **The `2^k` sign argument is not needed.**
   - §27.2 item 3 planned a cover of `J` by `2^k` clopen sets. One point suffices.
   - At `t₀ ∈ J`, the sibling gives germs `yᵢ = ±Yᵢ`. With those signs, let `A` be the set where
     `sqSrcFn − cval = 0` on a punctured neighbourhood, and `V` the set where it is `≠ 0` on one.
   - `A` and `V` are open (`isOpen_punct`) and disjoint, and the meromorphic dichotomy covers `J` by `A ∪ V` (both
     functions are meromorphic on `J`). So `J ∩ A`, which contains `t₀`, is all of `J`.
   - Hyp's `e_along_core` needs the germ fact at every point. This argument needs it at one.
   - Sq-E′ still assumes the conditions on all of `J`, for `cval`'s analyticity and real values.
2. **The "nonzero radicand" control of §27.3 was not false.**
   - §27.3 proposed "Sq-E′ without the nonzero clause on `(−1, 1)`" as a false control. But a radical node
     `exp(c·log a)` has the condition `logArg a`, whose real reading is `0 < realValAt t a`. So `e`'s real conditions
     already force every radicand positive on `J`, and dropping `hP` from Sq-E′ probably leaves a true statement.
   - I keep `hP`, as Hyp's A6e-E′ does: deriving it from `hcond` needs a link from `toLvl0` to `realValAt`, which
     does not exist yet.
   - I replace the control with `no_branch_at_zero` and the failed condition at `0` (29.5).
   - The redundancy is recorded, not proved.
3. **`k = 1` never reaches Sq through the router** (`toXYk` requires at least two radicands). This was already implicit
   in §27.3's probe row, and is now stated.

### 29.7 Pre-sign-off checklist

1. **Rule 9c.**
   - Problem data, computed from `e`: `P` and `src` (`toXYk e`).
   - Stored problem data, written by the producer and tied to the source by `checkSrcQ`: `comps`.
   - Witnesses: the `SqCert` (`IndepCert`, the `CompCert`s, including `g0`'s `X`, `Y`, `coord`).
   - Quantified, not supplied:
     - The branches `Y`: `∀` in Sq-H and Sq-Z; in Sq-E′ and Sq-RE, `∃`, fixed up to the sign at `t₀` by `e`.
     - `J`: the user's interval.
   - No sub-problem is cited.
2. **Degenerate settings.**

   | setting | outcome |
   |---|---|
   | `k = 0` | refused |
   | zero or square radicand | refused |
   | repeated roots | refused |
   | zero components | contribute `0` |
   | `log` term with `a = 0` or `b = 0` or `c = 0` | dropped by `nzB`; its contribution to the identity is `0` (`logDeriv(−u) = logDeriv u`) |
   | `g0` with `τ` having a pole in `J` | allowed: `Z` contains the pole. Test: the path certificate's `τ = y₀y₁/x` has its pole at the end `0`. A probe with `J = (−1, 1)` and `τ = 1/x` on a `k = 1` input has the pole inside |
   | empty `J` | 29.5 |
   | `J` touching a zero | 29.5 |

   Sq-H's statement is more general than its call site (any `h`, any branches). Its proof uses only `h` and the
   branch facts, and the controls test both.
3. **Honest-input controls:** the path test; and the `k = 1` probe (both entry points answer `integral` and agree).
4. **No unstated signatures:** every piece is listed in 29.3. The helpers are unpinned:
   - `sqReal_of`, the germ lemmas, the `checkParam` hom;
   - `sq_hid`, the identity at a point;
   - the one-point sign lemma, and `antideriv_unique_on`.
5. **Path coverage.**
   - The route's `integral` exit is `.sq` at `routeExpr6`, and Sq-RE covers it.
   - Every component kind lands in a stated case of `compV`/`compT`.
   - `notElementary` and `refused` claim nothing new.
   - The path test runs a real corpus entry with a `g0` component. `rat` and `log` components are exercised by Sq-Z's
     and Sq-H's tests on small inputs, plus one corpus entry with a `log` component, chosen at build time from the
     `Route2Sq` files.
6. **Stand-ins:**
   - `hr` in the path test and in the `k = 1` probe.
   - Possibly `hc` (29.5).
   - Each recorded at the build.
7. **Failure-site table:** 29.8. `python3 scripts/check_failure_sites.py notes/decisions/0069-analytic-a6e-and-jumps.md --section "29.8 Failure-site table" --draft notes/research/analytic-model/adr69/DraftSq.lean`: `failure-site check passed (11 rows, …)`, exit 0.
8. **Mutation:** at the build, from `mutate_common.py` on a spec beside the draft (`mutants-sq.json`). Mutants:
   - `compT`'s `log` case without `nzB`;
   - `tauFn` with `y_S` replaced by `Y₀`;
   - `ySFn` with the bit test negated;
   - `formRe_of_formB`'s `re` replaced by `im`.

   Each must be caught by a `#guard` or a test failing to compile.
9. **Corpus reach:** no new reach claim. The 552 recorded Sq answers get form (b) through Sq-RE when their hypotheses
   hold.
10. **Non-vacuity:** the path test (a realization exists). Failure-site row "no branches exist".
11. **Routing:** no routing change.
12. **Controls are non-vacuous:** 29.4 gives each reason.
13. **`ImplSound`:** not applicable (no level questions implemented).
14. **Statement check:** joins `Test/Adr69Statements.lean`, which is already in `ci.yml`'s step. Rows only.

### 29.8 Failure-site table

| failure site | excluded by |
|---|---|
| a function claimed a branch that is not one (wrong square) | `sq_along` (hypothesis `SqAlong`) |
| a log term identically zero near a point of `J` (A6e-C's `hnz`) | `sq_hnz` |
| a `g0` coordinate `τ` locally constant, so the composition is meaningless | `sq_hnz` (through `comp_hnz'`) |
| a pair term degenerate because `R_S` is a square | `sq_hnz` (`norm_ne_zero`, `checkIndep`) |
| the source not analytic on `J` (a radicand zero or pole inside `J`) | `sq_along` (its source-analyticity hypothesis), `sq_e_formB` (its radicand hypothesis) |
| no realization reading `x` as `X` | `sq_bridge_evX` |
| different signs at different points of `J` | `sq_e_along` |
| no branches exist (non-vacuity) | `sq_e_along` |
| `cval (toK e)` not the real integrand on `J` | `sq_e_formB` (`SqRAlong`'s real-value clause) |
| the real part taken of a non-real integrand | `formRe_of_formB` (its hypothesis that the integrand is real on the interval) |
| jumps of the real reading unaccounted for | `formRe_of_formB` (`FormRe`'s jump clause), `rAlong_re` |

### 29.9 Size and stop rule

| piece | estimate (lines) |
|---|---|
| `sqReal_of` (`k` generators), the germ lemmas, the `checkParam` hom and non-constancy | 200–260 |
| `sq_hid`, meromorphy, Sq-H | 200–260 |
| Sq-Z | 110–160 |
| Sq-X, the germ fact at a point, the one-point sign argument, Sq-E′ | 180–240 |
| Sq-RE, Sq-Re, `FormRe`, Re-B, Hyp-Re and its six corollaries | 140–200 |
| tests: sanity, controls, probes, path test, `k = 1` probe | 450–650 |
| statement rows | 80–120 |
| **total** | **1,360–1,890** |

§27.6's figures:
- sq after the τ step: 1,050–1,750, stop rule 2,100.
- The hyp `Re` corollary: 60–120, stop rule 200.

I propose the combined stop rule **2,300**. If the `k = 1` probe's A6e-2 side alone threatens to pass about 250 lines,
I stop and report (29.5).

### 29.10 Questions for sign-off

1. The definitions of 29.2, the statements of 29.3, the controls of 29.4 and the probes of 29.5.
2. The three corrections of 29.6. Especially 2: keep `hP` (redundant, as Hyp), not derive it from `hcond`.
3. The stop rule 2,300 (29.9).

### 29.11 Sign-off (lead, 2026-12-17, verbatim)

> Signed off: ADR 0069 §29 (70d77988). §29.2 definitions, §29.3
> statements (with certificate checks as hypotheses, provided the route
> headline links routeExpr6's answer to those checks), §29.4 controls,
> §29.5 probes, and the 2,300-line combined stop rule.
>
> §29.6 corrections accepted: (1) the clopen argument replaces the 2^k
> cases; (2) keep the redundant nonzero-radicand hypothesis, and record
> it as known debt to drop once the link from the real conditions exists;
> (3) the k = 1 probe through the two entry points directly.
>
> Condition: if the path test's checks exceed the kernel budget and you
> use a recorded stand-in, label it clearly in the test and ADR, don't
> count it as kernel evidence, and tell me in the build report. Also stop
> and report if A6e-2's side of the k = 1 probe passes ~250 lines, as you
> proposed. Build it.

- **The link to `routeExpr6`'s answer:** Sq-RE and Sq-Re take `hr : routeExpr6 … = .base (.base (.base (.base (.sq p hp
  s (.integral c hc)))))`. The checks `hc` are the field of the answer itself, so the headline's checks are exactly the
  ones the router's answer carries.
- **Correction 2** is recorded as known debt 54 (`notes/known-debt.md`; filed as 53, renumbered at the merge: `main`'s 53 came first).

### 29.12 Build log (2026-12-17)

Branch `adr69-sq`. Every statement of §29.3 is proved as signed. A script compared the built signatures (9 theorems,
13 definitions) with `DraftSq.lean` after whitespace normalization: identical. The five Hyp-Re corollaries signed by
shape have their A6e-RE headlines' hypotheses verbatim. `#print axioms` on `sq_along`, `sq_hnz`, `sq_bridge_evX`,
`sq_e_formB`, `sq_e_formRe` and `hypK_e_formRe_base`: `[propext, Classical.choice, Quot.sound]`.

| piece | where | status |
|---|---|---|
| D-SA … D-SX (§29.2) | `Risch/Analytic/SqAlong.lean` | as signed |
| `sqReal_of` (`k` generators), `sqReal_germ` | same | proved |
| `YBound` (helper), `toMQ_yBound`, `checkSrcQ_yBound`, `trk_yBound`, `toXYk_yBound` | same | proved |
| germs: `germ_srcK`, `germ_ySFn`, `germ_tauFn`, `germ_yS`, `GermOf.list_prod` | same | proved |
| `param_hom` (`g0_identity`'s hom restated), `tau_not_const`, `germ_tau` | same | proved |
| `certValAt_map`, `germ_comp` (per component), `sq_germs`, `sq_hid` | same | proved |
| **Sq-Z** `sq_hnz` (`comp_hnz_terms`), **Sq-H** `sq_along` | same | proved |
| **Sq-X** `sq_bridge_evX` | same | proved |
| `germ_y_of_sibSq`, `punct_eq_of_one` (the one-point argument, §29.6 correction 1), `sq_e_along_core` | same | proved |
| **Sq-E′** `sq_e_along`, **Sq-RE** `sq_e_formB` | same | proved |
| **Re-B** `formRe_of_formB`, **Sq-Re** `sq_e_formRe`, **Hyp-Re** `rAlong_re` and its six corollaries | same | proved |

**Tests** (all proved; times and peaks alone, `/usr/bin/time`, outside the lock):

| file | contents | time, peak |
|---|---|---|
| `Test/Adr69Sq.lean` | sanity tests (`ySFn`, `SqAlong`, `FormRe` holds and fails); controls `ctl_sq_along_without_radicand`, `ctl_sq_hnz_without_indep`, `ctl_formRe_without_hg` (each perturbed statement shown false on an instance whose checks pass, kernel); probes: `probe_k0`, `probe_zero_radicand`, `probe_square_radicand`, `probe_repeated_inside`, `probe_repeated_across`(`'`) (kernel `= false`), `no_branch_at_zero`, `sqAlong_empty_at_zero`, `probe_conditions_fail_at_zero`, `formB_empty`, `formRe_empty`, `sqEAlong_empty`; trivial witness: three refusal `#guard`s, `trivial_witness_form`, and the `checkComp := true` mutation's `#guard` (`acceptAllChecks` passes the all-zero forgery) | 6 s, 5.2 GB |
| `Test/Kernel/Adr69Sq.lean` | **path test** `path_sq`: `√x/√(1−x)` on `(0, 1)`, Sq-E′, Sq-RE and Sq-Re | 39 s, 10.35 GB |
| `Test/Kernel/Adr69SqK1.lean` | **the `k = 1` probe**: `probe_k1_sq` (Sq-H on `1/√(1−x²)`, `(−1, 1)`, checks in the kernel), `probe_k1_g0` (A6e-2-R), `probe_k1_agree` (`Re F_Sq − F_G0` constant, `antideriv_unique_on`) | 38.5 s, 10.7 GB |
| `Test/Kernel/Adr69SqLog.lean` | Sq-H on a corpus answer with a `log` component: `x^(3/2)/√(x⁵+1)` (m:1970) on `(0, ∞)`, checks in the kernel (§29.7 item 5) | 31 s, 9.1 GB |

**Kernel evidence and stand-ins** (§29.11's condition).
- **Kernel:**
  - `kernel_P`, the path entry's radicands from `toXYk e`, so `hP` is discharged with no stand-in.
  - `kernel_IS` and `kernel_A`, the path entry's literal certificate. The two were split for memory: one
    `decide` over all the checks peaked at 12.7 GB, over the 12,000 MB budget; split, they peak at 7.3 GB and 10.7 GB.
  - The `k = 1` and `log` entries' checks, also split.
- **Recorded stand-ins, not counted as kernel evidence:**
  - The router's dispatch `hr` in `path_sq`, pinned by `#guard isSqIntegral (routeExpr2 pr pr2 e)`, as in A7's and
    A6e-2's path tests.
  - `hr` in `probe_k1_g0`, pinned by `#guard isG0Integral (routeExpr pr e1)`.
  - `path_sq` takes the checks `hc` as the answer's own. `kernel_checks` shows they hold for the literal certificate;
    the literal's agreement with the router's stored part is part of the dispatch stand-in.
- **The `k = 1` probe's `.g0` side:** about 65 lines (`e1`, its producer, conditions, `KHypsK`, `probe_k1_g0`), well
  under the ~250-line stop. Its producer was generated by `scripts/route_producers.py`'s `produce_g0` on
  `expcorpus xy`'s output (an existing binary, `~/scratch/wt-adr70/.lake/build/bin/expcorpus`). It is untrusted data,
  and the run checks it (`#guard`).

**Statement check** (`Test/Adr69Statements.lean`, namespace `Adr69CheckSq`; `scripts/test_adr69_statements.py`, rows
only; logic unchanged):
- Pins of the 13 definitions' bodies, `compV` and `compT` per constructor.
- 14 copies, each with `type_of%` `rfl` and `#same_binders`: the 9 drafted statements and the 5 Hyp-Re corollaries.
- 8 controls:
  - Sq-H without the radicand clause;
  - Sq-Z without `checkIndep`;
  - the `SqEAlong` pin with pointwise equality;
  - `SqRAlong` without its real-value clause;
  - Re-B without `hg`;
  - Sq-H with `Y` explicit;
  - `FormRe` with a complex antiderivative;
  - Sq-RE with the router's answer decoupled from its checks (§29.11's condition: `r` arbitrary, `hc` no longer the
    answer's).
- Path pins on the four test files.

Run (`~/scratch/sq/run_new_rows.py`, the script's own functions on the new rows): both honest copies compile; all 8
perturbed copies rejected. The full script runs in the gate.

**Mutation** (`python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-sq.json --root
~/scratch/wt-sq --strict-listings`, proofs-on mode; `mut-sq.out`; exit 0):

| mutant | result |
|---|---|
| P1 `compT`'s `log` case without `nzB` | caught (2 errors) |
| P2 `tauFn` with `y_S` replaced by `Y 0` | caught (1) |
| P3 `ySFn` with the bit test negated | caught (5) |
| P4 Re-B taking the imaginary part | caught (3) |
| P5 `SqAlong` without the radicand clause | caught (14) |

The trivial-witness mutation (`checkComp := true`, in `Risch/Sqrt/`, outside the harness's draft) is shown by
`acceptAllChecks`'s `#guard`: the mutated check passes the all-zero forgery that the real one refuses.

**Trust-base rows** (reported, rows only):
- `scripts/run_tests.py`: `TIMED` 300 s and `RSS_MB` 12,000 MB for `Test/Kernel/Adr69Sq.lean`, `Adr69SqK1.lean` and
  `Adr69SqLog.lean`. The peaks above leave about 1.3–2.9 GB of headroom; Adr66Trig's container overhead was
  0.8 GB.
- `scripts/test_adr69_statements.py`: the rows above. Its self-test `test_run_tests.py` passes.

**Lemma map:** RISCH-0069-15 (Sq-Z/H/X/E′/RE) and RISCH-0069-16 (Re-B, Sq-Re, Hyp-Re and its six corollaries).
`check_lemma_map.py --text-only` passes (485 proved rows).

**Size:**

| part | lines |
|---|---|
| `SqAlong.lean` | 957 |
| tests | 764 |
| statement-check block | 234 |
| script rows | 58 |
| `Risch.lean` import | 1 |
| **total** | **about 2,014** |

That is against the stop rule 2,300. It is above the §29.9 estimate (1,360–1,890), because of two additions:
- the `log`-component corpus test (125 lines);
- splitting the kernel checks.

**Known debt 54** (correction 2): recorded in `notes/known-debt.md` (filed as 53; renumbered at the merge).

### 29.13 Memory headroom (lead, 2026-12-17)

The lead, verbatim:

> Approved: gate adr69-sq once memory headroom is fixed. The three new
> kernel test files peak at 9.1–10.7 GB against the 12,000 MB limit,
> leaving 0.5–2 GB, which is too tight and risks flaky gate failures later.
> Split the heaviest checks further (as you did for the path test) so each
> file peaks at ≤ 9.5 GB measured inside the container, then rerun
> preflight and start the gate. If splitting doesn't get there cheaply,
> stop and tell me rather than raising the budget.
>
> The size overrun (2,014 vs 1,360–1,890, under the 2,300 stop rule) is
> accepted.

**Where the memory went** (measured piece by piece, alone, outside the container):
- **The path entry:**
  - The certificate's `g0` component was computed in the kernel by the corpus tests' helper `g0c`, which runs
    `risch`. Evaluating it alone peaked at 9.5 GB.
  - Its checks are cheap: `checkParam` 5.7 GB, against the 5.3 GB import baseline.
  - The `k = 1` probe's certificate is built the same way.
- **The `log` entry m:1970:** `checkSrcQ` alone peaked at 8.5 GB, from an inverse in the multiquadratic algebra.

**The fix** (no budget change; the rows stay at 12,000 MB):
- **Path test and `k = 1` probe:** the `g0` component is now written as a literal (`sqCLit`; `c1`). It is `g0c`'s
  output, printed once by an untrusted printer (`~/scratch/sq/lit/Print.lean`). The data is untrusted either way:
  the kernel checks the literal, and a `#guard` shows the run accepts it. The path test's dispatch stand-in is
  unchanged. `path_sq` quantifies over the router's certificate, and `kernel_checks` is about the literal.
- **The `log` test:** moved to m:877, `√(x+1)·√(x²−x+1)/x`, a `log` component with the log term `(1/3, −1, 1)`. Its
  second argument is negative on `J = (0, ∞)`, so the test also covers a constant `πi` jump.

| file | before | after (outside) | expected inside (+0.45–0.6 GB, Adr66Trig and Adr66Quad's recorded gaps) |
|---|---|---|---|
| `Test/Kernel/Adr69Sq.lean` | 10.35 GB, 39 s | 7.37 GB, 25 s | ≈ 7.9 GB |
| `Test/Kernel/Adr69SqK1.lean` | 10.7 GB, 38.5 s | 7.79 GB, 20 s | ≈ 8.3 GB |
| `Test/Kernel/Adr69SqLog.lean` | 9.1 GB, 31 s | 7.46 GB, 19 s | ≈ 8.0 GB |

The gate record's per-file peaks will give the in-container figures.

**Literal guard** (lead, 2026-12-17: "a compiled #guard that the producer's current output for each literal certificate
equals the literal").
- `compEq` and `rsEq` compare the certificates field by field. `Lvl 0` and `Poly` are canonical, so no normalization
  is needed.
- The guards: `Test/Kernel/Adr69Sq.lean` compares `sqC`, the producer's certificate through `g0c`, with `sqCLit`.
  `Test/Kernel/Adr69SqK1.lean` compares `g0c` on the route producer's parametrization with `c1`.
- Negative controls in both files: the literal with its `v` changed, and with its root sums dropped, are told apart.
- Peaks unchanged: 7.37 GB and 7.79 GB.
- This came after the gate on `84069e02` started, so it is in the next merge.

**The statement-check split** (lead, 2026-12-17, decision (b), verbatim):

> Decision: (b). Move the statement checks for §28 onward (τ step, sq,
> and future stages) into Test/Adr69StatementsB.lean with its own script,
> added to ci.yml's statement step in the same merge (rule 14). The rows
> move unchanged; record the move in §29.13 and note it under the
> trust-base rule. Add an early warning: each statement-check script's
> self-test warns when its run time exceeds 75% of the step's limit.
> (c), parallel compilation inside the script, goes to the optimization
> session's gate-throughput list, not now.
> Renumber your debt entry to 54 at merge. Then re-run the sq gate; g0k
> after it passes.

**Why.** The sq gate `f0cce754` FAILED: `test_adr69_statements.py` timed out at the step's 900 s limit (step 8,
trust-base self-tests). It compiles the whole file once per row, sequentially. Recorded times: 478 s at 84 rows, 734 s
at 94, 873 s at 105 (the τ merge), then over 900 s at 113. Nothing was pushed.

**The move:**
- **The file.** `Test/Adr69StatementsB.lean` holds the `Adr69CheckTau` and `Adr69CheckSq` blocks, moved verbatim,
  with a copy of the `#same_binders` command. `Test/Adr69Statements.lean` keeps R1 through A6e-2 and no longer
  imports `Tau` or `SqAlong`.
- **The scripts.** `scripts/test_adr69b_statements.py` holds the 19 rows (τ's 11, sq's 8) and the 36 path pins on
  `Test/Adr69Tau.lean`, `Test/Adr69Sq.lean` and `Test/Kernel/Adr69Sq*.lean`, unchanged. It has its own honest
  whitespace copy (`theorem lvlFn_comp_mero :`) and three path controls on its own files:
  - `rootFn_rsC5`'s value changed;
  - `probe_reduced_den_false` renamed;
  - the sq kernel file's `#guard` dropped.
- **The code** is the old script's. The one difference: a path control edits whichever pinned file contains its
  pattern (exactly one must).
- **What is left behind.** `test_adr69_statements.py` keeps 94 rows and 157 path pins.
- **Where it runs.** `ci.yml`'s trust-base self-tests step and `fullsuite.sh` (rule 14).

**The early warning** (`scripts/run_selftests.py`, logic change signed off in the decision above):
- A statement script that passes after more than 75% of its limit prints a `WARNING` line, and gets `WARNING (…% of
  the … s limit)` before its last line in `selftests.tsv`, so in the record.
- `test_run_selftests.py` has the controls. A statement stub at 80% of `--limit 2` warns. One that returns at once
  does not. A non-statement stub at 80% does not.

**The trust-base rule** in `CLAUDE.md` notes the split pattern and the warning.

**The second split** (lead, 2026-12-17, verbatim):

> After the sq gate passes (before or alongside g0k): split the old
> statement check once more, e.g. its earlier stages (R1 through A6e-2)
> into a third file and script, the same pattern as today, so every
> statement script runs well under 75% of its limit even on a busy host.
> Same rules: rows moved unchanged, own honest copy and path controls,
> added to ci.yml and fullsuite.sh in the same merge.

**Why.** In the sq gate `d237e051` the scripts passed: `test_adr69_statements.py` in 557.3 s (62% of 900 s) and
`test_adr69b_statements.py` in 63.3 s. Outside the gate, on a busy host, the first took 713 s (79%).

**The split** (branch `adr69-stmt-c`):
- **The file.** `Test/Adr69StatementsC.lean` holds stages A6e-1 (with A6e-E′/RE), A6d-2, R2-H, R2-K, U4 and A6e-2:
  lines 399–1864 of the old file, moved verbatim into the same namespace `Adr69Check`, with the same imports and a
  copy of `#same_binders`.
- **What `Test/Adr69Statements.lean` keeps:** R1, A6d-1b, item 1 (improper integrals), R2 and R2-Q.
- **The script.** `scripts/test_adr69c_statements.py` holds 41 rows and 96 path pins, unchanged. Its honest
  whitespace copy is `theorem hyp_along :`. It has three path controls on its own files:
  - `hypAlong_zero_false` renamed;
  - `conds_e`'s list changed;
  - an R2-H `#guard` dropped.
- **The code** is `test_adr69b_statements.py`'s.
- **What `test_adr69_statements.py` keeps:** 53 rows and 61 path pins (53 + 41 = 94; 61 + 96 = 157).
- **Where it runs.** `ci.yml`'s trust-base step and `fullsuite.sh`.
- **The cost of one copy:** the old file took 6.5 s; the new A takes 3.8 s and C 6.5 s.
- **Full runs** (both at once, outside the gate, 2026-12-17):
  - `test_adr69_statements.py`: 208.2 s, 23% of 900 s (2 honest copies, 53 controls, 61 path pins);
  - `test_adr69c_statements.py`: 229.7 s, 26% (2 honest copies, 41 controls, 96 path pins);
  - with `test_adr69b_statements.py` at 63–66 s, every statement script is under 30% of its limit.

## 30. Scoping: completeness on real intervals, class by class (2026-12-17, for sign-off; nothing built)

The lead (2026-12-17), verbatim:

> Next after the sq gate: a scoping note, no build, for completeness on
> real intervals. Target statement per class: for every integrand in the
> class and every maximal interval of continuity, the tool's printed
> formula (⌊…⌋ terms allowed) is proved to be an antiderivative on that
> interval. Assess per class, in this order: rational (what, if anything,
> is missing given Rioboo), trig (whole class via floor-and-period),
> algebraic genus 0 (.g0, sq, g0k: exact isolation of jump points),
> exp/log with a single generator (via t = e^x). State why the mixed
> exp/log corner is out of scope. For each: the statements you'd pin,
> what existing machinery carries over, size estimate. g0k comes after
> the note unless the note shows it should be folded in.

Sources read for this note (read-only, on `adr69-sq` = `main` + §29):
- this ADR's §1, §3–§4, §13, §14.1, §17.4, §23 and §25;
- ADR 0070 §14.3 (the tool's trig stage);
- `Tool/Run.lean`, `Tool/Rioboo.lean`, `Tool/Answer.lean`, `Tool/DispCheck.lean`, `Tool/Explain.lean`;
- Mathlib on our pin: `Mathlib/Algebra/Polynomial/Sturm/Sequence.lean` and `RuleOfSigns.lean`.

### 30.1 What the target statement needs, whatever the class

The target is a **completeness** statement: every integrand of the class, every maximal interval, a printed formula
proved. Today every real-interval result is **per answer**: an untrusted producer offers a certificate, a signed
checker accepts it, and a theorem gives the real form on the certificate's interval. When the producer refuses, the
tool falls back to "proved to exist" or to a root-sum display. Three things are missing for every class.

1. **F1: the printed formula as a Lean object** (definitions; sign-off).
   - The tool prints text built by untrusted code in `Tool/`. Some of it is a rewrite of the proved form:
     - back-substitution to `sin` and `cos`;
     - `arctan(tan y) + π⌊…⌋ = y`;
     - quartic splits.
   - The rewrites are checked either by `integrateC`'s closure (which reads only `Expr`: no `arctan`, `|…|` or `⌊…⌋`)
     or numerically (`DispCheck`).
   - A theorem about "the printed formula" needs an output language with a real semantics: `ROut`, with `x`,
     rationals, real-algebraic constants, `+ − × ÷`, integer powers, `exp`, `log|·|`, `arctan`, `⌊·⌋`, `π`, and
     `sin`/`cos`/`tan` of `qx`.
   - The tool must print an `ROut` value **from** the value the theorem is about. Display rewrites become either
     proved `ROut` identities or are dropped.
   - The interface is ADR 0070's. The definitions are this ADR's, for sign-off.
2. **F2: maximal intervals, computed exactly** (definitions; trust base if done by certificate).
   - "Maximal interval of continuity" needs a definition: `IsMaxInterval e I`, a connected component of
     `{t | ∀ cd ∈ e.conditions, cd.RealHoldsAt t}`.
   - It also needs a procedure that lists the components, with a theorem `I ∈ maxIntervals e ↔ IsMaxInterval e I`.
   - For the algebraic classes the endpoints are real roots of polynomials in `ℚ[x]`: denominators, radicands, and
     for logs the norms. They are generally irrational (`1/(x² − 2)`).
   - Today every interval certificate has **rational** endpoints (§23.2 decision H1). R2-H at an irrational pole
     covers only `(b, ∞)` for a rational `b` beyond it.
3. **F3: exact real root isolation, verified.** F2, the irrational endpoints, and any "no zero inside" claim made
   without a certificate need Sturm's theorem, or an equivalent, **proved**.
   - Mathlib on our pin has the Sturm sequence (`Polynomial.sturmSeq`: its algebraic properties only, 147 lines) and
     Descartes' rule of signs (`roots_countP_pos_le_signVariations`, an upper bound).
   - It does **not** have Sturm's theorem (the count of real roots in an interval).
   - A verified isolation needs:
     - Sturm's theorem;
     - a computable Sturm sequence over `ℚ` (CompPoly) proved equal to Mathlib's;
     - bisection, with termination by `Nat.find` on "every cell has ≤ 1 root and no root at an endpoint", whose
       existence follows from the finiteness of the roots.
   - Certificates alone (R2-H's sums-of-squares witnesses) are sound but do not give completeness. That would need
     the producer proved complete: Lukács's theorem plus rational sums of squares (Pourchet). Both are **unverified**
     citations, not in `sources/`, and far heavier to formalize.

**Completeness also needs canonical answers (rule 9c (a)).** The printed formula must be a function of `e` alone.
Today's producers are untrusted and may refuse.
- The answer's **log part** is the deterministic run's, so it is a function of `e`.
- The **real form** (Rioboo chains, positivity witnesses, roots) comes from producers. For completeness it must
  instead be computed by verified procedures: the chain by the extended Euclidean algorithm (Rioboo, Bronstein
  Theorem 2.8.1, p. 62, as checked in ADR 0066), the roots and signs by F3.
- The certificate checkers stay, as a second reading. They are no longer the source of the claim.

### 30.2 Rational

**Have.**
- `integrateExpr` (Hermite plus Lazard–Rioboo–Trager), and A6c's real form.
- Rioboo certificates with an accepted certificate per answer:
  - R1/R2: intervals `[a, b]`, roots in `ℚ(i)`, plus one tower generator;
  - R2-Q: roots `a + b√d·i`; the whole line and intervals;
  - R2-H: half-lines with a rational endpoint;
  - R2-K: roots in `ℚ(√d, i)`;
  - R2-B: bounded open intervals with rational endpoints.
- The tool prints the arctangent form when `checkRiobooQL` accepts its own certificate (U3).

**Missing**, in decreasing cost:
1. **Roots outside the supported fields.**
   - `R` (the Rothstein–Trager resultant factor) of degree ≥ 3 with non-real roots, or of degree 4 not of the form
     `z⁴ + κ`.
   - The real and imaginary parts of `α` are then real algebraic numbers of higher degree. Their field
     `K = ℚ(Re α, Im α)` is a real number field.
   - What is needed:
     - arithmetic in `K` with a fixed real embedding (ADR 0033's `NF P` plus an isolating interval for the real
       root of the minimal polynomial);
     - the `LogToAtan` chain over `K[x]`;
     - signs of elements of `K` (F3 on the minimal polynomial, or Sturm–Tarski).
   - This is §14.1's R2-C / §17.4's A6r-2, now required for completeness and not only for reach.
   - The printed formula then has `RootOf` constants (degree ≥ 5 roots have no radical form). F1's output language
     carries them.
2. **Irrational interval endpoints** (F2 and F3): the maximal intervals between irrational real poles.
3. **The printed formula defined on all of `I`.** A real zero of a log argument `u` strictly inside a maximal
   interval would make `log|u|` undefined at a point where the integrand is continuous. `Tool/Explain.formulaGaps`
   exists for this case.
   - For the run's Lazard–Rioboo–Trager output (`S_α` coprime, `uᵢ | denominator`), such zeros are poles. That is a
     property of the run, to prove: Rat-D below.
   - Hermite's `v` has poles only at poles of `e`. Also part of Rat-D.
4. **Completeness of the chain.** Rioboo's theorem guarantees the Euclidean chain exists. The procedure must be
   proved never to fail on the run's `(A, B)` (`gcd(A, B)` has no real zero in `I`, by Rat-D).

**Statements I would pin** (shapes):

| id | statement |
|---|---|
| D-OUT | `ROut` and `ROut.eval : ROut → ℝ → ℝ` (F1) |
| D-MAX | `IsMaxInterval e I`; `maxIntervals e` with real-algebraic endpoints (F2) |
| F3-S | Sturm's theorem over `ℝ` for `p ∈ ℚ[x]`, and `isolate p` complete: its cells' roots are exactly `p`'s real roots |
| Rat-D | for `e` rational, `integrateExpr e = .ran … (.integral c …)`: every real zero of `v`'s denominator, of a log argument, and of `gcd(A_α, B_α)` is a real pole of `e` |
| Rat-F | `printRat e : ROut`, computed from the run's answer and verified procedures (no producer) |
| **Rat-C** | for every rational `e` and every `I` with `IsMaxInterval e I`: `∀ t ∈ I, HasDerivAt (printRat e).eval (realValAt t e) t` |
| Rat-T | the tool prints `printRat e` (ADR 0070 side: a round-trip pin) |

**Carries over:**
- A6c's real form;
- R-A, R-F and R-F′ (the chain's analytic lemma): soundness of an arctangent chain on any open preconnected
  interval free of `gcd(A, B)`'s zeros;
- R2-Q, R2-K, R2-H and R2-B's statements, as instances once the procedure's output is shown to pass their checkers
  (a cross-check, not needed for Rat-C).

**Size:**

| piece | lines |
|---|---|
| F1 | 800–1,500 |
| F2 + F3 (Sturm's theorem 800–1,500 on Mathlib's sequence; computable sequence and equality 300–600; isolation and `Nat.find` termination 300–600; `maxIntervals` 200–400) | 1,600–3,100 |
| number fields with a real embedding, and signs | 1,200–2,500 |
| the `LogToAtan` procedure over `K[x]`, proved | 600–1,200 |
| Rat-D | 400–900 |
| Rat-F, Rat-C assembly | 400–800 |
| tests | 600–1,000 |
| **total** | **5,600–11,000** |

Splitting it into stages:
- F3 first. It is reusable by every class, and it is the one piece without a precedent here.
- Then F1/F2, Rat-D, and the number fields.

### 30.3 Trig (rational in `sin`, `cos` of rational multiples of `x`)

**Have:**
- `toTrig` (`t = tan(qx/2)`), and `routeTrig3`'s direct answers on `ℚ(t)`.
- A6d-1b's `trig_floor` and `trig_floor_checked`: the whole line, `H(tan(qx/2)) + P·⌊(qx + π)/(2π)⌋`, and the
  period integral.
- U4 on main (`TrigCellQ.lean`, `RiobooBoundedQ.lean`): T-I inside a chart cell, T-X across chart points
  (`floorForm` on `I`), R2-B in `t`.

**Missing**, given Rat-C in `t`:
1. Rat-C's completeness in `t`, on half-lines and bounded intervals with **algebraic** endpoints (F2 in `t`).
2. **Every maximal `x`-interval.**
   - Endpoints are `x = (2/q)(arctan t₀ + kπ)` for real poles `t₀` of `e_t`, and chart points where `e` itself is
     singular.
   - Membership is decided in `t`, so no isolation in `x` is needed.
   - Every period has the same cell pattern, so one statement covers the infinitely many intervals, with `k(x)`
     counting the chart points crossed (T-X's `floorForm`).
3. **`q < 0`** (U3 excluded it): normalize by `x ↦ −x`, or state both orientations. Small.
4. **The display rewrites** (`x/2` for `arctan(tan(x/2)) + π⌊…⌋`, and the back-substitution to `sin`/`cos`)
   become proved `ROut` identities. Today they are checked numerically.
5. **Routed trig answers** (radicals, A6d-2) are not in "rational in `sin`, `cos`". They belong with the algebraic
   classes (30.4) through `t`.

**Statements:**

| id | statement |
|---|---|
| Trig-F | `printTrig e : ROut`: `H_t(tan(qx/2)) + Σ_{chart crossings} (Lp − Lm)·⌊…⌋`, with `H_t = printRat e_t` |
| Trig-I | the maximal `x`-intervals as the preimages of `e_t`'s maximal `t`-intervals, cell by cell, plus the gluing at the chart points where `e` is analytic |
| **Trig-C** | for every rational-trig `e` and every `I` with `IsMaxInterval e I`: `∀ x ∈ I, HasDerivAt (printTrig e).eval (realValAt x e) x` |
| Trig-P | the period integral `∫_{x₀}^{x₀ + 2π/q} e = P` whenever `e` is defined on all of `ℝ` (A6d-1b's, now complete) |

**Carries over:** `trig_pullback` (A6d-P), `floorForm`, T-I and T-X's proofs, and R2Q-T's limit lemmas at `t → ±∞`.

**Size, after Rat-C:**

| piece | lines |
|---|---|
| Trig-I | 400–800 |
| Trig-F and Trig-C, generalizing T-X to `e_t` with algebraic poles | 500–1,000 |
| `q < 0` | 100–200 |
| display identities | 200–400 |
| tests | 300–500 |
| **total** | **1,500–2,900** |

### 30.4 Algebraic genus 0 (`.g0`, sq, g0k)

**Scope:**
- `.g0`: G0's answers with **no tower generators** (`m = 0`). The 22 corpus answers with log/exp generators
  (`log(x)/√x`) are in the mixed corner (30.6).
- sq: all of it. Its `log` components are not genus 0 (`y_S² = R_S` of any degree), but their real reading is a
  `log|·|` form, handled here.
- g0k.

**Have:**
- A6e-2 (real form for `.g0` with continuous arguments, ∃ form);
- §29 (complex form plus `Re` for sq);
- the τ step (compositions through `τ`).

**The real form, by pulling back through `t`.**
- **Mechanism.** For a `g0` piece, `x = X(t)` and `y = Y(t)` give `e dx = g(t) dt` with `g` rational, and
  `τ = Σ coordᵢ(x)·yⁱ` is the inverse.
  - On a maximal `x`-interval `I` where `e` is continuous, `τ` is continuous except at its own real poles.
  - So `F(x) = H(τ(x)) + Σ_{x_j ∈ I, x_j < x} (Lp_j − Lm_j)`, with `H = printRat g` on the `t`-intervals.
  - The sum runs over `τ`'s real poles `x_j` in `I`. These are finitely many. At each one, `τ → ±∞` and
    `L±` = `H(±∞)`, which exist because `e` is analytic at `x_j`. This is the same gluing as the trig chart points.
- **"Exact isolation of jump points"** then means: the real poles of `τ` (roots of `coordᵢ`'s denominators, and of
  the norm of `τ`'s denominator after clearing `y`), and the branch points (radicand roots). All of them are real
  roots of polynomials in `ℚ[x]`, so F3 isolates them exactly.
- **sq's `log` components** (`c·(log(a + b·y_S) − log(a − b·y_S))`, rational `c`):
  - The real reading is `c·log|(a + b·y_S)/(a − b·y_S)|`.
  - Its zeros and poles inside `I` are real roots of the norm `a² − b²·R_S ∈ ℚ(x)`, again F3.
  - A zero there that is not a pole of `e` must cancel between components (as Rat-D). That is a property to prove,
    Alg-D.
- **g0k:**
  - For `d > 0`, the parametrization is real and the same pull-back works, with `H` over `ℚ(√d)` (R2-K's field
    layer).
  - For `d < 0`, `X(t)` and `Y(t)` are complex. A real form needs the conjugate pair combined, as in Rioboo, with
    `t` complex along a real path. That is a separate design.

**Statements:**

| id | statement |
|---|---|
| Alg-J | the jump points: `τ`'s real poles in `I`, and the norms' real zeros, listed by F3 with a completeness theorem |
| Alg-D | for a checked certificate's real reading, every real zero of a log argument (or a norm) inside a maximal interval is a pole of `e` or cancels |
| Alg-F | `printG0 e`, `printSq e`, `printG0K e : ROut`: `H(τ(x))` per component, plus the step terms at Alg-J's points |
| **Alg-C** | for each route, every `e` it answers `integral` with `m = 0` (`.g0`), every `I` with `IsMaxInterval e I`: `HasDerivAt (print… e).eval (realValAt t e) t` on `I`; for g0k, `d > 0` only |

**Carries over:**
- the τ step (meromorphy and germs of compositions);
- §29's realization along branches and its one-point sign argument (which branch is `e`'s on `I`);
- A6e-2's `RealRep` and `ContArg`;
- T-X's gluing, with `τ → ±∞` in place of `tan → ±∞`.

**Size**, after Rat-C and Trig (the gluing generalized once):

| piece | lines |
|---|---|
| `.g0` (`m = 0`) | 1,000–1,800 |
| sq | 1,200–2,200 (the `log` components and Alg-D add to `.g0`'s) |
| g0k, `d > 0` | 600–1,100 |
| g0k, `d < 0` | not estimated (own design) |

### 30.5 Exp/log with a single generator, via `t = e^{qx}`

**Class:** `e = f(e^{qx})` with `f ∈ ℚ(T)`, and no free `x`.
- `∫ f(e^{qx}) dx = ∫ f(t)/(q·t) dt` with `t = e^{qx}`, a monotone bijection from `ℝ` onto `(0, ∞)`.
- The maximal `x`-intervals are the logarithms of the maximal `t`-intervals inside `(0, ∞)`. Their endpoints
  `x_j = (1/q)·log t_j` have real algebraic `t_j`, so F3 isolates them in `t`.
- The printed formula is `printRat(f(t)/(qt))(e^{qx})`. Its `log t` terms become `qx`. No `⌊…⌋` terms are needed,
  since `t` never leaves `(0, ∞)`.
- The log analogue, `g(log x)/x` on `(0, ∞)` by `t = log x`, is the same argument. I would include it.

**Missing:**
- **A route.** `integrateExpr` answers in the tower `ℚ(x)(θ)`, not through `t`. Two options:
  - *(a)* a new route `toExpT` (as `toTrig`) with a bridge, so that the printed formula is `printRat` composed with
    `e^{qx}`. I recommend (a).
  - *(b)* prove that the tower answer's real form equals `H(e^{qx})` up to a constant on each interval.
- `q` rational: `e^{x/2}` is `t = e^{x/2}`, so the route computes `q` as the gcd of the exponents, as `toTrig`
  does.

**Statements:**

| id | statement |
|---|---|
| E1-R | `toExpT e = some p` exactly for `f(e^{qx})` (and `g(log x)/x`); a bridge as `toTrig`'s |
| E1-I | maximal `x`-intervals ↔ maximal `t`-intervals inside `(0, ∞)` |
| **E1-C** | for every such `e` and every maximal `I`: `HasDerivAt (printExp e).eval (realValAt t e) t` on `I` |

**Carries over:** Rat-C on `(0, ∞)`-intervals (half-lines and bounded ones), the chain rule, and A6d-P's pattern.

**Size**, after Rat-C:

| piece | lines |
|---|---|
| route and bridge | 600–1,100 (trig's `toTrig` is the precedent) |
| pull-back and E1-C | 300–600 |
| tests | 200–400 |
| **total** | **1,100–2,100** |

### 30.6 Why the mixed exp/log corner is out of scope

The mixed corner covers:
- integrands with `x` and `e^x` (or `log x`) together, e.g. `x·eˣ/(1 + eˣ)²`, `1/(x − e^{−x})`;
- several generators;
- `.g0` answers with tower generators.

**Why.** Every maximal interval's endpoint, and every jump point of a printed formula, is a real zero of an
exp-log function: a polynomial in `x` and `e^x`, or a `θ`-argument's real part. Neither the target statement nor F2
can be met without a procedure that:
1. finds **all** real zeros of such a function, and
2. decides whether two of them coincide.

No unconditional decision procedure for the real exponential field is known:
- Macintyre and Wilkie (1996) decide it assuming Schanuel's conjecture.
- Richardson's results show related problems with `sin` are undecidable.

Both are **unverified** citations, not in `sources/`.

What remains possible is what exists now: per-answer numeric certificates on bounded intervals with rational
endpoints (R2's one-generator interval checks). They are sound but not complete. The target statement fails there for
a reason no stage of this ADR removes.

### 30.7 Summary, order, and g0k

| class | after | size (lines) | status of the target statement |
|---|---|---|---|
| foundations F1–F3 | — | 2,400–4,600 (F1 800–1,500; F2+F3 1,600–3,100) | needed by every class |
| rational (beyond F) | F | 3,200–6,400 | complete |
| trig | rational | 1,500–2,900 | complete (`q ≠ 0`, the rational-trig class) |
| `.g0` (`m = 0`), sq, g0k `d > 0` | rational, trig's gluing | 2,800–5,100 | complete for those; g0k `d < 0` and `.g0` with generators excluded |
| exp/log, single generator | rational | 1,100–2,100 | complete for `f(e^{qx})`, `g(log x)/x` |
| mixed corner | — | — | out of scope (30.6) |
| **total** | | **11,000–21,100** | |

Calibration: the analytic stages so far overran their estimates by up to 1.4 (A6c). The figures above are not
multiplied.

**The largest risk** is the number-field layer (30.2 item 1). If it overruns, a fallback presentation is A6c's log
form, with explicit step terms at exactly isolated jump points (§4 (b1)). F3 now makes those points computable on
`ℚ[x]`. That keeps completeness without a generic `LogToAtan` over `K[x]`, at the cost of a formula with step terms.

**Order I would propose:**
1. F3 (Sturm's theorem; it unblocks everything);
2. F1/F2 (definitions; sign-off, with ADR 0070);
3. rational;
4. trig;
5. exp/log single generator;
6. genus 0.

**g0k.** The note does **not** show it should be folded in. g0k's complex form plus `Re` (signed in §27.8, 800–1,250
lines) gives coverage now, through the τ step. The completeness stage for genus 0 is several stages away (after F,
rational and trig). It would reuse g0k's realization-along-branch pieces either way. So g0k stays next, as planned.

**One adjustment if the lead accepts this programme:** give g0k's `d > 0` and `d < 0` cases separate headlines,
since 30.4 treats them differently.

### 30.8 Questions for the lead

1. The programme and its order (30.7). Alternatively, only some classes (e.g. rational and trig first, as the
   tool's flagship inputs).
2. F1 (`ROut` and the printed-formula contract) is shared with ADR 0070. Should it be designed jointly with the tool
   session (facts only between sessions, through the lead)?
3. For roots beyond `ℚ(√d, i)` (30.2 item 1): arctangent forms over number fields (complete, larger), or the
   step-term fallback (smaller, with step terms in the printed formula)?
4. g0k next as planned (30.7)?

### 30.9 Decisions on §30 (lead, 2026-12-17, verbatim)

> Decisions on §30:
> 1. Programme accepted in stages: F3 (Sturm's theorem) first, then F1/F2,
>    then rational and trig. Then stop and report before exp/log single
>    generator and genus 0; I'll re-confirm those. Each stage gets its own
>    design, pins and stop rule as usual.
> 2. F1 jointly: the main session's ADR 0070 §24 (U12) also needs a real
>    semantics for the printed language, with a trace/checker. There must
>    be ONE semantics. You draft it as a small shared ADR (math owner),
>    the main session reviews it for printer fit via me, then sign-off.
> 3. Roots beyond ℚ(√d, i): step-term fallback first; arctan forms over
>    number fields later, as polish.
> 4. g0k next, with separate d > 0 and d < 0 headlines.
> Macintyre–Wilkie (1996) is correctly cited as conditional on Schanuel;
> note it as unverified-in-sources until the paper is added. Also consider
> Sturm's theorem as a Mathlib upstream contribution later.

**Order:**
1. g0k: complex form plus `Re`, with separate `d > 0` and `d < 0` headlines.
2. F3: Sturm's theorem. It is written so it could later go upstream to Mathlib: Mathlib's style, and statements over
   any real closed field where that costs nothing.
3. F1: a small shared ADR on the one real semantics of the printed language, with a trace checker. I own the
   mathematics; the main session reviews it for printer fit through the lead.
4. F2.
5. Rational, with the step-term fallback for roots beyond `ℚ(√d, i)`.
6. Trig.
7. Stop and report.

Macintyre–Wilkie (1996) stays marked unverified in sources until the paper is added (30.6).

## 31. g0k: form (b) for the G0K route, with separate `d > 0` and `d < 0` headlines (design, 2026-12-17, for sign-off)

The lead (§30.9, item 4): "g0k next, with separate d > 0 and d < 0 headlines." This follows §27's plan: complex form
plus `Re`, through the τ step.

The draft, with every statement elaborated against the τ and sq builds (proofs `sorry`):
`notes/research/analytic-model/adr69/DraftG0K.lean`. Command: `lake env lean -DautoImplicit=false DraftG0K.lean`;
the output is only `declaration uses 'sorry'` warnings.

### 31.1 What G0K's answer is, and why the sign of `d` matters

`G0KResult.integral w hc hs ic hi` carries:
- a parametrization `x = X(t)`, `y = Y(t)` over `k = ℚ(√d)`;
- the coordinate `t = Σ coord[i](x)·yⁱ`;
- Phase 1's certificate `ic = (v, [(cᵢ, Gᵢ)])` over `k` for `g = f·X′`: `cᵢ ∈ k`, `Gᵢ ∈ k[t]`, and
  `checkIntegral` already requires `Gᵢ ≠ 0`.

There are no root sums.

Read along a branch `Y` of `yⁿ = a`, with an embedding `σ : k → ℂ`, the log form is:
- the algebraic part `V = v^σ(τ)`;
- the terms `(σ(cᵢ), Gᵢ^σ(τ))`;
- where `τ = Σ coordᵢ^σ(x)·Y(x)ⁱ`.

This is the τ step's τ-HK (`germ_lvlKFn_comp`, `homAtK`), built for this use. The two signs of `d` then differ:
- **`d > 0`:** both embeddings are real (`σ(√d) = ±√d`), so every `σ(cᵢ)` is real.
  - `jumpLF`'s real parts are `−2π·Im σ(cᵢ)·k = 0`.
  - So the real reading has **no jumps**: `F = Re v^σ(τ) + Σ σ(cᵢ)·log|Gᵢ^σ(τ)| + C` with **one** constant `C` on
    all of `J` minus the excluded points.
  - This is stronger than `FormRe`, and it is the headline G0K-R⁺.
- **`d < 0`:** `σ(√d) = ±i·√|d|`, so the coefficients are complex and the real reading has the arcsin-type jumps
  `−2π·Im σ(cᵢ)`. The headline G0K-R⁻ is the complex form plus `FormRe`, as Sq-Re.
- **Corpus:** of the 122 g0k answers (`Test/Route2G0k0*.lean`), 90 have `d > 0` (`d ∈ {2, 3, 5, 7, 11, 35}`) and
  32 have `d < 0` (`d ∈ {−1, −2, −3}`). The sign is the producer's choice of field.

### 31.2 Definitions for sign-off (as in the draft)

| id | definition |
|---|---|
| D-GA `PowAlong n P J Y` | `∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, Y z ^ n = lvlFn P z` (`HypAlong` is `n = 2`; G0K allows any `n ≥ 1`) |
| D-GS `g0kSrcFn inp Y z` | `inp.src.f.eval z (Y z) (fun _ => 0)` |
| D-GT `g0kTau σ inp Y z` | `Σ_{(a, i) ∈ coord.zipIdx} lvlKFn σ a z · Y z ^ i` |
| D-GV `g0kV σ inp ic Y z` | `lvlKFn σ (ofRatFnK ic.v) (g0kTau σ inp Y z)` |
| D-GL `g0kTerms σ inp ic Y` | `ic.logs.map fun (c, G) => (σ c, lvlKFn σ (ofPolyK G) ∘ g0kTau σ inp Y)` |
| D-GX `SibG0K σ inp e` | `SibSq`'s shape with `OrigRealizationK`, plus `ρ (const c) = σ c` (the realization's constants are read through `σ`) |
| D-GE `G0KEAlong inp e J` | `SqEAlong`'s shape with `PowAlong` and `g0kSrcFn` |

### 31.3 Statements for sign-off

| id | statement |
|---|---|
| **G0K-Z `g0k_hnz`** | `hc`, `hi` (the checks), every `σ`; at `t` with `Y` analytic and `Yⁿ = a` near `t`: every term is meromorphic and not identically zero near `t` (`Gᵢ ≠ 0` from `checkIntegral`, `τ` non-constant from `checkParamK`, τ-N) |
| **G0K-H `g0k_along`** | `hc`, `hs`, `hi`, every `σ`, `J` open and preconnected, `PowAlong n a J Y`, the source analytic on `J`: `FormB J (g0kSrcFn inp Y) (g0kV σ …) (g0kTerms σ …)` |
| **G0K-X `g0k_bridge_evX`** | `toXY e = some p`, `p.kind = .g0`, `checkParamK` on the offer's witness: `SibG0K σ (p.toG0K o.s) e` for **every** `σ` (the existing `g0k_bridge` fixes one, `IsAlgClosed.lift`) |
| **G0K-E′ `g0k_e_along`** | at `routeExpr6`'s `.g0k … (.integral w hc hs ic hi)`, `J` preconnected, `e`'s real conditions and the radicand analytic and nonzero on `J`: `G0KEAlong (p.toG0K o.s) e J` |
| **G0K-R⁺ `g0k_e_real_pos`** | as G0K-E′, plus `0 < o.d`, every `σ`, `J` open: some branch along `J`, `cval (toK e)` real on `J`, `FormB`, **and** a real `F` with `F′ = realValAt · e` on `J` and one `C` with `F = Re v^σ(τ) + Σ (σ cᵢ).re·log‖Gᵢ^σ(τ)‖ + C` on `J \ Z` |
| **G0K-R⁻ `g0k_e_formRe_neg`** | as G0K-E′, plus `o.d < 0`, every `σ`, `J` open: some branch, real values, `FormB`, and `FormRe J (realValAt · e) …` (jumps `Re(jumpLF)`) |

Notes on the statements:
- **The checks come from the router's answer.** The headlines take them as the fields of `hr`'s answer
  (`.integral w hc hs ic hi`), as Sq-RE does (§29.11's condition).
- **G0K-R⁺ has no `ℓ`.** `Re` of a continuous logarithm is `log|·|`, and real coefficients make the jumps' real parts
  zero. So the conclusion names no continuous logarithms at all.
- **Every `σ`.** The two embeddings give two different log forms of the same real function, both proved.

### 31.4 Proof plan (what carries over)

- **The realization along `Y` at a point.**
  - `exists_paramK_hom`, the G0K bridge's construction, gives a hom `ψ : k(t) → M z` with `ψ t = τ`'s germ, `ψ X = x`,
    `ψ Y = y` and `ψ(const) = σ`. It is applied with `ev` the germ hom reading constants through `σ`.
  - `τ` is non-constant because `ψ X = x` (the τ step's τ-T argument over `k`, through `homAtK`).
  - Then `holds_integral` gives the identity in `M z`, and τ-HK turns it into functions.
- **G0K-Z:** `comp_hnz'` with `Gᵢ^σ` a nonzero polynomial (`σ` injective).
- **G0K-E′:**
  - `branch_exists` generalized to `n`: `Y = c·exp(log(P/P(t₀))/n)`.
  - §29's one-point sign argument, with `n`-th roots of unity in place of signs. At `t₀` the sibling's germ `y` has
    `yⁿ = Yⁿ`, so `y/Y` is a constant `ζ` with `ζⁿ = 1`, and `ζ·Y` is a branch.
  - `punct_eq_of_one` carries it along `J`.
- **G0K-R⁺:**
  - `formRe_of_formB` on `FormB`.
  - With all `σ(cᵢ)` real (`σ(√d)² = d > 0`), `Re` of every element of `jumpLF` is `0`. So `F − Re antiLF` is
    constant on `J \ Z`.
  - `Re antiLF = Re V + Σ σ(cᵢ)·log|Uᵢ|` for any continuous logarithms (`Complex.exp ℓ = U` gives `Re ℓ = log|U|`).
    Some exist, by `contLogLF_exists`.

### 31.5 Controls (rule 9, checklist 12)

| control | why it is a genuine change |
|---|---|
| G0K-H without `PowAlong`'s radicand clause | false. `y² = x`, `X = t²`, `Y = t`, `coord = [0, 1]`, `f = t` (source `y`), `ic = ((2/3)t³, [])`, `d = 2`. With the non-branch `Y = 1` on `(0, 1)`, the source is `1` and `V` is constant, so `FormB` would need `F′ = 1` with `F` locally constant. Proved in the test, with the checks pinned |
| G0K-Z without `checkParamK` | false. `coord = [0]` (`τ ≡ 0`), `X = t`, `f = 1/t`, `ic = (0, [(1, t)])` (`checkIntegral` passes). The term `G^σ(τ) = 0` is identically zero. Proved in the test |
| G0K-R⁺ without `0 < d` | a different statement. With `d < 0` the coefficients are not real and the one-constant clause fails (arcsin-type jumps). Evidence: the `d < 0` path test's certificate has a coefficient with `Im σ(c) ≠ 0` (a test). A full falsity proof on an instance is not planned |
| G0K-E′ with pointwise equality | a different statement (§19.3's withdrawn form) |
| `SibG0K` without its `σ` clause | a different definition (the constants' embedding is unpinned) |
| G0K-H with `σ` implicit | a binder change |
| G0K-R⁺ with its checks decoupled from `hr`'s answer | a different statement (as Sq-RE's control) |

### 31.6 Probes (the standing six)

| probe | test |
|---|---|
| overlap (the `k = 1` analogue) | `1/√(1−x²)` answered by G0K over `ℚ(√2)` with rational parametrization data (the route producer's, embedded): G0K-H's antiderivative agrees with the §29.5 probe's Sq and `.g0` ones up to a constant on `(−1, 1)` (`antideriv_unique_on`) |
| radicand zero or a perfect square | `checkParamK` needs `degXK X = n` and `Σ coordᵢ(X)·Yⁱ = t`. With `a = 0` that forces `coord₀(X) = t`, impossible at degree `n = 2`. With `a = x²`, `Y = ±X` and the coordinate cannot separate `t` from `−t`. Nearest forgeries refused (kernel `= false`) |
| repeated roots | `a = (x−1)²(x+1)` (a nodal cubic, `X = t² − 1`) is accepted (genus 0): FormB on `(−1, 1)`. The radicand hypothesis excludes `x = 1` although a branch `(x−1)√(x+1)` is analytic there: recorded as conservative (known debt 54's companion) |
| an interval touching a radicand's zero | the `d < 0` path test on the maximal interval `((2−√10)/3, (2+√10)/3)` of `√(−3x²+4x+2)`, both ends radicand zeros (positivity proved by hand) |
| a zero-length interval | `FormB ∅` and `FormRe ∅` (§29's lemmas); G0K-E′ for `J = ∅` |
| trivial witness | `ic = (0, [])` for a nonzero `g`, and `w.integral = none`, refused (`#guard`); the mutation `checkIntegral := true` caught by that `#guard` (as §29's `acceptAllChecks`) |

**Path tests:**
- `d > 0`: `√(3x²+4x−2)` (m:235, `d = 3`) on `(1, ∞)`, giving G0K-R⁺.
- `d < 0`: `√(−3x²+4x+2)` (m:232, `d = −3`) on its maximal interval, giving G0K-R⁻.
- In both, `hr` is the recorded dispatch stand-in.
- The checks `hc`, `hs`, `hi` go in the kernel, as literals, if each file stays at or below 9.5 GB inside the
  container (§29.13's rule). Otherwise they become a labelled stand-in, reported.

### 31.7 Checklist and failure sites

**Rule 9c.**
- Problem data: `n`, `a` and `src`, all from `toXY e`.
- Stored data: `coord` and `f`. They are tied by `checkSrcK` and `checkParamK`.
- Witnesses: `w` and `ic`.
- Quantified, not supplied: `σ` (every embedding), `Y`, `J`.

**Degenerate settings:** 31.6.

**Path coverage:** the route's `integral` exit at `routeExpr6`; `refused` claims nothing.

**Non-vacuity:** the path tests, plus a failure-site row "no branch exists".

**Mutation (planned):**
- `g0kTerms` without `σ` on the coefficient (reading `1`);
- `g0kTau` with `Y` replaced by `1`;
- `PowAlong` without the radicand clause;
- G0K-R⁺'s `log‖·‖` replaced by `‖·‖`.

**Failure sites:**

| failure site | excluded by |
|---|---|
| a non-branch `Y` | `g0k_along` (its branch hypothesis) |
| a log term identically zero near a point | `g0k_hnz` |
| `τ` locally constant | `g0k_hnz` (through `checkParamK`) |
| no realization with the chosen embedding | `g0k_bridge_evX` |
| different roots of unity at different points | `g0k_e_along` |
| no branch exists (non-vacuity) | `g0k_e_along` |
| jumps in the real reading for `d > 0` | `g0k_e_real_pos` |
| the real part taken of a non-real integrand | `g0k_e_formRe_neg` (its real-value clause) |

`python3 scripts/check_failure_sites.py … --section "31.7 Checklist and failure sites" --draft notes/research/analytic-model/adr69/DraftG0K.lean`: `failure-site check passed (8 rows, …)`, exit 0.

### 31.8 Size and stop rule

| piece | lines |
|---|---|
| definitions, `branch_exists` for `n` | 80–120 |
| the realization along `Y` with `σ`, `τ` non-constant | 150–220 |
| the identity at a point, G0K-Z, G0K-H | 180–260 |
| G0K-X (every `σ`) | 80–130 |
| the germ at a point, the roots-of-unity sign argument, G0K-E′ | 120–180 |
| G0K-R⁺ (the jump-free real form), G0K-R⁻ | 120–200 |
| tests (controls, probes, two path tests) | 350–500 |
| statement rows | 90–130 |
| **total** | **1,170–1,740** |

§27.6's figure for g0k's complex form was 800–1,250 lines with a stop rule of 1,500. This design adds G0K-R⁺'s
jump-free real form, general `n`, and every `σ`. I propose the stop rule **1,900**.

### 31.9 Questions for sign-off

1. The definitions of 31.2, the statements of 31.3 (in particular G0K-R⁺'s jump-free form), the controls and probes.
2. The stop rule 1,900.
3. `PowAlong` for general `n`, rather than restricting to `n = 2` with `HypAlong`.

### 31.10 Sign-off (lead, 2026-12-17, verbatim)

> Signed off: ADR 0069 §31 (cd19f47f): §31.2 definitions (PowAlong with
> general n), §31.3 statements including the jump-free d > 0 headline,
> controls and probes, stop rule 1,900.
>
> One upgrade: give the d > 0 headline a real false control, not just a
> "different statement" label. Use the d < 0 path test: show that the
> real-coefficient, single-constant form fails there (a derivative
> mismatch at a point or a jump), proved or as a kernel-checked numerical
> witness.
>
> Numbering clash: the optimization session also filed "known debt 53"
> (log(x)/x^n slowdown, branch gate-scope). Check notes on main for the
> next free number before filing; whichever merges second renumbers. Put
> the repeated-root conservativeness under your debt, with the correct
> number. Build it after the sq gate.

**Upgrade.** The G0K-R⁺-without-`0 < d` control becomes a false control on the `d < 0` path test:
- the real-coefficient, single-constant form `Re v(τ) + Σ (σ c).re·log|G(τ)| + C` is not an antiderivative there;
- proved, or as a kernel-checked numerical witness (a derivative mismatch at a point, or a jump).

**Known debt.**
- On `main` (2026-12-17) the list ends at 52. `origin/gate-scope` also adds a 53.
- The radicand hypothesis's redundancy (§29.6) is filed as 53 on `adr69-sq`, which is in the gate now. After the
  gate, I check `main` and renumber mine if `gate-scope` merged first.
- The repeated-root conservativeness (31.6) goes under the same entry.
### 31.11 G0K-X amended (lead, 2026-12-17, verbatim)

> Approved: amend G0K-X (g0k_bridge_evX) to require checkSrcK together
> with checkParamK. Record the amendment and this sign-off verbatim in
> §31, add the log(x)/√x counterexample (the unamended statement is false)
> as a permanent test, and update its statement-check row accordingly.
>
> The d > 0 false control: do the exact version (derivative mismatch at
> t₀ = 2/3) if the stage stays under the 1,900 stop rule; otherwise use a
> kernel-checked numerical witness instead and tell me. Good work on the
> headlines, especially the jump-free d > 0 form and the general-n sign
> argument.

**What was false.** The signed G0K-X took only `checkParamK` on the offer's witness. A `.g0` problem's source may
mention a tower generator: `log(x)/√x` routes as kind `.g0` with the step `log x`. `OrigRealizationK.srcVal` reads
generators as `0`, so no realization has `e`'s value, while `checkParamK` passes for `y² = x`. The existing
`g0k_bridge` takes `checkSrcK` for this reason: its steps are empty, so there are no generators.

**The amended statement** (`Risch/Analytic/G0KAlong.lean`):
- `g0k_bridge_evX hp hk o (w) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true) σ`.
- It holds for any witness passing both checks, not only the offer's. The headlines apply it to the router's
  answer's witness, whose checks are the fields `hc` and `hs` of `.integral w hc hs ic hi`.
- **Done (§31.12):** the counterexample is the permanent test `ctl_bridge_without_src` (`Test/Adr69G0K.lean`), and
  the statement-check row is a false control (`scripts/test_adr69b_statements.py`).

### 31.12 Build log (branch `adr69-g0k`, 2026-12-17)

**Built as signed** (§31.2, §31.3), with G0K-X amended (§31.11). `Risch/Analytic/G0KAlong.lean`, imported from
`Risch.lean` after `SqAlong`. Every declaration is proved, and each depends only on `propext`, `Classical.choice` and
`Quot.sound`. A comparison of the draft's and the built signatures differs only by section-variable binders (`hnz`,
`along`) and by the amendment.

| statement | Lean name |
|---|---|
| G0K-Z | `g0k_hnz` |
| G0K-H | `g0k_along` |
| G0K-X (amended) | `g0k_bridge_evX` |
| G0K-E′ | `g0k_e_along` (with `g0k_e_along_core`, the roots-of-unity sign argument, and `branch_exists_pow`) |
| G0K-R⁺ | `g0k_e_real_pos` (`qf_real_of_pos`: every embedding of `ℚ(√d)`, `d > 0`, is real; `jumpLF_re_zero`) |
| G0K-R⁻ | `g0k_e_formRe_neg` (`formRe_of_formB`) |

**Controls** (§31.5, all proved in Lean):

| control | test | status |
|---|---|---|
| G0K-H without `PowAlong`'s radicand clause | `ctl_g0k_along_without_radicand` (`Test/Adr69G0K.lean`; `y² = x`, `Y = 1`, checks by `decide +kernel`) | false, proved |
| G0K-Z without `checkParamK` | `ctl_g0k_hnz_without_param` (`coord = [0]`, `τ ≡ 0`) | false, proved |
| G0K-X without `checkSrcK` (the unamended statement) | `ctl_bridge_without_src` (`log(x)/√x`, `toXY` by the kernel) | false, proved (§31.11) |
| G0K-R⁺ without `0 < d` | `ctl_real_pos_neg` (`Test/Kernel/Adr69G0K.lean`) | **false, proved exactly** (below) |
| G0K-E′ pointwise; `SibG0K` without `σ`; `σ` implicit; R⁺'s checks decoupled from `hr` | statement-check rows | different statements, definitions or binders |

**The `d > 0` false control, exact** (the lead's condition, §31.11: the stage stays under 1,900 lines). The entry is
the `d < 0` path test's √(−3x²+4x+2) on its maximal interval `J`, with the corpus certificate. For **every** `σ` and
every branch `Y`, the conclusion of G0K-R⁺ without `0 < d` is false. The proof is a continuity argument at
`t₀ = 2/3`, not a derivative mismatch:
- `σ(√−3)` is purely imaginary, so the one log term's coefficient `(5/9)·σ(√−3)` has zero real part;
- the one-constant form then makes `Im ℓ₀`, and with it `q = Im U / Re U = tan(Im ℓ₀)`, locally constant on `J \ Z`,
  where `U = Y + σ(√−3)·(2/3 − x)`;
- explicitly, `q(x) = Im σ(√−3)·(2/3 − x)/Y(x)`, which is continuous at `2/3` with value 0. A right neighbourhood of
  `2/3` lies in `J \ Z`, and `q` is constant there, so it equals 0 there. That is false at `2/3 + ε/2`.

The certificate's log argument and the coordinate are read through CompPoly's `toPoly` lemmas. The proof is about 190
lines. No numerical witness was needed.

**Probes** (§31.6):

| probe | result |
|---|---|
| `k = 1` / overlap | `probe_overlap_g0k`, `probe_overlap_agree`, `probe_overlap_nonvac`. G0K over `ℚ(i)` on `1/√(1−x²)` (`x = −2t/(t²+1)`, log part `i·log(t−i) − i·log(t+i)`, checks by the kernel) gives `FormB` on `(−1, 1)`. Its real part differs by a constant from any real antiderivative of `.g0`'s integrand (`probe_k1_g0`, `Test/Kernel/Adr69SqK1.lean`, gives one) |
| radicand zero / a perfect square | `probe_zero_radicand`, `probe_square_radicand`: `checkParamK … = false` by the kernel |
| repeated roots | `probe_nodal`: `y² = (x−1)²(x+1)`, `X = t²−1`, `Y = t³−2t`, `FormB` on `(−1, 1)` with every hypothesis discharged. The exclusion of `x = 1` is debt 54's companion |
| an interval touching a radicand's zero | `path_g0k_neg`: the maximal interval `((2−√10)/3, (2+√10)/3)`, whose ends are both zeros |
| zero-length interval | `g0kEAlong_empty` |
| trivial witness | `#guard`s: `integral = none` and the all-zero certificate are refused, and the honest one is accepted. The mutation `checkIntegral := true` is exhibited: the parametrization and source checks alone pass the all-zero certificate, which `checkIntegral` refuses |

**Path tests** (`Test/Kernel/Adr69G0K.lean`; literal offers copied from `Test/Route2G0k01.lean`). In each, the kernel
checks `toXY`'s kind, `n` and radicand and the offer's three checks (`kernel_pos`, `kernel_neg`). Every hypothesis
except `hr` is discharged.
- `path_g0k_pos`: √(3x²+4x−2), `d = 3`, on `(1, ∞)`, G0K-R⁺.
- `path_g0k_neg`: √(−3x²+4x+2), `d = −3`, on its maximal interval, G0K-R⁻.
- **Recorded stand-in:** the router's dispatch `hr`, as in A6e-2's and §29's path tests, pinned by the corpus file's
  `#guard`.

**Measurements** (outside the container, 2026-12-17):

| file | time | peak |
|---|---|---|
| `Test/Adr69G0K.lean` | 39.6 s | 6.5 GB |
| `Test/Kernel/Adr69G0K.lean` | 31.0 s | 7.5 GB (the target is ≤ 9.5 GB inside the container) |
| `scripts/test_adr69b_statements.py` | 88.6 s | 2 positive and 27 negative controls (8 new), 51 path pins, 3 path controls |

**Mutation** (`python3 scripts/mutate_common.py notes/research/analytic-model/adr69/mutants-g0k.json --root
~/scratch/wt-g0k --strict-listings`, proofs-on mode; `mut-g0k.out`; exit 0):

| mutant | result |
|---|---|
| P1 `g0kTerms` without `σ` on the coefficient (reading 1) | caught (2) |
| P2 `g0kTau` with `Y` replaced by 1 | caught (1) |
| P3 `PowAlong` without the radicand clause | caught (22) |
| P4 G0K-R⁺'s `log‖·‖` replaced by `‖·‖` | caught (1) |

**Trust-base rows** (reported, rows only, no logic change):
- `scripts/run_tests.py`: `TIMED` 300 s and `RSS_MB` 12,000 MB for `Test/Kernel/Adr69G0K.lean`. Its self-test passes.
- `scripts/test_adr69b_statements.py`: the eight rows and the path pins above.

**Lemma map:** RISCH-0069-17 (G0K-Z/H/X/E′/R⁺/R⁻).

**Known debt:** 54's "Where" now names G0K's three e-level headlines, which take the same redundant `hP`.

**Size:** 1,684 lines against the stop rule of 1,900.

| file | lines |
|---|---|
| `G0KAlong.lean` | 718 |
| tests | 418 |
| kernel tests | 390 |
| statement rows | 121 + 33 |
| `run_tests.py` | 4 |

The estimate was 1,170–1,740.


## 32. F3: Sturm's theorem and verified real root isolation (design, 2026-12-17, for sign-off; nothing built)

The first stage of §30.9's programme. It gives, **proved**, the number of distinct real roots of a real polynomial in
an interval, and a computable, complete isolation of the real roots of a rational polynomial. F2 (maximal intervals),
rational completeness (Rat-D, its roots and signs) and every later class use it (§30.1 item 3).

### 32.1 What exists, and the source

**Mathlib** (on our pin; read, not yet `#check`ed: the gate of `adr69-g0k` holds this session's compiles, so every
name below is checked by a draft before the sign-off request):
- `Polynomial.sturmSeq p q` (`Mathlib/Algebra/Polynomial/Sturm/Sequence.lean`): `[p, q, -(p % q), …]`, with
  `sturmSeq_cons`, `zero_notMem_sturmSeq`, `dvd_of_mem_sturmSeq`, `sturmSeq_mul_left` and the induction principle
  `sturmSeq.induct`. Its own docstring states Sturm's theorem as the intended use; **the theorem is not there**.
- `List.signVariations` (`Mathlib/Data/List/SignVariations.lean`): sign changes after deleting zeros, with
  `signVariations_map` (invariance under sign-preserving maps) and the cons lemmas.
- Descartes' rule of signs (`Mathlib/Algebra/Polynomial/RuleOfSigns.lean`), an upper bound only.
- `IsRealClosed` (`Mathlib/FieldTheory/IsRealClosed/Basic.lean`), but **no intermediate value theorem for polynomials
  over a real closed field**. Over `ℝ` the topological one applies.
- `Polynomial.map_mod`, `Polynomial.derivative_map`, `Polynomial.rootSet`.

**CompPoly:** `CPolynomial.mod`, `CPolynomial.derivative` with `derivative_toPoly`, and
`mod_toPoly_eq_smul_mod : (p.mod q).toPoly = q.leadingCoeff⁻¹ • (p.toPoly % q.toPoly)`.
- **A trap:** CompPoly's `mod` is Mathlib's `%` *scaled by `q.leadingCoeff⁻¹`*. When that coefficient is negative,
  the signs flip.
- So a Sturm sequence built from `mod` directly counts sign variations of a different sequence, which is wrong. The
  computable step must rescale: `-(C q.leadingCoeff * p.mod q)`, which is exactly `-(p % q)`.

**Source:** Cohen, *A Course in Computational Algebraic Number Theory*, Theorem 4.1.10 (Sturm), printed pp. 153–154
(`~/sources-local/`, checked against the text). It is stated for squarefree `T` and counts the roots in `]a, b]` as
`s(a) − s(b)`, and the roots in `ℝ` from the leading coefficients. Its proof is the one planned below. Mathlib's file
cites Basu–Pollack–Roy §2.2.2 and Li's AFP entry; **neither is in `sources/`** (unverified here). The general,
non-squarefree form planned below is derived from Cohen's argument (the gcd factors out, `sturmSeq_mul_left`) and is
not cited from a source.

### 32.2 Files and the upstream boundary

- `Risch/Sturm/Theorem.lean`: imports **only Mathlib**, namespace `Polynomial`, written in Mathlib's style: module
  docstring, `variable`s, no `Risch` names, no `decide +kernel`. This is the file proposed for upstreaming later.
- `Risch/Sturm/Computable.lean`: CompPoly's computable sequence, `sturmSeqC`, and its agreement with Mathlib's.
- `Risch/Sturm/Isolate.lean`: the root bound, bisection, and `isolate` with its completeness theorem.

**Generality.**
- The counting step (how the sign variations jump at a root of one entry) holds over any linearly ordered field, and
  is stated so.
- The step from "no root of any entry in a cell" to "constant signs in the cell" is the intermediate value theorem,
  so the headline is over `ℝ`.
- A real closed version needs the polynomial IVT for `IsRealClosed`, which Mathlib lacks (about 300–600 lines more).
  §30.9 asked for generality "where that costs nothing". This does not, so it is left for the upstream submission.

### 32.3 Definitions for sign-off

| id | definition |
|---|---|
| D-SV `sturmVar l x` | `(l.map fun q => q.eval x).signVariations`, for `l : List ℝ[X]`, `x : ℝ` (a Mathlib-style abbreviation; it may stay inline) |
| D-SVinf `sturmVarTop l`, `sturmVarBot l` | `(l.map leadingCoeff).signVariations` and `(l.map fun q => (-1) ^ q.natDegree * q.leadingCoeff).signVariations` (the signs at `±∞`) |
| D-SC `sturmSeqC p q` | computable, on `CPolynomial ℚ`: `p :: sturmSeqC q (-(C q.leadingCoeff * p.mod q))` while `p ≠ 0`, by the same measure as Mathlib's |
| D-CELL `Cell` | `pt (r : ℚ)` or `ivl (l u : ℚ)`; `Cell.set : Cell → Set ℝ`: `{r}` or `Ioo l u` |
| D-ISO `isolate p` | computable, `CPolynomial ℚ → List Cell`: bisection of `[−B, B]` (`B` Cauchy's root bound, rational), with a `pt` cell when a midpoint is a root, to the least depth at which every cell has at most one root by `sturmSeqC`'s count (`Nat.find`, whose existence comes from finitely many roots) |

The Cauchy index, the jump lemma and the depth predicate are proof-internal helpers, not pinned.

### 32.4 Statements for sign-off

Write `pℝ = (toPoly p).map (algebraMap ℚ ℝ)`.

| id | statement |
|---|---|
| **F3-S `Polynomial.card_roots_Ioo_eq_sturmVar`** | `p : ℝ[X]`, `p ≠ 0`, `a < b`, `p.eval a ≠ 0`, `p.eval b ≠ 0`: `((p.roots.toFinset.filter (· ∈ Set.Ioo a b)).card : ℤ) = sturmVar (sturmSeq p (derivative p)) a − sturmVar (sturmSeq p (derivative p)) b` |
| **F3-S′ `Polynomial.card_roots_Ioc_eq_sturmVar`** | as F3-S, with `p.eval b ≠ 0` dropped and `Ioc a b` (Cohen's `]a, b]`) |
| **F3-S∞ `Polynomial.card_roots_eq_sturmVarBot_sub_sturmVarTop`** | `p ≠ 0`: `(p.roots.toFinset.card : ℤ) = sturmVarBot (sturmSeq p p′) − sturmVarTop (sturmSeq p p′)` |
| **F3-C `sturmSeqC_toPoly`** | `(sturmSeqC p q).map toPoly = sturmSeq (toPoly p) (toPoly q)`, and its `map (algebraMap ℚ ℝ)`: `= sturmSeq pℝ qℝ` (by `map_mod`) |
| **F3-I `isolate_spec`** | `p ≠ 0`: (i) each cell holds exactly one real root of `pℝ` (`∃! x ∈ c.set, pℝ.eval x = 0`); (ii) every real root of `pℝ` lies in a cell; (iii) the cells are sorted and pairwise disjoint (`l < u` for `ivl`, and `List.Chain'` of "lies strictly left of"); (iv) every `ivl l u` has `pℝ.eval l ≠ 0` and `pℝ.eval u ≠ 0` |
| F3-I′ `isolate_length` | `p ≠ 0`: `(isolate p).length = pℝ.roots.toFinset.card` (a corollary of F3-I) |

**Rule 9c.**
- No witnesses and no producer anywhere: `isolate` is a deterministic, verified procedure.
- Its output is a function of `p` alone. So F3-I is of form (a), canonical answers; there are no checked answers to
  depend on.
- Later users (F2, Rat-D) cite cells computed by `isolate` from `f`, never chosen ones.

### 32.5 Proof plan

1. **Jump lemma** (any linearly ordered field, algebraic):
   - consecutive entries of `sturmSeq p q` have no common root unless it divides `gcd(p, q)`;
   - at a root `x` of an interior entry `Sᵢ` that is not a root of `gcd`, the neighbours `Sᵢ₋₁(x)` and `Sᵢ₊₁(x)`
     have opposite signs (`Sᵢ₊₁ = −(Sᵢ₋₁ % Sᵢ)`);
   - so the variation count is locally unchanged there.
   This is Cohen's "no `+,0,+`" step.
2. **Local constancy** (`ℝ`): on an interval free of roots of every entry, every entry has a constant sign (IVT), so
   `sturmVar` is constant.
3. **At a root of `p`** (squarefree case): `p′(x) ≠ 0`, and `p·p′ < 0` just left of `x` and `> 0` just right. So the
   first pair loses exactly one variation (Cohen's `i = 0` case). Finitely many roots of the entries: induction along
   the sorted list of them in `[a, b]`.
4. **General `p`:**
   - `g = gcd(p, p′)` divides every entry (`dvd_of_mem_sturmSeq`), and `sturmSeq_mul_left` writes the sequence as
     `g·(reduced sequence)`;
   - off `g`'s roots, `signVariations_map` removes `g`;
   - the reduced sequence starts `p/g, p′/g`, and `p·p′/g² ` has the same sign behaviour at a root of `p/g` as in
     step 3 (`p′/p ~ m/(t − x)`);
   - at a root of `g` (a multiple root of `p`, also a simple root of `p/g`) the count is read through the reduced
     sequence.
   Distinct roots are counted, hence `toFinset`.
5. **F3-S′:** apply F3-S on `(a, b − ε)` with `ε` below the distance to the nearest root. F3-S∞ applies it on
   `(−R, R)` beyond every root of every entry, where signs are the leading coefficients'.
6. **F3-C:** by `sturmSeq.induct`; the rescaled step equals `-(p % q)` by `mod_toPoly_eq_smul_mod`.
7. **F3-I:**
   - roots lie in `(−B, B)` (Cauchy's bound, proved);
   - the count of a cell is F3-S on `sturmSeqC`'s cast;
   - a bisection depth exists at which every cell has ≤ 1 root (cells shorter than the minimal root gap);
   - completeness by the partition of `(−B, B)` into the cells and their shared rational endpoints, each endpoint
     either a root (a `pt` cell) or not.

### 32.6 Controls (rule 9, checklist 12)

| control | why it is a genuine change |
|---|---|
| F3-S without `p.eval a ≠ 0` | false. `p = X² − X`, `(a, b) = (0, 1)`: no roots inside, but the sequence `[X² − X, 2X − 1, 1/4]` has `sturmVar` 1 at 0 and 0 at 1. To be proved in the test |
| F3-S with `b < a` allowed | false. `p = X`, `(a, b) = (1, −1)`: count 0, difference `−1`. To be proved |
| F3-S counting with multiplicity (`(p.roots.filter …).card`) | false. `p = X²`, `(−1, 1)`: two with multiplicity, Sturm gives 1. To be proved |
| F3-C with CompPoly's unscaled `mod` | false. `p = X² + 1`, `q = −2X` (`q.leadingCoeff = −2`): the unscaled sequence differs from Mathlib's in the sign of its third entry. A `#guard` and a proof |
| F3-I without `p ≠ 0` | false. `isolate 0` is a finite list, but every real is a root of `0`. To be proved |
| F3-I without clause (ii) | a different statement (`isolate p = []` meets the rest). Its control: the probe that `isolate (X² − 2)` has length 2 |
| D-SVinf with `(-1) ^ natDegree` dropped | a different definition. `X² − 1` then gets count 0. A `#guard` and a proof |

### 32.7 Probes

| probe | test |
|---|---|
| `p` constant (nonzero) | no roots; `isolate` is `[]`; F3-S's difference 0 |
| `p = 0` | refused by every hypothesis; `sturmSeq 0 _ = []` |
| repeated roots | `(X − 1)²(X + 1)`: 2 distinct roots, `isolate` gives 2 cells |
| a root at a bisection midpoint | `X(X − 1)` and `X`: `pt` cells, exact |
| roots at the root bound's scale | `X − 100`, and `X² − 10⁶` |
| close roots | `(X − 1)(X − 1 − 1/1000)`: depth about 11 |
| irrational roots | `X² − 2`: two `ivl` cells, `√2` in the second (by `decide`-free proof: the cell's endpoints' squares bracket 2) |
| degree 10 | `∏_{k=1}^{10} (X − k)`: 10 cells; compiled timing recorded |
| interval endpoints at roots | F3-S′ with `b` a root: `X` on `(−1, 0]` counts 1 |
| a trivial-output mutation | `isolate := fun _ => []` passes (i), (iii), (iv): the `X² − 2` length `#guard` catches it |

### 32.8 Checklist

1. Rule 9c table: §32.4; no inputs but `p`.
2. Degenerate settings:
   - `p = 0` (control);
   - `p` constant (probe);
   - repeated roots (probe);
   - `a = b` (F3-S needs `a < b`; F3-S′ gives 0 on the empty `Ioc`);
   - the characteristic is 0 throughout.
3. Honest inputs: every probe with roots is an accepted, nontrivial case.
4. Every stage stated: F3-S, F3-S′, F3-S∞, F3-C, F3-I, F3-I′.
5. Path coverage: `isolate` → bisection → `sturmSeqC` → F3-C → F3-S. The `X² − 2` probe flows through all of it.
6. No stand-ins.
7. Failure sites:

   | failure site | excluded by |
   |---|---|
   | wrong sign at a cell endpoint | F3-I (iv) |
   | a missed root | F3-I (ii) |
   | two roots in a cell | F3-I (i) |
   | a CompPoly sign flip | F3-C |
   | non-termination | `Nat.find`'s existence lemma |

8. Mutation spec `mutants-f3.json`:
   - the unscaled `mod`;
   - `sturmVarBot` without `(-1)^deg`;
   - bisection keeping only the left half;
   - the root bound halved.
9. Corpus reach: none directly. F3 has no route of its own; its reach is F2's.
10. Non-vacuity: the probes exhibit polynomials with roots, and F3-I's cells.
11. No routing change.
12. Controls non-vacuous: each falsity row above is a concrete instance.
13. Not applicable (no level questions).
14. Statement check: a new `Test/Adr69StatementsF3.lean` with its script, joined to `ci.yml`'s statement step and
    `fullsuite.sh` in the same merge.

### 32.9 Size and stop rule

| piece | lines |
|---|---|
| jump lemma and local constancy | 300–500 |
| F3-S (squarefree, then general via the gcd), F3-S′, F3-S∞ | 500–900 |
| `sturmSeqC` and F3-C | 150–300 |
| root bound, bisection, `isolate`, F3-I, F3-I′ | 400–700 |
| tests (controls, probes) | 250–400 |
| statement check and script | 120–180 |
| **total** | **1,720–2,980** |

§30's estimate for F2 + F3 was 1,600–3,100, with F2's `maxIntervals` (200–400) still to come. I propose the stop rule
**3,200**.

### 32.10 Questions for sign-off

1. ℝ-only headlines now, with the real-closed generalization deferred to the upstream submission (§32.2)?
2. Count **distinct** roots (`toFinset`), as Sturm's theorem does? F2 needs exactly this.
3. Place F3 in this ADR (§32), or reserve its own ADR number, since it is meant for upstreaming?
4. Upstreaming itself (a Mathlib PR) is not part of this stage. It waits until the file has been stable on `main`.
