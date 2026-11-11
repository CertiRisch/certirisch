# ADR 0020: stage 2b-3, infinite order on genus 1 by reduction (`notElementaryTor`)

**Status:** **draft v1, for the lead's review** (2026-11-11).
- **Branch:** `adr20-torsion`.
- **Lean draft:** Appendix A (`~/scratch/adr20/Draft.lean`, verbatim; it compiles, and its
  statements are `sorry`).
- **Tests:** Appendix B (35 guards, all passing).
- **Basis:** the spike approved by the lead on 2026-11-11, recorded in
  `~/scratch/spike-2b3/REPORT.md` (summarised under "Context", since scratch is not in the repo).
- **The lead's staging (2026-11-11):**
  - **milestone 1:** the 4 cubic problems over quadratic fields, with the exact-multiples
    certificate (the kernel lemma, no reduction homomorphism), the Abel–Jacobi link and
    Trager's step with nonzero residues; T2 guards Abel–Jacobi;
  - **milestone 2:** the 5 quartics;
  - **out of scope:** the 41 superelliptic special entries.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

**What it answers.** `notElementary` for integrands `A + B·y` on `y² = P`, `P ∈ ℚ[x]` squarefree of
degree 3 (genus 1), in this case:
- stage 2a's Hermite step leaves a remainder `c_r/y` with simple poles;
- the residues of `c_r dx/y` lie in `ℚ(√d)` and are rational multiples of one `e`;
- the residue divisor's class has **infinite order**.

These entries are refused today by stage 2a, by ADR 0013 (no log part over ℚ) and by ADR 0015 (no
log part over `ℚ(√d)`). The new answer `notElementaryTor` runs after ADR 0015's `rischHypK`, which
it does not change.

**How the decision is reached.**
1. **The divisor:** `D = Σᵢ nᵢ([(αᵢ, βᵢ)] − [(αᵢ, −βᵢ)])`, from the residues.
2. **Its point:** `S = Σᵢ 2nᵢ·ψ(αᵢ, βᵢ)` on the Weierstrass model `E` of the curve. `S` is
   computed by the run in `ℚ(√d)`.
3. **Infinite order, from the certificate:** two primes `pᵢ` split in `ℚ(√d)` (`sᵢ² ≡ d`).
   - The run computes `Rᵢ = mᵢ·S` exactly and checks `Rᵢ ≠ O` and `Rᵢ ∈ E₁(𝔭ᵢ)`.
   - `Rᵢ ∈ E₁(𝔭ᵢ)` is checked as: `1/x(Rᵢ)` is `p`-integral and `≡ 0` under `√d ↦ sᵢ`.
   - **The kernel lemma** (no torsion of order prime to `p` in `E₁`; AEC IV.3.2(b), VII.3.1(a))
     then makes `N/gcd(N, mᵢ)` a positive power of `pᵢ` for a torsion `S` of order `N`.
   - `p₁ ∤ m₂` (or `p₂ ∤ m₁`) contradicts that, so `S` has infinite order.
   - **No reduction map of points is used.**
4. **Why that refutes elementarity:**
   - an elementary integral gives `w` with `div(w) = m·D` (Liouville; Trager's step with
     nonzero residues);
   - `div(w) = m·D` gives `m·S = O` (Abel–Jacobi, AEC III.3.5);
   - `m·S = O` contradicts infinite order.

**What the spike and this draft established (untrusted unless marked):**
- **The 51 entries are 9 distinct problems** (4 cubic, 5 quartic). All 9 get two-prime
  certificates with primes `≤ 173`.
- **On the `L`-models used for `S`**, at every degree-1 prime above every certificate prime:
  - the model is integral;
  - its discriminant is a unit;
  - `mᵢ·S ∈ E₁`.
- **Sizes of the exact multiples:**
  - cubics: at most **767 digits**;
  - quartics: up to **4,424 digits** (problem C, `19·S`).
- **The core of the kernel lemma is proved in scratch Lean**, with standard axioms
  (`~/scratch/spike-2b3/Kernel.lean`, 259 lines):
  - `chord`: `t₁ + t₂ + t₃ ∈ M^{5r}`;
  - `no_torsion`: by Krull's intersection theorem.

**Corpus impact:**
- **milestone 1:** the **8 entries** of the 4 cubic problems, all Rubi-special. Each is a
  presumed → proved `notElementary`;
- **milestone 2:** **43 more**.

**Plan:**
- **milestone 1:** S0–S4, 4,100–10,500 Lean lines, caps of 16 days;
- **milestone 2:** S5–S6, 1,500–3,500 lines, 5 days.

## Context

- **ADR 0013 (stage 2b-1)** gives `integralLog` over ℚ, and `notElementaryLog` when the residue
  divisor is torsion and the remainder is refuted.
- **ADR 0015 (2b-2)** gives `integralLogK` over `ℚ(√d)`.
- **The gap:** neither can answer when the residue divisor has **infinite order**. Then no log
  part exists, and `notElementary` needs a torsion theorem.
- **The 2b scoping note** (`notes/research/v2-stage2b-scope.md` §4.1) recommended the reduction
  route (AEC VII.3.1), because it works over number fields.
- **The spike (2026-11-11)** answered the lead's five questions:
  - **Mathlib:** it has the group law, `Point.map` along field homs, `Point.toClass`
    (injective, into the class group of the coordinate ring), `ℤ_p`, Hensel and Krull. It has
    no formal group of `E`, no reduction of points, and no torsion results.
  - **The certificate:** the experiment `~/scratch/spike-2b3/cert.gp` found certificates for
    all 9 problems.
    - **The torsion control:** `2·(2, 3)` on `y² = x³ + 1`, of order 3, never gets one at 76
      primes.
    - **The infinite-order control:** `(3, 5)` on `y² = x³ − 2` gets one at once.
  - **The hardest piece, tried in Lean:** the kernel lemma's core, proved.
- **ADR 0015's torsion data** (`notes/research/adr15-torsion-proto.py`; the review's rerun)
  classifies 51 special entries as of infinite order, numerically.
  - **The 4 `x + 3` cubic problems** were checked exactly by the ADR 0015 review: `nQ ≠ O` for
    `n ≤ 18` in `ℚ(√d)`, with Kamienny–Kenku–Momose's bound.
  - **This ADR replaces that bound** (a deep theorem, not formalized) by a certificate.

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed. (local, `sources/SOURCES.md`; PDF page = printed + 21) | III.3.4–3.5 pp.61–62 (`σ : Div⁰(E) → E`; **Cor. 3.5**: `D` principal ⇔ `deg D = 0` and `Σ[n_P]P = O`); IV.1 p.115 (`z = −x/y`, `w = −1/y`, `w = z³ + a₁zw + a₂z²w + a₃w² + a₄zw² + a₆w³`); **IV.3.2** p.124 ((a) `F(Mⁿ)/F(Mⁿ⁺¹) ≅ Mⁿ/Mⁿ⁺¹`; (b) torsion in `F(M)` has `p`-power order; the second proof: `R` Noetherian, induction on `n`, Krull); VII.2 p.187 (the reduction map); **VII.2.1** p.188 (`0 → E₁ → E₀ → Ẽ_ns → 0`); **VII.2.2** p.191 (`Ê(M) ≅ E₁(K)`); **VII.3.1** p.192 ((a) `E₁(K)` has no nontrivial points of order `m`, `m` prime to `char k`; (b) `E(K)[m] ↪ Ẽ(k)` under good reduction) | text layer (`pdftotext`) of the local PDF, pages above |
| Trager 1984, Ch. 6 §2 pp.66–67 | two reductions of different characteristic give the order; mismatching orders prove infinite order | as read for the 2b scoping note (page images) |
| Washington, *Elliptic Curves*, Thm 2.17 (the quartic with a rational point → Weierstrass) | milestone 2's model | **unverified (from memory)**: the spike checked every mapped point with `ellisoncurve`, and Lean will check the map by substitution |

**Our elementary route** to IV.3.2(b) and VII.3.1(a) uses no formal group (*our reading*):
- **the setting:** `E₁` over a Noetherian local domain `R`, in coordinates `t = −x/y`,
  `s = −1/y` (Silverman's `z`, `w`);
- **the chord:** the third point of a chord through two points of `E_r` stays in `E_r`, and
  `t₁ + t₂ + t₃ ∈ M^{5r}`;
- **the conclusion:** IV.3.2(b)'s second proof then goes through, with `t` in place of the
  formal-group isomorphism IV.3.2(a).

It does not need `R` complete. Silverman's statements assume a complete local field and a
minimal equation; we use only an integral equation, through `ℚ(√d) ↪ ℚ_p` at a split prime.

## Scope

**In (milestone 1): genus-1 cubics.**
- `y² = P`, `deg P = 3`, with the remainder's residues in `ℚ(√d)` and of rank 1.
- The corpus has 4 such problems: `y² = ±x³ ± 1` with poles at `x = −3`, so `d ∈ {−26, 28, −28,
  26}`. They cover 8 entries.

**In (milestone 2): the 5 quartics, `deg P = 4`, over biquadratic `L`.** What they need is in
"Milestone 2" below.

**Out:**
- residue rank `≥ 2` (none in the corpus);
- torsion divisors (ADR 0013's `notElementaryLog`, and ADR 0015's F3);
- genus `≥ 2`;
- **the 41 genus-1 superelliptic special entries**, left for later (lead, 2026-11-11);
- residue fields of degree `> 2` in milestone 1.

## Decisions proposed

1. **The exact-multiples certificate** (lead, 2026-11-11). The run computes `mᵢ·S` in `ℚ(√d)`;
   only `mᵢ·S ∈ E₁(𝔭ᵢ)` and `≠ O` are checked. `mᵢ` is a witness, so no reduced order is trusted.
   This avoids the reduction homomorphism (AEC VII.2.1) and its case analysis.
2. **The entry point `rischTor`.** It runs `rischHypK` (ADR 0015) first, keeps every answer, and
   tries the torsion certificate on its refusals. The new code goes in `Risch/Tor/`, with no
   edits to `Risch/Hyp/` or `Risch/HypK/`.
3. **Rank 1.** All residues are `nᵢ·e`, one `e ∈ ℚ(√d)`. Rank `≥ 2` is refused (there is no
   certificate kind for it).
4. **The point is computed, not supplied** (rule 9c). The divisor's places and `nᵢ`, `e` are
   witnesses, checked against `c_r`. The model, `S` and the multiples are computed by the run.
5. **Abel–Jacobi through Mathlib's `toClass`**, guarded by T2. The route:
   - the fractional ideal of `w` in the model's coordinate ring is `∏ XYIdeal(P)^{ord_P w}`;
   - so `toClass(Σ n_P P)` is the class of a principal ideal;
   - `toClass` is injective (Mathlib's `toClass_injective`).

   Two pieces are missing from Mathlib: the coordinate ring's Dedekind property, and the link
   from stage 2a's Laurent-series orders to ideal valuations. T2's options are listed under the
   stop triggers.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| T1 | `evNum`, `evDen`, `evDen'`, `modP`, `pInt`, `dcoeff`, `ddeg` | a level-0 element's numerator, denominator and denominator′ evaluated in `ℚ(√d)`; a rational mod `p` |
| T2 | `Model`, `model`, `Pt`, `addPt`, `negPt`, `nsmulPt`, `zsmulPt` | the model `Y² = X³ + c₂X² + c₁c₃X + c₀c₃²` of `P = c₃x³ + c₂x² + c₁x + c₀` (computed); computable chord-and-tangent addition over `ℚ(√d)`; `k·P` by double-and-add |
| T3 | `TorPlace`, `TorPrime`, `TorCert` | witnesses only: stage 2a's curve and Hermite parts; a Bézout pair for `Dn`; `d`; places `(α, β, n)`; `e`; two primes `(p, s, m)` |
| T4 | `cr`, `Dn`, `checkTorCurve`, `checkDivisor`, `pointS`, `inE1`, `checkPrime`, `checkTor` | `deg P = 3`; `Dn` squarefree, the `α`s its distinct roots, all listed; `β² = P(α)`, `β ≠ 0`; residues `G(α) = n·e·Dn′(α)·β`; `S` computed; per prime: `p` odd prime, `p ∤ d`, `s² ≡ d`, model `p`-integral, `m ≥ 1`, `m·S ∈ E₁(𝔭)`; `p₁ ≠ p₂` and (`p₁ ∤ m₂` or `p₂ ∤ m₁`) |
| T5 | `TorRefuse`, `TorResult` | `base` (ADR 0015's answer), `notElementaryTor c h`, `refused` with four reasons |
| T6 | `rischTor` | `rischHypK` first; then `prodT` on its refusals |
| T7 | `TorResult.Holds` | `notElementaryTor`: no generator and no elementary integral with any constants (ADR 0011's E7); `base`: ADR 0015's meaning |
| — | `Model.toW`, `mkPt`, `toPoint`, `ordAt`, `checkTor_curve` | the bridge to Mathlib's `WeierstrassCurve` and points; the order of `w` at a point through stage 2a's places (helpers used by the statements; `checkTor_curve` is proved) |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| U1 | `model_spec` | for a checked cubic, `Δ ≠ 0`, and `ψ` maps the curve's points to the model's over any char-0 field | S2 |
| U2 | `toPoint_addPt` | `addPt` is Mathlib's addition on the model's points | S2 |
| **U3** | `kernel_no_torsion` | **the kernel lemma**: over `ℚ_p`, a `p`-integral model (`a₁ = a₃ = 0`), a point with `‖x‖ > 1` of finite order prime to `p` does not exist | S1 |
| **U4** | `checkTor_infinite_order` | the checked certificate gives `N·S ≠ O` for all `N ≥ 1` in `E(ℚ(√d))` | S2 |
| **U5** | `trager_step` | in a realization with `σ : ℚ(√d) → C`: an elementary integral (any constants) gives `m ≥ 1`, `w ≠ 0` with `ord(w) = ±m·nᵢ` at `(σαᵢ, ±σβᵢ)` and `0` at every other place of stage 2a's family | S4 |
| **U6** | `abel_jacobi` | (T2) such a `w` gives `m·Σᵢ 2nᵢ·ψ(aᵢ, bᵢ) = O` on the model over `C` | S3 |
| U7 | `rischTor_sound` | every answer holds in every realization over `K`, for every producer | S4 |
| U8 | `rischTor_base` | ADR 0015's non-refused answers are kept | S4 |
| U9 | `rischTor_refused_iff` | the torsion step refuses exactly on no certificate, or a failed check | S4 |
| U10 | `checkTor_consistent` | a checked torsion certificate never coexists with a checked `integralLogK` (nor, through U7, with stage 2a's and ADR 0013's `integral` answers) | S4 |
| U11 | `exists_realization_tor` | realizations exist (ADR 0015's `exists_hypRealizationK`) | S4 |

**Proof sketches** (*our reading*):
- **U3** (S1): the spike's `chord` and `no_torsion`, plus three pieces:
  - the tangent case: the same slope formula with `t₁ = t₂`;
  - the identification of the chord's third point with Mathlib's `−(P₁ + P₂)`: its `slope`,
    `addX` and `addY`, with `a₁ = a₃ = 0`;
  - `t(P) = 0 ⇒ P = O` on `E₁`.

  `ℤ_p` is a Noetherian local domain (`PadicInt`).
- **U4** (S2).
  - **The embedding:** `s² ≡ d` with `p ∤ 2d`, so Hensel gives `√d ∈ ℤ_p` with `√d ≡ s`. That
    gives a field hom `ℚ(√d) → ℚ_p`, and `Point.map` along it is an injective homomorphism.
  - **`E₁` membership:** `inE1` gives `‖x(Rᵢ)‖ > 1` in `ℚ_p`.
  - **The multiples:** U2 gives `Rᵢ = mᵢ·S` in Mathlib's group.
  - **The conclusion:** for a torsion `S` of order `N`, `ord(Rᵢ) = N/gcd(N, mᵢ)`. By U3 applied
    to its prime-to-`p` part, this is `pᵢ^{eᵢ}`, with `eᵢ ≥ 1` since `Rᵢ ≠ O`. Then `pᵢ | N`, so
    `p₁ | m₂·p₂^{e₂}`, so `p₁ | m₂`, and likewise `p₂ | m₁`. The certificate's check excludes
    this.
- **U5** (S4): ADR 0011's H5 proof with the residues kept.
  - **The residue relation:** at every used place `q`, `Σⱼ γⱼ ord_q(uⱼ) = res_q(c_r/y)`, which
    is `±nᵢ·e` at the listed places and `0` elsewhere. The finite non-poles have no pole, and
    the place over `∞` is ramified, as stage 2a's `res_place3` (*for a rational function with
    no pole at `∞`; to check*).
  - **The functional:** take a `ℚ`-linear functional `λ` on `span(e, γⱼ)` with `λ(e) = 1`, and
    a common denominator `m` of the `λ(γⱼ)`.
  - **The function:** `w = ∏ uⱼ^{m·λ(γⱼ)}`.

  The H4 split comes first (`hasElementaryIntegral_odd_iff`), then the Hermite part is
  subtracted.
- **U6** (S3, **T2**): the model's coordinate ring over `C`, `σ`-images of the points, and these
  steps:
  - the orders of `w` at the explicit places are the valuations at the maximal ideals
    `XYIdeal(P)`;
  - so `(w) = ∏ XYIdeal(P)^{ord_P w}` as fractional ideals;
  - so `toClass(Σ ord_P(w)·P) = 0`, which gives `m·Σ 2nᵢ·ψ(Pᵢ) = O`, because
    `XYIdeal(ιP)` is the inverse class (`mk_XYIdeal'_neg_mul`).

  `ψ` is the scaling isomorphism (U1).
- **U7–U11** (S4): as ADR 0015's L7–L11. `notElementaryTor`: U5 ⇒ U6 ⇒ (σ, `Point.map`
  injective) `m·S = O` in `E(ℚ(√d))`, contradicting U4.

## The certificates and their sizes (untrusted; scratch)

**Two primes per problem** (`cert.gp`; on the `L`-model, every degree-1 prime above `p` is
integral with `v(Δ) = 0`, and `m·S ∈ E₁`, by `e1check.gp`):

| problem | curve | `L` | `(p₁, m₁)`, `(p₂, m₂)` | size of `S` | `m₁·S` | `m₂·S` |
|---|---|---|---|---|---|---|
| F | `x³ + 1` | `ℚ(√−26)` | (5, 3), (17, 9) | 4 digits | 31 | 275 |
| G | `1 − x³` | `ℚ(√7)` | (19, 3), (29, 15) | 4 | 31 | 767 |
| H | `x³ − 1` | `ℚ(√−7)` | (11, 6), (23, 12) | 4 | 124 | 491 |
| I | `−x³ − 1` | `ℚ(√26)` | (5, 3), (11, 6) | 4 | 31 | 122 |
| A | `x⁴ + 3x² + 2` | `ℚ(√−35, √−6)` | (11, 3), (29, 2) | 11 | 85 | 37 |
| B | `−x⁴ + x² + 2` | `ℚ(√−35, √−34)` | (29, 7), (71, 2) | 14 | 609 | 52 |
| C | `x⁴ + 3x² + 4` | `ℚ(√−35, √11)` | (79, 4), (151, 19) | 13 | 196 | **4,424** |
| D | `2x⁴ + 2x² + 1` (`2x² + 3`) | `ℚ(√−6, √10)` | (53, 12), (173, 24) | 7 | 841 | 3,369 |
| E | `2x⁴ + 2x² + 1` (`2x² − 3`) | `ℚ(√6, √34)` | (5, 2), (29, 3) | 9 | 31 | 69 |

- **"Digits"** is the largest numerator or denominator among the coordinates of `x`, `y` over
  the field's basis (`sizes.gp`).
- **Milestone 1:** the cubic multiples are checked by `#guard` in Appendix B. The whole test file
  takes 3.4 s.
- **Milestone 2:** the larger quartic multiples (C, D) are measured at S6 (T5). The fallback is
  smaller primes from `cert.gp`'s list, or a third prime.

## Milestone 2: the quartics (what biquadratic support needs)

- **The constant field `L = ℚ(√a, √b)`.**
  - **The representation:** `QuadraticAlgebra (QF a) b 0`, computable, with
    `Fact (¬ IsSquare b)` in `QF a`. Decidable by norms, as `QF.fact_not_isSquare` does for one
    level.
  - **The evaluations:** of `Lvl 0` elements at points of `L` (T1, over `L`).
  - **The degree-1 primes:** `√a ↦ s_a`, `√b ↦ s_b` mod `p`. The `E₁` test is on the four
    coordinates of `1/x` in `{1, √a, √b, √ab}`, and the embedding `L ↪ ℚ_p` comes from two
    Hensel roots.
- **The model over `L`.**
  - **The base point:** `(α, β)` from the divisor's support, so every residue divisor brings its
    own.
  - **The map:** `x = α + U`, `V = y`, then Washington's formulas (*unverified*: checked by
    substitution in Lean). This gives `a₁ = d/q` and `a₃ = 2qb` nonzero.
  - **What follows:** the kernel lemma (U3) must take general `a₁, a₃`. Silverman's IV.1
    equation has all five; the chord lemma's slope identity gains the `a₁zw` and `a₃w²` terms.
- **The divisor's point.**
  - `[P] + [ιP]` is the same class for every `P` (the divisor of `x − c`). So every quartic
    divisor in the corpus is `~ 2[(−α, β)] − 2[(α, β)]`, and `S = 2·ψ(−α, β)` with `ψ(α, β) = O`.
  - The certificate states this reduction. Lean checks it as a divisor identity, using the
    function `x + α` and the `ι`-pairs.
- **Abel–Jacobi through the map:** U6 is applied on the model. The orders transport along the
  birational map, through the places of both curves, which costs the composite of two place
  families.
- **Sizes:** C's `19·S` (4,424 digits) and D's `24·S` (3,369) must be measured as Lean `#guard`s
  before gating (T5).
- **Estimate:** S5 (biquadratic fields, the model and map, general `a₁, a₃` in U3) 1,000–2,500
  lines, 3 days; S6 (the producer and corpus for 43 entries) 500–1,000 lines, 2 days.

## Corpus impact

| milestone | problems | entries | Rubi | answer |
|---|---|---|---|---|
| 1 | F, G, H, I (cubics, `x + 3`) | 8 (Rubi 1.1.3.2 lines 44–47 and 311–314) | special (`EllipticPi`) | `notElementaryTor` |
| 2 | A–E (quartics) | 43 | special | `notElementaryTor` |

- **Every new answer is a presumed → proved entry.**
- **Rule 14 (T3):** a `notElementaryTor` against a Rubi-elementary entry stops the run. The
  9 problems are all Rubi-special.
- **The existing answers are kept:** stage 2a, ADR 0013 and ADR 0015 answer first (U8).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | risk |
|---|---|---|---|---|
| S0 | this draft; checklist; review; sign-off | ~530 (draft and tests) | 2 days | low |
| S1 | U3, the kernel lemma: the spike's `chord` and `no_torsion`, the tangent case, the link to `Affine.Point`'s addition, `t = 0 ⇒ O` | 1,000–2,500 | 3 days | medium |
| S2 | U1, U2, U4: the model, the computable law equals Mathlib's, `ℚ(√d) ↪ ℚ_p` (Hensel), `E₁` transfer, the incompatibility arithmetic | 800–2,000 | 3 days | medium |
| S3 | **U6, Abel–Jacobi** (T2) | 1,500–4,000 | 5 days | **high** |
| S4 | U5, U7–U11; the producer (Python, from the spike; `gp` not trusted) and corpus (8 entries); `Test/TorSignedOff.lean` | 800–2,000 (+ Python 400–800) | 3 days | medium |
| **milestone 1** | | **4,100–10,500** | **caps 16 days** | calendar guess 5–8 days (calibration: ADR 0019, 3,091 lines in a day against 2,200–5,500) |
| S5–S6 | milestone 2 (above) | 1,500–3,500 | 5 days | medium |

**Merges:** S1–S2 at a milestone through `gate_merge.sh`, then S3–S4, then milestone 2.

**Stop triggers:**
- **T0:** no library code before sign-off.
- **T1 (S1):** if linking the `(t, s)` argument to `Affine.Point`'s addition exceeds 1,500 lines
  or 2 days, stop with options:
  1. Mathlib's Jacobian coordinates;
  2. our own group law on `E₁`, proved equal.
- **T2 (S3, Abel–Jacobi; the lead's guard):** if after 2 days there is no proved path to
  "orders of `w` at the explicit places ⇒ `(w) = ∏ XYIdeal(P)^{ord}`", or the route exceeds
  3,000 lines, stop with options:
  1. prove the coordinate ring Dedekind (smooth affine curve) and use Mathlib's factorization;
  2. avoid ideals: explicit line functions `g` with `div(g) = [P] + [Q] − [P ⊕ Q] − [O]` reduce
     `D` to `k[R] − k[O]`, then `h ∈ L(k·O)` with that divisor and a norm argument, through
     Mathlib's `XYIdeal_neg_mul`;
  3. stop at milestone 1's checks with `refused` (no `notElementary`).
- **T3 (rule 14):** stop on any `integral` ↔ `notElementary` difference against Rubi.
- **T4:** no edits to `Risch/Hyp/`, `Risch/HypK/`, `Risch/Const/` or signed-off definitions.
- **T5:** time and peak memory for each test file, against the 6,144 MB cap. Milestone 2's
  multiples are measured before gating.
- **T6:** a false statement means stop and report the counterexample.
- **T7:** a problem that gets no certificate from primes `≤ 10⁴` means stop and report.

## Follow-ups (recorded, not in this ADR)

- **The 41 genus-1 superelliptic special entries** (`y³ = T`, `y⁴ = T`): their torsion
  classification, then this route on their Weierstrass models (lead, 2026-11-11: later).
- **Residue rank `≥ 2`.**
- **Genus `≥ 2`:** Cassels–Flynn, *not read*.
- **Lemma-map rows at S4:**
  - AEC IV.3.2(b) and VII.3.1(a) → `kernel_no_torsion`;
  - AEC III.3.5 → `abel_jacobi`;
  - Trager Ch. 6 §2 → `checkTor_infinite_order`.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `inp` (`P`, `src`, `A`, `B`) | all | problem data (ADR 0011's front end; `A`, `B` checked against `src`) | — |
| `base` (`s`, `t`, `h`) | `checkTorCurve`, `cr` | witness (stage 2a's) | `c_r` |
| `sD`, `tD` | `checkDivisor` | witness (Bézout) | `Dn` (from `c_r`), the identity |
| `d`, places `(α, β, n)`, `e` | `checkDivisor`, `pointS` | witness | roots, `β² = P(α)`, residues, `S` |
| primes `(p, s, m)` | `checkPrime` | witness | `s² ≡ d`, `m·S` (exact), `E₁` membership, incompatibility |
| the model | `model` | — | computed from `P` |

No problem data is supplied, and the meaning (T7) is about `src`.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| no places (a pole unlisted) | rejected | `places := []` |
| two poles, one listed (count) | rejected | `iTwo` (KEEP, M4) |
| `e = 0`; `n` doubled; `e` scaled | rejected | three guards |
| `β = 0`; `β² ≠ P(α)`; `α` not a pole (with a genuine residue identity over `ℚ(√−7)`) | rejected | three guards (one KEEP, M13) |
| `p = 2`, `p = 15` (not prime), `m = 0`, `s² ≢ d`, `p₁ = p₂` | rejected | five guards |
| compatible orders (`p₁` divides `m₂`, `p₂` divides `m₁`, both multiples in `E₁`) | rejected | one guard |
| a wrong `m` at either prime (`m·S ∉ E₁`) | rejected | two KEEP guards (M1) |
| `d` changed | rejected | one guard |
| `deg P = 4` (milestone 2) | rejected | one guard |
| **a torsion divisor** (`2·(2, 3)` on `y² = x³ + 1`, order 3) | the divisor checks; no prime pair certifies; no `m < 13` at `p = 5` passes `checkPrime` | four guards |
| characteristic `p`, zero derivation | not in scope: realizations are ADR 0011's (`CharZero C`, `x′ = 1`) | — |

### 3. Honest-input controls

| exit | honest input that is not rejected |
|---|---|
| `notElementaryTor` (`checkTor`) | the 8 cubic entries (`checkTor iᵢ cᵢ`, 8 guards) |
| `refused … noCertificate` | `runT i0 none` |
| `refused … checkFails` | the 8 honest entries pass (so the exit is reached only by failing checks) |
| `base` | — (`rischHypK` answers first; U8. Tested in S4 with ADR 0015's corpus) |

### 4. No unstated signatures

Every stage has a stated lemma:
- S1: U3;
- S2: U1, U2, U4;
- S3: U6;
- S4: U5, U7–U11.

The producer is untrusted.

### 5. Path coverage

- **The branches of `rischTor`:**
  - `rischHypK`'s non-refused answers go to `base`, stated by U8;
  - its refusals reach `prodT`. With no certificate the answer is `refused`; otherwise
    `checkTor` decides between `notElementaryTor` and `refused`, stated by U7 and U9.
- **The path test:** `runT i0 (some c0)` gives `"notElementaryTor"` on Rubi 1.1.3.2:44,
  `1/((x + 3)√(x³ + 1))`. Every check in `checkTor` runs, and `S` and the multiples are computed.

### 6. Stand-ins

The 8 certificates in Appendix B come from the scratch producer (`~/scratch/adr20/cubic_certs.py`,
untrusted). S4's producer regenerates them, and the guards are re-run.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the computable group law differs from Mathlib's | a wrong `S` or `m·S`; false infinite order | `toPoint_addPt`, `checkTor_infinite_order` |
| a torsion `S` certified (`m·S` accepted in `E₁` wrongly, or compatible orders) | false `notElementaryTor` | `kernel_no_torsion`, `checkTor_infinite_order` |
| `√d ↦ s` not an embedding into `ℚ_p` (`s² ≢ d`, `p` dividing `d`, `p = 2`) | `E₁` membership meaningless | `checkTor_infinite_order` |
| the model not elliptic, or `ψ` not into it | the group argument void | `model_spec` |
| residues mis-assigned (a pole omitted, wrong `n` or `e`, `α` not a pole) | `S` is not the residue divisor's point | `trager_step` |
| the place over `∞` carries a residue | the divisor misses a place | `trager_step` |
| principal divisor, nonzero point (Abel–Jacobi) | the contradiction fails | `abel_jacobi` |
| `S` over `ℚ(√d)` vs over `C` (the embedding `σ`) | infinite order not transferred | `checkTor_infinite_order`, `abel_jacobi` |
| a source with a generator answered | a meaning about the wrong integrand | `rischTor_sound` |
| ADR 0015's answers changed | a regression | `rischTor_base` |
| a refusal hides an answerable input | silent refusals | `rischTor_refused_iff` |
| `notElementaryTor` and an `integral` answer together | inconsistency | `checkTor_consistent` |
| realizations do not exist | vacuous answers | `exists_realization_tor` |

The output of `check_failure_sites.py` is under "Commands run".

### Mutation controls

Each mutant of `Draft.lean` was compiled with Appendix B (`~/scratch/adr20/mutate.py`).
11 of 13 are caught. M8 and M12 are equivalent mutants:
- **M8:** `m = 0` gives `O`, which `inE1` rejects;
- **M12:** `e = 0` cannot satisfy the residue equation for a reduced `c_r` (`G(α) ≠ 0`).

Both checks are kept.

```
M1 inE1 without the residue condition: rc=1, 1 guards fail
M2 no incompatibility: rc=1, 1 guards fail
M3 no residue equation: rc=1, 2 guards fail
M4 no places count: rc=1, 1 guards fail
M5 no s^2 = d: rc=1, 1 guards fail
M6 no p prime: rc=1, 1 guards fail
M7 S with n for 2n: rc=1, 9 guards fail
M8 no m >= 1: rc=0, 0 guards fail        (equivalent)
M9 no deg 3: rc=1, 1 guards fail
M10 no beta^2 = P(alpha): rc=1, 1 guards fail
M11 no p1 != p2: rc=1, 2 guards fail
M12 no e != 0: rc=0, 0 guards fail       (equivalent)
M13 no alpha root of Dn: rc=1, 1 guards fail
```

## Commands run (2026-11-11, draft v1)

- **Compile:** `cat Draft.lean Tests.lean > Compiled.lean; /usr/bin/time -f '%e s %M KB' lake env
  lean Compiled.lean`. No errors, 11 `declaration uses 'sorry'` warnings (U1–U11), 35 guards;
  3.4 s, 3.62 GB.
- **Mutation:** `python3 ~/scratch/adr20/mutate.py`, above.
- **The spike's tools:**
  - `gp -q cert.gp`: the certificates;
  - `gp -q sizes.gp`: the sizes;
  - `gp -q e1check.gp`: integrality, `v(Δ)` and `E₁` membership at the certificate primes;
  - `lake env lean Kernel.lean`: the kernel lemma's core, standard axioms.
- **Silverman's pages:** `pdftotext` of the local PDF, at the pages cited.
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0020-torsion-genus1-reduction.md --section "7. Failure-site table" --draft
  ~/scratch/adr20/Draft.lean`: `failure-site check passed (13 rows)`, exit 0. Negative control
  (`~/scratch/adr20/AdrMut.md`: the Abel–Jacobi row cites `abel_jacobi_bogus`): exit 1.

## Appendix A: the Lean draft (`~/scratch/adr20/Draft.lean`, verbatim)

```lean
import Risch
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# ADR 0020 draft: stage 2b-3, milestone 1 — infinite order on genus-1 cubics over `ℚ(√d)`

Definitions T1–T7 (for sign-off) and statements U1–U11 (for sign-off; proofs `sorry`).

**The class.** `y² = P(x)`, `P ∈ ℚ[x]` squarefree of degree 3 (genus 1). Stage 2a's Hermite step
leaves `B·y − (h·y)′ = c_r/y` with `c_r = G/Dn` having simple finite poles; the residues of
`c_r dx/y` lie in `ℚ(√d)` and span a rank-1 `ℚ`-space, `res = n·e`. The residue divisor is
`D = Σᵢ nᵢ ([(αᵢ, βᵢ)] − [(αᵢ, −βᵢ)])`, and its point on the Weierstrass model
`E : Y² = X³ + c₂X² + c₁c₃X + c₀c₃²` (`ψ(x, y) = (c₃x, c₃y)`) is `S = Σᵢ 2nᵢ·ψ(αᵢ, βᵢ)`.

**`notElementaryTor`** (the new answer) when the certificate shows `S` has infinite order:
- for two primes `pᵢ` split in `ℚ(√d)` (`sᵢ² ≡ d`), the run computes `Rᵢ = mᵢ·S` exactly in
  `ℚ(√d)`, checks `Rᵢ ≠ O` and `Rᵢ ∈ E₁(𝔭ᵢ)` (`1/x(Rᵢ)` reduces to `0` under `√d ↦ sᵢ`);
- the kernel lemma (no prime-to-`p` torsion in `E₁`; AEC IV.3.2(b), VII.3.1(a)) then gives, for a
  torsion `S` of order `N`, `N / gcd(N, mᵢ) = pᵢ^{eᵢ}` with `eᵢ ≥ 1`; `p₁ ∤ m₂` (or `p₂ ∤ m₁`)
  contradicts this. No reduction map of points is used.

**Why that refutes elementarity:** an elementary integral gives (Liouville, Trager's step) `w`
with `div(w) = m·D`, so `m·S = O` (Abel–Jacobi, AEC III.3.5), contradicting infinite order.
-/

universe u

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

/-! ## T1: polynomials of `ℚ(x)` evaluated in `ℚ(√d)`, residues mod `p` -/

/-- The denominator's coefficients of a level-0 element (a reduced fraction). -/
def dcoeff (g : Lvl 0) (i : ℕ) : ℚ := (show Frac ℚ from g).1.den.coeff i

/-- The denominator's degree. -/
def ddeg (g : Lvl 0) : ℕ := (show Frac ℚ from g).1.den.natDegree

/-- **T1.** The numerator of `g`, evaluated at `a ∈ ℚ(√d)`. -/
def evNum {d : ℚ} (g : Lvl 0) (a : QF d) : QF d :=
  ((List.range (pdeg g + 1)).map fun i => (pcoeff g i : QF d) * a ^ i).sum

/-- **T1.** The denominator of `g`, evaluated at `a`. -/
def evDen {d : ℚ} (g : Lvl 0) (a : QF d) : QF d :=
  ((List.range (ddeg g + 1)).map fun i => (dcoeff g i : QF d) * a ^ i).sum

/-- **T1.** The denominator's derivative, evaluated at `a`. -/
def evDen' {d : ℚ} (g : Lvl 0) (a : QF d) : QF d :=
  ((List.range (ddeg g + 1)).map fun i : ℕ => ((((i : ℚ) * dcoeff g i : ℚ)) : QF d) * a ^ (i - 1)).sum

/-- **T1.** A rational number mod `p` (meaningful when `p ∤ den q`). -/
def modP (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * ((q.den : ℕ) : ZMod p)⁻¹

/-- `p ∤ den q`. -/
def pInt (p : ℕ) (q : ℚ) : Bool := q.den % p != 0

/-! ## T2: the Weierstrass model and its computable group law -/

/-- **T2.** The model of `y² = c₃x³ + c₂x² + c₁x + c₀`: `Y² = X³ + a₂X² + a₄X + a₆` with
`a₂ = c₂`, `a₄ = c₁c₃`, `a₆ = c₀c₃²`, through `(X, Y) = (c₃x, c₃y)`. Computed from `P`. -/
structure Model where
  a₂ : ℚ
  a₄ : ℚ
  a₆ : ℚ
  c₃ : ℚ

/-- **T2.** The model of a cubic `P`. -/
def model (P : Lvl 0) : Model :=
  ⟨pcoeff P 2, pcoeff P 1 * pcoeff P 3, pcoeff P 0 * pcoeff P 3 ^ 2, pcoeff P 3⟩

/-- **T2.** Affine points over `ℚ(√d)`, `none` the point at infinity `O`. -/
abbrev Pt (d : ℚ) := Option (QF d × QF d)

/-- **T2.** The chord-and-tangent addition on the model (computable; U2 ties it to Mathlib's). -/
def addPt {d : ℚ} (M : Model) : Pt d → Pt d → Pt d
  | none, q => q
  | p, none => p
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if y₁ + y₂ = 0 then none
      else
        let l := (3 * x₁ ^ 2 + 2 * (M.a₂ : QF d) * x₁ + (M.a₄ : QF d)) / (2 * y₁)
        let x₃ := l ^ 2 - (M.a₂ : QF d) - x₁ - x₂
        some (x₃, -(y₁ + l * (x₃ - x₁)))
    else
      let l := (y₂ - y₁) / (x₂ - x₁)
      let x₃ := l ^ 2 - (M.a₂ : QF d) - x₁ - x₂
      some (x₃, -(y₁ + l * (x₃ - x₁)))

/-- **T2.** `−P`. -/
def negPt {d : ℚ} : Pt d → Pt d
  | none => none
  | some (x, y) => some (x, -y)

/-- **T2.** `k·P` by double-and-add. -/
def nsmulPt {d : ℚ} (M : Model) (P : Pt d) : ℕ → Pt d
  | 0 => none
  | k + 1 =>
    let Q := nsmulPt M (addPt M P P) ((k + 1) / 2)
    if (k + 1) % 2 = 0 then Q else addPt M Q P
  decreasing_by omega

/-- **T2.** `n·P` for `n : ℤ`. -/
def zsmulPt {d : ℚ} (M : Model) (P : Pt d) (n : ℤ) : Pt d :=
  if 0 ≤ n then nsmulPt M P n.toNat else negPt (nsmulPt M P (-n).toNat)

/-! ## T3: the certificate -/

/-- **T3.** One place pair: `(α, β)` with coefficient `n` (and `(α, −β)` with `−n`). -/
structure TorPlace (d : ℚ) where
  α : QF d
  β : QF d
  n : ℤ

/-- **T3.** A prime of the infinite-order certificate: `p`, `s` with `s² ≡ d (mod p)`, and `m`
(the producer's order of the reduced class; only `m·S ∈ E₁` is checked). -/
structure TorPrime where
  p : ℕ
  s : ℕ
  m : ℕ

/-- **T3.** The witness. Witnesses only (rule 9c): the remainder `c_r`, its numerator `G` and
denominator `Dn`, the model, `S` and the multiples are computed by the run. -/
structure TorCert where
  /-- ADR 0011's curve part and Hermite part (`lin` unused). -/
  base : HypCert
  /-- A Bézout pair for `Dn` squarefree: `sD·Dn + tD·Dn′ = 1`. -/
  sD : Lvl 0
  tD : Lvl 0
  d : ℚ
  places : List (TorPlace d)
  /-- The residue unit `e` (rank 1: every residue is `n·e`). -/
  e : QF d
  p₁ : TorPrime
  p₂ : TorPrime

/-! ## T4: the checks -/

/-- The remainder `c_r` (stage 2a's `crOf`, computed). -/
def cr (inp : HypInput) (c : TorCert) : Lvl 0 := crOf inp c.base

/-- `Dn` as a level-0 element (the remainder's monic denominator). -/
def Dn (inp : HypInput) (c : TorCert) : Lvl 0 :=
  ((List.range (ddeg (cr inp c) + 1)).map fun i =>
    (dcoeff (cr inp c) i : Lvl 0) * Lvl.x 0 ^ i).sum

/-- **T4.** The curve: stage 2a's check, and `deg P = 3`. -/
def checkTorCurve (inp : HypInput) (c : TorCert) : Bool :=
  checkCurve inp c.base && decide (pdeg inp.P = 3)

/-- **T4.** The residue divisor: `Dn` squarefree (Bézout), `e ≠ 0`, the `αᵢ` distinct roots of `Dn`
with `#places = deg Dn` (so every pole is listed), `βᵢ² = P(αᵢ)`, `βᵢ ≠ 0`, and the residue at
`(αᵢ, βᵢ)` is `nᵢ·e`: `G(αᵢ) = nᵢ·e·Dn′(αᵢ)·βᵢ`. -/
def checkDivisor (inp : HypInput) (c : TorCert) : Bool :=
  let r := cr inp c
  isPoly c.sD && isPoly c.tD &&
  decide (c.sD * Dn inp c + c.tD * D0 (Dn inp c) = 1) &&
  decide (c.e ≠ 0) &&
  decide (c.places.length = ddeg r) &&
  decide ((c.places.map (·.α)).Nodup) &&
  c.places.all fun pl =>
    decide (evDen r pl.α = 0) && decide (pl.β ≠ 0) &&
    decide (pl.β ^ 2 = evNum inp.P pl.α) &&
    decide (evNum r pl.α = (pl.n : QF c.d) * c.e * evDen' r pl.α * pl.β)

/-- **T4.** The divisor's point `S = Σᵢ 2nᵢ·ψ(αᵢ, βᵢ)` on the model (computed). -/
def pointS (inp : HypInput) (c : TorCert) : Pt c.d :=
  let M := model inp.P
  c.places.foldl (fun acc pl =>
    addPt M acc (zsmulPt M (some ((M.c₃ : QF c.d) * pl.α, (M.c₃ : QF c.d) * pl.β)) (2 * pl.n)))
    none

/-- **T4.** `R ∈ E₁(𝔭)` at `√d ↦ s (mod p)`: `R ≠ O` and `z = 1/x(R) = u + v√d` has `u, v`
`p`-integral with `u + v·s ≡ 0 (mod p)`. -/
def inE1 {d : ℚ} (pr : TorPrime) : Pt d → Bool
  | none => false
  | some (x, _) =>
    let z := x⁻¹
    decide (x ≠ 0) && pInt pr.p z.re && pInt pr.p z.im &&
      decide (modP pr.p z.re + modP pr.p z.im * (pr.s : ZMod pr.p) = 0)

/-- **T4.** A prime of the certificate: `p` an odd prime, `p ∤ d`, `s² ≡ d`, the model
`p`-integral, `m ≥ 1`, and `m·S ∈ E₁(𝔭)` (exact multiple, computed). -/
def checkPrime (inp : HypInput) (c : TorCert) (pr : TorPrime) : Bool :=
  let M := model inp.P
  decide (Nat.Prime pr.p) && decide (pr.p ≠ 2) &&
  pInt pr.p c.d && decide (modP pr.p c.d ≠ 0) &&
  decide ((pr.s : ZMod pr.p) ^ 2 = modP pr.p c.d) &&
  pInt pr.p M.a₂ && pInt pr.p M.a₄ && pInt pr.p M.a₆ &&
  decide (1 ≤ pr.m) &&
  inE1 pr (nsmulPt M (pointS inp c) pr.m)

/-- **T4.** The certificate: curve, source, divisor, two primes, and incompatibility
(`p₁ ≠ p₂`, and `p₁ ∤ m₂` or `p₂ ∤ m₁`). -/
def checkTor (inp : HypInput) (c : TorCert) : Bool :=
  checkTorCurve inp c && checkSrcH inp && checkDivisor inp c &&
  checkPrime inp c c.p₁ && checkPrime inp c c.p₂ &&
  decide (c.p₁.p ≠ c.p₂.p) && (decide (¬ c.p₁.p ∣ c.p₂.m) || decide (¬ c.p₂.p ∣ c.p₁.m))

/-! ## T5–T6: the answer and the run -/

/-- **T5.** Why the torsion check refused (it claims nothing). -/
inductive TorRefuse where
  | noCertificate
  | checkFails
  deriving DecidableEq, Repr

/-- **T5.** The answer: ADR 0015's answer when it gives one; else `notElementaryTor` from a
checked certificate; else a refusal. -/
inductive TorResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : HypKResult K inp)
  | notElementaryTor (c : TorCert) (h : checkTor inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse) (whyK : HypKRefuse) (whyT : TorRefuse)

/-- **T6.** The run: ADR 0015's `rischHypK` first (unchanged), then the torsion certificate on
its refusals. -/
def rischTor {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (inp : HypInput) : TorResult K inp :=
  match rischHypK prodA prodL prodK inp with
  | .refused why whyLog whyK =>
    match prodT inp with
    | none => .refused why whyLog whyK .noCertificate
    | some c =>
      if h : checkTor inp c = true then .notElementaryTor c h
      else .refused why whyLog whyK .checkFails
  | r => .base r

/-! ## T7: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **T7.** What an answer means: ADR 0015's for its answers; for `notElementaryTor`, the source
names no generator and has no elementary integral, with any constants (ADR 0011's E7 meaning of
`notElementary`). Refusals claim nothing. -/
def TorResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : TorResult K inp → Prop
  | .base r => r.Holds R
  | .notElementaryTor .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## Mathlib's side: the model as a `WeierstrassCurve`, points over a field -/

/-- The model as Mathlib's Weierstrass curve over `ℚ`. -/
def Model.toW (M : Model) : WeierstrassCurve ℚ := ⟨0, M.a₂, 0, M.a₄, M.a₆⟩

/-- A point of `W` over a field `F` from coordinates (`0` if they are not on the curve). -/
noncomputable def mkPt {F : Type*} [Field F] (W : WeierstrassCurve F) (x y : F) :
    W.toAffine.Point := by
  classical
  exact if h : W.toAffine.Nonsingular x y then .some x y h else 0

/-- A computable point as Mathlib's affine point over `QF d` (`O`, or `some` when it lies on
the curve; `0` otherwise). -/
noncomputable def toPoint {d : ℚ} [Fact (¬ IsSquare d)] (M : Model) : Pt d → (M.toW.baseChange (QF d)).toAffine.Point
  | none => 0
  | some (x, y) => mkPt (M.toW.baseChange (QF d)) x y

/-- The curve part of a checked torsion certificate (a helper for the statements; proved). -/
theorem checkTor_curve {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    checkCurve inp c.base = true := by
  simp only [checkTor, checkTorCurve, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1

/-! ## Statements for sign-off (U1–U11; `sorry` in the draft) -/

section Statements

open Classical

/-- **U1 (the model).** For a checked curve of degree 3, the model is an elliptic curve (`Δ ≠ 0`),
and `ψ(x, y) = (c₃x, c₃y)` maps the curve's points over any field of characteristic 0 to the
model's. -/
theorem model_spec {inp : HypInput} {c : TorCert} (h : checkTorCurve inp c = true)
    (F : Type*) [Field F] [CharZero F] :
    (model inp.P).toW.Δ ≠ 0 ∧
    ∀ x y : F, y ^ 2 = Polynomial.eval₂ (algebraMap ℚ F) x ((numQ inp.P)) →
      ((model inp.P).toW.baseChange F).toAffine.Equation
        ((model inp.P).c₃ * x) ((model inp.P).c₃ * y) := by
  sorry

/-- **U2 (the computable law).** On points of the model, `addPt` is Mathlib's addition. -/
theorem toPoint_addPt {d : ℚ} [Fact (¬ IsSquare d)] (M : Model) (hΔ : M.toW.Δ ≠ 0)
    {P Q : Pt d} (hP : ∀ x y, P = some (x, y) →
      (M.toW.baseChange (QF d)).toAffine.Nonsingular x y)
    (hQ : ∀ x y, Q = some (x, y) → (M.toW.baseChange (QF d)).toAffine.Nonsingular x y) :
    toPoint M (addPt M P Q) = toPoint M P + toPoint M Q := by
  sorry

/-- **U3 (the kernel lemma; AEC IV.3.2(b), VII.3.1(a)).** Over `ℚ_p`, for a model with
`p`-integral coefficients: a point of `E₁` (`‖x‖ > 1`) of finite order prime to `p` is `O`. -/
theorem kernel_no_torsion {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])
    (hW : W.a₁ = 0 ∧ W.a₃ = 0 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1)
    {x y : ℚ_[p]} (h : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖)
    {n : ℕ} (hn : ¬ p ∣ n) (htor : n • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0) : False := by
  sorry

/-- **U4 (infinite order from the certificate).** If the certificate's primes check, the
divisor's point `S` has infinite order in the model's group over `ℚ(√d)`. -/
theorem checkTor_infinite_order {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    [Fact (¬ IsSquare c.d)] (N : ℕ) (hN : 1 ≤ N) :
    N • toPoint (model inp.P) (pointS inp c) ≠ 0 := by
  sorry

/-- The order of `w` at the point `(a, b)` of the curve (`P(a) ≠ 0`), through stage 2a's place
over `x = a` whose `y` has constant term `b`, or its sign change. -/
noncomputable def ordAt {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) (a b : C) (w : L) : ℤ := by
  classical
  exact if h : (Pk (C := C) inp).eval a ≠ 0 then
    if PowerSeries.constantCoeff (sqrtPS _ (by
        rw [ofPS_coe_constantCoeff, Polynomial.taylor_coeff_zero]; exact h)) = b then
      ((place1 hc a h).phi hc R w).order
    else (((place1 hc a h).neg).phi hc R w).order
  else 0

/-- **U5 (Trager's step with nonzero residues).** On a checked certificate, in a realization over
`C` with `σ : ℚ(√d) → C`: if the source has an elementary integral (any constants), there are
`m ≥ 1` and `w ≠ 0` with `ord(w) = m·nᵢ` at `(σαᵢ, σβᵢ)`, `−m·nᵢ` at `(σαᵢ, −σβᵢ)`, and `0` at
every other place of stage 2a's family. -/
theorem trager_step {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (R : HypRealization inp C L) (σ : QF c.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (m : ℕ) (w : L), 1 ≤ m ∧ w ≠ 0 ∧
      (∀ pl ∈ c.places,
        ordAt (checkTor_curve h)
          R (σ pl.α) (σ pl.β) w = m * pl.n ∧
        ordAt (checkTor_curve h)
          R (σ pl.α) (-σ pl.β) w = -(m * pl.n)) ∧
      (∀ q : Place inp C, IsUsed (checkTor_curve h) q →
        (∀ pl ∈ c.places, q.s ≠ algebraMap C (LaurentSeries C) (σ pl.α) + T) →
        (q.phi (checkTor_curve h) R w).order = 0) := by
  sorry

/-- **U6 (Abel–Jacobi, one direction; AEC III.3.5; guarded by T2).** In a realization over `C`:
if `w ≠ 0` has order `m·nᵢ` at `(aᵢ, bᵢ)`, `−m·nᵢ` at `(aᵢ, −bᵢ)` and `0` at every other place,
then `m·Σᵢ 2nᵢ·ψ(aᵢ, bᵢ) = O` on the model over `C`. -/
theorem abel_jacobi {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (h3 : pdeg inp.P = 3) (R : HypRealization inp C L)
    (pts : List (C × C × ℤ))
    (hpts : ∀ q ∈ pts, q.2.1 ^ 2 = Polynomial.eval q.1 (Pk (C := C) inp) ∧ q.2.1 ≠ 0)
    {m : ℕ} {w : L} (hw : w ≠ 0)
    (hord : ∀ q ∈ pts, ordAt hc R q.1 q.2.1 w = m * q.2.2 ∧ ordAt hc R q.1 (-q.2.1) w = -(m * q.2.2))
    (hrest : ∀ q : Place inp C, IsUsed hc q →
      (∀ r ∈ pts, q.s ≠ algebraMap C (LaurentSeries C) r.1 + T) → (q.phi hc R w).order = 0) :
    m • (pts.map fun q => (2 * q.2.2) • mkPt ((model inp.P).toW.baseChange C)
        ((model inp.P).c₃ * q.1) ((model inp.P).c₃ * q.2.1)).sum = 0 := by
  sorry

/-- **U7 (soundness).** Every answer holds in every realization over `K`, for every producer. -/
theorem rischTor_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischTor prodA prodL prodK prodT inp).Holds R := by
  sorry

/-- **U8 (the base answers are kept).** -/
theorem rischTor_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (inp : HypInput) {r : HypKResult K inp} (hr : rischHypK prodA prodL prodK inp = r)
    (hnr : ∀ a b c, r ≠ .refused a b c) :
    rischTor prodA prodL prodK prodT inp = .base r := by
  sorry

/-- **U9 (refusals).** The torsion step refuses exactly when there is no certificate, or its
check fails. -/
theorem rischTor_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (inp : HypInput) {a b c} (hr :
      rischHypK prodA prodL prodK inp = .refused a b c) :
    (rischTor prodA prodL prodK prodT inp = .refused a b c .noCertificate ↔ prodT inp = none) ∧
    (∀ t, prodT inp = some t →
      (rischTor prodA prodL prodK prodT inp = .refused a b c .checkFails ↔
        checkTor inp t = false)) := by
  sorry

/-- **U10 (consistency).** A checked torsion certificate never coexists with a checked `integral`
answer of stage 2a, ADR 0013 or ADR 0015 (`K = ℚ(√d')`), in a realization (ADR 0015's
`exists_hypRealizationK`). -/
theorem checkTor_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorCert}
    (h : checkTor inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  sorry

/-- **U11 (non-vacuity).** Realizations over `K` exist for a checked curve: ADR 0015's
`exists_hypRealizationK`, reused. (Stated here for the path test.) -/
theorem exists_realization_tor [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorCert}
    (h : checkTor inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  sorry

end Statements

end Risch.Tor
```

## Appendix B: the tests (`~/scratch/adr20/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0020 draft tests (Appendix B): compiled appended to `Draft.lean`

The 8 cubic entries' certificates (the producer's, untrusted; Lean decides), the run, forgeries
(rule 9b), degenerate witnesses (checklist item 2), and the torsion control. -/

namespace Risch.Tor.Tests

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor

local notation "X" => Lvl.x 0

/-- The input with the stored integrand computed by `toH` (an honest front end). -/
def inp (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

-- 1/((x + 3)*sqrt(x**3 + 1))  (y² = x**3 + 1, Q(√-26))
def c0 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/26⟩, ⟨5, 2, 3⟩, ⟨17, 5, 9⟩⟩
def i0 : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i0 c0
-- 1/(sqrt(1 - x**3)*(x + 3))  (y² = 1 - x**3, Q(√28))
def c1 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, 28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 1/28⟩, ⟨19, 3, 3⟩, ⟨29, 12, 15⟩⟩
def i1 : HypInput := inp (1 - X ^ 3) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i1 c1
-- 1/((x + 3)*sqrt(x**3 - 1))  (y² = x**3 - 1, Q(√-28))
def c2 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, -28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/28⟩, ⟨11, 4, 6⟩, ⟨23, 8, 12⟩⟩
def i2 : HypInput := inp (X ^ 3 - 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i2 c2
-- 1/((x + 3)*sqrt(-x**3 - 1))  (y² = -x**3 - 1, Q(√26))
def c3 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, 26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 1/26⟩, ⟨5, 1, 3⟩, ⟨11, 2, 6⟩⟩
def i3 : HypInput := inp (-X ^ 3 - 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i3 c3
-- x/((x + 3)*sqrt(x**3 + 1))  (y² = x**3 + 1, Q(√-26))
def c4 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 3/26⟩, ⟨5, 2, 3⟩, ⟨17, 5, 9⟩⟩
def i4 : HypInput := inp (X ^ 3 + 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i4 c4
-- x/(sqrt(1 - x**3)*(x + 3))  (y² = 1 - x**3, Q(√28))
def c5 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, 28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -3/28⟩, ⟨19, 3, 3⟩, ⟨29, 12, 15⟩⟩
def i5 : HypInput := inp (1 - X ^ 3) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i5 c5
-- x/((x + 3)*sqrt(x**3 - 1))  (y² = x**3 - 1, Q(√-28))
def c6 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, -28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 3/28⟩, ⟨11, 4, 6⟩, ⟨23, 8, 12⟩⟩
def i6 : HypInput := inp (X ^ 3 - 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i6 c6
-- x/((x + 3)*sqrt(-x**3 - 1))  (y² = -x**3 - 1, Q(√26))
def c7 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, 26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -3/26⟩, ⟨5, 1, 3⟩, ⟨11, 2, 6⟩⟩
def i7 : HypInput := inp (-X ^ 3 - 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i7 c7

/-! ## The run: `rischTor` with no stage-2a, log or `K` certificate reaches `notElementaryTor` -/

def kindT {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    TorResult K i → String
  | .base _ => "base"
  | .notElementaryTor .. => "notElementaryTor"
  | .refused _ _ _ w => s!"refused {repr w}"

instance : Fact (¬ IsSquare (-26 : ℚ)) := QF.fact_not_isSquare (by decide)

def runT (i : HypInput) (c : Option TorCert) : String :=
  kindT (rischTor (K := QF (-26)) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => c) i)

#guard runT i0 (some c0) == "notElementaryTor"
#guard runT i0 none == "refused Risch.Tor.TorRefuse.noCertificate"

/-! ## Forgeries and degenerate witnesses (each must fail) -/

-- the residue unit scaled (the residue equation fails)
#guard !checkTor i0 { c0 with e := ⟨0, -1/13⟩ }
-- `e = 0`
#guard !checkTor i0 { c0 with e := 0 }
-- the coefficient doubled (`n = 2`: the residue equation fails)
#guard !checkTor i0 { c0 with places := [⟨⟨-3, 0⟩, ⟨0, 1⟩, 2⟩] }
-- no places (the pole at `x = −3` unlisted)
#guard !checkTor i0 { c0 with places := [] }
-- `β = 0` (not a place of the curve's `y ≠ 0` part)
#guard !checkTor i0 { c0 with places := [⟨⟨-3, 0⟩, 0, 1⟩] }
-- `β` not a square root of `P(α)` (`β = 2√d`)
#guard !checkTor i0 { c0 with places := [⟨⟨-3, 0⟩, ⟨0, 2⟩, 1⟩], e := ⟨0, -1/52⟩ }
-- `α` not a pole (`α = −2`)
#guard !checkTor i0 { c0 with places := [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩] }
-- a prime whose `m` is not the reduced order (`m·S ∉ E₁`)
#guard !checkTor i0 { c0 with p₁ := ⟨5, 2, 2⟩ }
-- `s` not a square root of `d` mod `p`
#guard !checkTor i0 { c0 with p₁ := ⟨5, 1, 3⟩ }
-- `p = 2`, `p` not prime, `m = 0`
#guard !checkTor i0 { c0 with p₁ := ⟨2, 0, 3⟩ }
#guard !checkTor i0 { c0 with p₁ := ⟨15, 2, 3⟩ }
#guard !checkTor i0 { c0 with p₁ := ⟨5, 2, 0⟩ }
-- the same prime twice
#guard !checkTor i0 { c0 with p₂ := c0.p₁ }
-- compatible orders: `p₁ | m₂` and `p₂ | m₁` (both multiples in `E₁`, no contradiction)
-- (built from the second prime at a multiple: m = 5·9 at 17, 17·3 at 5)
#guard !checkTor i0 { c0 with p₁ := ⟨5, 2, 3 * 17⟩, p₂ := ⟨17, 5, 9 * 5⟩ }
-- `d` wrong (the field changes: `β² ≠ P(α)`)
#guard !checkTor i0 { c0 with d := -27, places := [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], e := ⟨0, -1/27⟩ }
-- `Dn`'s Bézout pair wrong
#guard !checkTor i0 { c0 with tD := 2 }
-- the curve: degree 4 is refused (milestone 2)
#guard !checkTor (inp (X ^ 4 + 1) (.inv (.mul (.add .x (.rat 3)) .y))) c0

/-! ## KEEP forgeries for mutants M1, M4, M13 (see the ADR's mutation table) -/

-- M1: a wrong `m` whose multiple has `1/x` `p`-integral but not `0` mod `𝔭` (not in `E₁`)
#guard (List.range 9).all fun m => m % 3 == 0 || !checkPrime i0 c0 ⟨5, 2, m⟩
#guard (List.range 9).all fun m => m % 9 == 0 || !checkPrime i0 c0 ⟨17, 5, m⟩
-- M4: two poles (`x = −3`, `x = 2`), only one listed: the count check rejects
def iTwo : HypInput := inp (X ^ 3 + 1)
  (.inv (.mul (.mul (.add .x (.rat 3)) (.add .x (.rat (-2)))) .y))
-- (`Dn = x² + x − 6`: Bézout `sD = −4/25`, `tD = (2x + 1)/25`; the residue at `(−3, √−26)` is
-- `√−26/130`; the place over `x = 2` (`β = 3`, residue `1/15`) is omitted)
#guard !checkDivisor iTwo { c0 with sD := -4/25, tD := (2 * X + 1) / 25, e := ⟨0, 1/130⟩ }
-- M13: `α = −2` is not a pole, but `β² = P(−2) = −7` and `G(α) = n·e·Dn′(α)·β` hold over `ℚ(√−7)`
#guard !checkDivisor i0 ⟨c0.base, 0, 1, -7, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/7⟩, c0.p₁, c0.p₂⟩

/-! ## The torsion control: `Q = (2, 3)` on `y² = x³ + 1` (order 6; `2Q` has order 3) -/

-- `1/((x − 2)·y)`: residue `±1/3` at `(2, ±3)`; `e = 1/3`, `n = 1`; any `d` (here −26: `β = 3`)
def ct (p₁ p₂ : TorPrime) : TorCert :=
  ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨2, 0⟩, ⟨3, 0⟩, 1⟩], ⟨1/3, 0⟩, p₁, p₂⟩
def it : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat (-2))) .y))
-- the divisor checks (honest), but no pair of primes certifies: `3·S = O` is not in `E₁`, and
-- `m·S` for `3 ∤ m` reduces to a point of order 3, not to `O`
#guard checkDivisor it (ct ⟨5, 2, 3⟩ ⟨7, 3, 3⟩)
#guard !checkTor it (ct ⟨5, 2, 3⟩ ⟨7, 3, 3⟩)
#guard !checkTor it (ct ⟨5, 2, 1⟩ ⟨7, 3, 2⟩)
#guard (List.range 13).all fun m => !checkPrime it (ct ⟨5, 2, m⟩ ⟨7, 3, 1⟩) ⟨5, 2, m⟩

end Risch.Tor.Tests
```
