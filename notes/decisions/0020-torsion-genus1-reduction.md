# ADR 0020: stage 2b-3, infinite order on genus 1 by reduction (`notElementaryTor`)

**Status:** **signed off as draft v2** (lead, 2026-11-11); **U6 amended during the build**
(`hnd`, signed off by the lead on 2026-11-11; see "Amendment during the build" below).
**Milestone 1 built** on `tor-m1`: U1–U11 proved (see "Build record: milestone 1").
- **The re-review** (`notes/reviews/2026-11-11-adr20v2.md`) found it ready once two KEEP guards
  were added and the mutation harness was corrected.
- **Its fixes are tests and wording only;** no definition or statement changed since draft v2
  (`d323728`).
- **Draft v2 itself** changed definitions and statements; see "Review and draft v2" below.
- **Draft v1:** `fd21e46`, reviewed in `notes/reviews/2026-11-11-adr20.md`. The review found one
  high finding: T6 fired, because U7 was false as stated (H-1).
- **Branch:** `adr20-torsion`.
- **Lean draft:** Appendix A (`~/scratch/adr20/Draft.lean`, verbatim; it compiles, and its
  statements are `sorry`).
- **Tests:** Appendix B (49 guards, both reviews' KEEP guards included, all passing).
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
3. **Infinite order, from the certificate:** `d` a non-square, and **one odd prime** `p` split in
   `ℚ(√d)` (`s² ≡ d`).
   - The run computes `R = m·S` exactly and checks `R ≠ O` and `R ∈ E₁(𝔭)`.
   - `R ∈ E₁(𝔭)` is checked as: `1/x(R)` is `p`-integral and `≡ 0` under `√d ↦ s`.
   - **The kernel lemma, in its torsion-free form:** `E₁(ℚ_p)` has no torsion for `p` odd. By
     AEC VII.3.4, a torsion point has `x ∈ ℤ_p` (`r = 0` over `ℚ_p`, `p ≥ 3`). So `R`, and hence
     `S`, has infinite order.
   - **No reduction map of points is used.**
   - Draft v1's second prime and incompatibility check are dropped (review M-1, option (b)).
4. **Why that refutes elementarity:**
   - an elementary integral gives `w` with `div(w) = m·D` (Liouville; Trager's step with
     nonzero residues);
   - `div(w) = m·D` gives `m·S = O` (Abel–Jacobi, AEC III.3.5);
   - `m·S = O` contradicts infinite order.

**What the spike and this draft established (untrusted unless marked):**
- **The 51 entries are 9 distinct problems** (4 cubic, 5 quartic). All 9 get certificates with
  primes `≤ 173`. Each prime of the spike's two-prime certificates certifies on its own (review,
  item 6).
- **On the `L`-models used for `S`**, at every degree-1 prime above every certificate prime:
  - the model is integral;
  - its discriminant is a unit;
  - `m·S ∈ E₁`.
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
| Silverman AEC, **VII.3.4** pp.193–194 (draft v2) | for an equation with all `aᵢ ∈ R` (it **need not be minimal**), `char K = 0`, `p = char k > 0`, and `P` of exact order `m ≥ 2`: (a) if `m` is not a power of `p`, then `x(P), y(P) ∈ R`; (b) if `m = pⁿ`, then `π^{2r}x(P), π^{3r}y(P) ∈ R` with `r = ⌊v(p)/(pⁿ − pⁿ⁻¹)⌋`. Over `ℚ_p` (`v(p) = 1`), `r = 0` for `p ≥ 3` (Application 3.5: `r = 0` unless `p = 2`, `n = 1`) | text layer of the local PDF (PDF pp.214–215) |
| Trager 1984, Ch. 6 §2 pp.66–67 | two reductions of different characteristic give the order; mismatching orders prove infinite order (the background; draft v2 needs one prime) | as read for the 2b scoping note (page images) |
| Washington, *Elliptic Curves*, Thm 2.17 (the quartic with a rational point → Weierstrass) | milestone 2's model | **unverified (from memory)**: the spike checked every mapped point with `ellisoncurve`, and Lean will check the map by substitution |

**Our elementary route to U3** (VII.3.4 over `ℚ_p`, `p` odd) uses no formal group (*our
reading*):
- **the setting:** `E₁` over `ℤ_p`, in coordinates `t = −x/y`, `s = −1/y` (Silverman's `z`, `w`);
- **the chord:** the third point of a chord through two points of `E_r` stays in `E_r`, and
  `t₁ + t₂ + t₃ ∈ M^{3r}` once `a₂ ≠ 0` is allowed. The spike's `M^{5r}` holds for `a₂ = 0`
  (review N-1);
- **closure:** so `E₁ ∪ {O}` is a subgroup (review M-1);
- **no prime-to-`p` torsion:** IV.3.2(b)'s second proof then goes through, with `t` in place of
  the formal-group isomorphism IV.3.2(a);
- **no `p`-torsion:** for `p` odd, `t(p·Q) ≡ p·t(Q) (mod M^{3r})` and `v(p·t(Q)) = r + 1 < 3r`, so
  `p·Q ≠ O` (the review's few-dozen-line step).

It works with an integral (not minimal) equation, through `ℚ(√d) ↪ ℚ_p` at a split odd prime, as
VII.3.4 states.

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

1. **The exact-multiples certificate, at one odd prime** (lead, 2026-11-11; v2 per review M-1,
   option (b)).
   - The run computes `m·S` in `ℚ(√d)`, and checks only `m·S ∈ E₁(𝔭)` and `m·S ≠ O`.
   - `m` is a witness, so no reduced order is trusted.
   - This avoids the reduction homomorphism (AEC VII.2.1) and its case analysis.
   - `d` is checked to be a non-square, so `QF d` is a field (review H-1).
2. **The entry point `rischTor`.** It runs `rischHypK` (ADR 0015) first, keeps every answer, and
   tries the torsion certificate on its refusals. The new code goes in `Risch/Tor/`, with no
   edits to `Risch/Hyp/` or `Risch/HypK/`.
3. **Rank 1.** All residues are `nᵢ·e`, one `e ∈ ℚ(√d)`. Rank `≥ 2` is refused (there is no
   certificate kind for it).
4. **The point is computed, not supplied** (rule 9c). The divisor's places and `nᵢ`, `e` are
   witnesses, checked against `c_r`. The model, `S` and the multiples are computed by the run.
5. **Abel–Jacobi by two co-primary routes**, guarded by T2 (review L-3).
   - **(A) Mathlib's `toClass`.**
     - The fractional ideal of `w` is `∏ XYIdeal(P)^{ord_P w}`.
     - So `toClass(Σ n_P P)` is the class of a principal ideal, and `toClass_injective` concludes.
     - **Dedekind comes from integral closure:** for `h = a + bY` integral over `C[X]`, the trace
       `2a` and the norm `a² − b²P` lie in `C[X]`. So `4b²P ∈ C[X]`, and `b ∈ C[X]` because `P`
       is squarefree. Then Mathlib's `IsIntegralClosure.isDedekindDomain` applies, as in
       `NumberTheory/FunctionField.lean`.
     - **The risk** is the link from orders to valuations.
   - **(B) Line functions** (four kinds of step; the re-review's L-1 named the last two):
     - **chord or tangent:** `(y − λx − ν)/(x − x₃)`, with divisor
       `[P₁] + [P₂] − [P₁ ⊕ P₂] − [O]`, for each `addPt` step that returns a point;
     - **vertical:** `x − x₁`, with divisor `[P₁] + [−P₁] − 2[O]`, for each `addPt` step that
       returns `O` (`P₂ = −P₁`, the `none` branch);
     - **the `[ιPᵢ]` step:** `x − αᵢ`, the same divisor, which turns `D`'s `−nᵢ[ιPᵢ]` into
       `nᵢ[Pᵢ] − 2nᵢ[O]`, so that `S = Σ 2nᵢ·ψ(Pᵢ)` matches `D`;
     - **The count:** together these reduce `m·D` to `[m·S] − [O]`. For milestone 1's 8 entries,
       each has one place, so one `[ιPᵢ]` step and one tangent step make `S = 2ψ(P)`. Double-and-add
       for `m ≤ 6` then takes at most 3 more chord, tangent or vertical steps.
     - Then use `L(O) = C`: an `h = a(x) + b(x)·y` with no finite poles has `a`, `b` polynomials
       (stage 2a's places, as in `const_of_places`), and `ord_∞ h ∈ {0} ∪ (−∞, −2]`.
     - It needs neither Dedekind domains nor valuations.

   T2's options are under the stop triggers.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| T1 | `evNum`, `evDen`, `evDen'`, `modP`, `pInt`, `dcoeff`, `ddeg` | a level-0 element's numerator, denominator and denominator′ evaluated in `ℚ(√d)`; a rational mod `p` |
| T2 | `Model`, `model`, `Pt`, `addPt`, `negPt`, `nsmulPt`, `zsmulPt` | the model `Y² = X³ + c₂X² + c₁c₃X + c₀c₃²` of `P = c₃x³ + c₂x² + c₁x + c₀` (computed); computable chord-and-tangent addition over `ℚ(√d)`; `k·P` by double-and-add |
| T3 | `TorPlace`, `TorPrime`, `TorCert` | witnesses only: stage 2a's curve and Hermite parts; a Bézout pair for `Dn`; `d`; places `(α, β, n)`; `e`; **one prime** `(p, s, m)` (v2) |
| T4 | `cr`, `Dn`, `checkTorCurve`, `checkDivisor`, `pointS`, `inE1`, `checkPrime`, `checkTor` | `deg P = 3`; `Dn` squarefree, the `α`s its distinct roots, all listed; `β² = P(α)`, `β ≠ 0`; residues `G(α) = n·e·Dn′(α)·β`; `S` computed; **`d` a non-square** (v2, H-1); the prime: `p` odd prime, `p ∤ d`, `s² ≡ d`, model `p`-integral, `m ≥ 1`, `m·S ∈ E₁(𝔭)` (`≠ O`) |
| T5 | `TorRefuse`, `TorResult` | `base` (ADR 0015's answer), `notElementaryTor c h`, `refused` with four reasons |
| T6 | `rischTor` | `rischHypK` first; then `prodT` on its refusals |
| T7 | `TorResult.Holds` | `notElementaryTor`: no generator and no elementary integral with any constants (ADR 0011's E7); `base`: ADR 0015's meaning |
| — | `Model.toW`, `mkPt`, `toPoint`, `ordAt`, `checkTor_curve`, `checkTor_fact` | the bridge to Mathlib's `WeierstrassCurve` and points; the order of `w` at a point through stage 2a's places (helpers used by the statements; `checkTor_curve` and `checkTor_fact` (`QF d` a field, from the check; v2) are proved) |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| U1 | `model_spec` | for a checked cubic, `Δ ≠ 0`, and `ψ` maps the curve's points to the model's over any char-0 field | S2 |
| U2 | `toPoint_addPt` | `addPt` is Mathlib's addition on the model's points | S2 |
| **U3** | `kernel_torsion_free` | **(v2) `E₁(ℚ_p)` is torsion-free for `p` odd**: over `ℚ_p`, a `p`-integral model (`a₁ = a₃ = 0`, not necessarily minimal), a point with `‖x‖ > 1` has no finite order `n ≥ 1` (AEC VII.3.4) | S1 |
| **U4** | `checkTor_infinite_order` | (v2) the checked certificate gives `N·S ≠ O` for all `N ≥ 1` in `E(ℚ(√d))`, with `QF d`'s field structure from the check (`checkTor_fact`) | S2 |
| **U5** | `trager_step` | in a realization with `σ : ℚ(√d) → C`: an elementary integral (any constants) gives `m ≥ 1`, `w ≠ 0` with `ord(w) = ±m·nᵢ` at `(σαᵢ, ±σβᵢ)` and `0` at every other place of stage 2a's family | S4 |
| **U6** | `abel_jacobi` | (T2; amended: distinct `aᵢ`) such a `w` gives `m·Σᵢ 2nᵢ·ψ(aᵢ, bᵢ) = O` on the model over `C` | S3 |
| U7 | `rischTor_sound` | every answer holds in every realization over `K`, for every producer | S4 |
| U8 | `rischTor_base` | ADR 0015's non-refused answers are kept | S4 |
| U9 | `rischTor_refused_iff` | the torsion step refuses exactly on no certificate, or a failed check | S4 |
| U10 | `checkTor_consistent` | a checked torsion certificate never coexists with a checked `integralLogK` (nor, through U7, with stage 2a's and ADR 0013's `integral` answers) | S4 |
| U11 | `exists_realization_tor` | realizations exist (ADR 0015's `exists_hypRealizationK`) | S4 |

**Proof sketches** (*our reading*):
- **U3** (S1): the spike's `chord` (redone with the `a₂t²s` term: `M^{3r}`) and `no_torsion`,
  plus four pieces:
  - the tangent case: the same slope formula with `t₁ = t₂`;
  - the identification of the chord's third point with Mathlib's `−(P₁ + P₂)`: its `slope`,
    `addX` and `addY`, with `a₁ = a₃ = 0`;
  - `t(P) = 0 ⇒ P = O` on `E₁`, so `E₁ ∪ {O}` is a subgroup (review M-1);
  - no `p`-torsion for `p` odd: `t(p·Q) ≡ p·t(Q) (mod M^{3r})` with `v(p·t(Q)) = r + 1 < 3r` for
    `r ≥ 1`.

  `ℤ_p` is a Noetherian local domain (`PadicInt`). The source is AEC VII.3.4, whose proof goes
  through IV.3.2(b) and IV.6.1.
- **U4** (S2).
  - **The embedding:** `s² ≡ d` with `p ∤ 2d`, so Hensel gives `√d ∈ ℤ_p` with `√d ≡ s`. That
    gives a field hom `ℚ(√d) → ℚ_p`, and `Point.map` along it is an injective homomorphism.
  - **`QF d` is a field:** `checkTor_fact` derives `Fact (¬ IsSquare d)` from the check
    (review H-1).
  - **`E₁` membership:** `inE1` gives `‖x(R)‖ > 1` in `ℚ_p`.
  - **The multiple:** U2 gives `R = m·S` in Mathlib's group, and `R ≠ O`.
  - **The conclusion:** if `N·S = O` with `N ≥ 1`, then `N·R = O`, and `R`'s image in `E(ℚ_p)`
    is a torsion point of `E₁`, which U3 excludes.
- **U5** (S4): ADR 0011's H5 proof with the residues kept.
  - **The residue relation:** at every used place `q`, `Σⱼ γⱼ ord_q(uⱼ) = res_q(c_r/y)`, which
    is `±nᵢ·e` at the listed places and `0` elsewhere.
  - **Where the residues vanish:**
    - at `∞`: stage 2a's `res_place3` (`Risch/Hyp/Explicit.lean`) proves it for **any** level-0
      `cp`, poles at `∞` included, because `c dx/y` is anti-invariant under `ι` and `∞` is
      fixed (review L-2);
    - at the ramified finite places: `res_place2`;
    - at `place1` where `c_r` has no pole: residue 0, which needs `res_place1`'s argument
      without its `isPoly` hypothesis;
    - at the simple poles: the residue `G(α)/(Dn′(α)·β)`.

    These last two are what U5 needs beyond ADR 0011's H5, and S4 covers them.
  - **`σ(e) ≠ 0`** because `QF d` is a field (`checkTor_fact`; review H-1).
  - **The functional:** take a `ℚ`-linear functional `λ` on `span(e, γⱼ)` with `λ(e) = 1`, and
    a common denominator `m` of the `λ(γⱼ)`.
  - **The function:** `w = ∏ uⱼ^{m·λ(γⱼ)}`.

  The H4 split comes first (`hasElementaryIntegral_odd_iff`), then the Hermite part is
  subtracted.
- **U6** (S3, **T2**; decision 5's two co-primary routes): the model's coordinate ring over `C`,
  and the `σ`-images of the points.
  - **Route (A):**
    - the coordinate ring is Dedekind, as the integral closure of `C[X]`;
    - the orders of `w` at the explicit places are the valuations at the maximal ideals
      `XYIdeal(P)`;
    - so `(w) = ∏ XYIdeal(P)^{ord_P w}`, and `toClass(Σ ord_P(w)·P) = 0`, with
      `mk_XYIdeal'_neg_mul` for `ιP`.
  - **Route (B):** line functions reduce `m·D` to `[m·S] − [O]`, and `L(O) = C` closes it.

  `ψ` is the scaling isomorphism (U1).
- **U7–U11** (S4): as ADR 0015's L7–L11. `notElementaryTor`: U5 ⇒ U6 ⇒ (σ, `Point.map`
  injective) `m·S = O` in `E(ℚ(√d))`, contradicting U4.

## The certificates and their sizes (untrusted; scratch)

**The spike's two primes per problem** (`cert.gp`; on the `L`-model, every degree-1 prime
above `p` is integral with `v(Δ) = 0`, and `m·S ∈ E₁`, by `e1check.gp`).
- **Each prime alone certifies** in draft v2, which uses one odd prime. The review re-checked
  this in PARI (item 6).
- **The chosen prime** (**bold**) is the one with the smaller multiple.

| problem | curve | `L` | `(p₁, m₁)`, `(p₂, m₂)` | size of `S` | `m₁·S` | `m₂·S` |
|---|---|---|---|---|---|---|
| F | `x³ + 1` | `ℚ(√−26)` | **(5, 3)**, (17, 9) | 4 digits | **31** | 275 |
| G | `1 − x³` | `ℚ(√7)` | **(19, 3)**, (29, 15) | 4 | **31** | 767 |
| H | `x³ − 1` | `ℚ(√−7)` | **(11, 6)**, (23, 12) | 4 | **124** | 491 |
| I | `−x³ − 1` | `ℚ(√26)` | **(5, 3)**, (11, 6) | 4 | **31** | 122 |
| A | `x⁴ + 3x² + 2` | `ℚ(√−35, √−6)` | (11, 3), **(29, 2)** | 11 | 85 | **37** |
| B | `−x⁴ + x² + 2` | `ℚ(√−35, √−34)` | (29, 7), **(71, 2)** | 14 | 609 | **52** |
| C | `x⁴ + 3x² + 4` | `ℚ(√−35, √11)` | **(79, 4)**, (151, 19) | 13 | **196** | 4,424 |
| D | `2x⁴ + 2x² + 1` (`2x² + 3`) | `ℚ(√−6, √10)` | **(53, 12)**, (173, 24) | 7 | **841** | 3,369 |
| E | `2x⁴ + 2x² + 1` (`2x² − 3`) | `ℚ(√6, √34)` | **(5, 2)**, (29, 3) | 9 | **31** | 69 |

- **"Digits"** is the largest numerator or denominator among the coordinates of `x`, `y` over
  the field's basis (`sizes.gp`).
- **Milestone 1:** the cubic multiples are checked by `#guard` in Appendix B. The whole test file
  takes 3.4 s.
- **Milestone 2:** with one prime, the largest multiple needed is **841 digits** (D, `12·S`),
  not 4,424. It is still measured as a Lean `#guard` at S6 (T5).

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
  - **What follows (review N-1):** at the odd certificate prime, complete the square,
    `y ↦ y + (a₁x + a₃)/2`. It is integral at odd `p`, and it leaves `x`, and hence the `E₁` test,
    unchanged. So U3 with `a₁ = a₃ = 0` serves milestone 2 as stated; no general `a₁, a₃`
    kernel lemma is needed.
- **The divisor's point.**
  - `[P] + [ιP]` is the same class for every `P` (the divisor of `x − c`). So every quartic
    divisor in the corpus is `~ 2[(−α, β)] − 2[(α, β)]`, and `S = 2·ψ(−α, β)` with `ψ(α, β) = O`.
  - The certificate states this reduction. Lean checks it as a divisor identity, using the
    function `x + α` and the `ι`-pairs.
- **Abel–Jacobi through the map:** U6 is applied on the model. The orders transport along the
  birational map, through the places of both curves, which costs the composite of two place
  families.
- **Sizes:** at most D's `12·S` (841 digits) with one prime, measured as a Lean `#guard` before
  gating (T5).
- **Estimate:**
  - **S5:** biquadratic fields, the model and map, and the completed square. 800–2,000 lines,
    3 days (shrunk by N-1).
  - **S6:** the producer and corpus for 43 entries. 500–1,000 lines, 2 days.

## Corpus impact

| milestone | problems | entries | Rubi | answer |
|---|---|---|---|---|
| 1 | F, G, H, I (cubics, `x + 3`) | 8 (Rubi 1.3.2 lines 44–47 and 311–314) | special (`EllipticPi`) | `notElementaryTor` |
| 2 | A–E (quartics) | 43 | special | `notElementaryTor` |

- **Every new answer is a presumed → proved entry.**
- **Rule 14 (T3):** a `notElementaryTor` against a Rubi-elementary entry stops the run. The
  9 problems are all Rubi-special.
- **The existing answers are kept:** stage 2a, ADR 0013 and ADR 0015 answer first (U8).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | risk |
|---|---|---|---|---|
| S0 | this draft; checklist; review; sign-off | ~530 (draft and tests) | 2 days | low |
| S1 | U3 (v2: torsion-free `E₁(ℚ_p)`, `p` odd): the spike's `chord` (with `a₂`) and `no_torsion`, the tangent case, the link to `Affine.Point`'s addition, `t = 0 ⇒ O` (closure), no `p`-torsion | 1,100–2,600 | 3 days | medium |
| S2 | U1, U2, U4: the model, the computable law equals Mathlib's, `ℚ(√d) ↪ ℚ_p` (Hensel), `E₁` transfer (one prime: no incompatibility arithmetic) | 700–1,800 | 3 days | medium |
| S3 | **U6, Abel–Jacobi** (T2): route (A) or (B). Route (B) adds the vertical and `[ιPᵢ]` steps, about 100–200 lines | 1,600–4,200 | 5 days | **high** |
| S4 | U5, U7–U11; the producer (Python, from the spike; `gp` not trusted) and corpus (8 entries); `Test/TorSignedOff.lean` | 800–2,000 (+ Python 400–800) | 3 days | medium |
| **milestone 1** | | **4,100–10,600** | **caps 16 days** | calendar guess 5–8 days (calibration: ADR 0019, 3,091 lines in a day against 2,200–5,500) |
| S5–S6 | milestone 2 (above; S5 shrunk by N-1) | 1,300–3,000 | 5 days | medium |

**Merges:** S1–S2 at a milestone through `gate_merge.sh`, then S3–S4, then milestone 2.

**Stop triggers:**
- **T0:** no library code before sign-off.
- **T1 (S1):** if linking the `(t, s)` argument to `Affine.Point`'s addition exceeds 1,500 lines
  or 2 days, stop with options:
  1. Mathlib's Jacobian coordinates;
  2. our own group law on `E₁`, proved equal.
- **T2 (S3, Abel–Jacobi; the lead's guard).** Routes (A) and (B) of decision 5 are co-primary
  (v2, review L-3). Stop with options if after 2 days neither route has a proved path, or if the
  route in use exceeds 3,000 lines. The paths in question:
  - for (A): the orders of `w` at the explicit places give `(w) = ∏ XYIdeal(P)^{ord}`;
  - for (B): the line-function reduction of `m·D` to `[m·S] − [O]`, with `L(O) = C`.

  The options:
  1. **(A) through integral closure:** the coordinate ring is the integral closure of `C[X]`
     (trace and norm), Mathlib's `IsIntegralClosure.isDedekindDomain` applies, and then the
     factorization follows.
  2. **(B), corrected:** the line functions of decision 5 reduce `m·D` to `[m·S] − [O]`: chord or
     tangent `(y − λx − ν)/(x − x₃)`, vertical `x − x₁` when `addPt` returns `O`, and `x − αᵢ` for
     the `[ιPᵢ]` terms (re-review L-1). Then `L(O) = C`: an `h = a(x) + b(x)·y`
     with no finite poles has `a`, `b` polynomials (stage 2a's places), and
     `ord_∞ h ∈ {0} ∪ (−∞, −2]`. It needs neither Dedekind domains nor valuations. (Draft v1's
     "`k[R] − k[O]` and a norm argument" did not close; review L-3.)
  3. **Stop** at milestone 1's checks with `refused` (no `notElementary`).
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
  - AEC VII.3.4 (with IV.3.2(b)) → `kernel_torsion_free`;
  - AEC III.3.5 → `abel_jacobi`;
  - AEC VII.3.4, one prime → `checkTor_infinite_order`.

## Amendment during the build: U6 needs distinct `aᵢ` (2026-11-11)

Found at the start of S3, while planning U6's proof (stop trigger T6: a false statement). Neither
the review nor the re-review caught it. **Signed off by the lead (2026-11-11):** add
`(hnd : (pts.map (·.1)).Nodup)` to U6. No definition and no other statement changes.

- **The defect.** U6 lets `pts` repeat an entry. `hord` then states the same order twice, but
  the conclusion counts the entry twice in `Σᵢ 2nᵢ·ψ(aᵢ, bᵢ)`.
- **The counterexample.**
  - Take `pts = [(a₁, b₁, 1), (a₁, b₁, 1), (a₂, b₂, 1)]`, with `P₁ = ψ(a₁, b₁)` of infinite
    order, and `P₂ = ψ(a₂, b₂) = −P₁ + R` with `R ≠ O` of order 2 (so `a₂ ≠ a₁`).
  - The divisor `m([P₁] − [ιP₁] + [P₂] − [ιP₂])` sums to `2m(P₁ + P₂) = 2mR = O`. So, by
    Abel–Jacobi's converse, some `w` has exactly this divisor, and it satisfies `hpts`, `hord`
    (twice for the repeated entry) and `hrest`.
  - U6's conclusion is `m·(2P₁ + 2P₁ + 2P₂) = 2mP₁ + 2mR = 2mP₁ ≠ O`.
- **The call site already satisfies `hnd`.** U7 applies U6 to `c.places` mapped through `σ`.
  `checkDivisor` checks that the `αᵢ` are distinct, and `σ` is injective.
- **The statement check.** `Test/Adr20Statements.lean` restates the signed-off statements
  proved so far (U1–U4 now; U6's amended text when it is proved), with its negative control
  `scripts/test_adr20_statements.py`.

## Build record: milestone 1 (2026-11-11)

All of U1–U11 are proved on branch `tor-m1`, with no `sorry`. Their axioms are `propext`,
`Classical.choice` and `Quot.sound` only. Each statement is the Appendix A text, with U6 as
amended. Stop triggers: only T6 fired, for U6 (the amendment above). T1 and T2 did not fire.

| stage | files | Lean lines | estimate |
|---|---|---|---|
| S0 | `Risch/Tor/Defs.lean` (T1–T7, verbatim) | 281 | (draft) |
| S1 | `Kernel.lean` (U3) | 640 | 1,100–2,600 |
| S2 | `Model.lean` (U1, U2, validity of `nsmulPt`, `zsmulPt`, `pointS`), `Embed.lean` (Hensel's `√d`, `ι`, U4) | 482 | 700–1,800 |
| S3 | `AJ/Local`, `AJ/Div`, `AJ/Steps`, `AJ/Core`, `AbelJacobi.lean` (U6, route B) | 1,441 | 1,600–4,200 |
| S4 | `Trager.lean` (U5), `Run.lean` (`checkTor_not_elementary`, U7–U11) | 658 | 800–2,000 |
| **total** | | **3,502** | 4,100–10,600 |

- **Route (B) for U6, as built:**
  - each kind of used place gives orders of the vertical `X − X₀` and the line `Y − λX − ν`;
    at ramified places the line's order comes from a parity argument (an even part plus an odd
    part);
  - each step of Mathlib's group law gives the divisor `[A] + [B] − [A + B] − [O]`, and an
    induction gives `[S] − [O]`;
  - `L(O) = C` in the form used (`no_simple_pole`): a function with no finite pole is `a + b·y`
    with `a`, `b` polynomials, so its order at `∞` is `−2 deg a` or `≤ −3`, never `−1`. This
    needs neither Dedekind domains nor valuations.
- **U5, beyond H5:**
  - the residue `num(α)/(den′(α)·y(0))` at a simple pole of `c_r` (`res_kind1`);
  - every pole of `c_r` over `C` is some `σαᵢ` (`pole_is_place`: `Dn`'s Bézout pair and
    `#places = deg Dn`).
- **Stand-ins (checklist item 6):** Appendix B's 8 certificates (the scratch producer's) are
  replaced by `scripts/tor_producer.py`'s (untrusted; `--selftest`: 0 failures, with 5 negative
  controls). Two choices differ from Appendix B's:
  - the squarefree `d`: `7` and `−7` with `β = 2√d`, in place of `28` and `−28`;
  - the smallest prime: `p = 3` for four entries. There the model has bad reduction, but U3 needs
    only a `p`-integral model.

  Lean re-checks every certificate (`Test/TorCorpus.lean`, 8 guards on `rischTor`). Appendix B's
  guards also pass against the library (`Test/TorChecks.lean`). Entry 44's guard in
  `Test/TorCorpus.lean` is the end-to-end path test.
- **The statement check.** `Test/Adr20Statements.lean` restates U1–U11 and checks each with
  `type_of%` `rfl` and `#same_binders`. Its negative control (`scripts/test_adr20_statements.py`)
  has 2 honest copies and 11 perturbations, and is a step of `fullsuite.sh`. It plays the role the
  plan gave `Test/TorSignedOff.lean`, so there is no separate copy.
- **New test files** (measured one at a time; cap 6,144 MB):

  | file | time | peak RSS |
  |---|---|---|
  | `Test/TorChecks.lean` | 3.1 s | 3.61 GB |
  | `Test/TorCorpus.lean` | 2.4 s | 3.60 GB |
  | `Test/Adr20Statements.lean` | 2.1 s | 3.60 GB |

- **Lemma map:** RISCH-145 (U3), RISCH-146 (U4), RISCH-147 (U6), RISCH-148 (U5) and RISCH-149
  (U1–U11).
- **Commands run:**
  - `lake build Risch`: success.
  - `scripts/check_imports.py`: passed.
  - `check_axioms.sh` on `Test/Axioms.lean`: passed, 11,652 declarations.
  - `check_lemma_map.py`: passed, 206 proved rows, 229 signed-off statements, 0 warnings.
  - `tor_producer.py --selftest`: 0 failures.
  - Corpus negative control: setting `m = 2` in the four `p = 3` certificates makes exactly those
    4 guards fail.

## Review and draft v2 (2026-11-11)

**The review:** `notes/reviews/2026-11-11-adr20.md`, an independent top-level review of draft v1
(`fd21e46`).
- **H-1 (high):** T6 fired. A square `d` let `checkTor` pass on an elementary integrand, so U7
  and U5 were false as stated.
- **Mediums:** three, M-1 to M-3.
- **Lows:** four, L-1 to L-4.
- **Notes:** three, N-1 to N-3.
- **What held:** U5's "to check" holds, and the 8 certificates re-check in PARI.

Draft v2 makes the lead's resolutions (2026-11-11), which **change definitions and statements**,
so the draft goes back for a targeted re-review.

| finding | resolution in draft v2 |
|---|---|
| **H-1** (`d` never checked non-square) | `checkDivisor` checks `¬ (IsSquare d.num ∧ IsSquare d.den)` (as `QF.fact_not_isSquare` decides it). `checkTor_fact` (proved) gives `Fact (¬ IsSquare d)` from the check; U4 uses it in place of an instance argument, and U5's proof uses it for `σ(e) ≠ 0`. New failure-site row; the review's H-1 guard is a KEEP test. **Definition change (T4), statement change (U4).** |
| **M-1** (U3 too weak for U4) | option (b), with the simplification. U3 is restated as `kernel_torsion_free`: `E₁(ℚ_p)` is torsion-free for `p` odd (AEC VII.3.4, read in the local copy, pp.193–194; any integral equation). The certificate has **one** odd prime (`TorCert.pr`): `m·S ∈ E₁`, `m·S ≠ O`. The second prime and the incompatibility check are dropped. U4 is restated. **Definition changes (T3, T4); statement changes (U3, U4).** |
| **M-2** (N9: no `Nodup`) | the review's KEEP guard (`cN9`); N9 in the mutation table, caught |
| **M-3** (N3: no model `p`-integrality) | the review's KEEP guard (`cN3`); N3 in the table, caught |
| **L-1** (N2, N6 uncovered) | the review's KEEP guards (`⟨13, 0, 1⟩`; `cN6` at `p = 2`); both caught |
| **L-2** (U5's "to check") | U5's sketch now cites `res_place3` (any level-0 `cp`, by `ι`-anti-invariance) and `res_place2`, and names what U5 needs beyond H5 |
| **L-3** (T2 fallbacks) | decision 5 and T2: Dedekind through integral closure (`IsIntegralClosure.isDedekindDomain`). The corrected line-function route (reduce `m·D` to `[m·S] − [O]`, then `L(O) = C`) is co-primary with `toClass` |
| **L-4** (Rubi file) | the 8 entries are in `1.3.2 Algebraic functions.m` (commit `3330670`) |
| **N-1** (milestone 2) | milestone 2 completes the square at the odd prime (`y ↦ y + (a₁x + a₃)/2`), so U3 with `a₁ = a₃ = 0` serves it. S5 shrinks, and the `a₂` term is redone in S1 |
| N-2 (equivalent mutants) | recorded in the mutation table (M8, M12, N1, N10) |
| N-3 (the reviewer's rule-11 slip) | recorded in the review note |

**The review's KEEP guards** are in Appendix B's last section, adapted to the single prime: each
certificate keeps the reviewer's first prime, which passed `checkPrime` under its mutant.

**The re-review of draft v2** (`notes/reviews/2026-11-11-adr20v2.md`, at `d323728`) found it ready
for sign-off with these fixes:

| finding | resolution |
|---|---|
| **M-1** (M9, N12 survive under `#guard`-only counting; each gives a false `notElementaryTor`) | `Keep2.lean`'s two KEEP guards are appended to Appendix B: `cM9`, a quartic `y² = q² + 2(x + 2)(x + 1)(x − 4)` with the elementary `w′/w`, and `cN12`, the singular `y² = x²(x + 1)` with an elementary source. The harness is corrected: the helper proofs are `sorry`'d, only `#guard` failures count, and a `BASE` run must be error-free. The mutation table now reads 19 caught and 4 equivalent, and records the correction to the first review's M9/N12 counts and to draft v2's own table |
| **L-1** (route (B) omits two steps) | the vertical step (`x − x₁` when `addPt` returns `O`) and the `[ιPᵢ]` step (`x − αᵢ`) are named and counted in decision 5, T2 and S3 (+100–200 lines; milestone 1 now 4,100–10,600) |
| N-1 (U3 holds beyond its hypotheses) | noted; only the non-singular odd case is used |

No definition or statement changed (Appendix A is identical to draft v2's), so ADR 0020 is
**signed off as draft v2** (2026-11-11).

## Pre-sign-off checklist (CLAUDE.md), re-run on draft v2

### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `inp` (`P`, `src`, `A`, `B`) | all | problem data (ADR 0011's front end; `A`, `B` checked against `src`) | — |
| `base` (`s`, `t`, `h`) | `checkTorCurve`, `cr` | witness (stage 2a's) | `c_r` |
| `sD`, `tD` | `checkDivisor` | witness (Bézout) | `Dn` (from `c_r`), the identity |
| `d` | `checkDivisor` | witness that fixes the field: **checked non-square** (v2, H-1) | — |
| places `(α, β, n)`, `e` | `checkDivisor`, `pointS` | witness | roots, `β² = P(α)`, residues, `S` |
| the prime `(p, s, m)` | `checkPrime` | witness | `p` odd prime, `p ∤ d`, `s² ≡ d`, `m·S` (exact), `E₁` membership, `m·S ≠ O` |
| the model | `model` | — | computed from `P` |

No problem data is supplied, and the meaning (T7) is about `src`.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| no places (a pole unlisted) | rejected | `places := []` |
| two poles, one listed (count) | rejected | `iTwo` (KEEP, M4) |
| `e = 0`; `n` doubled; `e` scaled | rejected | three guards |
| `β = 0`; `β² ≠ P(α)`; `α` not a pole (with a genuine residue identity over `ℚ(√−7)`) | rejected | three guards (one KEEP, M13) |
| `p = 2`, `p = 15` (not prime), `m = 0`, `s² ≢ d` | rejected | four guards |
| `p = 2` with everything else passing (`y² = x³ − 2`, `(3, 5)`, `d = −3`; `s² ≡ d (mod 2)` holds, `√d ∉ ℚ₂`) | rejected | KEEP (review L-1, N6) |
| a ramified prime (`p = 13`, dividing `d = −26`, `s = 0`) | rejected | KEEP (review L-1, N2) |
| **`d` a square** (`d = 1`, `QF 1 ≅ ℚ × ℚ`; the elementary `w′/w` on `y² = x³ + 17`; each component lists one pole twice and omits one) | rejected (v2) | KEEP (review **H-1**) |
| a pole listed twice (`d = −26`, the same elementary integrand) | rejected | KEEP (review M-2, N9) |
| a non-integral model at `p` (`ℤ/7` torsion, `y² = x³ − 43x + 166` scaled by 15) | rejected | KEEP (review M-3, N3) |
| `1/x(m·S)` not `p`-integral (`ℤ/7` torsion, integral model) | rejected | KEEP (review N5) |
| the source not the stored integrand (`src = 0`) | rejected | KEEP (review N8) |
| a quartic (`deg P = 4`) with every other check passing (an elementary `w′/w`) | rejected | KEEP (re-review M-1, M9) |
| a singular cubic `y² = x²(x + 1)` (no `checkCurve`) with an elementary source | rejected | KEEP (re-review M-1, N12) |
| a wrong `m` (`m·S ∉ E₁`), at either of the spike's primes | rejected | two KEEP guards (M1) |
| the spike's second prime alone (`17, 9`) | **accepted** (one prime suffices) | one guard |
| `d` changed | rejected | one guard |
| `deg P = 4` (milestone 2) | rejected | one guard |
| **a torsion divisor** (`2·(2, 3)` on `y² = x³ + 1`, order 3) | the divisor checks; no `m < 13` certifies at `p = 5` or `p = 7` | three guards |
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
- **The path test:** `runT i0 (some c0)` gives `"notElementaryTor"` on Rubi 1.3.2:44,
  `1/((x + 3)√(x³ + 1))`. Every check in `checkTor` runs, and `S` and the multiples are computed.

### 6. Stand-ins

The 8 certificates in Appendix B come from the scratch producer (`~/scratch/adr20/cubic_certs.py`,
untrusted). S4's producer regenerates them, and the guards are re-run.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the computable group law differs from Mathlib's | a wrong `S` or `m·S`; false infinite order | `toPoint_addPt`, `checkTor_infinite_order` |
| a torsion `S` certified (`m·S` accepted in `E₁` wrongly) | false `notElementaryTor` | `kernel_torsion_free`, `checkTor_infinite_order` |
| `d` a square (`QF d` not a field): the count check is void, and division is junk | false `notElementaryTor` (review H-1) | `checkTor_infinite_order`, `trager_step` |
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

### Mutation controls (corrected harness, after the re-review)

**The harness** (`~/scratch/adr20/mutate.py`, corrected per the re-review's M-1):
- `mut/` is emptied, and each mutant gets a fresh copy of the draft.
- The proofs of the two proved helpers (`checkTor_curve`, `checkTor_fact`) are replaced by
  `sorry`, so a mutant cannot be "caught" by breaking a proof.
- Only `#guard` failures count, meaning errors whose message says the expression "did not evaluate
  to `true`".
- A `BASE` run (no mutation) must show no error at all.

**The results:**
- **Caught: 19 of 23.** M9 and N12 are now caught by the re-review's KEEP guards (`cM9`,
  `cN12`).
- **The other 4 are equivalent** (review N-2):
  - **M8:** `m = 0` gives `O`, which `inE1` rejects;
  - **M12:** `e = 0` would need `G(α) = 0`;
  - **N1:** distinct roots in a field force `Dn` squarefree (H-1's check guarantees the field);
  - **N10:** `β = 0` forces `G(α) = 0`.

**Corrections to earlier counts:**
- **Draft v2's own table** counted every `: error` line, so its "M9 caught" and "N12 caught" came
  from `checkTor_curve`'s proof breaking, not from a guard. Its "19 caught" was therefore 17 by
  guards.
- **The first review's** "M9: 1 guard fails" and "N12 killed by Appendix B" have the same flaw;
  the re-review records this as a correction to its first report.

```
BASE (no mutation): rc=0, 0 #guard failures, 0 other errors
M1 inE1 without the residue condition: 1 #guard failures, 0 other errors -> caught
M3 no residue equation: 2 #guard failures, 0 other errors -> caught
M4 no places count: 1 #guard failures, 0 other errors -> caught
M5 no s^2 = d: 1 #guard failures, 0 other errors -> caught
M6 no p prime and p != 2: 2 #guard failures, 0 other errors -> caught
M7 S with n for 2n: 9 #guard failures, 0 other errors -> caught
M8 no m >= 1: 0 #guard failures, 0 other errors -> SURVIVES
M9 no deg 3: 1 #guard failures, 0 other errors -> caught
M10 no beta^2 = P(alpha): 1 #guard failures, 0 other errors -> caught
M12 no e != 0: 0 #guard failures, 0 other errors -> SURVIVES
M13 no alpha root of Dn: 1 #guard failures, 0 other errors -> caught
N1 no isPoly sD tD: 0 #guard failures, 0 other errors -> SURVIVES
N2 no p ∤ d: 1 #guard failures, 0 other errors -> caught
N3 no model p-integrality: 1 #guard failures, 0 other errors -> caught
N4 no x != 0 in inE1: 2 #guard failures, 0 other errors -> caught
N5 no z p-integral: 4 #guard failures, 0 other errors -> caught
N6 no p != 2 alone: 1 #guard failures, 0 other errors -> caught
N8 no checkSrcH: 1 #guard failures, 0 other errors -> caught
N9 no Nodup: 1 #guard failures, 0 other errors -> caught
N10 no beta != 0: 0 #guard failures, 0 other errors -> SURVIVES
N12 no checkCurve (deg 3 kept): 1 #guard failures, 0 other errors -> caught
N13 no Bezout identity for Dn: 1 #guard failures, 0 other errors -> caught
H1 no non-square d (review H-1): 1 #guard failures, 0 other errors -> caught
```

## Commands run (2026-11-11, after the re-review)

- **Compile:** `cat Draft.lean Tests.lean > Compiled.lean; /usr/bin/time -f '%e s %M KB' lake env
  lean Compiled.lean`. No errors, 11 `sorry` (U1–U11), 49 guards; 3.6 s, 3.63 GB.
- **Mutation:** `python3 ~/scratch/adr20/mutate.py`, the corrected harness: 19 caught, 4
  equivalent, and `BASE` error-free (table above).
- **The failure-site check:** passed (14 rows), exit 0. Negative control: exit 1.
- **The draft is unchanged since draft v2:** Appendix A compared with `Draft.lean`, identical.

## Commands run (2026-11-11, draft v2)

- **Compile:** `cat Draft.lean Tests.lean > Compiled.lean; /usr/bin/time -f '%e s %M KB' lake env
  lean Compiled.lean`. No errors, 11 `declaration uses 'sorry'` warnings (U1–U11), 45 guards;
  4.8 s, 3.63 GB.
- **Mutation:** `python3 ~/scratch/adr20/mutate.py` (the clean harness: `mut/` emptied first),
  above.
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0020-torsion-genus1-reduction.md --section "7. Failure-site table" --draft
  ~/scratch/adr20/Draft.lean`: `failure-site check passed (14 rows)`, exit 0. Negative control
  (`~/scratch/adr20/AdrMut.md`: the Abel–Jacobi row cites `abel_jacobi_bogus`): exit 1.
- **The draft diff:** `diff Draft.v1.lean Draft.lean`. It changes T3 (one prime), T4 (the
  non-square check; `checkTor` with one prime), U3 (restated), U4 (restated) and adds
  `checkTor_fact` (a proved helper).
- **Silverman VII.3.4:** `pdftotext -f 214 -l 215` of the local PDF.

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

## Appendix A: the Lean draft (`~/scratch/adr20/Draft.lean`, verbatim; draft v2)

```lean
import Risch
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# ADR 0020 draft v2: stage 2b-3, milestone 1 — infinite order on genus-1 cubics over `ℚ(√d)`

Definitions T1–T7 (for sign-off) and statements U1–U11 (for sign-off; proofs `sorry`).

**The class.** `y² = P(x)`, `P ∈ ℚ[x]` squarefree of degree 3 (genus 1). Stage 2a's Hermite step
leaves `B·y − (h·y)′ = c_r/y` with `c_r = G/Dn` having simple finite poles; the residues of
`c_r dx/y` lie in `ℚ(√d)` and span a rank-1 `ℚ`-space, `res = n·e`. The residue divisor is
`D = Σᵢ nᵢ ([(αᵢ, βᵢ)] − [(αᵢ, −βᵢ)])`, and its point on the Weierstrass model
`E : Y² = X³ + c₂X² + c₁c₃X + c₀c₃²` (`ψ(x, y) = (c₃x, c₃y)`) is `S = Σᵢ 2nᵢ·ψ(αᵢ, βᵢ)`.

**`notElementaryTor`** (the new answer) when the certificate shows `S` has infinite order:
- for one odd prime `p` split in `ℚ(√d)` (`s² ≡ d`, `d` a non-square), the run computes
  `R = m·S` exactly in `ℚ(√d)`, checks `R ≠ O` and `R ∈ E₁(𝔭)` (`1/x(R)` reduces to `0` under
  `√d ↦ s`);
- `E₁(ℚ_p)` is torsion-free for `p` odd (AEC VII.3.4: a torsion point has `x ∈ ℤ_p`), so `R`, and
  hence `S`, has infinite order. No reduction map of points is used (review M-1, option (b)).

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

/-- **T3.** The prime of the infinite-order certificate: `p`, `s` with `s² ≡ d (mod p)`, and `m`
(the producer's order of the reduced class; only `m·S ∈ E₁`, `m·S ≠ O` is checked). -/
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
  /-- One odd prime (draft v2; review M-1, option (b)). -/
  pr : TorPrime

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

/-- **T4.** The residue divisor: `d` a non-square (so `QF d` is a field; review H-1), `Dn`
squarefree (Bézout), `e ≠ 0`, the `αᵢ` distinct roots of `Dn`
with `#places = deg Dn` (so every pole is listed), `βᵢ² = P(αᵢ)`, `βᵢ ≠ 0`, and the residue at
`(αᵢ, βᵢ)` is `nᵢ·e`: `G(αᵢ) = nᵢ·e·Dn′(αᵢ)·βᵢ`. -/
def checkDivisor (inp : HypInput) (c : TorCert) : Bool :=
  let r := cr inp c
  isPoly c.sD && isPoly c.tD &&
  decide (c.sD * Dn inp c + c.tD * D0 (Dn inp c) = 1) &&
  decide (c.e ≠ 0) && decide (¬ (IsSquare c.d.num ∧ IsSquare (c.d.den : ℤ))) &&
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

/-- **T4.** The certificate: curve, source, divisor, and one odd prime with `m·S ∈ E₁`,
`m·S ≠ O` (draft v2: the second prime and the incompatibility check are dropped; review M-1). -/
def checkTor (inp : HypInput) (c : TorCert) : Bool :=
  checkTorCurve inp c && checkSrcH inp && checkDivisor inp c && checkPrime inp c c.pr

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
  simp only [checkTor, checkTorCurve, Bool.and_eq_true] at h; exact h.1.1.1.1

/-- A checked certificate's `d` is a non-square, so `QF d` is a field (review H-1; proved). -/
theorem checkTor_fact {inp : HypInput} {c : TorCert} (h : checkTor inp c = true) :
    Fact (¬ IsSquare c.d) := by
  simp only [checkTor, checkDivisor, Bool.and_eq_true, decide_eq_true_eq] at h
  exact QF.fact_not_isSquare (by tauto)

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

/-- **U3 (`E₁(ℚ_p)` is torsion-free, `p` odd; AEC VII.3.4).** Over `ℚ_p`, `p` odd, for a model
with `p`-integral coefficients (`a₁ = a₃ = 0`; the equation need not be minimal): a point of `E₁`
(`‖x‖ > 1`) has no finite order. (Draft v2; review M-1, option (b).) -/
theorem kernel_torsion_free {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W : WeierstrassCurve ℚ_[p])
    (hW : W.a₁ = 0 ∧ W.a₃ = 0 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1)
    {x y : ℚ_[p]} (h : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖)
    {n : ℕ} (hn : 1 ≤ n)
    (htor : n • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0) : False := by
  sorry

/-- **U4 (infinite order from the certificate).** If the certificate checks, the divisor's point
`S` has infinite order in the model's group over the field `ℚ(√d)` (its `Fact` from the check). -/
theorem checkTor_infinite_order {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (N : ℕ) (hN : 1 ≤ N) :
    haveI := checkTor_fact h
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
then `m·Σᵢ 2nᵢ·ψ(aᵢ, bᵢ) = O` on the model over `C`. The `aᵢ` are distinct (`hnd`; amended
during the build, 2026-11-11: without it the statement is false). -/
theorem abel_jacobi {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (h3 : pdeg inp.P = 3) (R : HypRealization inp C L)
    (pts : List (C × C × ℤ))
    (hpts : ∀ q ∈ pts, q.2.1 ^ 2 = Polynomial.eval q.1 (Pk (C := C) inp) ∧ q.2.1 ≠ 0)
    (hnd : (pts.map (·.1)).Nodup)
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

## Appendix B: the tests (`~/scratch/adr20/Tests.lean`, verbatim; with the re-review's KEEP guards; compiled appended to Appendix A)

```lean
/-! # ADR 0020 draft v2 tests (Appendix B): compiled appended to `Draft.lean`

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
def c0 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/26⟩, ⟨5, 2, 3⟩⟩
def i0 : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i0 c0
-- 1/(sqrt(1 - x**3)*(x + 3))  (y² = 1 - x**3, Q(√28))
def c1 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, 28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 1/28⟩, ⟨19, 3, 3⟩⟩
def i1 : HypInput := inp (1 - X ^ 3) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i1 c1
-- 1/((x + 3)*sqrt(x**3 - 1))  (y² = x**3 - 1, Q(√-28))
def c2 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, -28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/28⟩, ⟨11, 4, 6⟩⟩
def i2 : HypInput := inp (X ^ 3 - 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i2 c2
-- 1/((x + 3)*sqrt(-x**3 - 1))  (y² = -x**3 - 1, Q(√26))
def c3 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, 26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 1/26⟩, ⟨5, 1, 3⟩⟩
def i3 : HypInput := inp (-X ^ 3 - 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard checkTor i3 c3
-- x/((x + 3)*sqrt(x**3 + 1))  (y² = x**3 + 1, Q(√-26))
def c4 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 3/26⟩, ⟨5, 2, 3⟩⟩
def i4 : HypInput := inp (X ^ 3 + 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i4 c4
-- x/(sqrt(1 - x**3)*(x + 3))  (y² = 1 - x**3, Q(√28))
def c5 : TorCert := ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, 28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -3/28⟩, ⟨19, 3, 3⟩⟩
def i5 : HypInput := inp (1 - X ^ 3) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i5 c5
-- x/((x + 3)*sqrt(x**3 - 1))  (y² = x**3 - 1, Q(√-28))
def c6 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, -28, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, 3/28⟩, ⟨11, 4, 6⟩⟩
def i6 : HypInput := inp (X ^ 3 - 1) (.mul .x (.inv (.mul (.add .x (.rat 3)) .y)))
#guard checkTor i6 c6
-- x/((x + 3)*sqrt(-x**3 - 1))  (y² = -x**3 - 1, Q(√26))
def c7 : TorCert := ⟨⟨-1, X / 3, 0, .sol 0⟩, 0, 1, 26, [⟨⟨-3, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -3/26⟩, ⟨5, 1, 3⟩⟩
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
-- the second prime of draft v1 alone also certifies (one prime suffices: AEC VII.3.4)
#guard checkTor i0 { c0 with pr := ⟨17, 5, 9⟩ }
-- a prime whose `m` is not the reduced order (`m·S ∉ E₁`)
#guard !checkTor i0 { c0 with pr := ⟨5, 2, 2⟩ }
-- `s` not a square root of `d` mod `p`
#guard !checkTor i0 { c0 with pr := ⟨5, 1, 3⟩ }
-- `p = 2`, `p` not prime, `m = 0`
#guard !checkTor i0 { c0 with pr := ⟨2, 0, 3⟩ }
#guard !checkTor i0 { c0 with pr := ⟨15, 2, 3⟩ }
#guard !checkTor i0 { c0 with pr := ⟨5, 2, 0⟩ }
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
#guard !checkDivisor i0 ⟨c0.base, 0, 1, -7, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/7⟩, c0.pr⟩

/-! ## The torsion control: `Q = (2, 3)` on `y² = x³ + 1` (order 6; `2Q` has order 3) -/

-- `1/((x − 2)·y)`: residue `±1/3` at `(2, ±3)`; `e = 1/3`, `n = 1`; any `d` (here −26: `β = 3`)
def ct (pr : TorPrime) : TorCert :=
  ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [⟨⟨2, 0⟩, ⟨3, 0⟩, 1⟩], ⟨1/3, 0⟩, pr⟩
def it : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat (-2))) .y))
-- the divisor checks (honest), but no prime certifies: `3·S = O` is not in `E₁`, and `m·S` for
-- `3 ∤ m` reduces to a point of order 3, not to `O`
#guard checkDivisor it (ct ⟨5, 2, 3⟩)
#guard (List.range 13).all fun m => !checkTor it (ct ⟨5, 2, m⟩)
#guard (List.range 13).all fun m => !checkTor it (ct ⟨7, 3, m⟩)

/-! ## The review's KEEP guards (draft v2; `~/scratch/review-adr20/Tests-keep.lean`, review
2026-11-11, adapted to the single prime: each certificate keeps the reviewer's first prime, which
passed `checkPrime` under its mutant). H-1, M-2 (N9), M-3 (N3), L-1 (N2, N6), and N5, N8. -/

/-! ## H-1 (d a square): the elementary `w′/w` on `y² = x³ + 17`, `d = 1` -/

def srcW : XYExpr :=
  .mul (.add (.add (.pow .x 3) (.mul (.rat 15) (.pow .x 2))) (.rat (-34)))
    (.inv (.mul (.add (.add (.add (.pow .x 3) (.mul (.rat (-1)) (.pow .x 2)))
      (.mul (.rat (-10)) .x)) (.rat (-8))) .y))
def iW : HypInput := inp (X ^ 3 + 17) srcW
def mx (a b : ℚ) : QF 1 := ⟨(a + b) / 2, (a - b) / 2⟩
def bW : HypCert := ⟨1 / 17, -X / 51, 0, .sol 0⟩
def sDW : Lvl 0 := 37 / 90 - 31 * X / 150
def tDW : Lvl 0 := 31 * X ^ 2 / 450 - 4 * X / 25 - 193 / 450
def cW : TorCert :=
  ⟨bW, sDW, tDW, 1,
    [⟨mx (-2) 4, mx 3 9, 1⟩, ⟨mx (-2) (-1), mx 3 4, 1⟩, ⟨mx (-1) 4, mx 4 9, 1⟩], 1,
    ⟨3, 1, 1⟩⟩
-- KEEP (H-1): `checkTor` passed on draft v1; draft v2 checks `d` non-square
#guard !checkTor iW cW

/-! ## N9 (no `Nodup`): the same elementary integrand, `d = −26`, `(−2, 3)` listed twice -/
def cN9 : TorCert :=
  ⟨bW, sDW, tDW, -26, [⟨⟨-2, 0⟩, ⟨3, 0⟩, 1⟩, ⟨⟨-2, 0⟩, ⟨3, 0⟩, 1⟩, ⟨⟨-1, 0⟩, ⟨4, 0⟩, 1⟩], 1,
    ⟨3, 1, 3⟩⟩
#guard !checkTor iW cN9

/-! ## N3 (no model `p`-integrality): `Z/7` torsion, `y² = x³ − 43x + 166` scaled by 15 -/
def iN3 : HypInput := inp (X ^ 3 - 43 / 50625 * X + 166 / 11390625) (.inv (.mul (.add .x (.rat (-1/75))) .y))
def cN3 : TorCert :=
  ⟨⟨991838671875 * X / 212992 + 25526390625 / 212992,
     -330612890625 * X ^ 2 / 212992 - 8508796875 * X / 212992 + 93605625 / 106496, 0, .sol 0⟩,
   0, 1, -26, [⟨⟨1/75, 0⟩, ⟨8/3375, 0⟩, 1⟩], ⟨3375/8, 0⟩, ⟨3, 1, 1⟩⟩
#guard checkDivisor iN3 cN3
#guard nsmulPt (model iN3.P) (pointS iN3 cN3) 7 = none   -- S has order 7
#guard !checkTor iN3 cN3

/-! ## N5 (no `p`-integrality of `z = 1/x` in `inE1`): `Z/7` torsion, integral model -/
def iN5 : HypInput := inp (X ^ 3 - 43 * X + 166) (.inv (.mul (.add .x (.rat (-3))) .y))
def cN5 : TorCert :=
  ⟨⟨387 * X / 212992 + 2241 / 212992, -129 * X ^ 2 / 212992 - 747 * X / 212992 + 1849 / 106496, 0,
    .sol 0⟩, 0, 1, -26, [⟨⟨3, 0⟩, ⟨8, 0⟩, 1⟩], ⟨1/8, 0⟩, ⟨3, 1, 3⟩⟩
#guard checkDivisor iN5 cN5
#guard nsmulPt (model iN5.P) (pointS iN5 cN5) 7 = none   -- S has order 7
#guard !checkTor iN5 cN5

/-! ## N8 (no `checkSrcH`): the stored integrand of entry 44 under the source `0` -/
#guard !checkTor ⟨i0.P, .rat 0, i0.A, i0.B⟩ c0

/-! ## N6 (no `p ≠ 2` alone): `y² = x³ − 2`, `(3, 5)`, `d = −3`; everything else passes at `p = 2` -/
def iN6 : HypInput := inp (X ^ 3 - 2) (.inv (.mul (.add .x (.rat (-3))) .y))
def cN6 : TorCert := ⟨⟨-1/2, X / 6, 0, .sol 0⟩, 0, 1, -3, [⟨⟨3, 0⟩, ⟨5, 0⟩, 1⟩], ⟨1/5, 0⟩,
  ⟨2, 1, 1⟩⟩
#guard checkDivisor iN6 cN6
#guard !checkPrime iN6 cN6 ⟨2, 1, 1⟩

/-! ## N2 (no `p ∤ d`): entry 44's certificate at the ramified prime 13 (`s = 0`) -/
#guard !checkPrime i0 c0 ⟨13, 0, 1⟩

end Risch.Tor.Tests

/-! # The re-review's KEEP guards for M9 and N12 (`~/scratch/review-adr20v2/Keep2.lean`, re-review
2026-11-11, verbatim below this line).
Each passes on draft v2; under its mutant the certificate passes `checkTor` on an elementary
integrand (a false `notElementaryTor`). -/

namespace Risch.Tor.Keep2

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Tor.Tests

local notation "X" => Lvl.x 0

/-! ## M9 (no `deg P = 3`): the quartic `y² = x⁴ + 4x³ + x² − 18x − 15 = q² + 2(x+2)(x+1)(x−4)`,
`q = x² + x + 1`; the source is `w′/w`, `w = (y − q)/(y + q)` (elementary) -/
def srcM9 : XYExpr :=
  .mul (.add (.add (.add (.add (.mul (.rat (-1)) (.pow .x 4)) (.mul (.rat 3) (.pow .x 3)))
      (.mul (.rat 33) (.pow .x 2))) (.mul (.rat 40) .x)) (.rat 6))
    (.inv (.mul (.add (.add (.add (.pow .x 3) (.mul (.rat (-1)) (.pow .x 2)))
      (.mul (.rat (-10)) .x)) (.rat (-8))) .y))
def iM9 : HypInput := inp (X ^ 4 + 4 * X ^ 3 + X ^ 2 - 18 * X - 15) srcM9
def cM9 : TorCert :=
  ⟨⟨-362 * X ^ 2 / 12177 - 872 * X / 12177 + 29 / 451,
     181 * X ^ 3 / 24354 + 617 * X ^ 2 / 24354 - 68 * X / 4059 - 443 / 4059, 0, .sol 0⟩,
   sDW, tDW, -26, [⟨⟨4, 0⟩, ⟨21, 0⟩, 1⟩, ⟨⟨-1, 0⟩, ⟨1, 0⟩, 1⟩, ⟨⟨-2, 0⟩, ⟨3, 0⟩, 1⟩], 1, ⟨3, 1, 3⟩⟩
#guard checkCurve iM9 cM9.base && checkSrcH iM9 && checkDivisor iM9 cM9
#guard !checkTor iM9 cM9

/-! ## N12 (no `checkCurve`, degree kept): the singular cubic `y² = x²(x + 1)` (genus 0); the
source `1/((x − 3)·y)` is elementary (`u = y/x`: `(1/6) log((u−2)/(u+2)) − (1/3) log((u−1)/(u+1))`) -/
def iN12 : HypInput := inp (X ^ 3 + X ^ 2) (.inv (.mul (.add .x (.rat (-3))) .y))
def cN12 : TorCert := ⟨⟨0, 0, 0, .sol 0⟩, 0, 1, -26, [⟨⟨3, 0⟩, ⟨6, 0⟩, 1⟩], ⟨1/6, 0⟩, ⟨5, 2, 2⟩⟩
#guard checkSrcH iN12 && checkDivisor iN12 cN12
#guard !checkTor iN12 cN12

end Risch.Tor.Keep2
```
