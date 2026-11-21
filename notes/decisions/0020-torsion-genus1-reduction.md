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

- **Milestone 2 (2026-11-13): an amendment drafted for sign-off, route S** ("Milestone 2
  amendment" below; Appendices C and D). Not signed off; no library code (T0).
  **Reviewed 2026-11-14; v2 and build shelved by the lead; see the review**
  (`notes/reviews/2026-11-14-adr20m2.md`).
  **Unshelved by the lead (2026-11-21): draft v2** resolves the review ("Route S draft v2" below).
  **Signed off by the lead (2026-11-21) after a targeted re-review**
  (`notes/reviews/2026-11-21-adr20m2-v2.md`), as **draft v2b**: v2 with the re-review's findings
  folded in ("Sign-off (route S, 2026-11-21)" below). **Milestone 2 built** on `adr20m2-build`:
  U14–U20 proved ("Build record: milestone 2"); the statement check signed off (2026-11-21).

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
- **milestone 2:** **43 more** (`notElementaryTorH`, route S).

**Plan:**
- **milestone 1:** S0–S4, 4,100–10,500 Lean lines, caps of 16 days;
- **milestone 2 (route S, draft v2):** S5–S6, about 695–1,560 calibrated Lean lines, about 4–5
  days ("Stages, timeboxes, stop triggers (route S)"; v2, review L-4).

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

**Superseded, pending sign-off, by route S** ("Milestone 2 amendment" below; the lead's choice,
2026-11-13). This section was prose only, never signed off. It is kept as route Q, the alternative.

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
| 2 | A–E (quartics) | 43 | special | `notElementaryTorH` (route S; v2, review L-4) |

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
| S5–S6 | **superseded by route S** (v2, review L-4): route Q's milestone 2 (above; S5 shrunk by N-1). Route S's stages: "Stages, timeboxes, stop triggers (route S)" | (route Q: 1,300–3,000) | — | — |

**Merges:** S1–S2 at a milestone through `gate_merge.sh`, then S3–S4, then milestone 2 (route S:
S5, then S6).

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

## Milestone 2 amendment: route S, the quartics through `u = x²` (signed off as draft v2b, 2026-11-21)

**Status (2026-11-21): signed off by the lead as draft v2b**, after the targeted re-review of v2
(`1d585e20`; `notes/reviews/2026-11-21-adr20m2-v2.md`: no high or medium finding). See "Sign-off
(route S, 2026-11-21)" below for what v2b changes. Appendices C and D are the signed-off text.

### Sign-off (route S, 2026-11-21)

**The lead's decision (2026-11-21), verbatim:**

> ADR 0020 route S v2 re-review: copy ~/scratch/review-adr20m2/REPORT.md verbatim into
> notes/reviews/ with the provenance check (the 2026-11-14 report kept as is). Signed off. Fold in:
> L-1 drop the identically true checkSrcH (halve inp) conjunct (rev_checkSrcH_halve; this removes
> M5; update §8 and the spec); L-2 relabel the "P scaled" row as a wrong-certificate perturbation;
> I-1 at the build, use toH_sound (not srcVal_eq), and adopt the reviewer's U14 lemmas (a/Rev.lean:
> rev_srcVal_arith, rev_rad_arith, rev_xderiv_arith, rev_stable_g, rev_stable_xy); the nits (the
> duplicate guard; U12 cited for the general form only). Record the sign-off, merge the ADR
> (docs-only, under the lock), and build S5–S6, stopping for trust-base sign-off before the gate.

**What v2b changes from the reviewed v2 (`1d585e20`):**
- **L-1:** `checkHalve` loses its last conjunct, `checkSrcH (halve inp)`. The conjunct is
  identically true (the re-review's `rev_checkSrcH_halve`, through `toH_lvlXY`), and `checkTor
  (halve inp)` runs `checkSrcH (halve inp)` anyway. So mutant M5 no longer exists: the spec drops
  it and its listing, M4's pattern follows the shorter text, and §8 is re-run. `rev_checkSrcH_halve`
  becomes a permanent test at the build.
- **L-2:** the "`P` scaled" row moves from the degenerate settings to a wrong-certificate
  perturbation (§2).
- **I-1 (at the build):** U14 uses `toH_sound`, not `srcVal_eq` (which needs `checkCurve`), and
  the re-review's five arithmetic lemmas are adopted (S5's row).
- **Nits:** the L-3 `B = 0` guard, a repeat of L-1's `i0`, is removed (99 guards). The statements
  table says U12 is cited for the general form only (U15 goes through `changeGen_tower` and
  `towerOfAlgebraic`).
- No other definition or statement changed. The draft compiles (6 `sorry`: U14, U16–U20), and its
  99 guards pass.

**Status (2026-11-21, v2): draft v2, sent to the re-review.**
- **History:** v1 (`fd12706`, 2026-11-13) was reviewed on 2026-11-14
  (`notes/reviews/2026-11-14-adr20m2.md`): no high finding, "ready for sign-off once M-1 is
  resolved". The lead shelved v2 and the build that day, and unshelved v2 on 2026-11-21, after the
  comparison with a G5 stage over a number field (route S covers G5's 12 non-torsion targets;
  G5's other 33 are torsion cases; G5 over K is parked: `notes/2026-11-20-g5-status.md`).
- **What v2 changes:** "Route S draft v2: the review's findings" below. In short: U12 and U13 are
  cited from `Risch/ChangeGen.lean` instead of restated (M-1); U15 is proved in the draft from U14;
  the cubic's source uses ADR 0024's `lvlXY` (I-2); `sqHom`'s side condition is proved from `degX`'s
  definition (I-1); 22 guards added (L-1–L-3); the stale text and estimates are corrected (L-4).
  v2b removes one of the 22, a duplicate (re-review nit).

**Status (2026-11-13, v1): draft, not signed off.** The lead's correction (2026-11-13): milestone 2 was prose only
(the section "Milestone 2: the quartics" above), not signed off, so it needs its own definitions and
statements before any library code (T0). The lead chose **route S** (2026-11-13) after the
measurement below, with two instructions:
- use `restrictDifferential` (`Risch/DifferentialAlgebra/Restrict.lean`, as ADR 0016 did) for the
  subfield's derivation, in place of a new `Differential` instance;
- frame the transport (G2 plus prepending `x`) so it can later become an instance of a general
  change-of-generator theorem.

**Route S supersedes the biquadratic plan** in "Milestone 2: the quartics". Route Q is recorded
below as the alternative.
- **The Lean draft (v2b, signed off):** Appendix C, a verbatim copy of
  `~/scratch/adr20m2/v2/Draft.lean`. It compiles. Of its 7 statements, U15 is proved (from U14)
  and the other 6 are `sorry`. (The reviewed v2 is kept at `~/scratch/adr20m2/v2-as-reviewed/`.)
- **The tests (v2b):** Appendix D (`~/scratch/adr20m2/v2/Tests.lean`), 99 guards, all passing.
- **The mutation spec (v2b):** `notes/decisions/0020-m2-mutants.json`, a copy of
  `~/scratch/adr20m2/v2/mutants.json`.
- **Branch:** `adr20-m2-v2-draft` (v1: `adr20-m2-draft`, `fd12706`).

### Route S draft v2: the review's findings (2026-11-21)

The review (`notes/reviews/2026-11-14-adr20m2.md`, of v1 at `fd12706`) found no high finding.
v2 resolves each finding as follows. Apart from U12 and U13 (now citations of library theorems)
and `xyTimesY`'s body (I-2), no definition or statement text changed.

| finding | resolution in v2 |
|---|---|
| **M-1** (U12 restates a library theorem; U13 too narrow) | **U12 and U13 are cited, not restated.** The shared library `Risch/ChangeGen.lean` (on `main` since `9d667c2`, 2026-11-14) has the review's `changeGen_tower` (U13 over any elementary tower), `descend_adjoin_algebraic` (U12), the one-step tower builder `towerOfAlgebraic` and the instance `changeGen_adjoin_algebraic`. The draft `#check`s all of them, and U15's proof uses the instance. There is no `Risch/Tor/Half/ChangeGen.lean`. S5's estimate is lowered (L-4). Decision 3, the statements table, the sketches, the failure-site rows and the stages are updated |
| **L-1** (no statement-level controls) | The table under "8. Mutation table" records which statement each soundness-critical mutant falsifies. Its witnesses are permanent guards (Appendix D §5): `iG` for M1 and M7 (a source naming a generator, with every other conjunct of `checkHalf` passing), and `i0` for M8 (the zero integrand, passing `checkCurve` and `checkHalve`) |
| **L-2** (the torsion control has order 2) | The review's order-3 control `i3`, `c3` (`u³ − u² − u`, `d = −1`), 8 guards (Appendix D §6), and a row in the degenerate-settings table |
| **L-3** (missing zero and malformed inputs) | The five guards (`B = 0`, `P = 0`, `P = x⁴`, `P` not a polynomial, `P` scaled), the `Q(0) = 0` row run through `checkHalve` and `checkHalf`, and `halfRat (x/x³) = 1/x` (Appendix D §7); the degenerate-settings rows |
| **L-4** (stale text and estimates) | The Summary's plan, the corpus-impact answer (`notElementaryTorH`), and route Q's `S5–S6` stages row (marked superseded). S5–S6 are re-estimated with the calibration (≈ 695–1,560 calibrated lines). T8's option 1 is dropped, with the reason. `SubstCorpus.lean`'s header (in scratch) is corrected |
| **I-1** (`decide +kernel` normalizes `X ^ 2`) | `sqHom`'s side condition is `one_le_degX_sq`, proved from `degX`'s definition through `degX_eq`, with no kernel normalization. Axioms: `[propext, Classical.choice, Quot.sound]` |
| **I-2** (parallel definitions with ADR 0024) | ADR 0024 landed first: `Risch.Route.polyXY` and `lvlXY` (`Risch/Route/Norm.lean`) are on `main`. v2 drops `xyPoly`, and `xyTimesY g` is `.mul (lvlXY g) .y`. The data are the same: `g`'s reduced numerator over its denominator, with zero coefficients now omitted. The 43 corpus guards and every other guard pass unchanged. Mutant M14 (v1: `xyPoly`'s fold) is retargeted to `xyTimesY` |

**Also in v2:**
- **U15 is proved in the draft from U14** (still `sorry`). This checks that U14's conclusion
  (`D`-stability, the realization, the source value, `x` algebraic, `(Bh R)⟮x⟯ = ⊤`) is what the
  library's `changeGen_adjoin_algebraic` and milestone 1's `checkTor_not_elementary` need. The
  only extra fact is `s ≠ 0`.
- **Measured again on today's library** (`origin/main` `d8aebdbb`; `Risch/Tor/` unchanged since
  milestone 1): milestone 1's `rischTor` answers all 43 route S cubics `notElementaryTor`, and
  both negative controls fail as they should (`SubstNeg_m` 43 of 43, `SubstNeg_h` 1 of 1).
  **None of the 43 is answered on `main`** (43 distinct ids, checked against `corpus/`).
- **Why now (the lead, 2026-11-21):** G5 over a number field had 12 non-torsion targets, exactly
  route S's problem B (`y² = −x⁴ + x² + 2`, `d = 1190`). Its other 33 targets are torsion cases.
  G5 over K is parked (`notes/2026-11-20-g5-status.md`).

### The check against the plan: both routes measured through Lean (2026-11-13)

**The lead's question.** The even-degree spike (`~/scratch/spike-evendeg/REPORT.md`) found the
poles' `x`-coordinates outside `ℚ(√d)`. Can milestone 2's place witnesses over `ℚ(√a, √b)` express
all 43 residue divisors? Checklist item 9 requires the answer to be measured through Lean.

**Route Q (biquadratic places): yes, for all 43.**
- **The test:** a scratch restatement of T4's `checkDivisor` over `BQ a b`
  (`~/scratch/adr20m2/BQPlaces.lean`), with places `(α, β, n)` in `BQ.mk4` coordinates. It runs
  stage 2a's `crOf` with a Hermite part, `checkCurve`, `checkSrcH`, `checkBQ`, the Bézout pair
  for `Dn`, `#places = deg Dn`, `Nodup`, `Dn(α) = 0`, `β² = P(α)`, `β ≠ 0`, and the residue
  equation.
- **The result:** **43 of 43** pass, in 8.9 s and 3.65 GB.
- **The negative controls:** a wrong `n`, one place dropped, and `a := 1` each fail **43 of 43**.
- **The fields:**
  - `a = sqf(u₀)` and `b = sqf(Q(u₀))`, where `u₀ = α²` is the pole of `D̃n(u)`;
  - they are exactly ADR 0021's table: A `(−35, −6)`, B `(−35, −34)`, C `(−35, 11)`, D
    `(−6, 10)`, E `(6, 34)`.
- **So route Q's witnesses are sufficient.** It would still need the quartic-to-Weierstrass map
  (Washington 2.17, *unverified*), BQ versions of T1–T4 and U4, the completed square, and
  Abel–Jacobi transported along the map.

**Route S (substitution): also 43 of 43, end to end, with milestone 1's code unchanged.**
- **The input data:** all 43 integrands have `A = 0`, `P(x) = Q(x²)` and `B(x) = B̃(x²)`
  (`~/scratch/adr20m2/subst.py`; `subst.json`).
- **The substitution:** `u = x²`, `w = x·y` give `w² = u·Q(u)`, a cubic, and
  `B(x)·y dx = B̃(u)·w/(2u) du`.
- **What it buys:**
  - the pole `u₀ = α²` is **rational**;
  - `w(u₀) = αβ ∈ ℚ(√d)`, with `d = sqf(u₀·Q(u₀)) = sqf(a·b)`;
  - so the residues lie in a **quadratic** field, with `d` equal to the spike's residue fields:
    210, 1190, −385, −15, 51.
- **The test:** milestone 1's own `rischTor` (on main, unchanged), applied to the 43
  Python-substituted cubics with Python-produced certificates (Hermite part `h ≠ 0`), answers
  `notElementaryTor` on **43 of 43** (`~/scratch/adr20m2/SubstCorpus.lean`; 9.1 s, 3.64 GB).
- **The negative controls:**
  - `m ↦ m + 1` in every certificate fails **43 of 43**;
  - `h ↦ 0` in the first certificate fails 1 of 1.
- **The certificates per problem:**

| problem | entries | cubic `u·Q(u)` | `d` | `(p, s, m)` |
|---|---|---|---|---|
| A | 9 | `u³ + 3u² + 2u` | 210 | (11, 1, 3) |
| B | 12 | `−u³ + u² + 2u` | 1190 | (29, 1, 7) |
| C | 11 | `u³ + 3u² + 4u` | −385 | (23, 11, 2) |
| D | 8 | `2u³ + 2u² + u` | −15 | (17, 6, 5) |
| E | 3 | `2u³ + 2u² + u` | 51 | (5, 1, 2) |

All primes are `≤ 29`, far below T7's `10⁴`.

**The lead's choice: route S.** It reuses milestone 1's U1–U11 over `ℚ(√d)`. It needs:
- no biquadratic constants (ADR 0021 stays useful for later);
- no quartic model, so no Washington map (an unverified source);
- no completed square, and no general-`a₁, a₃` kernel statement;
- no Abel–Jacobi transport.

What it adds is the change of generator. Route S covers only even quartics with `A = 0`, which
is all 43. A non-even quartic would need route Q or ADR 0023 in even degree; none is in the corpus.

### Decisions proposed (route S)

1. **The computed cubic** (rule 9c). The run computes `halve inp`:
   - `P₃ = u·Q(u)`, with `Q = halfRat P`;
   - the stored integrand `B' = B̃(u)/(2u)`, with `B̃ = halfRat B`, and `A' = 0`;
   - the source expression `xyTimesY B'`.

   It then checks:
   - `P = Q(x²)` and `B = B̃(x²)`, through G0's computable `subst` (so evenness is decided, not
     assumed);
   - `A = 0`;
   - stage 2a's `checkSrcH` on the quartic. (On the cubic it is identically true, by
     `rev_checkSrcH_halve`, and `checkTor` runs it; v2b drops it from `checkHalve`.)

   The certificate carries only witnesses: the quartic's Bézout pair and a milestone-1
   `TorCert` **for the computed cubic**.
2. **Milestone 1's `checkTor` decides**, signed off and unchanged, on `halve inp`.
3. **The transport, as a change of generator** (the lead's framing). **v2 (review M-1): cited from
   the shared library `Risch/ChangeGen.lean`** (namespace `Risch.ChangeGen`, on `main` since
   `9d667c2`, 2026-11-14), not restated:
   - **U13 is `changeGen_tower`**, the general theorem: for `s ≠ 0`, a `D`-stable
     `B ⊆ Scaled L s` and **any** elementary tower `T : ElementaryTower B (Scaled L s)`, an
     elementary integral of `f` over `L` (any constants) gives one of `g = s·f` over `B`. Proof: G2
     (`hasElementaryIntegral_scale_iff`, signed off and built), then `anyConstants_of_tower`. A tower,
     not one algebraic generator, so ADR 0022's trig route (a logarithm and radicals) is an instance
     too (the review's test cases).
   - **U12 is `descend_adjoin_algebraic`:** `anyConstants_of_tower` on the one-step tower
     `towerOfAlgebraic B [t]`. An `ElementaryTower` admits algebraic steps, so no trace or norm is
     needed, unlike ADR 0016's Q6, which split a sum of components.
   - **The one-generator instance** that U15 uses is `changeGen_adjoin_algebraic`: `changeGen_tower`
     on `towerOfAlgebraic B [t]`, with hypotheses `IsAlgebraic B t` and `B⟮t⟯ = ⊤`.
   - **The halving** is the instance `x̃ = x²`, `s = (2x)⁻¹`, `t = x`, `B = C⟮x², x·y⟯`.
   - These library statements carry no `CharZero C` or `IsAlgClosed C`; route S adds no hypothesis
     to them.
4. **The subfield's derivation is `restrictDifferential`** (ADR 0004 S6), used through `letI`.
   - `B` is not finite-dimensional over `C`, so Mathlib's instance does not apply (the "`letI`
     pitfall" does not arise).
   - `D`-stability comes from `adjoin_deriv_mem`, as in ADR 0016's `SqRealization.Bf_deriv` and
     `toB`, which U14's proof follows.
   - **No new `Differential` instance.**
5. **The entry point `rischTorH`.** It runs `rischTor` first and keeps every answer, then tries
   the halved certificate on its refusals. New code goes in `Risch/Tor/Half/`, with no edits to
   `Risch/Tor/*` (T4).

### Definitions for sign-off (Lean text: Appendix C)

| # | name | content |
|---|---|---|
| T8 | `polyOf`, `halfRat`, `xyTimesY` | `g̃` from the even-index coefficients of numerator and denominator (odd ones dropped; evenness is checked in T10); `g·y` as a source expression, `.mul (lvlXY g) .y` with ADR 0024's `Risch.Route.lvlXY` (v2, review I-2: v1's parallel `xyPoly` is dropped) |
| T9 | `halve` | the cubic problem `⟨x·Q, xyTimesY B', 0, B'⟩`, `Q = halfRat P`, `B' = halfRat B/(2x)`; computed |
| T10 | `checkHalve`, `TorHCert`, `checkHalf` | `checkSrcH inp`, `A = 0`, `subst (x²) (halfRat P) = P`, `subst (x²) (halfRat B) = B` (v2b: v2's `checkSrcH (halve inp)` dropped, re-review L-1); the witness (the quartic's curve part, milestone 1's `TorCert` for `halve inp`); `checkCurve inp ∧ checkHalve ∧ checkTor (halve inp)` |
| T11 | `TorHRefuse`, `TorHResult`, `rischTorH` | `base` (milestone 1's answer), `notElementaryTorH c h`, `refused` with the earlier reasons plus `noCertificate`, `checkFails`; `rischTor` first |
| T12 | `TorHResult.Holds` | `notElementaryTorH`: T7's meaning (no generator, no elementary integral with any constants); `base`: milestone 1's |
| — | `sqHom`, `sH`, `Bh` | helpers for the statements: `x ↦ x²` (G0's `substHom`; its side condition `1 ≤ degX (x²)` is `one_le_degX_sq`, proved from `degX`'s definition through `degX_eq`, with no kernel normalization: v2, review I-1), `s = (2x)⁻¹`, `B = C⟮x², x·y⟯ ⊆ Scaled L s` |

### Statements for sign-off (Appendix C)

| # | name | statement (informal) | stage |
|---|---|---|---|
| U12 | **cited (v2), for the general form only:** `Risch.ChangeGen.descend_adjoin_algebraic` | `B` a `D`-stable intermediate field of `M`, `M = B⟮t⟯`, `t` algebraic over `B`: an elementary integral (any constants) over `M` of `g ∈ B` is one over `B` (restricted derivation). On `main`; not for sign-off. Not on U15's path, which goes through `changeGen_tower` and `towerOfAlgebraic` (v2b, re-review nit) | — |
| U13 | **cited (v2):** `Risch.ChangeGen.changeGen_tower`, and its instance `changeGen_adjoin_algebraic` | the change of generator over any elementary tower `T : ElementaryTower B (Scaled L s)`: `s ≠ 0`, `B ⊆ Scaled L s` `D`-stable: `Elem_L(f) ⇒ Elem_B(s·f)` (G2, then `anyConstants_of_tower`). On `main`; not for sign-off | — |
| U14 | `halve_realization` | a checked halving makes `Bh R` `D`-stable and a realization of `halve inp` whose source value is `(2x)⁻¹` times the quartic's, with `Scaled L (2x)⁻¹ = B⟮x⟯`, `x` algebraic | S5 |
| U15 | `checkHalf_not_elementary` | a checked halved certificate excludes an elementary integral of the quartic's source, in every realization (U14, U13, milestone 1's `checkTor_not_elementary`). **v2: proved in the draft from U14** (about 20 lines), so U14's conclusion is checked to be what U15 needs | S5 |
| U16 | `rischTorH_sound` | every answer holds in every realization over `K`, for every producer | S6 |
| U17 | `rischTorH_base` | milestone 1's non-refused answers are kept | S6 |
| U18 | `rischTorH_refused_iff` | the halved step refuses exactly on no certificate or a failed check | S6 |
| U19 | `checkHalf_consistent` | never with a checked `integralLogK` (or stage 2a / ADR 0013 `integral`) on the quartic | S6 |
| U20 | `exists_realization_torH` | realizations of the quartic exist (ADR 0015's `exists_hypRealizationK`, via the curve part) | S6 |

**Proof sketches** (*our reading*):
- **U12, U13 (v2):** proved on `main` (`Risch/ChangeGen.lean`, lines 219 and 335–354). v1's
  sketches are superseded.
- **U14** (ADR 0016's `toB` as the template).
  - **`D`-stability** by `adjoin_deriv_mem`:
    - for `ev(subst (x²) g)`: `(2x)⁻¹ · ev(D(subst (x²) g)) = ev(subst (x²) (Dg))`, by
      `chain_rule0` with `(x²)′ = 2x`;
    - for `x·y`: `(2x)⁻¹·(x·y)′ = ev(subst (x²) (P₃′/(2P₃)))·(x·y)`, using `x·P′(x) = 2x²·Q′(x²)`.
  - **The realization:**
    - `ev' = of ∘ R.ev ∘ sqHom`, `y' = of (x·y)`;
    - `x_deriv`: `(2x)⁻¹·2x = 1`;
    - `rad`: `(xy)² = x²·Q(x²) = ev'(u·Q)`, from `subst (x²) Q = P`;
    - `const` and `constants` hold because `s ≠ 0`;
    - `gen` as in `toB`.
  - **The source value:** `R'.srcVal = ev'(B')·xy = B̃(x²)·xy/(2x²) = (2x)⁻¹·B·y = s·R.srcVal`,
    from `srcVal_eq` on both checked sources, `A = 0` and `subst (x²) B̃ = B`.
  - **`Scaled L s = B⟮x⟯`:**
    - `x² ∈ B`, so `x` is algebraic over `B`;
    - `y = (xy)/x ∈ B⟮x⟯`, and `R.gen` covers the rest.
- **U15 (v2: proved in the draft from U14).** From U14, `changeGen_adjoin_algebraic` (with `t = x`
  and U14's last two conjuncts) and milestone 1's `checkTor_not_elementary` applied to `R'`.
  `s = (2x)⁻¹ ≠ 0`: `x ≠ 0` from `x′ = 1`, and `2 ≠ 0` in `L` because `C → L` is injective and
  `C` has characteristic 0.
- **U16–U20** as U7–U11, with `rischTor` in place of `rischHypK`.

### Stages, timeboxes, stop triggers (route S)

| stage | content | Lean lines | timebox | risk |
|---|---|---|---|---|
| S5 | T8–T12 verbatim (`Risch/Tor/Half/Defs.lean`); U14, U15 (U15's proof from the draft). U12 and U13 are cited from `Risch/ChangeGen.lean`, with no new file for them (v2, M-1). **U14 (v2b, re-review I-1):** the source value through `toH_sound`, not `srcVal_eq` (which takes `checkCurve`); adopt the re-review's `rev_srcVal_arith`, `rev_rad_arith`, `rev_xderiv_arith`, `rev_stable_g`, `rev_stable_xy` (`~/scratch/review-adr20m2/v2/a/Rev.lean`), which prove U14's identities from `checkHalve` alone; `Bh R` is not ChangeGen's `imageField` (the extra generator `x·y`), so `imageField_stable` and `imageField_constants` are templates only | see below | 3 days | medium (U14's bookkeeping) |
| S6 | U16–U20; the producer (`scripts/tor_producer.py --half`, untrusted; Python 200–400, of which `subst.py` exists in scratch); the 43-entry corpus test; the statement check `Test/Adr20M2Statements.lean` with its negative control; the lemma map | see below | 2 days | low |
| **milestone 2** | | **≈ 695–1,560 calibrated** | **5 days** | (v1: 1,000–2,100; route Q: 1,300–3,000) |

**The estimate (v2, review L-4),** with the calibration of ADR 0038 amendment E (0.85 for new
code, 0.45 for a port of an existing pattern, 2× for a new bridge):

| piece | kind | raw | calibrated |
|---|---|---|---|
| T8–T12 (`checkHalve`, `halve`, `halfRat`, `TorHCert`, `checkHalf`) | new, 0.85 | 150–250 | 130–215 |
| U14 `halve_realization` (the change of generator's bookkeeping; ADR 0016's `toB` as template; T8 guards it) | new bridge, 2× | 150–400 | 300–800 |
| U15 (from U14, `changeGen_adjoin_algebraic`, `checkTor_not_elementary`; proved in the draft) | port, 0.45 | 50–100 | 25–45 |
| U16–U20 (run, soundness, provenance, consistency, existence via `exists_hypRealizationK`) | port, 0.45 | 150–350 | 70–160 |
| tests (Appendix D into `Test/`), statement check, lemma map | new, 0.85 | 200–400 | 170–340 |
| **total** | | **700–1,500** | **≈ 695–1,560** |

The review put S5 at 300–800 lines (U12 and U13 now cost nothing; `toB` is about 60 lines). The
table keeps U14 at the 2× bridge rate, because U14 is where route S's risk is. Python is not
counted.

**Merges:** S5, then S6, each at its milestone through `gate_merge.sh`.

**Stop triggers:**
- **T0–T7 as above**, with T4 extended: no edits to `Risch/Tor/*`, `Risch/G0/` (`Scaled`, `subst`),
  `Risch/DifferentialAlgebra/`, `Risch/ChangeGen.lean` or `Risch/Route/Norm.lean` (`lvlXY`).
- **T8 (new; S5):** stop with options if U14 exceeds 1,000 lines or 2 days. The options:
  1. route Q (its place witnesses are measured: 43 of 43, "The check against the plan");
  2. stop at milestone 1, with the quartics `refused`.

  v2 (review L-4): v1's option 1, "a realization built from `exists_hypRealizationK` and an
  embedding", is dropped. U15 must hold for **every** realization of the quartic, so an abstract
  cubic realization would still have to be embedded in `Scaled L s`, which is U14's work.
- **T6** applies to U14–U20 as to U1–U11.

### Pre-sign-off checklist (route S; re-run on draft v2, 2026-11-21)

#### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `inp` (`P`, `src`, `A`, `B`) | all | problem data (`A`, `B` checked against `src`) | — |
| `halve inp` | `checkHalve`, `checkTor` | — | computed from `inp` (T9): `x·halfRat P`, `xyTimesY B'`, `0`, `B'`; evenness checked through `subst` |
| `c.curve` (`s`, `t`) | `checkCurve inp` | witness (Bézout for the quartic `P`) | the identity |
| `c.tor` | `checkTor (halve inp)` | witness: milestone 1's, **for the computed cubic** | everything milestone 1 computes (rule 9c table above) |

No sub-problem is supplied: the cubic is `halve inp`, and `checkTor` reads only `halve inp` and
the witness.

#### 2. Degenerate settings (machine-checked: Appendix D; v2 rows marked)

| setting | outcome | test |
|---|---|---|
| `P` not even (`P + x`; `halfRat` drops the odd term, so the cubic and its certificate pass unchanged) | rejected (`subst` check) | forgery `iPodd` (3 guards) |
| `B` not even (`B + x`, same cubic) | rejected | forgery `iBodd` (3 guards) |
| a rational part `A = x` | rejected | `iAx` |
| the stored `B` not the source's | rejected | `iSrc` |
| a zero curve part | rejected | 1 guard |
| empty places, `e = 0`, `m = 0` (on the cubic) | rejected | 3 guards |
| another problem's certificate | rejected | 1 guard |
| `Q(0) = 0` (`P = x²(x² + 3)`, the cubic singular) | the halving checks pass; `checkHalf` rejected (no Bézout pair: `P` is not squarefree) | v2 (review L-3): 2 guards through `checkHalve` and `checkHalf` on the input (v1's guard read only `checkCurve` on the cubic) |
| v2 (L-3): `B = 0` (the zero integrand) | rejected (`checkTor`; certificate-independent, since `0` is elementary) | L-1's `i0` (§5); v2's repeat guard removed in v2b |
| v2 (L-3): `P = 0` | rejected | 1 guard |
| v2 (L-3): `P = x⁴` (`Q = u²`) | rejected | 1 guard |
| v2 (L-3): `P` not a polynomial (`1/(x⁴ + 1)`) | rejected | 1 guard |
| v2 (L-3): `B = x/x³` | normalized on construction to `1/x²`, so `halfRat` reads the reduced form | 1 guard |
| even `P` of degree 6 or 2 (the cubic of degree 4 or 2) | halving checks; `checkHalf` rejected | 2 guards |
| **a torsion divisor through the halving** (`√(x⁴ + 1)/(x² − 1)`: the cubic `u³ + u`, `S` of order 2 in `ℚ(√2)`) | the divisor checks; no `m < 13` certifies at `p = 7` or `p = 17` | 4 guards |
| **v2 (review L-2): order-3 torsion through the halving** (`1/((x² − 1)·√(x⁴ − x² − 1))`: the cubic `u³ − u² − u`, place `(1, i)`, `d = −1`; `3·S = O`, `S ≠ O`, so the chord-and-tangent multiples are exercised, not only `R ≠ O`) | `checkSrcH`, `checkHalve`, `checkCurve` and the divisor check pass; no `m < 13` certifies at `p = 5, 13, 17, 29` | 8 guards (the review's) |
| an odd-degree input (milestone 1's entry 44) | not halved; milestone 1's answer kept (`base`) | 2 guards |
| `s = 0` in U13 | excluded by `hs` (library); in U15, `x ≠ 0` from `x′ = 1` and `2 ≠ 0` in `L` (proved in the draft) | (statement; U15's proof) |
| characteristic `p`, zero derivation | not in scope: realizations are ADR 0011's (`CharZero C`, `x′ = 1`) | — |

**Wrong-certificate perturbation (v2b, re-review L-2; not a degenerate setting).** `4·P` (another
curve), with `B` and `cA` unchanged: rejected, 1 guard. It fails only because `cA` is the wrong
certificate: `cA`'s Bézout pair is `P`'s, and `cA.tor` is for the cubic `u·Q`, not `4u·Q`. With an
honest pair for `4P`, `checkCurve` and `checkHalve` pass (the re-review's conjunct vector
`[T, T, F]`), and the integrand on `y² = 4P` is non-elementary too. So an honest certificate for
it should be accepted, which S6's producer can check as an honest-input control.

**Statements more general than their call site (item 2).** U12 and U13 are general by design (the
lead's change-of-generator framing), and v2 cites them proved on `main`: U13 for any elementary
tower over any `D`-stable `B`; the call site is the one-step tower `[x]`. U14 holds for any checked halving, whatever `deg P`; the
degree-6 and degree-2 guards show the run still refuses those, through milestone 1's degree check.

#### 3. Honest-input controls

| exit | honest input that is not rejected |
|---|---|
| `notElementaryTorH` | the 43 quartic entries (43 guards on `rischTorH`) |
| `refused … noCertificate` | `trunH0 iA` |
| `refused … checkFails` | the 43 honest entries pass, so the exit is reached only by failing checks |
| `base` | milestone 1's entry 44 (`== "base"`) |

#### 4. No unstated signatures

Every stage has a stated lemma:
- S5: U14, U15 (U12, U13: cited library theorems, proved on `main`);
- S6: U16–U20.

The producer is untrusted.

#### 5. Path coverage

- **The branches of `rischTorH`:**
  - `rischTor`'s non-refused answers go to `base`, stated by U17;
  - its refusals reach `prodH`, and then `refused … noCertificate`, `notElementaryTorH` or
    `refused … checkFails`, stated by U16 and U18.
- **The path test:** `trunH iA cA` gives `notElementaryTorH` on Rubi 1.2.2.3:642,
  `√(x⁴ + 3x² + 2)/(5x² + 7)²`.
  - `rischHypK` refuses, and so does `rischTor` (it is offered `cA.tor`, which fails its degree
    check on the quartic).
  - `checkHalf` then runs every check, milestone 1's `checkTor` on the computed cubic included.
- **The README.** It makes no milestone-2 claim. Line 506 lists "divisors of infinite order (stage
  2b-3)" as a limit, to be updated at S6.

#### 6. Stand-ins

The 43 certificates come from the scratch producer (`~/scratch/adr20m2/substlib.py`,
`gen_tests.py`; untrusted). S6's producer regenerates them, and the guards are re-run.

#### 7. Failure-site table (route S)

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| the computed cubic is not the quartic's (`P` or `B` not even, a wrong `halve`) | a refutation of the wrong integrand | `halve_realization` |
| a rational part `A ≠ 0` ignored | the meaning about a different source | `halve_realization`, `checkHalf_not_elementary` |
| the subfield `C⟮x², xy⟯` not `D`-stable, or its derivation not the scaled one | no realization of the cubic | `halve_realization` |
| the scaled derivation does not carry elementary integrals | the transport fails | `checkHalf_not_elementary`, through `Risch.ChangeGen.changeGen_adjoin_algebraic` (v2: library) |
| the tower over `L` not elementary over the subfield | the transport fails | `checkHalf_not_elementary`, through `Risch.ChangeGen.changeGen_tower` and `Risch.ChangeGen.towerOfAlgebraic` (v2: library) |
| the cubic's certificate does not refute the cubic | false `notElementaryTorH` | `checkHalf_not_elementary` |
| a source with a generator answered | a meaning about the wrong integrand | `rischTorH_sound` |
| milestone 1's answers changed | a regression | `rischTorH_base` |
| a refusal hides an answerable input | silent refusals | `rischTorH_refused_iff` |
| `notElementaryTorH` and an `integral` answer together | inconsistency | `checkHalf_consistent` |
| realizations of the quartic do not exist | vacuous answers | `exists_realization_torH` |

The output of `check_failure_sites.py` is under "Commands run (route S, draft v2)". v2: the two
transport rows cite the library theorems that U15's proof uses, with U15 as the draft lemma (the
checker requires one draft lemma per row).

#### 8. Mutation table (`scripts/mutate_common.py`; draft v2b, signed off)

The spec is `notes/decisions/0020-m2-mutants.json`, a copy of `~/scratch/adr20m2/v2/mutants.json`
(v1's and v2's specs are in git history).
- **Proved helpers, `sorry`'d by the harness:** `one_le_degX_sq` (I-1) and U15
  `checkHalf_not_elementary`, which v2 proves from U14.
- **M5 is gone (v2b, re-review L-1).** v1 and v2 listed it as equivalent: it dropped `checkHalve`'s
  conjunct `checkSrcH (halve inp)`. v2b drops that conjunct from the definition, because it is
  identically true (`rev_checkSrcH_halve`). M4's pattern follows the shorter text. The other
  mutants keep their names, so the numbering skips 5.
- **M13 and M14 are retargeted** to v2's `xyTimesY` (I-2). v1's M14 mutated `xyPoly`'s fold, and
  `xyPoly` is gone; v2's M14 keeps only the numerator.
- **Run with `--strict-listings`** (the lead, 2026-11-21): no listing at all now, so none stale or
  orphan.

The command and its output (v2b):

```
$ nice -n 19 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 \
    python3 scripts/mutate_common.py ~/scratch/adr20m2/v2/mutants.json --root . --strict-listings
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (15.8 s, peak 5286 MB)
M1 checkHalve: no checkSrcH inp: 2 #guard failures, 0 other errors -> caught
M2 checkHalve: no A = 0: 1 #guard failures, 0 other errors -> caught
M3 checkHalve: no P even: 2 #guard failures, 0 other errors -> caught
M4 checkHalve: no B even: 2 #guard failures, 0 other errors -> caught
M6 checkHalf: no quartic curve: 1 #guard failures, 0 other errors -> caught
M7 checkHalf: no checkHalve: 5 #guard failures, 0 other errors -> caught
M8 checkHalf: no checkTor: 10 #guard failures, 0 other errors -> caught
M9 halve: B~ without 1/(2u): 55 #guard failures, 0 other errors -> caught
M10 halve: Q in place of u Q: 56 #guard failures, 0 other errors -> caught
M11 halfRat: index i, not 2i: 63 #guard failures, 0 other errors -> caught
M12 rischTorH: no certificate answers checkFails: 1 #guard failures, 0 other errors -> caught
M13 xyTimesY: no y: 52 #guard failures, 0 other errors -> caught
M14 xyTimesY: the numerator only (v2: lvlXY replaces xyPoly): 52 #guard failures, 0 other errors -> caught
M15 halfRat: denominator from the numerator: 65 #guard failures, 0 other errors -> caught
M16 rischTorH: base answers dropped to the halved step: 1 #guard failures, 0 other errors -> caught
summary: 15 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

v2's run (15 caught, M5 equivalent, exit 0; the re-review reproduced every verdict line) is in
git history at `1d585e20`.

**Statement-level controls (v2, review L-1).** Which statement each soundness-critical mutant
would make false, with the concrete witness. Each witness is a permanent guard in Appendix D §5, and
each passes every other conjunct of `checkHalf` (guarded):

| mutant | statement made false | witness (Appendix D) |
|---|---|---|
| M1 (no `checkSrcH inp`), M7 (no `checkHalve`) | U16 (T12's `hasGen = false`) | `iG := ⟨iA.P, .add iA.src (.mul (.rat 0) (.gen 0)), 0, iA.B⟩`: `hasGen = true`; `checkCurve`, `A = 0`, both evenness checks and `checkTor (halve iG)` pass (the guard also checks `checkSrcH (halve iG)`, true for every input). M1 is now caught by 2 guards (v1: 1) |
| M8 (no `checkTor`) | U16 (`¬ Elem` is false for `srcVal = 0`) | `i0 := ⟨iA.P, .rat 0, 0, 0⟩`: `checkCurve` and `checkHalve` pass |
| M2 (no `A = 0`) | U14's source-value conjunct only | `iAx`. Not U15 or U16: `A ∈ ℚ(x)` always has an elementary integral, so `A + B·y` is elementary iff `B·y` is (the review's argument) |
| M3, M4 (no evenness) | U14 | caught by `iPodd`, `iBodd`. No U15 witness is known; for M4, the automorphism `x ↦ −x` shows the odd part of `B` cannot make a non-elementary `B_e·y` elementary (the review's argument) |

#### 9. Corpus reach (through the Lean entry points)

- **43 of 43** quartic entries answer `notElementaryTorH` through the draft's `rischTorH`, on
  Appendix D's 43 guards (v2: re-run on `origin/main` `d8aebdbb`, with `xyTimesY` through `lvlXY`).
- **The same 43 cubics** answer `notElementaryTor` through milestone 1's library `rischTor`
  (`SubstCorpus.lean`).
- Every new answer is a presumed → proved `notElementary` on a Rubi-special entry, so **no
  integral ↔ notElementary flip** (rule 14).

### Commands run (route S, draft v2b, at sign-off, 2026-11-21)

Same worktree and caps as v2's below.
- **The draft and its tests (v2b):** `Compiled.lean` as below: exit 0, no errors, 6 `sorry`
  warnings (U14, U16–U20), 99 guards; 16.1 s, 4.60 GB.
- **Mutation (v2b):** the command and output under "8. Mutation table": 15 caught, exit 0. BASE
  15.8 s, peak 5,286 MB.
- **The failure-site check:** the same command as below on v2b's draft: `failure-site check passed
  (11 rows)`, exit 0.
- **The review note's copy:** checked by script: the text between the note's separators is
  byte-identical to `~/scratch/review-adr20m2/REPORT.md` (SHA-256 prefix `a39facac4276a749`).

### Commands run (route S, draft v2, 2026-11-21)

In worktree `~/scratch/wt-adr20m2-v2b` (branch `adr20-m2-v2-draft`, from `origin/main`
`d8aebdbb`; `.lake/build` copied from the amendment B build worktree, then `lake build Risch`:
`Build completed successfully (4836 jobs)`). Every Lean run was under `nice -n 19 systemd-run
--user --scope -p MemoryMax=16G -p MemorySwapMax=0`.
- **The draft and its tests:** `cat Draft.lean TestsBody.lean <#print axioms lines> >
  Compiled.lean; /usr/bin/time -f '%e s %M KB' lake env lean ~/scratch/adr20m2/v2/Compiled.lean`:
  exit 0, no errors, 6 `sorry` warnings (U14, U16–U20), 100 guards; 16.8 s, 4.60 GB.
  - The `#check`s of `Risch.ChangeGen.changeGen_tower`, `descend_adjoin_algebraic`,
    `changeGen_adjoin_algebraic` and `Risch.Route.lvlXY` resolve.
  - Axioms: `one_le_degX_sq`, `sqHom`, `checkHalf`, `halve` and `rischTorH` use
    `[propext, Classical.choice, Quot.sound]`. `checkHalf_not_elementary` adds `sorryAx`, through
    U14 only.
- **Mutation:** the command and output under "8. Mutation table": exit 0. BASE 16.0 s, peak
  5,286 MB.
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0020-torsion-genus1-reduction.md --section "7. Failure-site table (route S)"
  --draft ~/scratch/adr20m2/v2/Draft.lean`: `failure-site check passed (11 rows)`, exit 0. Its
  negative controls (copies in `~/scratch/adr20m2/v2/adr/`):
  - `AdrNeg1.md` cites `Risch.ChangeGen.changeGen_adjoin_algebraic_bogus`: exit 1, `undeclared`;
  - `AdrNeg2.md` drops the draft lemma from the `changeGen_tower` row: exit 1, `names no
    theorem/lemma of the draft`.
- **Route S against the library:** `lake env lean ~/scratch/spike-routeS/{SubstCorpus,SubstNeg_m,SubstNeg_h}.lean`
  (2026-11-21, on the amendment B build, `Risch/Tor/` unchanged): 0 / 43 / 1 error lines, 9.5 s,
  4.49 GB each. `~/scratch/adr20m2/SubstCorpus.lean` with its corrected header (L-4): 0 errors on
  `d8aebdbb`.
- **New against `main`:** the 43 ids, against a copy of `origin/main:corpus/` (84 files) with the
  data spike's `newcheck.py` index. 0 of 43 are answered. The controls pass: 1.1.2.2:1179 is found
  answered, and a fake id is absent.

### Commands run (route S, 2026-11-13) (v1)

- **Build:** `lake build Risch` on `origin/main` `d15dca6`: success.
- **Route S, against the library:** `lake env lean ~/scratch/adr20m2/SubstCorpus.lean` (43
  guards): no errors, 9.09 s, 3.64 GB.
  - Negative controls: `SubstNeg_m` fails 43 of 43, and `SubstNeg_h` fails 1.
- **Route Q's places:** `lake env lean ~/scratch/adr20m2/BQPlacesAll.lean` (43 guards): no errors,
  8.88 s, 3.65 GB.
  - Negative controls `BQNeg_n`, `BQNeg_count` and `BQNeg_asq`: each fails 43 of 43.
- **The draft and its tests:** `cat Draft.lean TestsBody.lean > Compiled.lean; /usr/bin/time -f
  '%e s %M KB' lake env lean Compiled.lean`. No errors, 9 `sorry` warnings (U12–U20), 78 guards;
  12.54 s, 3.68 GB.
- **Mutation:** `python3 scripts/mutate_common.py ~/scratch/adr20m2/mutants.json --root .`
  (output above).
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0020-torsion-genus1-reduction.md --section "7. Failure-site table (route S)"
  --draft ~/scratch/adr20m2/Draft.lean`: `failure-site check passed (11 rows)`, exit 0. Negative control
  (`~/scratch/adr20m2/AdrMut.md`, the U13 row citing `hasElementaryIntegral_changeGen_bogus`): exit 1.
- **Untrusted Python:** `subst.py`, `places_bq.py`, `gen_tests.py` and `torsion_search.py` in
  `~/scratch/adr20m2/` (sympy).

## Build record: milestone 2 (route S, 2026-11-21)

Branch `adr20m2-build` (worktree `~/scratch/wt-adr20m2-build`, from `origin/main` `d95da1da`, the
sign-off merge). One commit per stage piece; nothing merged yet.

**S5:**
- **T8–T12 and the statement helpers** (`Risch/Tor/Half/Defs.lean`, 142 lines): Appendix C's text,
  verbatim.
- **U14's identities in `L`** (`Risch/Tor/Half/Arith.lean`, 155 lines): the re-review's five lemmas,
  adopted (re-review I-1), adapted to v2b's four-conjunct `checkHalve` and renamed
  (`rev_srcVal_arith` → `halve_srcVal_arith`, and so on; the file's header maps the names). The
  source value goes through `toH_sound`, not `srcVal_eq`. Also `checkSrcH_halve` (the re-review's
  `rev_checkSrcH_halve`), `XYExpr.eval_map`, `sH_ne_zero`.
- **U14 `halve_realization` and U15 `checkHalf_not_elementary`** (`Risch/Tor/Half/Realize.lean`,
  206 lines). U14:
  - `D`-stability by `adjoin_deriv_mem`;
  - `toBh`, the realization, with `x_deriv`, `rad`, `const`, `constants` and `gen` as in ADR 0016's
    `toB`;
  - the source value through `XYExpr.eval_map`;
  - `x` algebraic over `Bh R` as a root of `T² − x²`;
  - `(Bh R)⟮x⟯ = ⊤` through `Risch.Route.ev_mem` and `y = (x·y)/x`.

  U15 is the draft's proof, unchanged. **T8 did not fire:** U14 took about 150 lines and well under
  a day, against T8's 1,000 lines or 2 days.

**S6:**
- **U16–U20** (`Risch/Tor/Half/Run.lean`, 105 lines): milestone 1's U7–U11 proofs, ported.
- **The producer** `scripts/tor_producer.py --half` (untrusted; 227 lines added). It pins the 43
  entries by Rubi file and line. `--half --selftest` checks:
  - 43 certificates produced, each `m` minimal at its prime;
  - the five residue fields (`d = −385, −15, 51, 210, 1190`);
  - 5 out-of-class inputs refused (`P` not even, `B` not even, `A ≠ 0`, a cubic, degree 6);
  - Appendix D's order-2 torsion divisor refused;
  - a wrong `m` rejected.

  Result: 0 failures. Milestone 1's `--selftest` is unchanged: 0 failures.
- **`Test/TorHalfCorpus.lean`** (generated, 43 guards): **43 of 43 `notElementaryTorH`**; 13.6 s,
  4.55 GB. Negative control `m ↦ m + 1` in every certificate: 43 of 43 guards fail. This replaces
  Appendix D §1's scratch certificates (checklist item 6, stand-ins).
- **`Test/TorHalfChecks.lean`** (57 guards, all pass; 5.6 s, 4.53 GB): Appendix D §2–§7 against
  the library, plus §8, `checkSrcH_halve` as a permanent test (re-review L-1).
- **The statement check** `Test/Adr20M2Statements.lean` (2.9 s, 3.43 GB):
  - U14–U20 verbatim, each with `type_of%` `rfl` and `#same_binders`;
  - T8–T12 (with the three `TorHResult.Holds` cases) and `sqHom`, `sH`, `Bh` pinned to their bodies
    by `rfl`.

  Its negative control `scripts/test_adr20m2_statements.py`: 2 positive and 16 negative controls,
  passed. It is wired into `fullsuite.sh` (with `--half --selftest`) and `ci.yml`. **Trust base:
  signed off by the lead (2026-11-21):** "Signed off: Test/Adr20M2Statements.lean and
  scripts/test_adr20m2_statements.py (869f9091), the fullsuite.sh and ci.yml wiring (84c966c9),
  lemma-map row RISCH-0020-1 (6ccfce07). Run gate_merge.sh adr20m2-build."
- **Lemma map:** RISCH-0020-1. The README's stage 2b-3 section is updated.

**Size:** 608 lines in `Risch/Tor/Half/`, plus 373 lines of hand-written tests and statement check
(and the generated corpus file). The calibrated estimate was ≈ 695–1,560.

**Rule 14:** every new answer is `notElementaryTorH` on a Rubi-special entry (the producer checks
each against Rubi), so there is no `integral` ↔ `notElementary` flip, and no existing answer changes
(`rischTorH_base`).

**Commands run:**

| command | result |
|---|---|
| `lake build Risch` (capped, nice 19) | `Build completed successfully (4843 jobs)` |
| `scripts/check_axioms.sh` | `axiom audit passed (24445 declarations, 25 CompPoly bridge declarations)`; U14–U20 and `checkSrcH_halve` use `[propext, Classical.choice, Quot.sound]` |
| `scripts/ci_local/preflight.sh` | `preflight: passed` |
| `python3 scripts/check_lemma_map.py` | passed (314 proved rows, 818 signed-off statements checked) |
| `~/venvs/risch/bin/python -I scripts/tor_producer.py --half --selftest` | 0 failures |
| `~/venvs/risch/bin/python -I scripts/tor_producer.py --selftest` | 0 failures |
| `lake env lean Test/TorHalfCorpus.lean`, `Test/TorHalfChecks.lean`, `Test/Adr20M2Statements.lean` | 0 errors each; 43, 57 guards |
| the corpus with `m ↦ m + 1` (`~/scratch/adr20m2/v2/TorHalfCorpusNeg_m.lean`) | 43 guard failures |
| `python3 scripts/test_adr20m2_statements.py` | passed (2 positive, 16 negative controls) |
| after the `ci.yml` change: `scripts/test_ci_local.sh`, `test_docs_only.sh`, `test_gate_merge.sh`, `test_preflight.sh` | all four: `all cases ok` |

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

## Appendix C: milestone 2's Lean draft (`~/scratch/adr20m2/v2/Draft.lean`, verbatim; route S, draft v2b, signed off 2026-11-21)

v1's text (`~/scratch/adr20m2/Draft.lean`) is at `fd12706`, and v2's at `1d585e20`, in git history.

```lean
import Risch

/-!
# ADR 0020 milestone 2 draft v2 (route S): the quartics through `u = x²`

**Draft for sign-off; statements are `sorry`.** The class: `y² = P`, `P(x) = Q(x²)` with
`deg P = 4`, integrand `B·y` with `B(x) = B̃(x²)` (even) and no rational part (`A = 0`). With
`u = x²` and `w = x·y`,

  `B(x)·y dx = B̃(u)·w/(2u) du`,  `w² = u·Q(u)` (a cubic).

The run **computes** the cubic problem `halve inp` (rule 9c) and runs milestone 1's signed-off
`checkTor` on it, with a milestone-1 certificate for the cubic. Soundness (U15) moves an
elementary integral of the quartic's integrand to one of the cubic's, by the **change of
generator** `x ↦ x̃ = x²` (U13): G2's scaled derivation `(2x)⁻¹·D` (`Scaled`, signed off), then the
subfield `B = C⟮x², x·y⟯` with `restrictDifferential` (ADR 0004 S6), over which `L = B(x)` is
algebraic, so the elementary tower descends along the one-step tower `[x]`. Milestone 1's
`checkTor_not_elementary` on that realization (U14) gives the contradiction.

New: T8–T12 (definitions), U14–U20 (statements). v2 (review M-1): U12 and U13 are no longer new
statements. Both are cited from the shared library `Risch/ChangeGen.lean` (on `main` since
`9d667c2`): U12 is `Risch.ChangeGen.descend_adjoin_algebraic` (`anyConstants_of_tower` on the
one-step tower `towerOfAlgebraic B [t]`), and U13 is `Risch.ChangeGen.changeGen_tower` (the
review's text) with its one-generator instance `Risch.ChangeGen.changeGen_adjoin_algebraic`, which
U15 uses. v2 (review I-2): the cubic's source uses ADR 0024's `Risch.Route.lvlXY` (on `main`) in
place of a parallel `xyPoly`. Milestone 1's T1–T7 and U1–U11 are unchanged and not edited (T4).
-/

universe u

/-! ## U12, U13 (v2): cited, not restated

The library statements (`Risch/ChangeGen.lean`, namespace `Risch.ChangeGen`), checked here so a
rename on `main` breaks the draft: -/

#check @Risch.ChangeGen.changeGen_tower
#check @Risch.ChangeGen.descend_adjoin_algebraic
#check @Risch.ChangeGen.changeGen_adjoin_algebraic
#check @Risch.Route.lvlXY

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

local notation "X" => Lvl.x 0

/-! ## T8: halving an even rational function (computed by the run) -/

/-- **T8.** `Σ cᵢ xⁱ` from a coefficient function, up to degree `n`. -/
def polyOf (c : ℕ → ℚ) (n : ℕ) : Lvl 0 :=
  ((List.range (n + 1)).map fun i => (c i : Lvl 0) * X ^ i).sum

/-- **T8.** `g̃` with `g(x) = g̃(x²)` when `g` is even: the even-index coefficients of the
numerator and of the denominator, halved in degree. (Odd-index coefficients are dropped; the
check `subst (x²) g̃ = g` in `checkHalve` decides evenness.) -/
def halfRat (g : Lvl 0) : Lvl 0 :=
  polyOf (fun i => pcoeff g (2 * i)) (pdeg g / 2) / polyOf (fun i => dcoeff g (2 * i)) (ddeg g / 2)

/-- **T8.** The source expression `g·y` of a level-0 element `g`: `g`'s reduced numerator over its
denominator, as ADR 0024's `Risch.Route.lvlXY` (v2, review I-2: shared, not a parallel
`xyPoly`). -/
def xyTimesY (g : Lvl 0) : XYExpr :=
  .mul (Risch.Route.lvlXY g) .y

/-! ## T9: the cubic problem `halve inp` (computed) -/

/-- **T9.** The cubic `u·Q(u)` and its integrand `B̃(u)/(2u) · w`. -/
def halve (inp : HypInput) : HypInput :=
  let B' := halfRat inp.B / (2 * X)
  ⟨X * halfRat inp.P, xyTimesY B', 0, B'⟩

/-! ## T10: the checks and the certificate -/

/-- **T10.** The quartic is halved exactly: the source is the stored `A + B·y` with `A = 0`,
`P = Q(x²)` and `B = B̃(x²)` (decided through G0's computable `subst`). (v2b, re-review L-1: v2's
conjunct `checkSrcH (halve inp)` is dropped; it is identically true, `rev_checkSrcH_halve`, through
`toH_lvlXY`, and `checkTor (halve inp)` runs it anyway.) -/
def checkHalve (inp : HypInput) : Bool :=
  checkSrcH inp && decide (inp.A = 0) &&
  decide (subst (X ^ 2) (halfRat inp.P) = inp.P) &&
  decide (subst (X ^ 2) (halfRat inp.B) = inp.B)

/-- **T10.** The witness: the quartic's curve part (stage 2a's Bézout pair for `P`; for
non-vacuity and consistency only), and milestone 1's certificate **for the computed cubic**
`halve inp` (rule 9c: the sub-problem is computed by the run, never supplied). -/
structure TorHCert where
  curve : HypCert
  tor : TorCert

/-- **T10.** The check: the quartic's curve, the halving, and milestone 1's `checkTor` (T4,
signed off, unchanged) on `halve inp`. -/
def checkHalf (inp : HypInput) (c : TorHCert) : Bool :=
  checkCurve inp c.curve && checkHalve inp && checkTor (halve inp) c.tor

/-! ## T11: the answer and the run -/

/-- **T11.** Why the halved step refused (it claims nothing). -/
inductive TorHRefuse where
  | noCertificate
  | checkFails
  deriving DecidableEq, Repr

/-- **T11.** The answer: milestone 1's when it gives one; else `notElementaryTorH` from a checked
halved certificate; else a refusal. -/
inductive TorHResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : TorResult K inp)
  | notElementaryTorH (c : TorHCert) (h : checkHalf inp c = true)
  | refused (why : HypRefuse) (whyLog : HypLogRefuse) (whyK : HypKRefuse) (whyT : TorRefuse)
      (whyH : TorHRefuse)

/-- **T11.** The run: milestone 1's `rischTor` first (unchanged), then the halved certificate on
its refusals. -/
def rischTorH {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodH : HypInput → Option TorHCert) (inp : HypInput) : TorHResult K inp :=
  match rischTor prodA prodL prodK prodT inp with
  | .refused why whyLog whyK whyT =>
    match prodH inp with
    | none => .refused why whyLog whyK whyT .noCertificate
    | some c =>
      if h : checkHalf inp c = true then .notElementaryTorH c h
      else .refused why whyLog whyK whyT .checkFails
  | r => .base r

/-! ## T12: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **T12.** What an answer means: milestone 1's for its answers; for `notElementaryTorH`, T7's
`notElementaryTor` meaning (no generator, no elementary integral with any constants). -/
def TorHResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : TorHResult K inp → Prop
  | .base r => r.Holds R
  | .notElementaryTorH .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## Helpers for the statements (definitions of the realization on the subfield) -/

/-- `x²` has positive degree (v2, review I-1: from `degX`'s definition through `degX_eq`, so no
kernel normalization of `X ^ 2`). -/
theorem one_le_degX_sq : 1 ≤ degX (X ^ 2) := by
  rw [degX_eq, map_pow, toR0_x, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap]
  simp

/-- `x ↦ x²` on level 0 (G0's `substHom`). -/
noncomputable def sqHom : Lvl 0 →+* Lvl 0 := substHom (X ^ 2) one_le_degX_sq

/-- The scale `s = (2x)⁻¹`, so that `x̃ = x²` has derivative `1` in `Scaled L s`. -/
noncomputable def sH {inp : HypInput} (R : HypRealization inp C L) : L :=
  (2 * R.ev X)⁻¹

/-- `B = C⟮x², x·y⟯ ⊆ Scaled L s`. -/
noncomputable def Bh {inp : HypInput} (R : HypRealization inp C L) :
    IntermediateField C (Scaled L (sH R)) :=
  IntermediateField.adjoin C
    (Set.range (fun g => Scaled.of (R.ev (sqHom g))) ∪ {Scaled.of (R.ev X * R.y)})

/-! ## Statements -/

section Statements

/-! U12, U13 (v2, review M-1): cited from `Risch/ChangeGen.lean`. U15 applies
`Risch.ChangeGen.changeGen_adjoin_algebraic` (`changeGen_tower` on `towerOfAlgebraic (Bh R) [x]`)
to U14's realization, with `t = x`; `x` algebraic over `Bh R` and `(Bh R)⟮x⟯ = ⊤` are U14's last
two conjuncts. -/

/-- **U14 (the cubic's realization).** For a checked halving, `B = C⟮x², x·y⟯ ⊆ Scaled L (2x)⁻¹`
is `D`-stable and is a realization of the computed cubic `halve inp` (`x̃ = x²`, `ỹ = x·y`), whose
source value is `(2x)⁻¹` times the quartic's; and `Scaled L (2x)⁻¹ = B⟮x⟯` with `x` algebraic
over `B`. -/
theorem halve_realization {inp : HypInput} (hh : checkHalve inp = true)
    (R : HypRealization inp C L) :
    ∃ hB : ∀ z ∈ (Bh R), z′ ∈ (Bh R),
      letI := restrictDifferential (Bh R) hB
      ∃ R' : HypRealization (halve inp) C (Bh R),
        ((R'.srcVal : (Bh R)) : Scaled L (sH R)) = Scaled.of ((sH R) * R.srcVal) ∧
        IsAlgebraic (Bh R) (Scaled.of (R.ev X) : Scaled L (sH R)) ∧
        IntermediateField.adjoin (Bh R) {(Scaled.of (R.ev X) : Scaled L (sH R))} = ⊤ := by
  sorry

/-- **U15.** A checked halved certificate excludes an elementary integral of the quartic's source
(any constants), in every realization: U14, U13 (`changeGen_tower` with the one-step tower `[x]`
over `Bh R`: `Risch.ChangeGen.changeGen_adjoin_algebraic`), then milestone 1's
`checkTor_not_elementary` on the cubic's realization. v2: proved here from U14 (still `sorry`), as
a check that U14's conclusion is what U15 needs. -/
theorem checkHalf_not_elementary {inp : HypInput} {c : TorHCert} (h : checkHalf inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  intro he
  simp only [checkHalf, Bool.and_eq_true] at h
  obtain ⟨⟨-, hh⟩, ht⟩ := h
  obtain ⟨hB, R', hsrc, halg, htop⟩ := halve_realization hh R
  let _ := restrictDifferential (Bh R) hB
  have hx : R.ev X ≠ 0 := by
    intro h0
    have := R.x_deriv
    rw [h0] at this
    simp at this
  have h2 : (2 : L) ≠ 0 := by
    intro h0
    apply (two_ne_zero : (2 : C) ≠ 0)
    apply (algebraMap C L).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hs : sH R ≠ 0 := inv_ne_zero (mul_ne_zero h2 hx)
  exact checkTor_not_elementary ht R'
    (Risch.ChangeGen.changeGen_adjoin_algebraic hs (Bh R) hB halg htop R'.srcVal hsrc he)

open Classical in
/-- **U16 (soundness).** Every answer holds in every realization over `K`, for every producer. -/
theorem rischTorH_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodH : HypInput → Option TorHCert) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischTorH prodA prodL prodK prodT prodH inp).Holds R := by
  sorry

/-- **U17 (the base answers are kept).** -/
theorem rischTorH_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodH : HypInput → Option TorHCert) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hnr : ∀ a b c d, r ≠ .refused a b c d) :
    rischTorH prodA prodL prodK prodT prodH inp = .base r := by
  sorry

/-- **U18 (refusals).** The halved step refuses exactly when there is no certificate, or its
check fails. -/
theorem rischTorH_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodH : HypInput → Option TorHCert) (inp : HypInput)
    {a b c d} (hr : rischTor prodA prodL prodK prodT inp = .refused a b c d) :
    (rischTorH prodA prodL prodK prodT prodH inp = .refused a b c d .noCertificate ↔
      prodH inp = none) ∧
    (∀ t, prodH inp = some t →
      (rischTorH prodA prodL prodK prodT prodH inp = .refused a b c d .checkFails ↔
        checkHalf inp t = false)) := by
  sorry

/-- **U19 (consistency).** A checked halved certificate never coexists with a checked `integral`
answer of stage 2a, ADR 0013 or ADR 0015 on the quartic (`K = ℚ(√d')`), in a realization. -/
theorem checkHalf_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}
    (h : checkHalf inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  sorry

/-- **U20 (non-vacuity).** Realizations over `K` of the quartic exist for a checked halved
certificate (ADR 0015's `exists_hypRealizationK`, through the certificate's curve part). -/
theorem exists_realization_torH [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}
    (h : checkHalf inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  sorry

end Statements

end Risch.Tor
```

## Appendix D: milestone 2's tests (`~/scratch/adr20m2/v2/Tests.lean`, verbatim; draft v2b; compiled appended to Appendix C)

v2 added sections 5–7 (22 guards: the review's L-1, L-2 and L-3) to v1's 78; v2b removes one
duplicate (99 guards).

```lean
import Risch
-- (the draft is prepended by the harness)

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor

local notation "X" => Lvl.x 0

def thkind {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    TorHResult K i → String
  | .base _ => "base"
  | .notElementaryTorH .. => "notElementaryTorH"
  | .refused _ _ _ w h => s!"refused {repr w} {repr h}"

/-- `rischTorH` with no other certificate; `ct` is offered to milestone 1's `prodT` too. -/
def trunH (i : HypInput) (c : TorHCert) : String :=
  thkind (rischTorH (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some c.tor) (fun _ => some c) i)

def trunH0 (i : HypInput) : String :=
  thkind (rischTorH (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => none) (fun _ => none) i)

/-! ## 1. The corpus: the 43 quartic entries (honest inputs; the end-to-end path) -/

-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:642  sqrt(x**4 + 3*x**2 + 2)/(5*x**2 + 7)**2   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 4 + (70 : Lvl 0) * X ^ 2 + (49 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((1 : Lvl 0)) / ((70 : Lvl 0) * X ^ 1 + (98 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (1/29400 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:643  sqrt(x**4 + 3*x**2 + 2)/(5*x**2 + 7)**3   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 6 + (525 : Lvl 0) * X ^ 4 + (735 : Lvl 0) * X ^ 2 + (343 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((55 : Lvl 0) * X ^ 1 + (161 : Lvl 0)) / ((58800 : Lvl 0) * X ^ 2 + (164640 : Lvl 0) * X ^ 1 + (115248 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (1201/4939200 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:650  (x**4 + 3*x**2 + 2)**(3/2)/(5*x**2 + 7)   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.pow .y 3) (.inv (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((5 : Lvl 0) * X ^ 2 + (7 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (3/4375 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:663  1/((5*x**2 + 7)*sqrt(x**4 + 3*x**2 + 2))   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 6 + (22 : Lvl 0) * X ^ 4 + (31 : Lvl 0) * X ^ 2 + (14 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (1/84 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:664  1/((5*x**2 + 7)**2*sqrt(x**4 + 3*x**2 + 2))   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 8 + (145 : Lvl 0) * X ^ 6 + (309 : Lvl 0) * X ^ 4 + (287 : Lvl 0) * X ^ 2 + (98 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((-25 : Lvl 0)) / ((420 : Lvl 0) * X ^ 1 + (588 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (13/7056 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:665  1/((5*x**2 + 7)**3*sqrt(x**4 + 3*x**2 + 2))   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 10 + (900 : Lvl 0) * X ^ 8 + (2560 : Lvl 0) * X ^ 6 + (3598 : Lvl 0) * X ^ 4 + (2499 : Lvl 0) * X ^ 2 + (686 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((-1625 : Lvl 0) * X ^ 1 + (-2975 : Lvl 0)) / ((117600 : Lvl 0) * X ^ 2 + (329280 : Lvl 0) * X ^ 1 + (230496 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (505/395136 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:675  1/((5*x**2 + 7)**2*(x**4 + 3*x**2 + 2)**(3/2))   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 12 + (220 : Lvl 0) * X ^ 10 + (794 : Lvl 0) * X ^ 8 + (1504 : Lvl 0) * X ^ 6 + (1577 : Lvl 0) * X ^ 4 + (868 : Lvl 0) * X ^ 2 + (196 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((465 : Lvl 0) * X ^ 2 + (1451 : Lvl 0) * X ^ 1 + (1070 : Lvl 0)) / ((840 : Lvl 0) * X ^ 3 + (3696 : Lvl 0) * X ^ 2 + (5208 : Lvl 0) * X ^ 1 + (2352 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (25/1568 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:676  1/((5*x**2 + 7)**3*(x**4 + 3*x**2 + 2)**(3/2))   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 14 + (1275 : Lvl 0) * X ^ 12 + (5510 : Lvl 0) * X ^ 10 + (13078 : Lvl 0) * X ^ 8 + (18413 : Lvl 0) * X ^ 6 + (15379 : Lvl 0) * X ^ 4 + (7056 : Lvl 0) * X ^ 2 + (1372 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((144925 : Lvl 0) * X ^ 3 + (698290 : Lvl 0) * X ^ 2 + (1089803 : Lvl 0) * X ^ 1 + (550550 : Lvl 0)) / ((705600 : Lvl 0) * X ^ 4 + (4092480 : Lvl 0) * X ^ 3 + (8721216 : Lvl 0) * X ^ 2 + (8100288 : Lvl 0) * X ^ 1 + (2765952 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (38525/2370816 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:692  sqrt(-x**4 + x**2 + 2)/(5*x**2 + 7)   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul .y (.inv (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 2 + (7 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (1/350 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:693  sqrt(-x**4 + x**2 + 2)/(5*x**2 + 7)**2   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 4 + (70 : Lvl 0) * X ^ 2 + (49 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((1 : Lvl 0)) / ((70 : Lvl 0) * X ^ 1 + (98 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (99/166600 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:694  sqrt(-x**4 + x**2 + 2)/(5*x**2 + 7)**3   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 6 + (525 : Lvl 0) * X ^ 4 + (735 : Lvl 0) * X ^ 2 + (343 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((-155 : Lvl 0) * X ^ 1 + (259 : Lvl 0)) / ((333200 : Lvl 0) * X ^ 2 + (932960 : Lvl 0) * X ^ 1 + (653072 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (16601/158603200 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:702  (-x**4 + x**2 + 2)**(3/2)/(5*x**2 + 7)   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.pow .y 3) (.inv (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))))), ((0 : Lvl 0)), (((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((5 : Lvl 0) * X ^ 2 + (7 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (17/4375 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:703  (-x**4 + x**2 + 2)**(3/2)/(5*x**2 + 7)**2   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.pow .y 3) (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2))), ((0 : Lvl 0)), (((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((25 : Lvl 0) * X ^ 4 + (70 : Lvl 0) * X ^ 2 + (49 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((-17 : Lvl 0)) / ((875 : Lvl 0) * X ^ 1 + (1225 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (73/24500 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:704  (-x**4 + x**2 + 2)**(3/2)/(5*x**2 + 7)**3   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.pow .y 3) (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3))), ((0 : Lvl 0)), (((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)) / ((125 : Lvl 0) * X ^ 6 + (525 : Lvl 0) * X ^ 4 + (735 : Lvl 0) * X ^ 2 + (343 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((563 : Lvl 0) * X ^ 1 + (693 : Lvl 0)) / ((49000 : Lvl 0) * X ^ 2 + (137200 : Lvl 0) * X ^ 1 + (96040 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (9879/23324000 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:715  1/((5*x**2 + 7)*sqrt(-x**4 + x**2 + 2))   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) .y))), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 6 + (2 : Lvl 0) * X ^ 4 + (-17 : Lvl 0) * X ^ 2 + (-14 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (1/476 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:716  1/((5*x**2 + 7)**2*sqrt(-x**4 + x**2 + 2))   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2) .y))), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 8 + (45 : Lvl 0) * X ^ 6 + (-71 : Lvl 0) * X ^ 4 + (-189 : Lvl 0) * X ^ 2 + (-98 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((-25 : Lvl 0)) / ((2380 : Lvl 0) * X ^ 1 + (3332 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (167/226576 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:717  1/((5*x**2 + 7)**3*sqrt(-x**4 + x**2 + 2))   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3) .y))), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 10 + (400 : Lvl 0) * X ^ 8 + (-40 : Lvl 0) * X ^ 6 + (-1442 : Lvl 0) * X ^ 4 + (-1813 : Lvl 0) * X ^ 2 + (-686 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((-62625 : Lvl 0) * X ^ 1 + (-99575 : Lvl 0)) / ((11328800 : Lvl 0) * X ^ 2 + (31720640 : Lvl 0) * X ^ 1 + (22204448 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (58915/215700352 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:726  1/((5*x**2 + 7)*(-x**4 + x**2 + 2)**(3/2))   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 10 + (-3 : Lvl 0) * X ^ 8 + (-29 : Lvl 0) * X ^ 6 + (-1 : Lvl 0) * X ^ 4 + (48 : Lvl 0) * X ^ 2 + (28 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((16 : Lvl 0) * X ^ 1 + (-35 : Lvl 0)) / ((306 : Lvl 0) * X ^ 2 + (-306 : Lvl 0) * X ^ 1 + (-612 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (25/16184 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:727  1/((5*x**2 + 7)**2*(-x**4 + x**2 + 2)**(3/2))   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 12 + (20 : Lvl 0) * X ^ 10 + (-166 : Lvl 0) * X ^ 8 + (-208 : Lvl 0) * X ^ 6 + (233 : Lvl 0) * X ^ 4 + (476 : Lvl 0) * X ^ 2 + (196 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((25715 : Lvl 0) * X ^ 2 + (-18099 : Lvl 0) * X ^ 1 + (-68090 : Lvl 0)) / ((728280 : Lvl 0) * X ^ 3 + (291312 : Lvl 0) * X ^ 2 + (-2476152 : Lvl 0) * X ^ 1 + (-2039184 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (10825/7703584 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:728  1/((5*x**2 + 7)**3*(-x**4 + x**2 + 2)**(3/2))   (d = 1190, p = 29, m = 7)
#guard trunH ⟨((-1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 14 + (275 : Lvl 0) * X ^ 12 + (-690 : Lvl 0) * X ^ 10 + (-2202 : Lvl 0) * X ^ 8 + (-291 : Lvl 0) * X ^ 6 + (4011 : Lvl 0) * X ^ 4 + (4312 : Lvl 0) * X ^ 2 + (1372 : Lvl 0)))⟩
    (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((77161325 : Lvl 0) * X ^ 3 + (52667710 : Lvl 0) * X ^ 2 + (-276901253 : Lvl 0) * X ^ 1 + (-275518390 : Lvl 0)) / ((3466612800 : Lvl 0) * X ^ 4 + (6239903040 : Lvl 0) * X ^ 3 + (-9845180352 : Lvl 0) * X ^ 2 + (-26207592768 : Lvl 0) * X ^ 1 + (-13589122176 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (6898575/7333811968 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:744  sqrt(x**4 + 3*x**2 + 4)/(5*x**2 + 7)   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul .y (.inv (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 2 + (7 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (1/175 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:745  sqrt(x**4 + 3*x**2 + 4)/(5*x**2 + 7)**2   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 4 + (70 : Lvl 0) * X ^ 2 + (49 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((1 : Lvl 0)) / ((70 : Lvl 0) * X ^ 1 + (98 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (51/107800 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:746  sqrt(x**4 + 3*x**2 + 4)/(5*x**2 + 7)**3   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 6 + (525 : Lvl 0) * X ^ 4 + (735 : Lvl 0) * X ^ 2 + (343 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((695 : Lvl 0) * X ^ 1 + (1589 : Lvl 0)) / ((431200 : Lvl 0) * X ^ 2 + (1207360 : Lvl 0) * X ^ 1 + (845152 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (14999/132809600 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:754  (x**4 + 3*x**2 + 4)**(3/2)/(5*x**2 + 7)   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.pow .y 3) (.inv (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)) / ((5 : Lvl 0) * X ^ 2 + (7 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (44/4375 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:756  (x**4 + 3*x**2 + 4)**(3/2)/(5*x**2 + 7)**3   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.pow .y 3) (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)) / ((125 : Lvl 0) * X ^ 6 + (525 : Lvl 0) * X ^ 4 + (735 : Lvl 0) * X ^ 2 + (343 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((167 : Lvl 0) * X ^ 1 + (357 : Lvl 0)) / ((49000 : Lvl 0) * X ^ 2 + (137200 : Lvl 0) * X ^ 1 + (96040 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (1347/3018400 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:767  1/((5*x**2 + 7)*sqrt(x**4 + 3*x**2 + 4))   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 6 + (22 : Lvl 0) * X ^ 4 + (41 : Lvl 0) * X ^ 2 + (28 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (1/308 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:768  1/((5*x**2 + 7)**2*sqrt(x**4 + 3*x**2 + 4))   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 8 + (145 : Lvl 0) * X ^ 6 + (359 : Lvl 0) * X ^ 4 + (427 : Lvl 0) * X ^ 2 + (196 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((25 : Lvl 0)) / ((3080 : Lvl 0) * X ^ 1 + (4312 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (37/189728 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:769  1/((5*x**2 + 7)**3*sqrt(x**4 + 3*x**2 + 4))   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 10 + (900 : Lvl 0) * X ^ 8 + (2810 : Lvl 0) * X ^ 6 + (4648 : Lvl 0) * X ^ 4 + (3969 : Lvl 0) * X ^ 2 + (1372 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((13875 : Lvl 0) * X ^ 1 + (34825 : Lvl 0)) / ((18972800 : Lvl 0) * X ^ 2 + (53123840 : Lvl 0) * X ^ 1 + (37186688 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, 1⟩], ⟨0, (3285/233744896 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:778  1/((5*x**2 + 7)*(x**4 + 3*x**2 + 4)**(3/2))   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((5 : Lvl 0) * X ^ 10 + (37 : Lvl 0) * X ^ 8 + (127 : Lvl 0) * X ^ 6 + (239 : Lvl 0) * X ^ 4 + (248 : Lvl 0) * X ^ 2 + (112 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((-4 : Lvl 0) * X ^ 1 + (-13 : Lvl 0)) / ((308 : Lvl 0) * X ^ 2 + (924 : Lvl 0) * X ^ 1 + (1232 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (25/13552 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:779  1/((5*x**2 + 7)**2*(x**4 + 3*x**2 + 4)**(3/2))   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 12 + (220 : Lvl 0) * X ^ 10 + (894 : Lvl 0) * X ^ 8 + (2084 : Lvl 0) * X ^ 6 + (2913 : Lvl 0) * X ^ 4 + (2296 : Lvl 0) * X ^ 2 + (784 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((995 : Lvl 0) * X ^ 2 + (2633 : Lvl 0) * X ^ 1 + (2836 : Lvl 0)) / ((135520 : Lvl 0) * X ^ 3 + (596288 : Lvl 0) * X ^ 2 + (1111264 : Lvl 0) * X ^ 1 + (758912 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, -1⟩], ⟨0, (575/8348032 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.3 (d+e x^2)^m (a+b x^2+c x^4)^p.m:780  1/((5*x**2 + 7)**3*(x**4 + 3*x**2 + 4)**(3/2))   (d = -385, p = 23, m = 2)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (4 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 3) (.pow .y 3)))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((125 : Lvl 0) * X ^ 14 + (1275 : Lvl 0) * X ^ 12 + (6010 : Lvl 0) * X ^ 10 + (16678 : Lvl 0) * X ^ 8 + (29153 : Lvl 0) * X ^ 6 + (31871 : Lvl 0) * X ^ 4 + (19992 : Lvl 0) * X ^ 2 + (5488 : Lvl 0)))⟩
    (⟨⟨((-3/14 : Lvl 0) * X ^ 2 + (1/4 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 3 + (1/56 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/56 : Lvl 0) * X ^ 1 + (-9/14 : Lvl 0)), ((3/56 : Lvl 0) * X ^ 2 + (15/56 : Lvl 0) * X ^ 1 + (1/4 : Lvl 0)), (((453975 : Lvl 0) * X ^ 3 + (2838330 : Lvl 0) * X ^ 2 + (5811451 : Lvl 0) * X ^ 1 + (4496212 : Lvl 0)) / ((834803200 : Lvl 0) * X ^ 4 + (4841858560 : Lvl 0) * X ^ 3 + (11987773952 : Lvl 0) * X ^ 2 + (14258438656 : Lvl 0) * X ^ 1 + (6544857088 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-385 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (2/25 : ℚ)⟩, 1⟩], ⟨0, (529425/10284775424 : ℚ)⟩, ⟨23, 11, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:611  sqrt(2*x**4 + 2*x**2 + 1)/(x**2*(2*x**2 + 3))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul .y (.inv (.mul (.pow .x 2) (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ)))))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((2 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-1 : Lvl 0)) / ((3 : Lvl 0) * X ^ 1)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, 1⟩], ⟨0, (1/18 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:612  sqrt(2*x**4 + 2*x**2 + 1)/(x**4*(2*x**2 + 3))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul .y (.inv (.mul (.pow .x 4) (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ)))))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((2 : Lvl 0) * X ^ 6 + (3 : Lvl 0) * X ^ 4))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-1 : Lvl 0)) / ((9 : Lvl 0) * X ^ 2)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (1/27 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:613  sqrt(2*x**4 + 2*x**2 + 1)/(x**6*(2*x**2 + 3))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul .y (.inv (.mul (.pow .x 6) (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ)))))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((2 : Lvl 0) * X ^ 8 + (3 : Lvl 0) * X ^ 6))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-12 : Lvl 0) * X ^ 2 + (4 : Lvl 0) * X ^ 1 + (-9 : Lvl 0)) / ((135 : Lvl 0) * X ^ 3)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, 1⟩], ⟨0, (2/81 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:624  (2*x**4 + 2*x**2 + 1)**(3/2)/(x**2*(3 - 2*x**2))   (d = 51, p = 5, m = 2)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.pow .y 3) (.inv (.mul (.pow .x 2) (.add (.rat (3 : ℚ)) (.mul (.rat (-1 : ℚ)) (.mul (.rat (2 : ℚ)) (.pow .x 2))))))), ((0 : Lvl 0)), (((-2 : Lvl 0) * X ^ 4 + (-2 : Lvl 0) * X ^ 2 + (-1 : Lvl 0)) / ((2 : Lvl 0) * X ^ 4 + (-3 : Lvl 0) * X ^ 2))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-1 : Lvl 0)) / ((3 : Lvl 0) * X ^ 1)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (51 : ℚ),
      [⟨⟨(3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (17/36 : ℚ)⟩, ⟨5, 1, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:625  (2*x**4 + 2*x**2 + 1)**(3/2)/(x**4*(3 - 2*x**2))   (d = 51, p = 5, m = 2)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.pow .y 3) (.inv (.mul (.pow .x 4) (.add (.rat (3 : ℚ)) (.mul (.rat (-1 : ℚ)) (.mul (.rat (2 : ℚ)) (.pow .x 2))))))), ((0 : Lvl 0)), (((-2 : Lvl 0) * X ^ 4 + (-2 : Lvl 0) * X ^ 2 + (-1 : Lvl 0)) / ((2 : Lvl 0) * X ^ 6 + (-3 : Lvl 0) * X ^ 4))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-10 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)) / ((9 : Lvl 0) * X ^ 2)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (51 : ℚ),
      [⟨⟨(3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (17/54 : ℚ)⟩, ⟨5, 1, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:626  (2*x**4 + 2*x**2 + 1)**(3/2)/(x**6*(3 - 2*x**2))   (d = 51, p = 5, m = 2)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.pow .y 3) (.inv (.mul (.pow .x 6) (.add (.rat (3 : ℚ)) (.mul (.rat (-1 : ℚ)) (.mul (.rat (2 : ℚ)) (.pow .x 2))))))), ((0 : Lvl 0)), (((-2 : Lvl 0) * X ^ 4 + (-2 : Lvl 0) * X ^ 2 + (-1 : Lvl 0)) / ((2 : Lvl 0) * X ^ 8 + (-3 : Lvl 0) * X ^ 6))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-262 : Lvl 0) * X ^ 2 + (-46 : Lvl 0) * X ^ 1 + (-9 : Lvl 0)) / ((135 : Lvl 0) * X ^ 3)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (51 : ℚ),
      [⟨⟨(3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (17/81 : ℚ)⟩, ⟨5, 1, 2⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:639  x**4/((2*x**2 + 3)*sqrt(2*x**4 + 2*x**2 + 1))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.pow .x 4) (.inv (.mul (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 4) / ((4 : Lvl 0) * X ^ 6 + (10 : Lvl 0) * X ^ 4 + (8 : Lvl 0) * X ^ 2 + (3 : Lvl 0)))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (3/40 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:640  x**2/((2*x**2 + 3)*sqrt(2*x**4 + 2*x**2 + 1))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.pow .x 2) (.inv (.mul (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 2) / ((4 : Lvl 0) * X ^ 6 + (10 : Lvl 0) * X ^ 4 + (8 : Lvl 0) * X ^ 2 + (3 : Lvl 0)))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, 1⟩], ⟨0, (1/20 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:641  1/((2*x**2 + 3)*sqrt(2*x**4 + 2*x**2 + 1))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((4 : Lvl 0) * X ^ 6 + (10 : Lvl 0) * X ^ 4 + (8 : Lvl 0) * X ^ 2 + (3 : Lvl 0)))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (1/30 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:642  1/(x**2*(2*x**2 + 3)*sqrt(2*x**4 + 2*x**2 + 1))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.mul (.pow .x 2) (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ)))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((4 : Lvl 0) * X ^ 8 + (10 : Lvl 0) * X ^ 6 + (8 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((-1 : Lvl 0)) / ((3 : Lvl 0) * X ^ 1)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, 1⟩], ⟨0, (1/45 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:643  1/(x**4*(2*x**2 + 3)*sqrt(2*x**4 + 2*x**2 + 1))   (d = -15, p = 17, m = 5)
#guard trunH ⟨((2 : Lvl 0) * X ^ 4 + (2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.mul (.pow .x 4) (.add (.mul (.rat (2 : ℚ)) (.pow .x 2)) (.rat (3 : ℚ)))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((4 : Lvl 0) * X ^ 10 + (10 : Lvl 0) * X ^ 8 + (8 : Lvl 0) * X ^ 6 + (3 : Lvl 0) * X ^ 4))⟩
    (⟨⟨((-2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), (((1 : Lvl 0) * X ^ 3) / ((2 : Lvl 0))), 0, .sol 0⟩,
    (⟨⟨((-6 : Lvl 0) * X ^ 1 + (-7 : Lvl 0)), ((2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), (((6 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)) / ((9 : Lvl 0) * X ^ 2)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-15 : ℚ),
      [⟨⟨(-3/2 : ℚ), 0⟩, ⟨0, (1/2 : ℚ)⟩, -1⟩], ⟨0, (2/135 : ℚ)⟩, ⟨17, 6, 5⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"
-- 1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:118  (315*x**2 + 946)/((5*x**2 + 7)*sqrt(x**4 + 3*x**2 + 2))   (d = 210, p = 11, m = 3)
#guard trunH ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul (.add (.mul (.rat (315 : ℚ)) (.pow .x 2)) (.rat (946 : ℚ))) (.inv (.mul (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) .y))), ((0 : Lvl 0)), (((315 : Lvl 0) * X ^ 2 + (946 : Lvl 0)) / ((5 : Lvl 0) * X ^ 6 + (22 : Lvl 0) * X ^ 4 + (31 : Lvl 0) * X ^ 2 + (14 : Lvl 0)))⟩
    (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (505/84 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert) == "notElementaryTorH"

/-! ## 2. One entry in detail (Rubi 1.2.2.3:642, problem A) -/

def iA : HypInput := ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)), (.mul .y (.inv (.pow (.add (.mul (.rat (5 : ℚ)) (.pow .x 2)) (.rat (7 : ℚ))) 2))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((25 : Lvl 0) * X ^ 4 + (70 : Lvl 0) * X ^ 2 + (49 : Lvl 0)))⟩
def cA : TorHCert := (⟨⟨((3 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((-3/4 : Lvl 0) * X ^ 3 + (-5/4 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((-9/2 : Lvl 0) * X ^ 1 + (-9/2 : Lvl 0)), ((3/2 : Lvl 0) * X ^ 2 + (3 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), (((1 : Lvl 0)) / ((70 : Lvl 0) * X ^ 1 + (98 : Lvl 0))), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (210 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, 1⟩], ⟨0, (1/29400 : ℚ)⟩, ⟨11, 1, 3⟩⟩ : TorCert)⟩ : TorHCert)

#guard checkHalve iA
#guard checkHalf iA cA
#guard checkTor (halve iA) cA.tor
#guard !checkTor iA cA.tor                         -- milestone 1 on the quartic itself: deg 4
#guard trunH iA cA == "notElementaryTorH"
#guard trunH0 iA == "refused Risch.Tor.TorRefuse.noCertificate Risch.Tor.TorHRefuse.noCertificate"
#guard thkind (rischTorH (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
  (fun _ => some cA) iA) == "notElementaryTorH"    -- prodT none: milestone 1 refuses noCertificate
-- the computed cubic is `u·Q(u)` and `B̃(u)/(2u)`
#guard (halve iA).P == X * (X ^ 2 + 3 * X + 2)
#guard (halve iA).B == 1 / ((5 * X + 7) ^ 2 * (2 * X))
#guard (halve iA).A == 0



-- milestone 1's own answer is kept (`base`): Rubi 1.3.2:44, the cubic `1/((x + 3)√(x³ + 1))`
def i44 : HypInput := ⟨((1 : Lvl 0) * X ^ 3 + (1 : Lvl 0)), (.mul (.rat (1 : ℚ)) (.inv (.mul (.add .x (.rat (3 : ℚ))) .y))), ((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 3 + (1 : Lvl 0) * X ^ 1 + (3 : Lvl 0)))⟩
def c44 : TorCert := (⟨⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), 0, .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-26 : ℚ),
      [⟨⟨(-3 : ℚ), 0⟩, ⟨0, (1 : ℚ)⟩, -1⟩], ⟨0, (1/26 : ℚ)⟩, ⟨3, 1, 3⟩⟩ : TorCert)
#guard thkind (rischTorH (K := ℚ) (fun _ => none) (fun _ => none) (fun _ => none)
  (fun _ => some c44) (fun _ => none) i44) == "base"
#guard !checkHalve i44                             -- odd degree: not halved

/-! ## 3. Forgeries and degenerate inputs (rule 9b; checklist item 2) -/

-- P not even (`P + x`), with its own curve part, everything else from `cA`: `halfRat` drops the
-- odd term, so the computed cubic and its certificate are unchanged; only the evenness check
-- (`subst (x²) P̃ = P`) rejects
def iPodd : HypInput := ⟨((1 : Lvl 0) * X ^ 4 + (3 : Lvl 0) * X ^ 2 + (1 : Lvl 0) * X ^ 1 + (2 : Lvl 0)), iA.src, iA.A, iA.B⟩
def cPodd : TorHCert := { cA with curve := ⟨((240/761 : Lvl 0) * X ^ 2 + (-528/761 : Lvl 0) * X ^ 1 + (304/761 : Lvl 0)), ((-60/761 : Lvl 0) * X ^ 3 + (132/761 : Lvl 0) * X ^ 2 + (-166/761 : Lvl 0) * X ^ 1 + (153/761 : Lvl 0)), 0, .sol 0⟩ }
#guard checkCurve iPodd cPodd.curve && checkSrcH iPodd && checkTor (halve iPodd) cPodd.tor
#guard !checkHalve iPodd
#guard !checkHalf iPodd cPodd
-- B not even: `B + x` (source `y·(B + x)`): `halfRat` drops the odd numerator terms, the cubic is
-- unchanged; only the evenness check on B rejects
def iBodd : HypInput := ⟨iA.P, .mul .y (.add (.inv (.pow (.add (.mul (.rat 5) (.pow .x 2)) (.rat 7)) 2)) .x),
  0, iA.B + X⟩
#guard checkSrcH iBodd && checkTor (halve iBodd) cA.tor
#guard !checkHalve iBodd
#guard !checkHalf iBodd cA
-- a rational part `A = x` (source `y·B + x`)
def iAx : HypInput := ⟨iA.P, .add (.mul .y (.inv (.pow (.add (.mul (.rat 5) (.pow .x 2)) (.rat 7)) 2))) .x,
  X, iA.B⟩
#guard checkSrcH iAx && checkTor (halve iAx) cA.tor
#guard !checkHalf iAx cA
-- the stored B not the source's (source `y/(5x²+7)`, B from 642)
def iSrc : HypInput := ⟨iA.P, .mul .y (.inv (.add (.mul (.rat 5) (.pow .x 2)) (.rat 7))), 0, iA.B⟩
#guard checkTor (halve iSrc) cA.tor
#guard !checkHalf iSrc cA
-- a degenerate curve part (zero Bézout pair) with everything else honest
#guard !checkHalf iA { cA with curve := ⟨0, 0, 0, .sol 0⟩ }
-- the empty / zero witnesses on the cubic
#guard !checkHalf iA { cA with tor := { cA.tor with places := [] } }
#guard !checkHalf iA { cA with tor := { cA.tor with e := 0 } }
#guard !checkHalf iA { cA with tor := { cA.tor with pr := ⟨cA.tor.pr.p, cA.tor.pr.s, 0⟩ } }

-- problem B's certificate (line 692) on problem A's input
#guard !checkHalf iA (⟨⟨((-1/9 : Lvl 0) * X ^ 2 + (1/2 : Lvl 0)), ((1/36 : Lvl 0) * X ^ 3 + (-5/36 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
    (⟨⟨((7/6 : Lvl 0) * X ^ 1 + (-17/18 : Lvl 0)), ((-7/18 : Lvl 0) * X ^ 2 + (4/9 : Lvl 0) * X ^ 1 + (1/2 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (1190 : ℚ),
      [⟨⟨(-7/5 : ℚ), 0⟩, ⟨0, (1/25 : ℚ)⟩, -1⟩], ⟨0, (1/350 : ℚ)⟩, ⟨29, 1, 7⟩⟩ : TorCert)⟩ : TorHCert)

-- `Q(0) = 0` (`P = x²(x² + 3)`, not squarefree; the cubic `u²(u + 3)` is singular): any curve
-- part fails `checkCurve` on both
#guard !checkCurve (halve ⟨X ^ 4 + 3 * X ^ 2, iA.src, 0, iA.B⟩) cA.tor.base


-- even P of degree 6 and 2: the halved cubic has degree 4 or 2, so milestone 1's degree check fails
#guard checkHalve ⟨X ^ 6 + X ^ 2 + 1, iA.src, 0, iA.B⟩ && !checkHalf ⟨X ^ 6 + X ^ 2 + 1, iA.src, 0, iA.B⟩ cA
#guard checkHalve ⟨X ^ 2 + 1, iA.src, 0, iA.B⟩ && !checkHalf ⟨X ^ 2 + 1, iA.src, 0, iA.B⟩ cA

/-! ## 4. A torsion divisor through the halving (no certificate) -/

-- √(x⁴ + 1)/(x² − 1): the cubic `u³ + u`, the place over `u = 1` in `ℚ(√2)`, `S` of order 2
def iTor : HypInput := ⟨X ^ 4 + 1, .mul .y (.inv (.add (.pow .x 2) (.rat (-1)))), 0, 1 / (X ^ 2 - 1)⟩
def cTor (p s m : ℕ) : TorHCert :=
  ⟨⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((4 : Lvl 0))), 0, .sol 0⟩,
   ⟨⟨(((-9 : Lvl 0) * X ^ 1) / ((2 : Lvl 0))), ((3/2 : Lvl 0) * X ^ 2 + (1 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (2 : ℚ),
    [⟨⟨(1 : ℚ), 0⟩, ⟨0, (1 : ℚ)⟩, 1⟩], ⟨0, (1/2 : ℚ)⟩, ⟨p, s, m⟩⟩⟩
#guard checkHalve iTor && checkCurve iTor (cTor 7 3 1).curve
#guard checkDivisor (halve iTor) (cTor 7 3 1).tor
#guard nsmulPt (model (halve iTor).P) (pointS (halve iTor) (cTor 7 3 1).tor) 2 = none   -- order 2
#guard (List.range 13).all fun m => !checkHalf iTor (cTor 7 3 m)
#guard (List.range 13).all fun m => !checkHalf iTor (cTor 17 6 m)


/-! ## 5. Statement-level controls (v2, review L-1; rule 9b): witnesses that make U16 false under
M1/M7 (a source naming a generator: T12's `hasGen = false`) and under M8 (the zero integrand:
`¬ Elem` false), each with every other conjunct of `checkHalf` passing. -/

namespace L1Controls
open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor
-- M1's / M7's statement-level witness: a source naming a generator (value read as 0), A, B honest
def iG : HypInput := ⟨iA.P, .add iA.src (.mul (.rat 0) (.gen 0)), 0, iA.B⟩
#guard iG.src.hasGen = true
#guard !checkSrcH iG                                  -- rejected by checkSrcH inp
#guard !checkHalf iG cA
-- under M1 (no checkSrcH inp) or M7 (no checkHalve), every remaining conjunct passes, so
-- `notElementaryTorH` would be answered with `hasGen = true`, making U16 false
#guard checkCurve iG cA.curve && decide (iG.A = 0) &&
  decide (subst (Lvl.x 0 ^ 2) (halfRat iG.P) = iG.P) && decide (subst (Lvl.x 0 ^ 2) (halfRat iG.B) = iG.B) &&
  checkSrcH (halve iG) && checkTor (halve iG) cA.tor
-- M8's statement-level witness: the zero integrand (srcVal = 0, which has an elementary integral)
def i0 : HypInput := ⟨iA.P, .rat 0, 0, 0⟩
#guard checkCurve i0 cA.curve && checkHalve i0     -- under M8 (no checkTor) checkHalf would pass
#guard !checkHalf i0 cA                             -- milestone 1's checkTor rejects
end L1Controls

/-! ## 6. Order-3 torsion through the halving (v2, review L-2) -/

namespace L2Order3
open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor
-- 1/((x²−1)·√(x⁴ − x² − 1)); the cubic u³ − u² − u, place (1, i), d = −1; S of order 3
def i3 : HypInput := ⟨X ^ 4 - X ^ 2 - 1, .mul (.rat 1) (.inv (.mul (.add (.pow .x 2) (.rat (-1))) .y)), 0,
  (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 6 + (-2 : Lvl 0) * X ^ 4 + (1 : Lvl 0)))⟩
def c3 (p s m : ℕ) : TorHCert :=
  ⟨⟨((2/5 : Lvl 0) * X ^ 2 + (-1 : Lvl 0)), ((-1/10 : Lvl 0) * X ^ 3 + (3/10 : Lvl 0) * X ^ 1), 0, .sol 0⟩,
   (⟨⟨((-24/5 : Lvl 0) * X ^ 1 + (19/5 : Lvl 0)), ((8/5 : Lvl 0) * X ^ 2 + (-9/5 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)), ((0 : Lvl 0)), .sol 0⟩, ((0 : Lvl 0)), ((1 : Lvl 0)), (-1 : ℚ),
      [⟨⟨(1 : ℚ), 0⟩, ⟨0, (1 : ℚ)⟩, -1⟩], ⟨0, (1/2 : ℚ)⟩, ⟨p, s, m⟩⟩ : TorCert)⟩
#guard checkSrcH i3 && checkHalve i3 && checkCurve i3 (c3 5 2 1).curve
#guard checkDivisor (halve i3) (c3 5 2 1).tor
#guard nsmulPt (model (halve i3).P) (pointS (halve i3) (c3 5 2 1).tor) 3 = none
#guard nsmulPt (model (halve i3).P) (pointS (halve i3) (c3 5 2 1).tor) 1 ≠ none
#guard (List.range 13).all fun m => !checkHalf i3 (c3 5 2 m)
#guard (List.range 13).all fun m => !checkHalf i3 (c3 13 5 m)
#guard (List.range 13).all fun m => !checkHalf i3 (c3 17 4 m)
#guard (List.range 13).all fun m => !checkHalf i3 (c3 29 12 m)
end L2Order3

/-! ## 7. Degenerate inputs on the halving (v2, review L-3; checklist item 2) -/

namespace L3Degenerate
open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor
-- B = 0 (the zero integrand) is L-1's `i0` (section 5); its guard is not repeated here (v2b)
#guard !checkHalf ⟨0, .rat 0, 0, 0⟩ cA                                            -- P = 0
#guard !checkHalf ⟨Lvl.x 0 ^ 4, iA.src, 0, iA.B⟩ cA                               -- Q(0)=0, Q = u²
#guard !checkHalf ⟨1 / (Lvl.x 0 ^ 4 + 1), iA.src, 0, iA.B⟩ cA                     -- P not a polynomial
#guard !checkHalf ⟨(Lvl.x 0 ^ 4 + 3 * Lvl.x 0 ^ 2 + 2) * 4, iA.src, 0, iA.B⟩ cA   -- P scaled (other curve)
-- the `Q(0) = 0` row of section 3 through `checkHalf` (P = x²(x² + 3)): the halving checks pass,
-- and `checkHalf` rejects (no Bézout pair: P is not squarefree)
#guard checkHalve ⟨X ^ 4 + 3 * X ^ 2, iA.src, 0, iA.B⟩
#guard !checkHalf ⟨X ^ 4 + 3 * X ^ 2, iA.src, 0, iA.B⟩ cA
-- B = x/x³ is normalized on construction (= 1/x²), so halfRat sees the reduced form
#guard halfRat (Lvl.x 0 / Lvl.x 0 ^ 3) == 1 / Lvl.x 0
end L3Degenerate
```
