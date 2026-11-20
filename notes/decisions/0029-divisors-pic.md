# ADR 0029: divisors and `Pic⁰` on general curves (roadmap stages G3 and G4)

**Status:** **accepted** (signed off by the lead, 2026-11-14, on draft v2). Draft v2 is v1 with
the independent review's resolutions (`notes/reviews/2026-11-14-adr29.md`). Number reserved in
`RESERVED.md` (`4923c8b`, rule 14b).

## Sign-off (the lead, 2026-11-14)

The lead's brief on the review: resolve M-1–M-3 and L-1–L-5 as directed, re-run the checklist and
the spec, and "if no statement changed beyond D-S5's hypothesis and D-S7's dispatch as the reviewer
wrote them, record ADR 0029 as signed off by the lead".

**The condition holds.** `diff` of the v1 and v2 drafts (Appendix A): the only statement changes
are D-S5's hypothesis (`∀ j < C.n, lc.d.getD j 0 < 0`) and D-S7's dispatch on `A.1`, both as the
reviewer wrote them. The rest are docstrings, and `checkRed`'s conjunct, per M-2.

**The re-run checklist:**
- Appendices A + B compile: 132 guards, 30 s, 3.7 GB;
- the failure-site check passes (13 rows);
- `mutate_common.py`: 37 caught, 6 equivalent, 2 required, exit 0 (item 8).

**Build:** G3a–G4b under the stages, timeboxes and stop triggers below, merging through
`gate_merge.sh` at milestones (G3a+G3b, then G4a+G4b).

**Builds on:** ADR 0025 (accepted; G1 and G2 on `main` since `e4f0631`; S9 v3 since `b06f175`).

## The lead's decisions this draft follows (2026-11-14)

On the G3 prototype's report (`~/scratch/g3proto/REPORT.md`):

1. **Statements in Mathlib's `HeightOneSpectrum`, on `OC C` and `OC C.atInf`.** Computations run on
   G2's witnessed places. The prototype's valuation bridge connects the two.
2. **`D` may be given on G2's witnessed places.** S8/S9 make them a checked, canonical enumeration,
   so rule 9c is satisfied. Each statement states its meaning through the bridge.
3. **Riemann–Roch is out of scope.** The existence of reduced representatives would normally come
   from it (the Riemann inequality: `ℓ(D − rA) > 0` for `r ≪ 0`). **Here existence is
   producer-witnessed.** A later totality claim (every class has a reduced representative, found by
   the run) needs it, and is not made by this ADR.
4. **K1** (the prototype's fibre sums): recorded as equivalent. G3 adds no K1 conjunct. G2's
   `checkFibre` already checks `Σ e·f = n`, and K5's left inverse implies it (below, item 8).

The lead also asked for: the four stages G3a–G4b; statements verbatim in appendices; the full
checklist (`mutate_common.py`, the failure-site check, statement-level controls); stop triggers and
estimates.

## The lead's answers to v1's open questions (2026-11-14)

1. **Keep `g` (K4g) and the global proof.** D-S4 is proved through `g z ∈ O`
   (`mem_integers_of_valuation_le_one`), not by a local argument at each prime.
2. **The reduction place may be any rational listed place, finite or infinite** (as drafted).
3. **The six required listings (S1, S2, B1, B2, I1, P5) are accepted provisionally, pending the
   independent review.** ADR 0027's review found four of its seven reachable by tests.

Also recorded, at the lead's request, against ADR 0012's general `ℚ[z]/(m)` option (decision 2 there):
the `x⁴ + y⁴ = 1` finding ("Reach" below). `z⁴ + 1` is reducible mod every prime, so an
irreducibility certificate that factors mod primes cannot witness it.

The independent review of v1 (2026-11-14, `notes/reviews/2026-11-14-adr29.md`) resolved answer 3:
S1, B1 and P5 are reachable and now caught; S2 is equivalent with a proof-route debt; B2 and I1 stay
required, with the reviewer's arguments ("Changes in v2").

## Changes in v2 (the review of v1; the lead's brief, 2026-11-14)

| finding | resolution in v2 |
|---|---|
| **M-1** (three "required" survivors reachable) | The reviewer's forgeries (`Forge29.lean`, verbatim) are permanent tests in Appendix B. S1 (`checkMax`, the power basis `{1, y}` of the cusp), B1 (a padded `δ` saturating `sord`) and P5 (a short valid witness at the Picard curve's infinity) are **caught**. The S2, I1 and B2 arguments are recorded in their listings (S2: equivalent, L-1) |
| **M-2** (`d` read two ways) | `d` is read one way, through `getD`: D-S5's hypothesis is `∀ j < C.n, lc.d.getD j 0 < 0`, and `checkRed`'s conjunct is `(List.range C.n).all fun j => lc.d.getD j 0 < 0`. L8a is split: `d`'s length (L8a1) is caught by the reviewer's test; `dexp`/`hexp`/`gexp` (L8a2) are equivalent |
| **M-3** (D-S7's place on `p`'s side) | D-S7 dispatches on `A.1`, as the reviewer wrote: `if A.1 then ∃ w, p = .inr w ∧ … else ∃ v, p = .inl v ∧ …`. The control is `y² = x⁶ + 1`, whose curve at infinity is itself (guards) |
| **L-1** | S2 is equivalent, with a proof-route debt (S9 is proved with `checkMaxAt`) |
| **L-2** | Two test curves: `y² = x⁶ + 1` (genus 2, two rational places at infinity, a separator there; also M-3's control) and `y² = x³ + x` (genus 1, a ramified rational place at `x = 0` with the non-terminating expansion `y = s(1 + s⁴)^{1/2}`; a degree-2 place). 12 more `L(D)` certificates, two principal divisors, a reduction along `∞₊` |
| **L-3** | A failure-site row for precision |
| **L-4** | G3-D7's docstring states the equivalence with Hess Def. 8.1. D-S8 is cited as the uniqueness half of Hess Prop. 8.2, with the prototype's direct proof (Hess's uses existence) |
| **L-5** | Item 8 says which caught mutants show completeness rather than soundness |

**Statements changed:** only D-S5's hypothesis and D-S7's dispatch, as the reviewer wrote them. T2
now names a statement's *encoding* too.

## Summary

**What it gives.** For a curve with G1's checked maximal order and G2's checked fibres:

- **`L(D)` with a certified basis (G3).** For a divisor `D` given on witnessed places, a passing
  certificate proves `L(D) = span_ℚ {xⁱ vⱼ : 0 ≤ i ≤ dⱼ}`, linearly independent. So
  `ℓ(D) = Σⱼ max(0, dⱼ + 1)`.
  - The basis is Hess's (JSC 33 (2002) Thm 5.1, p.431), produced by an untrusted Python producer.
  - The checker certifies what Hess's own proof of Thm 5.1 uses: `v` spans `(D_S)⁻¹` over `ℚ[x]`,
    and `xᵈʲvⱼ` spans `(D^S)⁻¹` over `o∞`.
  - It does so prime by prime with **band matrices**: the series coefficients of `xⁱvⱼ` in the band
    `[−D(P), −D(P) + e_P)` at every place over `π`. Their left inverse proves local saturation.
  - Multiplications and comparisons only. **No Riemann–Roch, no genus.**
- **Principal divisors (G4a).** `D = E + (a)`, checked place by place. An inverse witness `a⁻¹` makes
  `a` a unit off the listed fibres.
- **Reduced representatives (G4b).** Along a rational place `A`: `D̃ ≥ 0` and an `L(D̃ − A)`
  certificate with every `dⱼ < 0`.
  - Uniqueness (Hess Prop. 8.2) is proved from facts about `ℓ` only. This is the general form of
    ADR 0023's `reduced_principal`.

**What it does not give.** No run computes these: certificates are checked, not found. That is for
the mixed-case and kernel stages (G5–G7). No existence or totality claim is made (decision 3).

**Evidence (all in this draft's Appendix B, 132 guards, 30 s, 3.7 GB):**
- 38 honest `L(D)` certificates on four curves, every `ℓ` as expected (v2 adds `y² = x⁶ + 1` and
  `y² = x³ + x`, review L-2):
  - the cusp `y² = x³` (genus 0, a singular model; a place of degree 4);
  - the Picard curve `y³ = x⁴ + 1` (genus 3, a smooth plane quartic, so not hyperelliptic;
    places of degree 1, 2 and 3, and `e = 3` at `∞`).
  - Examples: `ℓ(4∞) = 3 = g` (the canonical class), `ℓ(8∞) = 6`.
- 17 forgeries refused, each with every witness rebuilt by the forger, including `L` from the forged
  data's own bands (or, when they are singular, rows that make `L·Ψ`'s diagonal 1); plus
  perturbations of honest certificates.
- 7 honest principal-divisor certificates and their forgeries; reductions; the path test; the
  statement-level controls.

**Estimate:** 4,500–7,000 Lean lines (G3 2,500–3,500, G4 2,000–3,500), of which about 320 are
proved in the prototype: the key lemma and the valuation bridge. The roadmap had 3,000–6,000 plus
2,500–5,000, with Riemann–Roch optional; here Riemann–Roch is out of scope.

## Context

- **Roadmap** (`notes/research/general-curves-roadmap.md`, G3 and G4): Riemann–Roch spaces by Hess's
  constructive method, then `Pic⁰` arithmetic with a degree-1 place. As one ADR, "divisors and
  `Pic⁰`".
- **The prototype** (`~/scratch/g3proto/`, backed up on `spike/general-curves`, `dd7907b`):
  - a Python producer and mirror checker: 4 curves, 28 divisors, 445 forgeries refused, every check
    load-bearing under mutation;
  - **proved in Lean** (sorry-free, standard axioms):
    - `Key.lean` (221 lines): the key local lemma and its two uses;
    - `Bridge.lean` (93 lines): Mathlib's valuation is `exp(−ord_t ∘ ε)` at a G2 place.
- **What uses this:**
  - G5 (the kernel theorem over general curves): its holomorphic differentials are an `L(D)` basis
    for `D = W_{k,x} = D_{F/k(x)} − 2(x)∞` (Hess p.445);
  - G6–G7: the mixed case's `Pic⁰` arithmetic, generalizing ADR 0023's Mumford arithmetic.

## Sources (read for this ADR)

Hess, "Computing Riemann–Roch spaces in algebraic function fields and related topics", JSC 33 (2002)
425–445 (`~/sources-local/`, the publisher's file; text layer, printed pages):
- §4: Lemma 4.1 (reduced bases), Cor. 4.3–4.4 (pp.429–430);
- §5: Thm 5.1 and its proof, Prop. 5.3 (`L(D) = (D_S)⁻¹ ∩ (D^S)⁻¹`), Cor. 5.5 (pp.431–433);
- §8: Def. 8.1 (maximally reduced), Prop. 8.2 (uniqueness along a degree-1 divisor), Alg. 8.5
  (pp.437–440);
- the Appendix: Cor. 9.1, Lemmas 9.2–9.3, Thm 9.4 (Riemann–Roch; pp.443–445). Read to confirm that
  nothing here needs it.

Cor. 5.5 (`Σ dᵢ = deg D + 1 − g − n` when the constant field is `ℚ`) is used only as an independent
check of the prototype's producer and checker. It holds in all of the prototype's 28 cases.

## Scope

**In:**
- the Mathlib-side definitions (places, divisors, `L(D)`, principal relation, rational places,
  maximal reduction), and the witnessed side (supports, multiplicities, the divisor they denote);
- the `L(D)` checker and its completeness theorem;
- principal divisors of witnessed functions;
- reduced representatives along a rational place, and their uniqueness.

**Out:**
- Riemann–Roch, the genus, degrees of divisors (decision 3);
- computing `L(D)` or reductions in Lean (producers are untrusted Python);
- addition in `Pic⁰` as a run (the relations here are what G6's run will produce and check);
- curves whose places G2 cannot witness (see "Reach").

## Definitions for sign-off (Appendix A)

All are new definitions that the statements depend on. CLAUDE.md requires sign-off for each.

| | definition | meaning |
|---|---|---|
| G3-D1 | `phiInf` | S5's isomorphism `FF C ≃ FF C.atInf`, fixed by `Classical.choose`. D-S0 states it is the unique ring isomorphism with `x ↦ 1/t`, `y ↦ w/t^E`, so the choice is harmless |
| G3-D2 | `InfPlace`, `Place`, `Place.val` | places: the height-one primes of `OC C`, and those of `OC C.atInf` containing `t`. The valuation is Mathlib's `HeightOneSpectrum.valuation`, at infinity through `phiInf` |
| G3-D3 | `Divisor` | `Place C →₀ ℤ` |
| G3-D4 | `LSpace` | `L(D) = {z : v_p(z) ≤ exp(D p) for every place p}` (`ord_p z ≥ −D(p)`) |
| G3-D5 | `PrincipalRel D E a` | `D = E + (a)`: `a ≠ 0` and `v_p(a) = exp(E p − D p)` for every `p` |
| G3-D6 | `Place.IsRational` | the residue field is `ℚ`: every integral element is a rational constant modulo the prime |
| G3-D7 | `IsReducedAlong A D` | Hess Def. 8.1: `0 ≤ D` and `L(D − A) = {0}` (equivalent to Hess's "`dim(D − rA) = 0` for all `r ≥ 1`", as `A ≥ 0`; v2, L-4) |
| G3-D8 | `PlaceIs w P` | `P` is the place of the witness `w`: some expansion with `w`'s data (S6's `IsExpansion`) has valuation `P` (S7's `IsPlaceValuation`) |
| G3-D9 | `WSupp`, `Mults`, `wdivFun` | a witnessed divisor: fibres (finite, and the fibre of `C.atInf` over `t`), and one multiplicity per listed place. `wdivFun` is the divisor it denotes: at `p`, the multiplicity of the listed witness that `p` is (`PlaceIs`), `0` at unlisted places |
| G3-D10 | `LCert`, `checkL` (and `checkSupp`, `checkMults`, the band functions) | the `L(D)` certificate and its check (below) |
| G3-D11 | `vElem`, `basisL` | the certified elements `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ` and the basis `xⁱ vⱼ` |
| G4-D12 | `PCert`, `checkPrin` | the principal-divisor certificate and its check |
| G4-D13 | `checkRed` (and `Mults.subA`, `WSupp.placeAt`) | the reduction check |

### The `L(D)` check (G3-D10), conjunct by conjunct

Inputs:
- **problem data:** the curve; `D` as multiplicities on the support's listed places;
- **certified objects:** the support's G1/G2 witnesses;
- **witnesses (`LCert`):** `N`, `d`, `S`, `dexp`, `hexp`, `gexp`, `L`, `Linf`.

`δ = Π πᵢ^dexpᵢ` and `h = Π πᵢ^hexpᵢ` are computed over the listed fibres.

| | conjunct | what it gives the proof |
|---|---|---|
| support | `checkMax` (S4); `checkMaxAt C.atInf` (S9 v3, no `p = t` condition); every fibre `checkFibre` (S8); the infinite fibre's `π = t`; the `π` distinct | the places are all the places over the listed primes and over `∞`, each exactly once |
| shapes | multiplicities per place; `N`, `S` `n×n`; lengths of `d`, `dexp`, `hexp`, `gexp`, `L` | the meaning (`wdivFun`) and the check read the same data |
| K4 | `N S = h δ I` | `N` is invertible, and `O ⊆ h⁻¹·span(v)`: a coordinate's denominator divides `g h`, so it has its primes in `Π` |
| K4g | `gᵢ·e_P ≥ D(P)` | `z ∈ L(D) ⇒ g z ∈ O` (Dedekind: `mem_integers_of_valuation_le_one`). **A proof-route witness:** D-S4 holds without it, by a local argument at each prime. It is kept because it makes the step global |
| K2 | at each listed finite place, `ord vⱼ ≥ −D(P)` | membership (span ⊆ `L(D)`); the key lemma's hypothesis |
| K5 | `L_π Ψ_π = I` at each fibre | local saturation at `π` (the key lemma) |
| K2∞ | at each infinite place, `ord(xᵈʲ vⱼ) ≥ −D(Q)` | membership; `dⱼ` not too large |
| K6 | `L_∞ Ψ_∞ = I` | no missing element: `deg λⱼ ≤ dⱼ` (the key lemma at `t = 1/x`) |

**The bands, without series division:**
- **Finite places.** `vⱼ` has the common denominator `Q = (Π den)·δ`. The numerator series
  (G2's `elemSeries`, exact below `N = |ys|`) is read at `[o − m, o − m + e)`, where `o = ord Q` is
  exact (`sord` below the precision).
- **Infinity.** `φ(xᵈʲ vⱼ) = t^{−S} A′ⱼ(t, w) / Q̃(t)`, with:
  - `Q̃` the reversal of `Q`; `Q̃(0) = lc Q ≠ 0`, so it is a unit at every place over `t`;
  - `A′ⱼ` polynomial, read through the power basis of `C.atInf`;
  - the common shift `S`.

  So the band is read at `[e·S − m, e·S − m + e)`.
- In both cases a common unit factor does not change "ord ≥ k", which is all the proof uses.
- Precision is checked (`lo + e ≤ N`). A too-short `ys` refuses an honest certificate (sound, not
  complete); the producer lengthens `ys`.

### Principal divisors and reductions (G4-D12, G4-D13)

**`checkPrin`:**
- `a = δₐ⁻¹ Σ uₖ bₖ` and `a⁻¹ = δ′⁻¹ Σ u′ₖ bₖ`, both over the listed fibres;
- `a·a⁻¹ = 1` in coordinates (G1's structure constants), so `a ≠ 0` and `a` is a unit off the
  listed fibres;
- `ord_P a = D(P) − E(P)` exactly at every listed place, finite (`ordFin`) and infinite (`ordInf`).

**`checkRed`:**
- all multiplicities `≥ 0`;
- `A` listed and rational (`deg μ = 1`; then `deg π = 1`, since `π(α) = 0` with `α ∈ ℚ` and `π`
  irreducible);
- an `L(D − A)` certificate with every `dⱼ < 0`.

## Statements for sign-off (Appendix A)

| | name | stage | statement (informal) |
|---|---|---|---|
| D-S0 | `phiInf_unique` | G3a | `φ` satisfies S5's two equations iff `φ = phiInf C` |
| D-S1 | `wdiv_exists` | G3a | a checked support with well-shaped multiplicities denotes a divisor (`wdivFun` has finite support) |
| D-S2 | `val_bridge` | G3a | each place of a checked fibre is a unique height-one prime `v` (`PlaceIs` exactly at `v`), and `v_p(z) ≤ exp k ↔ −k ≤ orderTop(ε z)` |
| D-S3 | `val_bridge_inf` | G3a | the same at infinity, through `phiInf` |
| D-S4 | `L_basis` | G3b | `checkL` passes ⇒ for the denoted `D`, `L(D) = span_ℚ(basisL)`, and `basisL` is linearly independent |
| D-S5 | `L_eq_bot` | G3b | `checkL` passes with `dⱼ < 0` for every `j < n` (read through `getD`; v2, M-2) ⇒ `L(D) = {0}` |
| D-S6 | `prin_sound` | G4a | `checkPrin` passes ⇒ `D = E + (a)` for the denoted `D`, `E` |
| D-S7 | `reduced_of_check` | G4b | `checkRed` passes ⇒ the denoted `D` is maximally reduced along the place `A` names, on `A.1`'s side (v2, M-3), and that place is rational |
| D-S8 | `reduced_unique` | G4b | the uniqueness half of Hess Prop. 8.2 (proof: the prototype's, §5; v2, L-4): along a rational `A`, if `D₁ + r₁A ~ D₂ + r₂A` with both maximally reduced, then `D₁ = D₂` and `r₁ = r₂` |
| D-S9 | `reduced_principal` | G4b | a maximally reduced `D` with `D + rA` principal is `0`, and `r = 0` |

**Proof sketches.**
- **D-S2/D-S3:** the prototype's `Bridge.lean` (`valuation_le_iff`, proved), applied to S7's ideal.
  Uniqueness of `v` comes from S8's injectivity and S7's maximality.
- **D-S4.** Let `z ∈ L(D)`.
  1. `g z ∈ O` (K4g and the Dedekind lemma), so `g z = Σ βₖ bₖ` (S4).
  2. Then `g h z = Σ (Sβ)ⱼ vⱼ` (K4).
  3. The key lemma (prototype `LocalData.dvd`, proved), at each `π^m ∥ gh` using K2 and K5, gives
     `π^m ∣ (Sβ)ⱼ`. So `λⱼ ∈ ℚ[x]` (`Finset.prod_dvd_of_coprime`).
  4. The key lemma at infinity (`inf_deg`, proved; `X ↦ 1/x`, using K2∞ and K6) gives
     `deg λⱼ ≤ dⱼ`.

  Membership:
  - at listed places, K2 and K2∞ through the bridge;
  - off them, `vⱼ = δ⁻¹·(integral)` with `δ` a unit (every height-one prime lies over a prime of
    `ℚ[x]`; those over listed primes are listed, by S8).

  Independence: `det N ≠ 0`, from K4.
- **D-S6:** at listed places through the bridge; off them, `a` and `a⁻¹` are both integral there.
- **D-S8:**
  - `1 ∈ L(D̃)` because `D̃ ≥ 0`.
  - `ℓ(D̃) ≤ ℓ(D̃ − A) + 1 = 1`, by the residue map at `A` into `ℚ` (its kernel is `L(D̃ − A)`).
    So `L(D̃) = ℚ`.
  - If `r₁ > r₂`, then `L(D̃₂ − A) ≅ L(D̃₁ + (r₁ − r₂ − 1)A) ∋ 1`, a contradiction. So `r₁ = r₂`.
  - Then `D̃₂ = D̃₁ + (b)` with `b ∈ L(D̃₁) = ℚ`, so `(b) = 0`.
  - No Riemann–Roch. A rational place forces the exact constant field `ℚ` (it embeds in `A`'s
    residue field).
- **D-S9:** D-S8 with `D₂ = 0`, which is reduced: `L(−A) = 0`, because a function with no poles is
  integral over `ℚ[x]` and over `o∞`, so it is algebraic over `ℚ` and a unit unless `0`.

## Feasibility (the prototype, proved)

| piece | file | lines | status |
|---|---|---|---|
| the key local lemma (`LocalData.dvd`), finite and infinite uses (`fin_dvd`, `inf_deg`) | `~/scratch/g3proto/Key.lean` | 221 | proved, standard axioms |
| `IsFractionRing (OC C) (FF C)`; the valuation bridge (`intValuation_eq`, `valuation_le_iff`) against `Risch.GC` | `~/scratch/g3proto/Bridge.lean` | 93 | proved, standard axioms (one hypothesis, `ord ε ≥ 0` on `OC`, is G2's `exists_ps_of_integral`) |

**Test cost:** the draft and Appendix B compile in 22–38 s, at 3.7 GB.

## Reach

- **Inherited from G1:** a residue field whose minimal polynomial is reducible modulo every prime
  cannot be certified by `checkIrrQ` (ADR 0025, "The irreducibility certificate's reach").
  - This bites here. The smooth quartic `x⁴ + y⁴ = 1` (`C_quart` on `main`) has one place at
    infinity, with residue field `ℚ(ζ₈)` (`z⁴ + 1`).
  - So that place cannot be witnessed, and no `L(D)` on that curve can be certified. The draft's
    non-hyperelliptic example is the Picard curve `y³ = x⁴ + 1` instead.
  - Stop trigger T8 covers a curve that needs such a place.
- **Precision:** a band beyond `|ys|` refuses (sound). The producer extends `ys` (Appendix B uses
  24 terms).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| checker | input | witness or problem data |
|---|---|---|
| all | the curve `C`; G1's basis `B` and `MaxCert`; `Bi`, `mci` (the local order at `t`) | problem data / certified objects (G1) |
| `checkSupp` | the fibres (`FibreW`) | witnesses certified by G2; per decision 2 they are a canonical enumeration (S8/S9), so stating `D` on them is not a chosen sub-problem |
| `checkL` | the multiplicities `m` | **problem data** (the divisor asked about), given on the listed places |
| `checkL` | `N`, `d`, `S`, `dexp`, `hexp`, `gexp`, `L`, `Linf` | witnesses. `δ`, `h`, `g`, the bands `Ψ_π`, `Ψ_∞`, the shift `S` and `A′ⱼ` are computed |
| `checkPrin` | `mD`, `mE` | problem data (the relation asked about) |
| `checkPrin` | `u`, `aexp`, `u′`, `aexp′` | witnesses (the function and its inverse). The orders are computed |
| `checkRed` | `m` (the claimed representative) and `A` | the claim and its reduction place. `A`'s rationality is checked |
| `checkRed` | `lc` | witness |

**No sub-problem is supplied.** Every statement quantifies over every passing witness.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `D = 0` | `ℓ = 1` on both curves | guards |
| negative degree (`−P0`, `−P01 − ∞`, `−∞ − c0`); `ℓ = 0` | all `dⱼ < 0` | guards |
| an empty finite support (`3∞` with no fibres; `δ = h = g = 1`) | passes, `ℓ = 2` | guard |
| a place of degree 4 (`x² − 2` on the cusp), of degree 3, of degree 2; `e = 2, 3` | passes | guards |
| zero witness data: a zero column of `N`; an empty `Linf`; `δ` one power short | refused | guards |
| a perturbed `L`, `L_∞` | refused | guards |
| `a = 0`; a constant `a` (divisor `0`) | refused; passes | guards |
| `A` out of range | refused | guard |
| a fibre listed twice; a fibre missing a place; an empty fibre at infinity; a fibre over `t − 1` as "infinity" | refused | guards |
| precision too short for a band | refused (sound, not complete) | v2: guard (the review's `Extra29`: the honest `(x)` refused at a short infinite witness) |
| an order beyond the precision (`a = x³⁰`, order 30 at two places, `|ys| = 24`) | refused, not read as 24 | guard (mutant P4) |
| multiplicity lists shorter than the places (`checkPrin`) | refused | guards (mutants S8, S9) |
| characteristic `p`, a zero derivation | not applicable: constants `ℚ`, no derivations in G3/G4 | — |
| `n = 1` | excluded by G1's `Curve.Valid` (`n ≥ 2`) | ADR 0025's guard |

### 3. Honest-input controls

Every refusal has passing honest inputs:
- 38 `L(D)` certificates (v2);
- 9 principal-divisor certificates (v2 adds `(x)` on `y² = x⁶ + 1` and on `y² = x³ + x`): on the Picard curve `(x)`, `(y − 1)`, `((y − 1)/x)`,
  `(y − 1)⁻¹` and a constant; on the cusp `(c1p − c1m)` and `(c1p − c0)`;
- reductions along `∞` (Picard: `0`, `P01`) and along `c0` (cusp: `0`).

Honest refusals (true "no" answers) are also guarded:
- `P01 + P0w` is not reduced along `∞`, since `ℓ(2∞) = 1`;
- `c1p` is not reduced along `c0` on the genus-0 cusp.

### 4. No unstated signatures

Every checker has a stated lemma:
- `checkSupp`: D-S1–D-S3;
- `checkL`: D-S4, D-S5;
- `checkPrin`: D-S6;
- `checkRed`: D-S7.

The Mathlib-side definitions are characterized by D-S0, D-S8 and D-S9.

### 5. Path coverage

There is no algorithm run in G3/G4. The path test (Appendix B, "Path test") follows the Picard curve
through every checker:
1. G1: the maximal order and the local order at `t`;
2. G2: the fibres over `0`, `1` and `∞`;
3. G3: `L(D)` certificates;
4. G4a: `4·P01 = 4∞ + ((y − 1)⁻¹)`;
5. G4b: `0` is maximally reduced along `∞`.

So the class of `4·P01 − 4∞` is `0`, represented by `0 + 4∞`.

### 6. Stand-ins

None. Every certificate comes from the producer. The left inverses are computed from the band
matrices the Lean checker itself prints (a two-pass producer, `run_passes.sh`), so the bands are the
checker's own.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a basis element outside `L(D)` (a pole too large at a listed finite or infinite place) | `L_basis` |
| a basis missing an element (`d` too small, an element moved, `v` not spanning at a prime) | `L_basis` |
| a prime outside the support dividing a basis element | `L_basis` |
| a claimed `L(D) = 0` that is not | `L_eq_bot` |
| a place of the support missed, duplicated or bogus; a fibre listed twice | `wdiv_exists`, `val_bridge` |
| places at infinity missed, or a finite fibre of `C.atInf` posing as infinity | `val_bridge_inf`, `L_basis` |
| a valuation read from an expansion that is not the place's | `val_bridge`, `val_bridge_inf` |
| a wrong choice of the isomorphism at infinity | `phiInf_unique` |
| a function with an unlisted zero or pole claimed to have a listed divisor; `a = 0` | `prin_sound` |
| a non-effective or non-reduced representative; a non-rational reduction place | `reduced_of_check` |
| two different reduced representatives of one class | `reduced_unique`, `reduced_principal` |
| v2 (review L-3): an order or a band read beyond the witness's precision (a saturated `sord`, a short `ys`, a padded `δ`) | `L_basis`, `prin_sound` |
| v2 (review M-3): a reduction place named on the wrong side (a witness valid on `C` and on `C.atInf`) | `reduced_of_check` |

`python3 scripts/check_failure_sites.py notes/decisions/0029-divisors-pic.md --section "Failure-site table" --draft ~/scratch/adr29/Draft.lean`:

```
ok   row a basis element outside `L(D)` (a pole too large at a listed finite or infinite place): L_basis
ok   row a basis missing an element (`d` too small, an element moved, `v` not spanning at a prime): L_basis
ok   row a prime outside the support dividing a basis element: L_basis
ok   row a claimed `L(D) = 0` that is not: L_eq_bot
ok   row a place of the support missed, duplicated or bogus; a fibre listed twice: wdiv_exists, val_bridge
ok   row places at infinity missed, or a finite fibre of `C.atInf` posing as infinity: val_bridge_inf, L_basis
ok   row a valuation read from an expansion that is not the place's: val_bridge, val_bridge_inf
ok   row a wrong choice of the isomorphism at infinity: phiInf_unique
ok   row a function with an unlisted zero or pole claimed to have a listed divisor; `a = 0`: prin_sound
ok   row a non-effective or non-reduced representative; a non-rational reduction place: reduced_of_check
ok   row two different reduced representatives of one class: reduced_unique, reduced_principal
ok   row v2 (review L-3): an order or a band read beyond the witness's precision (a saturated `sord`, a short `ys`, a padded `δ`): L_basis, prin_sound
ok   row v2 (review M-3): a reduction place named on the wrong side (a witness valid on `C` and on `C.atInf`): reduced_of_check
failure-site check passed (13 rows, draft /home/claude/scratch/adr29/Draft.lean)
(exit 0)
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py notes/decisions/0029-mutants.json` (the spec beside the draft, a copy of `~/scratch/adr29/mutants.json`; 45 mutants; helpers none; v2):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
S1 supp checkMax (S4): 1 #guard failures, 0 other errors -> caught
S2 supp checkMaxAt at infinity (S9): 0 #guard failures, 0 other errors -> survives (equivalent: (v2, review L-1) checkFibre C.atInf Bi uses Bi only through the expansions of unif, resgen and the separators, which certify normalized valuations, the residue degree and distinct places for any Bi with nonzero denominators; with Σ e·f = n the fundamental identity then lists every place over t. Maximality enters S9's proof only through zOC (membership in OC), not its conclusions. A proof-route debt: S9 (and so D-S3, D-S4) is proved with checkMaxAt; dropping it needs S9 re-proved without it)
S3 supp finite fibres check: 1 #guard failures, 0 other errors -> caught
S4 supp infinite fibre checks: 1 #guard failures, 0 other errors -> caught
S5 supp infinite fibre over t: 1 #guard failures, 0 other errors -> caught
S6 supp fibres distinct: 1 #guard failures, 0 other errors -> caught
S7 mults fibre count: 1 #guard failures, 0 other errors -> caught
S8 mults per-fibre length: 1 #guard failures, 0 other errors -> caught
S9 mults infinite length: 1 #guard failures, 0 other errors -> caught
B1 finite orders exact: 1 #guard failures, 0 other errors -> caught
B2 finite band within precision: 0 #guard failures, 0 other errors -> survives (required by L_basis: the finite band lies below the numerator's exact precision |ys| (G2's approx_elem_num). (v2, review M-1) Not reached: on the test curves the inexact window [N, T) is exact (the cusp's c0: y = s³ terminates) or one index at an unramified place, where the first-order error (∝ ∂F/∂y(P)·z₀) vanishes on πM, so the computed band is an invertible transform of the true one (argued, not machine-checked); the non-terminating ramified place of y² = x³ + x (v2, L-2) adds coverage)
B3 finite band misses delta's order: 27 #guard failures, 0 other errors -> caught
B4 K2 finite vanishing: 1 #guard failures, 0 other errors -> caught
B5 band one coefficient short: 43 #guard failures, 0 other errors -> caught
B6 Psi_pi only i = 0: 13 #guard failures, 0 other errors -> caught
I1 infinite band within precision: 0 #guard failures, 0 other errors -> survives (required by L_basis: the infinite band lies below |ys| (approx_elem_num on C.atInf). (v2, review M-1) Unreachable when every infinite place is totally ramified with ord w prime to e (the cusp, the Picard curve, y² = x³ + x): the order of Σ aᵢ(t)wⁱ is minᵢ(e·ord aᵢ + i·ord w) with a unique minimizing term needing only w's leading coefficient, so a band beyond T reads zeros, Ψ_∞ is singular and the check refuses. Reachable in principle with several infinite places (y² = x⁶ + 1, v2, L-2); no forgery found)
I2 K2 infinite vanishing: 1 #guard failures, 0 other errors -> caught
I3 infinite shift ignores d: 43 #guard failures, 0 other errors -> caught
I4 infinite band start: 46 #guard failures, 0 other errors -> caught
V1 leftInv row count: 0 #guard failures, 0 other errors -> survives (equivalent: a left inverse with fewer than c rows has L.getD a [] = [] for some a < c, so (L·Ψ)[a][a] = 0 ≠ 1 and leftInv fails anyway; extra rows are never read)
V2 leftInv diagonal only: 2 #guard failures, 0 other errors -> caught
L1 K4 N S = h delta I: 1 #guard failures, 0 other errors -> caught
L2 K4g g covers D: 1 #guard failures, 0 other errors -> caught
L3 K2 finite membership: 2 #guard failures, 0 other errors -> caught
L4 K5 left inverse at each fibre: 5 #guard failures, 0 other errors -> caught
L5 K2 infinite membership: 1 #guard failures, 0 other errors -> caught
L6 K6 left inverse at infinity: 5 #guard failures, 0 other errors -> caught
L7 shapes N: 0 #guard failures, 0 other errors -> survives (equivalent: N and S are read only through mget with default 0 (colN, mmul over n×n), by the check and by the meaning (vElem uses colN) alike, so a ragged or oversized N or S denotes the same elements the check examined)
L8a1 shape: d's length: 1 #guard failures, 0 other errors -> caught
L8a2 shapes: dexp, hexp, gexp: 0 #guard failures, 0 other errors -> survives (equivalent: dexp, hexp, gexp are read only through piPow's zip, by the check and by the meaning (vElem uses piPow) alike; a short gexp only weakens g, which is a proof-route witness (K4g; D-S4 holds without it). (v2, review M-2: d's length, L8a1, is split off))
L8b one left inverse per fibre: 1 #guard failures, 0 other errors -> caught
P1 prin a a^-1 = 1: 1 #guard failures, 0 other errors -> caught
P2 prin finite orders: 2 #guard failures, 0 other errors -> caught
P3 prin infinite orders: 3 #guard failures, 0 other errors -> caught
P4 prin finite order exact: 1 #guard failures, 0 other errors -> caught
P5 prin infinite order exact: 2 #guard failures, 0 other errors -> caught
P6 prin shapes: 0 #guard failures, 0 other errors -> survives (equivalent: u, u′, aexp, aexp′ are read through lget and piPow's zip by the check and by aElem alike)
R1 red effective (finite): 1 #guard failures, 0 other errors -> caught
R2 red effective (infinite): 1 #guard failures, 0 other errors -> caught
R3 red A in range: 0 #guard failures, 0 other errors -> survives (equivalent: an out-of-range A makes placeAt return the default PlaceW, whose μ = 0 has natDegree 0 ≠ 1, so the rationality conjunct (R4) refuses it)
R4 red A rational: 2 #guard failures, 0 other errors -> caught
R5 red L(D - A) certified: 1 #guard failures, 0 other errors -> caught
R6 red every d < 0: 2 #guard failures, 0 other errors -> caught
R7 subA infinite: 4 #guard failures, 0 other errors -> caught
R8 subA finite: 1 #guard failures, 0 other errors -> caught
summary: 37 caught, 6 equivalent, 2 required by a statement, 0 unexplained survivors []
```

**Exit code: 0.** The reviewer's corrected table, with S2 equivalent (the lead, review L-1).

- **v1 → v2:** v1 had 33 caught, 5 equivalent, 6 required. The review showed that S1, B1, P5 and
  L8a were reachable (M-1, M-2), and its forgeries are now tests.
- **The 6 equivalent mutants** (reasons in the spec):
  - V1: a short `L` fails `L·Ψ`'s diagonal;
  - L7, L8a2, P6: shapes read through defaults, identically by the check and by the meaning;
  - R3: an out-of-range `A` yields the default witness, which is not rational;
  - S2: `checkFibre` certifies the places over `t` for any `Bi` with nonzero denominators. A
    proof-route debt: S9 is proved with `checkMaxAt`.
- **The 2 required listings** (rule 7; a build-stage debt each), with the reviewer's arguments in the
  spec:
  - B2 (the finite band within `|ys|`): not reached; the first-order error is invertible on `πM`
    (argued);
  - I1 (the infinite band within `|ys|`): unreachable when every infinite place is totally
    ramified; reachable in principle with several infinite places (`y² = x⁶ + 1` is now tested; no
    forgery found).
- **Caught, but showing completeness, not soundness** (v2, review L-5). Of the 37:
  - B3, B5, B6, I3 and I4 are caught **only** by honest guards failing (the review's
    `mut/modify.out`). This is inherent to modifying mutants.
  - L2 (K4g) is caught only by the guard refusing `g = 1`, a true claim (`g` is a proof-route
    witness).
  - L8a1 (`d`'s length) is, since M-2, a pure shape check. Its catching guard (the reviewer's
    truncated `d`) is refused also as a true claim by `checkL`. Its `checkRed` instance is refused
    by the `getD` reading itself.

  So 29 of the 37 are caught by a forgery's refusal.
- **K1 does not appear:** G3 adds no fibre-sum conjunct (decision 4).

### 9. Corpus reach

**No corpus reach is claimed.** G3 and G4 add no entry point.

## Statement-level controls

For each key hypothesis, an input shows the statement false without it. Rows marked **argued** have no
constructed example. At the build, `Test/Adr29Statements.lean` and
`scripts/test_adr29_statements.py` follow ADR 0023's and ADR 0025's pattern: verbatim restatements,
`type_of%` `rfl`, `#same_binders`, and a perturbation list.

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| D-S8 | `hA : A.IsRational` | the cusp (genus 0), `A = c2` (degree 4). `D₁ = c1p` and `D₂ = c1m` are effective; `L(Dᵢ − A) = 0` (certified, every `d < 0`); `D₁ = D₂ + (a)` with `a = (y − x)/(y + x)` (`checkPrin` passes). Yet `D₁ ≠ D₂` (distinct places, S8). Guards in Appendix B; only `checkRed`'s rationality conjunct refuses (mutant R4 accepts) |
| D-S8 | effectivity (`IsReducedAlong`'s `0 ≤ D`) | the cusp along `A = c0`: `D₂ = c1p − c0` has `L(D₂ − A) = 0` (certified), and `D₂ = 0 + (a)` (`checkPrin` passes). So `D₁ = 0` and `D₂` (both `r = 0`) are equivalent and distinct |
| D-S8 | `L(D − A) = 0` (`IsReducedAlong`) | `D₁ = A`, `r₁ = 0` and `D₂ = 0`, `r₂ = 1`: `D₁ + 0A = D₂ + 1A`, both effective, `D₁ ≠ D₂`. `L(D₁ − A) = L(0) ∋ 1` (certified: `ℓ = 1`) |
| D-S9 | the same three | the same inputs |
| D-S7 | (v2, M-3) the dispatch on `A.1` | `y² = x⁶ + 1`: `C.atInf = C`, and the finite place `(0, 1)`'s witness passes `checkPlace` on both (guards). Matching on `p`'s side instead would let the place `A` names be `∞₊` |
| D-S4, D-S5 | `checkL` | each conjunct: the forgeries and the mutation table (item 8) |
| D-S6 | `checkPrin`'s `a·a⁻¹ = 1` | `a = x − 2` on the Picard curve: every listed order is right (`0` at the finite places, `−3` at `∞`), but `a` has a zero over `x = 2`, off the support. Refused only by the inverse check (mutant P1 accepts) |
| D-S2, D-S3 | `checkMax`, `checkMaxAt` | **argued:** without a maximal order, S8/S9 do not apply. A non-maximal order's fibre need not list every place (ADR 0025, M-27) |

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | risk |
|---|---|---|---|---|
| G3a | G3-D1–D9; D-S0–D-S3 (the bridge, ported from the prototype; `phiInf`'s uniqueness; finite support) | 600–1,000 | 3 days | low (bridge proved) |
| G3b | G3-D10–D11 (the checker); D-S4, D-S5 (the key lemma, ported; bands ↔ expansion coefficients through G2's `approx_elem_num`; the infinite transport through `phiInf` and `recip`; assembly; independence) | 1,900–2,500 | 6 days | **high** (the band ↔ series correspondence, the infinite transport) |
| G4a | G4-D12; D-S6 | 700–1,300 | 3 days | medium |
| G4b | G4-D13; D-S7–D-S9 (`ℓ ≤ ℓ(D − A) + 1` by the residue map; `L(D + (b)) = b⁻¹L(D)`; the constants) | 1,300–2,200 | 5 days | medium |
| **G3+G4** | | **4,500–7,000** | **caps 17 days** | |

**Merges:** G3a+G3b at a milestone through `gate_merge.sh`, then G4a+G4b.

**Stop triggers:**
- **T1:** a forgery passes a final checker.
- **T2:** a statement, or a statement's encoding (v2, review M-2, M-3), needs to change (stop and report).
- **T3:** the valuation bridge (G3a) over 600 lines, or needing more than S7's `IsPlaceValuation`.
- **T4:** the band ↔ expansion correspondence (G3b) over 1,200 lines, or needing series division.
- **T5:** a `Test/` file over 300 s or 6 GB.
- **T6:** any stage over 1.5× its upper line estimate or its timebox.
- **T7:** G4b's `ℓ(D) ≤ ℓ(D − A) + 1`, or the constants lemma, needing Riemann–Roch or the genus.
  Riemann–Roch is out of scope (decision 3).
- **T8:** a needed curve has a place G2 cannot witness (the `z⁴ + 1` reach gap). Report; do not
  extend G1 here.

## Open questions for the lead

1. **K4g (`g`).** Keep it as a proof-route witness (the draft), or drop it and prove D-S4 with a
   local Dedekind argument at each prime (a smaller certificate, a harder proof)?
2. **The reduction place.** The draft allows any listed rational place, finite or infinite.
   Restrict it to infinite places (the usual choice, as in ADR 0023), or keep it general?
3. **Required conjuncts** (item 8): each is a build-stage debt (remove the conjunct and confirm the
   named proof fails). Accept these listings?

## Commands run (2026-11-14)

- Pass 1: `~/venvs/risch/bin/python -I prod.py > Data.lean`. Pass 2: `lake env lean Pass2.lean`
  prints the bands. Pass 3: `prod.py --linv psi.out > Linv.lean`, then `checkL` on every case.
  All of it is in `~/scratch/adr29/run_passes.sh`.
- `lake env lean ~/scratch/adr29/All.lean` (Draft + Data + Linv + Tests, from `~/scratch/wt-adr29`):
  no errors, 132 guards (v2), 30 s, 3.7 GB.
- `python3 scripts/check_failure_sites.py notes/decisions/0029-divisors-pic.md --section
  "Failure-site table" --draft ~/scratch/adr29/Draft.lean`: item 7.
- `python3 scripts/mutate_common.py notes/decisions/0029-mutants.json` (the spec, also
  `~/scratch/adr29/mutants.json`): item 8.

## Appendix A: the Lean draft (`~/scratch/adr29/Draft.lean`, verbatim)

```lean
import Risch.GC.Places.Fibre

/-!
# ADR 0029 (draft v2): divisors and `Pic⁰` on general curves (roadmap stages G3 and G4)

The definitions and statements for sign-off. Statements are `sorry`; definitions are complete.
Built on ADR 0025 (G1: curves, orders, `C.atInf`; G2: places and fibres, S6–S9).

* **G3a (definitions)**: `phiInf` (S5's isomorphism, fixed), `InfPlace`, `Place`, `Place.val`,
  `Divisor`, `LSpace` (Riemann–Roch spaces), `PrincipalRel` (`D = E + (a)`), `Place.IsRational`,
  `IsReducedAlong`; the witnessed side `PlaceIs`, `WSupp`, `Mults`, `wdivFun` (the divisor a
  witnessed divisor denotes). Statements D-S1 (`wdiv_exists`), D-S2/D-S3 (the valuation bridge).
* **G3b (Riemann–Roch spaces)**: `LCert`, `checkL` (Hess, JSC 33 (2002) Thm 5.1 as a certificate:
  the band matrices `Ψ_π`, `Ψ_∞` with left inverses), `basisL`. Statements D-S4 (`L_basis`), D-S5
  (`L_eq_bot`).
* **G4a (principal divisors)**: `PCert`, `checkPrin`. Statement D-S6 (`prin_sound`).
* **G4b (reduced representatives)**: `checkRed`. Statements D-S7 (`reduced_of_check`), D-S8
  (`reduced_unique`, Hess Prop. 8.2), D-S9 (`reduced_principal`).
-/

namespace Risch.GC

open CompPoly IsDedekindDomain

/-! ## G3a: the Mathlib side -/

section Divisors

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

instance factAtInf : Fact (Irreducible C.atInf.toPolyK) := ⟨irreducible_atInf C⟩

instance instFractionOC : IsFractionRing (OC C) (FF C) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc ℚ) (FF C)

/-- **G3-D1.** S5's isomorphism `FF C ≃ FF C.atInf` (`x ↦ 1/t`, `y ↦ w/t^E`), fixed. It is unique
(`phiInf_unique`): a ring hom out of `FF C` is determined by the images of `x` and `y`. -/
noncomputable def phiInf : FF C ≃+* FF C.atInf := Classical.choose (atInf_equiv (C := C))

/-- **G3-D2.** The places of `FF C`: the height-one primes of `OC C` (finite places) and those of
`OC C.atInf` over `t = 0` (infinite places). -/
def InfPlace : Type :=
  {w : HeightOneSpectrum (OC C.atInf) //
    algebraMap (Polynomial ℚ) (OC C.atInf) Polynomial.X ∈ w.asIdeal}

abbrev Place : Type := HeightOneSpectrum (OC C) ⊕ InfPlace C

/-- **G3-D2.** The valuation of `z` at a place (Mathlib's `HeightOneSpectrum.valuation`;
`v(z) = exp (-ord z)`); at an infinite place, through `phiInf`. -/
noncomputable def Place.val : Place C → FF C → WithZero (Multiplicative ℤ)
  | .inl v, z => v.valuation (FF C) z
  | .inr w, z => w.1.valuation (FF C.atInf) (phiInf C z)

/-- **G3-D3.** Divisors: finitely supported functions on the places. -/
abbrev Divisor : Type := Place C →₀ ℤ

/-- **G3-D4.** The Riemann–Roch space `L(D) = {z : ord_p z ≥ -D(p) for every place p}` (`0 ∈ L(D)`). -/
def LSpace (D : Divisor C) : Set (FF C) := {z | ∀ p, Place.val C p z ≤ WithZero.exp (D p)}

/-- **G3-D5.** `D = E + (a)`: `a ≠ 0` and `ord_p a = D(p) - E(p)` at every place. -/
def PrincipalRel (D E : Divisor C) (a : FF C) : Prop :=
  a ≠ 0 ∧ ∀ p, Place.val C p a = WithZero.exp (E p - D p)

/-- **G3-D6.** A place of degree 1: its residue field is `ℚ`. -/
def Place.IsRational : Place C → Prop
  | .inl v => ∀ z : OC C, ∃ q : ℚ, z - algebraMap (Polynomial ℚ) (OC C) (Polynomial.C q) ∈ v.asIdeal
  | .inr w => ∀ z : OC C.atInf, ∃ q : ℚ,
      z - algebraMap (Polynomial ℚ) (OC C.atInf) (Polynomial.C q) ∈ w.1.asIdeal

/-- **G3-D7.** Hess Def. 8.1 (p.437): `D` is maximally reduced along `A`: `D ≥ 0` and `L(D - A) = 0`.
Hess asks `dim(D − rA) = 0` for all `r ≥ 1`; that is equivalent, as `A ≥ 0` gives
`L(D − rA) ⊆ L(D − A)` (v2, review L-4). -/
def IsReducedAlong (A : Place C) (D : Divisor C) : Prop :=
  0 ≤ D ∧ LSpace C (D - Finsupp.single A 1) = {0}

end Divisors

/-! ## G3a: the witnessed side -/

section Witnessed

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **G3-D8.** `P` is the place of the witness `w`: some expansion with `w`'s data (S6) has
valuation `P` (S7). By S8/S9 each checked witness has exactly one such `P`. -/
def PlaceIs (w : PlaceW) (P : Ideal (OC C)) : Prop :=
  ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
    IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P

/-- **G3-D9.** A witnessed support: fibres over distinct irreducible `π` (finite), and the fibre of
`C.atInf` over `t`. Multiplicities, one per listed place. -/
structure WSupp where
  fins : List FibreW
  inf : FibreW
deriving Inhabited

structure Mults where
  fin : List (List ℤ)
  inf : List ℤ
deriving Inhabited

open Classical in
/-- **G3-D9.** The divisor a witnessed divisor denotes: at a place, the multiplicity of the listed
witness that it is (`PlaceIs`), and `0` at places not listed. -/
noncomputable def wdivFun (s : WSupp) (m : Mults) : Place C → ℤ
  | .inl v => (((s.fins.zip m.fin).flatMap fun fm => fm.1.places.zip fm.2).map
      fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum
  | .inr w => ((s.inf.places.zip m.inf).map
      fun wk => if PlaceIs C.atInf wk.1 w.1.asIdeal then wk.2 else 0).sum

end Witnessed

/-! ## G3b: the computable side -/

/-- `π^k` products over the listed fibres. -/
def piPow (ps : List PQ) (ex : List ℕ) : PQ := ((ps.zip ex).map fun pk => pk.1 ^ pk.2).prod

/-- Column `j` of a polynomial matrix (rows `k < n`). -/
def colN (N : Mat) (n j : ℕ) : List PQ := (List.range n).map fun k => mget N k j

/-- A truncated series' coefficient at an integer index (`0` below `0`). -/
def iget (s : List PQ) (k : ℤ) : PQ := if k < 0 then 0 else lget s k.toNat

/-- The `θ`-coordinates (length `deg μ`) of a residue. -/
def resCoords (μ a : PQ) : List ℚ := (List.range μ.natDegree).map fun i => (nred μ a).coeff i

/-- The power basis `1, y, …, y^{n-1}` as an order basis (a computation device only). -/
def powB (n : ℕ) : OrderBasis :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : PQ) else 0,
   List.replicate n 1⟩

/-- `L·Ψ = I` for `Ψ` given by its columns (`L` by rows): the band map is injective. -/
def leftInv (L : List (List ℚ)) (cols : List (List ℚ)) : Bool :=
  let c := cols.length
  L.length == c &&
  (List.range c).all fun a => (List.range c).all fun b =>
    (((L.getD a []).zip (cols.getD b [])).map fun p => p.1 * p.2).sum == if a = b then 1 else 0

/-- A witnessed support is well formed: the maximal order (S4) and the local order of `C.atInf` at
`t` (S9 v3, no `p = t` condition), every fibre checks (S8), the fibre polynomials are distinct, and
the fibre at infinity is over `t` (S9). -/
def checkSupp (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) : Bool :=
  let ps := s.fins.map (·.π)
  checkMax C B mc && checkMaxAt C.atInf Bi mci &&
  s.fins.all (checkFibre C B) && checkFibre C.atInf Bi s.inf && s.inf.π == pX &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-- Multiplicities match the support's shape. -/
def checkMults (s : WSupp) (m : Mults) : Bool :=
  m.fin.length == s.fins.length &&
  (s.fins.zip m.fin).all (fun fm => fm.2.length == fm.1.places.length) &&
  m.inf.length == s.inf.places.length

/-- **G3-D10.** An `L(D)` certificate (witnesses only, rule 9c): `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ` with
`δ = Π πᵢ^dexpᵢ`; integers `dⱼ`; `N S = h δ I` with `h = Π πᵢ^hexpᵢ`; `g = Π πᵢ^gexpᵢ` covering
`D`'s positive part; left inverses `L` (one per fibre) and `Linf` of the band matrices. -/
structure LCert where
  N : Mat
  d : List ℤ
  S : Mat
  dexp : List ℕ
  hexp : List ℕ
  gexp : List ℕ
  L : List (List (List ℚ))
  Linf : List (List ℚ)
deriving Inhabited

section Bands

variable (C : Curve) (B : OrderBasis)

/-- At a finite place `w` (multiplicity `m`) of a fibre: the numerator series of the element with
coordinates `u`, and the band start `lo = o - m`, where `o` is the order of the denominator
`(Π den) · δ` at `w`. Returns `(lo, numerator, ok)`, `ok` = exact orders and enough precision. -/
def finBand (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) : ℤ × List PQ × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let oD := sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T))
  let oδ := sord w.μ T (sevalQ w.μ T δ (w.xs T))
  let lo : ℤ := (oD + oδ : ℕ) - m
  (lo, (w.elemSeries C B T u).1, oD < T && oδ < T && lo + w.e ≤ N)

/-- K2 at a finite place: the numerator vanishes below the band (`ord vⱼ ≥ -m`). -/
def memFin (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) : Bool :=
  let (lo, num, ok) := finBand C B δ w m u
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

/-- The band entries (`θ`-coordinates of the `e` coefficients from `lo`) at a finite place. -/
def bandFin (δ : PQ) (w : PlaceW) (m : ℤ) (u : List PQ) : List ℚ :=
  let (lo, num, _) := finBand C B δ w m u
  (List.range w.e).flatMap fun r => resCoords w.μ (iget num (lo + r))

/-- `Ψ_π` by columns `(j, i)`, `i < deg π`: the bands of `xⁱ vⱼ` over the fibre's places. -/
def psiFin (N : Mat) (δ : PQ) (fw : FibreW) (ms : List ℤ) : List (List ℚ) :=
  (List.range C.n).flatMap fun j => (List.range fw.π.natDegree).map fun i =>
    (fw.places.zip ms).flatMap fun wm => bandFin C B δ wm.1 wm.2 ((colN N C.n j).map (pX ^ i * ·))

/-- At infinity: `φ(xᵈʲ vⱼ) = t^{-S} A'ⱼ(t, w) / Q̃(t)` with `Q = δ·Π den`, `Q̃` its reversal
(`Q̃(0) ≠ 0`), and `A'ⱼ` polynomial in `t, w` (coordinates over the power basis of `C.atInf`).
Returns `(S, [A'ⱼ])`. -/
def infCoords (N : Mat) (δ : PQ) (d : List ℤ) : ℤ × List (List PQ) :=
  let n := C.n
  let E := C.infExp
  let Q := δ * denExcept B n n
  let cs := (List.range n).map fun j => numPolyL B n (colN N n j)
  let Ks := cs.map fun c => (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0
  let ss : List ℤ := (List.range n).map fun j => (Ks.getD j 0 : ℤ) + d.getD j 0 - Q.natDegree
  let S := ss.foldl max (ss.getD 0 0)
  (S, (List.range n).map fun j =>
    let c := cs.getD j []
    let K := Ks.getD j 0
    (List.range n).map fun i => pX ^ (S - ss.getD j 0).toNat * recip (lget c i) (K - E * i))

/-- K2 and the band at an infinite place `w` (multiplicity `m`): `lo = e·S - m`. -/
def infBand (S : ℤ) (w : PlaceW) (m : ℤ) (a : List PQ) : ℤ × List PQ × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let lo : ℤ := w.e * S - m
  (lo, (w.elemSeries C.atInf (powB C.n) T a).1, lo + w.e ≤ N)

def memInf (S : ℤ) (w : PlaceW) (m : ℤ) (a : List PQ) : Bool :=
  let (lo, num, ok) := infBand C S w m a
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

def psiInf (S : ℤ) (As : List (List PQ)) (fw : FibreW) (ms : List ℤ) : List (List ℚ) :=
  As.map fun a => (fw.places.zip ms).flatMap fun wm =>
    let (lo, num, _) := infBand C S wm.1 wm.2 a
    (List.range wm.1.e).flatMap fun r => resCoords wm.1.μ (iget num (lo + r))

end Bands

/-- **G3-D10.** The `L(D)` check (Hess Thm 5.1 as a certificate; multiplications and comparisons):
the support and shapes; K4 `N S = h δ I`; K4g `gᵢ·e_P ≥ D(P)`; at each fibre K2 (membership) and
K5 (`L_π Ψ_π = I`); at infinity K2∞ and K6 (`L_∞ Ψ_∞ = I`). G2's `checkFibre` already checks
`Σ e·f = n` (K1; also implied by K5 with distinct places). `g` (K4g) is a proof-route witness: it
makes `z ∈ L(D) ⇒ g z ∈ O` global; D-S4 holds without it (a local argument at each prime). -/
def checkL (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (lc : LCert) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSupp C B mc Bi mci s && checkMults s m &&
  lc.N.length == n && lc.N.all (·.length == n) && lc.S.length == n && lc.S.all (·.length == n) &&
  lc.d.length == n && lc.dexp.length == r && lc.hexp.length == r && lc.gexp.length == r &&
  lc.L.length == r &&
  -- K4
  meq (mmul lc.N lc.S n n n) ((mid n).map (·.map (h * δ * ·))) n n &&
  -- K4g
  ((s.fins.zip m.fin).zip lc.gexp).all (fun fmg => (fmg.1.1.places.zip fmg.1.2).all
    fun wm => wm.2 ≤ (fmg.2 * wm.1.e : ℕ)) &&
  -- K2, K5 at each fibre
  ((s.fins.zip m.fin).zip lc.L).all (fun fmL =>
    let fw := fmL.1.1
    let ms := fmL.1.2
    (fw.places.zip ms).all (fun wm => (List.range n).all fun j => memFin C B δ wm.1 wm.2 (colN lc.N n j)) &&
    leftInv fmL.2 (psiFin C B lc.N δ fw ms)) &&
  -- K2∞, K6
  (let (S, As) := infCoords C B lc.N δ lc.d
   (s.inf.places.zip m.inf).all (fun wm => As.all fun a => memInf C S wm.1 wm.2 a) &&
   leftInv lc.Linf (psiInf C S As s.inf m.inf))

section Basis

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The certified elements `vⱼ = δ⁻¹ Σₖ N[k][j] bₖ`. -/
noncomputable def vElem (B : OrderBasis) (s : WSupp) (lc : LCert) (j : ℕ) : FF C :=
  vecL B C (colN lc.N C.n j) /
    algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.dexp))

/-- The index set `{(j, i) : j < n, 0 ≤ i ≤ dⱼ}`. -/
abbrev LIdx (lc : LCert) : Type := Σ j : Fin C.n, Fin (lc.d.getD j 0 + 1).toNat

/-- **G3-D11.** The certified basis `{xⁱ vⱼ : 0 ≤ i ≤ dⱼ}` (Hess Thm 5.1). -/
noncomputable def basisL (B : OrderBasis) (s : WSupp) (lc : LCert) : LIdx C lc → FF C :=
  fun ji => xF C ^ (ji.2 : ℕ) * vElem C B s lc ji.1

end Basis

/-! ## G4: principal divisors and reduced representatives (computable side) -/

/-- **G4-D12.** A principal-divisor certificate: `a = δₐ⁻¹ Σ uₖ bₖ` and its inverse
`a⁻¹ = δ'⁻¹ Σ u'ₖ bₖ` (both denominators over the listed fibres). -/
structure PCert where
  u : List PQ
  aexp : List ℕ
  u' : List PQ
  aexp' : List ℕ
deriving Inhabited

/-- Coordinates of a product (structure constants of the checked basis, G1's `MaxCert.m`). -/
def prodCoords (n : ℕ) (mc : MaxCert) (u v : List PQ) : List PQ :=
  (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 mc i j k).sum

/-- The exact order of the element with coordinates `u` over denominator `δ` at a finite place:
`some (ord)` if the numerator's order is below the precision, else `none`. -/
def ordFin (C : Curve) (B : OrderBasis) (δ : PQ) (w : PlaceW) (u : List PQ) : Option ℤ :=
  let (lo, num, ok) := finBand C B δ w 0 u
  let N := w.ys.length
  let k := sord w.μ N num
  if ok && k < N then some ((k : ℤ) - lo) else none

/-- The exact order at an infinite place (`d = 0`, one element). -/
def ordInf (C : Curve) (B : OrderBasis) (δ : PQ) (w : PlaceW) (u : List PQ) : Option ℤ :=
  let (S, As) := infCoords C B (u.map fun c => [c]) δ [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let k := sord w.μ N num
  if k < N then some ((k : ℤ) - w.e * S) else none

/-- **G4-D12.** `D = E + (a)` checked place by place: `a · a⁻¹ = 1` (so `a` is a unit off the listed
fibres), and `ord_P a = D(P) - E(P)` exactly at every listed place, finite and infinite. -/
def checkPrin (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (mD mE : Mults) (pc : PCert) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSupp C B mc Bi mci s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-- Lower the multiplicity of one listed place by 1 (`A = (isInf, fibre, place)`). -/
def Mults.subA (m : Mults) (A : Bool × ℕ × ℕ) : Mults :=
  if A.1 then { m with inf := m.inf.modify A.2.2 (· - 1) }
  else { m with fin := m.fin.modify A.2.1 (·.modify A.2.2 (· - 1)) }

/-- The witness of the listed place `A`. -/
def WSupp.placeAt (s : WSupp) (A : Bool × ℕ × ℕ) : PlaceW :=
  if A.1 then s.inf.places.getD A.2.2 default else ((s.fins.getD A.2.1 default).places).getD A.2.2 default

/-- **G4-D13.** `D` is maximally reduced along the listed rational place `A`: all multiplicities
`≥ 0`, `A`'s residue field is `ℚ` (`deg μ = 1`), and an `L(D - A)` certificate with every `dⱼ < 0`
for `j < n`, read through `getD` (so `L(D - A) = 0`; v2, review M-2). -/
def checkRed (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert) : Bool :=
  m.fin.all (·.all (0 ≤ ·)) && m.inf.all (0 ≤ ·) &&
  (if A.1 then A.2.2 < s.inf.places.length
   else A.2.1 < s.fins.length && A.2.2 < ((s.fins.getD A.2.1 default).places).length) &&
  (s.placeAt A).μ.natDegree == 1 &&
  checkL C B mc Bi mci s (m.subA A) lc && (List.range C.n).all fun j => lc.d.getD j 0 < 0

/-! ## Statements -/

section Statements

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **D-S0 (G3a).** `phiInf` is S5's isomorphism, and the only one. -/
theorem phiInf_unique (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔
      φ = phiInf C := by
  sorry

/-- **D-S1 (G3a).** A checked support and well-shaped multiplicities denote a divisor: the function
`wdivFun` has finite support. -/
theorem wdiv_exists (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  sorry

/-- **D-S2 (G3a), the valuation bridge (finite places).** Each place of a checked fibre is a unique
height-one prime `v`, and at `v` Mathlib's valuation is `exp (-ord_t ∘ ε)`. -/
theorem val_bridge (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (fw : FibreW)
    (h : checkFibre C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  sorry

/-- **D-S3 (G3a), the valuation bridge (infinite places).** The same at infinity, through `phiInf`. -/
theorem val_bridge_inf (Bi : OrderBasis) (mci : MaxCert) (hBi : checkMaxAt C.atInf Bi mci = true)
    (fw : FibreW) (hπ : fw.π = pX) (h : checkFibre C.atInf Bi fw = true)
    (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  sorry

/-- **D-S4 (G3b), the certified basis of `L(D)`** (Hess Thm 5.1): for the divisor `D` the
witnessed divisor denotes, `L(D)` is the `ℚ`-span of `{xⁱ vⱼ : 0 ≤ i ≤ dⱼ}`, which is linearly
independent; so `ℓ(D) = Σⱼ max(0, dⱼ + 1)`. -/
theorem L_basis (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧
      LinearIndependent ℚ (basisL C B s lc) := by
  sorry

/-- **D-S5 (G3b).** A certificate with every `dⱼ < 0` proves `L(D) = 0` (`d` read through `getD`, as
`basisL` reads it; v2, review M-2). -/
theorem L_eq_bot (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧ LSpace C D = {0} := by
  sorry

/-- The element `a = δₐ⁻¹ Σ uₖ bₖ` of a principal-divisor certificate. -/
noncomputable def aElem (B : OrderBasis) (s : WSupp) (pc : PCert) : FF C :=
  vecL B C pc.u / algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))

/-- **D-S6 (G4a).** A passing principal-divisor certificate proves `D = E + (a)`. -/
theorem prin_sound (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (mD mE : Mults) (pc : PCert) (h : checkPrin C B mc Bi mci s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  sorry

/-- **D-S7 (G4b).** A passing reduction certificate: the divisor is maximally reduced along the
place `A` names, on the side `A.1` names (v2, review M-3), and that place is rational. -/
theorem reduced_of_check (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (s : WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert)
    (h : checkRed C B mc Bi mci s m A lc = true) :
    ∃ (D : Divisor C) (p : Place C), ⇑D = wdivFun C s m ∧
      (if A.1 then ∃ w : InfPlace C, p = .inr w ∧ PlaceIs C.atInf (s.placeAt A) w.1.asIdeal
       else ∃ v, p = .inl v ∧ PlaceIs C (s.placeAt A) v.asIdeal) ∧
      Place.IsRational C p ∧ IsReducedAlong C p D := by
  sorry

/-- **D-S8 (G4b), uniqueness of reduced representatives**: the uniqueness half of Hess Prop. 8.2
(p.438), proved directly (the G3 prototype's report §5; Hess's proof uses existence, i.e. Riemann's
inequality). Along a rational place, `D₁ + r₁A ~ D₂ + r₂A` with both `Dᵢ` maximally reduced forces
`D₁ = D₂` and `r₁ = r₂` (v2, review L-4). -/
theorem reduced_unique (A : Place C) (hA : Place.IsRational C A) (D₁ D₂ : Divisor C)
    (h₁ : IsReducedAlong C A D₁) (h₂ : IsReducedAlong C A D₂) (r₁ r₂ : ℤ) (a : FF C)
    (ha : PrincipalRel C (D₁ + r₁ • Finsupp.single A 1) (D₂ + r₂ • Finsupp.single A 1) a) :
    D₁ = D₂ ∧ r₁ = r₂ := by
  sorry

/-- **D-S9 (G4b), the analogue of `reduced_principal`.** A maximally reduced `D` with `D + rA`
principal is `0`, and `r = 0`. -/
theorem reduced_principal (A : Place C) (hA : Place.IsRational C A) (D : Divisor C)
    (hD : IsReducedAlong C A D) (r : ℤ) (a : FF C)
    (ha : PrincipalRel C (D + r • Finsupp.single A 1) 0 a) : D = 0 ∧ r = 0 := by
  sorry

end Statements

end Risch.GC
```

## Appendix B: the tests (`~/scratch/adr29/Data.lean`, `LinvW.lean`, `Tests.lean`, verbatim; compiled appended to Appendix A)

Data from `~/scratch/adr29/prod.py` (untrusted; `run_passes.sh`). The left inverses `L` are computed from the band matrices the checker itself prints.

### Data.lean

```lean
-- Generated by ~/scratch/adr29/prod.py (untrusted data for the checkers).

namespace Risch.GC

open CompPoly

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MC_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_cusp_c0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_c0], []⟩

def PW_cusp_c1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(3/128 : ℚ)], ofList [(-3/256 : ℚ)], ofList [(7/1024 : ℚ)], ofList [(-9/2048 : ℚ)], ofList [(99/32768 : ℚ)], ofList [(-143/65536 : ℚ)], ofList [(429/262144 : ℚ)], ofList [(-663/524288 : ℚ)], ofList [(4199/4194304 : ℚ)], ofList [(-6783/8388608 : ℚ)], ofList [(22287/33554432 : ℚ)], ofList [(-37145/67108864 : ℚ)], ofList [(1002915/2147483648 : ℚ)], ofList [(-1710855/4294967296 : ℚ)], ofList [(5892945/17179869184 : ℚ)], ofList [(-10235115/34359738368 : ℚ)], ofList [(71645805/274877906944 : ℚ)], ofList [(-126233085/549755813888 : ℚ)], ofList [(447553665/2199023255552 : ℚ)], ofList [(-797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(11435320455/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_c1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-3/128 : ℚ)], ofList [(3/256 : ℚ)], ofList [(-7/1024 : ℚ)], ofList [(9/2048 : ℚ)], ofList [(-99/32768 : ℚ)], ofList [(143/65536 : ℚ)], ofList [(-429/262144 : ℚ)], ofList [(663/524288 : ℚ)], ofList [(-4199/4194304 : ℚ)], ofList [(6783/8388608 : ℚ)], ofList [(-22287/33554432 : ℚ)], ofList [(37145/67108864 : ℚ)], ofList [(-1002915/2147483648 : ℚ)], ofList [(1710855/4294967296 : ℚ)], ofList [(-5892945/17179869184 : ℚ)], ofList [(10235115/34359738368 : ℚ)], ofList [(-71645805/274877906944 : ℚ)], ofList [(126233085/549755813888 : ℚ)], ofList [(-447553665/2199023255552 : ℚ)], ofList [(797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-11435320455/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_c1p, PW_cusp_c1m], [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]]⟩

def PW_cusp_c2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], ofList [(0 : ℚ), (-3/1024 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (7/8192 : ℚ)], ofList [(0 : ℚ), (-9/16384 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (99/524288 : ℚ)], ofList [(0 : ℚ), (-143/1048576 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (429/8388608 : ℚ)], ofList [(0 : ℚ), (-663/16777216 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4199/268435456 : ℚ)], ofList [(0 : ℚ), (-6783/536870912 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (22287/4294967296 : ℚ)], ofList [(0 : ℚ), (-37145/8589934592 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1002915/549755813888 : ℚ)], ofList [(0 : ℚ), (-1710855/1099511627776 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (5892945/8796093022208 : ℚ)], ofList [(0 : ℚ), (-10235115/17592186044416 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (71645805/281474976710656 : ℚ)], ofList [(0 : ℚ), (-126233085/562949953421312 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (447553665/4503599627370496 : ℚ)], ofList [(0 : ℚ), (-797813055/9007199254740992 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (11435320455/288230376151711744 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_cusp2 : FibreW := ⟨ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_cusp_c2], []⟩

def PW_cusp_cinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_cusp : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_cinf], []⟩

def PW_cusp_ct1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-1/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-5/128 : ℚ)], ofList [(7/256 : ℚ)], ofList [(-21/1024 : ℚ)], ofList [(33/2048 : ℚ)], ofList [(-429/32768 : ℚ)], ofList [(715/65536 : ℚ)], ofList [(-2431/262144 : ℚ)], ofList [(4199/524288 : ℚ)], ofList [(-29393/4194304 : ℚ)], ofList [(52003/8388608 : ℚ)], ofList [(-185725/33554432 : ℚ)], ofList [(334305/67108864 : ℚ)], ofList [(-9694845/2147483648 : ℚ)], ofList [(17678835/4294967296 : ℚ)], ofList [(-64822395/17179869184 : ℚ)], ofList [(119409675/34359738368 : ℚ)], ofList [(-883631595/274877906944 : ℚ)], ofList [(1641030105/549755813888 : ℚ)], ofList [(-6116566755/2199023255552 : ℚ)], ofList [(11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-171529806825/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_ct1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-1/2 : ℚ)], ofList [(1/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(5/128 : ℚ)], ofList [(-7/256 : ℚ)], ofList [(21/1024 : ℚ)], ofList [(-33/2048 : ℚ)], ofList [(429/32768 : ℚ)], ofList [(-715/65536 : ℚ)], ofList [(2431/262144 : ℚ)], ofList [(-4199/524288 : ℚ)], ofList [(29393/4194304 : ℚ)], ofList [(-52003/8388608 : ℚ)], ofList [(185725/33554432 : ℚ)], ofList [(-334305/67108864 : ℚ)], ofList [(9694845/2147483648 : ℚ)], ofList [(-17678835/4294967296 : ℚ)], ofList [(64822395/17179869184 : ℚ)], ofList [(-119409675/34359738368 : ℚ)], ofList [(883631595/274877906944 : ℚ)], ofList [(-1641030105/549755813888 : ℚ)], ofList [(6116566755/2199023255552 : ℚ)], ofList [(-11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(171529806825/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWt1_cusp : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_ct1p, PW_cusp_ct1m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_cusp : WSupp := ⟨[FW_cusp0, FW_cusp1, FW_cusp2], FWi_cusp⟩

def C_pic : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_pic_p01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic_p0w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_p01, PW_pic_p0w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic_p1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 0, 6], [3])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2/3 : ℚ)], ofList [(0 : ℚ), (5/9 : ℚ)], ofList [(0 : ℚ), (-14/81 : ℚ)], ofList [(0 : ℚ), (-77/486 : ℚ)], ofList [(0 : ℚ), (200/729 : ℚ)], ofList [(0 : ℚ), (-514/6561 : ℚ)], ofList [(0 : ℚ), (-4454/19683 : ℚ)], ofList [(0 : ℚ), (67525/236196 : ℚ)], ofList [(0 : ℚ), (69553/3188646 : ℚ)], ofList [(0 : ℚ), (-7211435/19131876 : ℚ)], ofList [(0 : ℚ), (8820149/28697814 : ℚ)], ofList [(0 : ℚ), (232061503/1033121304 : ℚ)], ofList [(0 : ℚ), (-240430520/387420489 : ℚ)], ofList [(0 : ℚ), (296461186/1162261467 : ℚ)], ofList [(0 : ℚ), (6668669362/10460353203 : ℚ)], ofList [(0 : ℚ), (-238609008671/251048476872 : ℚ)], ofList [(0 : ℚ), (-14272043959/376572715308 : ℚ)], ofList [(0 : ℚ), (28828197979093/20334926626632 : ℚ)], ofList [(0 : ℚ), (-38652569448425/30502389939948 : ℚ)], ofList [(0 : ℚ), (-333585850976279/366028679279376 : ℚ)], ofList [(0 : ℚ), (565112932692671/205891132094649 : ℚ)], ofList [(0 : ℚ), (-3007945995480725/2470693585135788 : ℚ)], ofList [(0 : ℚ), (-22186650788405231/7412080755407364 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (2497816708891220489/533669814389330208 : ℚ)], dinv := ofList [(0 : ℚ), (1/6 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_pic_p1], []⟩

def PW_pic_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_pinf], []⟩

def S_pic : WSupp := ⟨[FW_pic0, FW_pic1], FWi_pic⟩

def C_six : Curve := ⟨2, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_six : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_six : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/6 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_six : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_six : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_six_s01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six_s0m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/128 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_six0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six_s01, PW_six_s0m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def PW_six_sinfp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six_sinfm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/128 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_six : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six_sinfp, PW_six_sinfm], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_six : WSupp := ⟨[FW_six0], FWi_six⟩

def C_ell : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_ell : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_ell : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_ell : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_ell : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_ell_e0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_ell0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_ell_e0], []⟩

def PW_ell_e1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (1/32 : ℚ)], ofList [(0 : ℚ), (-3/128 : ℚ)], ofList [(0 : ℚ), (1/64 : ℚ)], ofList [(0 : ℚ), (-21/2048 : ℚ)], ofList [(0 : ℚ), (15/2048 : ℚ)], ofList [(0 : ℚ), (-49/8192 : ℚ)], ofList [(0 : ℚ), (11/2048 : ℚ)], ofList [(0 : ℚ), (-325/65536 : ℚ)], ofList [(0 : ℚ), (297/65536 : ℚ)], ofList [(0 : ℚ), (-1067/262144 : ℚ)], ofList [(0 : ℚ), (475/131072 : ℚ)], ofList [(0 : ℚ), (-27149/8388608 : ℚ)], ofList [(0 : ℚ), (24507/8388608 : ℚ)], ofList [(0 : ℚ), (-89573/33554432 : ℚ)], ofList [(0 : ℚ), (10327/4194304 : ℚ)], ofList [(0 : ℚ), (-612959/268435456 : ℚ)], ofList [(0 : ℚ), (570103/268435456 : ℚ)], ofList [(0 : ℚ), (-2125093/1073741824 : ℚ)], ofList [(0 : ℚ), (992307/536870912 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (-29734145/17179869184 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_ell1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_ell_e1], []⟩

def PW_ell_einf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_ell : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_ell_einf], []⟩

def S_ell : WSupp := ⟨[FW_ell0, FW_ell1], FWi_ell⟩

def S_pic_nofib : WSupp := ⟨[], FWi_pic⟩

def M_c_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P0 : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_P0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_c_2inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(2 : ℤ)]⟩
def LC_c_2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P1p_minf : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_c_P1p_minf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_negP0 : Mults := ⟨[[(-1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_negP0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 0], hexp := [1, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P2 : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_P2 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ)], S := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 1], hexp := [0, 0, 0], gexp := [0, 0, 1], L := [[], [], []], Linf := [] }

def M_c_mix : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_c_mix : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [1, 0, 1], hexp := [0, 1, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_p_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_P01 : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P01 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(-2 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_3inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(3 : ℤ)]⟩
def LC_p_3inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_4inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(4 : ℤ)]⟩
def LC_p_4inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_8inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_p_8inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_P0w : Mults := ⟨[[(0 : ℤ), (1 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P0w : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ)]], d := [(-1 : ℤ), (-2 : ℤ), (0 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_P1 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P1 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], dexp := [0, 1], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_p_fib0_m : Mults := ⟨[[(-1 : ℤ), (-1 : ℤ)], [(0 : ℤ)]], [(6 : ℤ)]⟩
def LC_p_fib0_m : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [1, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_mix : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_p_mix : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_p_red0 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_red0 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_redP01 : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_redP01 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(-2 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_notred : Mults := ⟨[[(1 : ℤ), (1 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_notred : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_c_redP1p : Mults := ⟨[[(-1 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_redP1p : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 1, 0], hexp := [1, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_c1p_c2 : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(-1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1p_c2 : LCert := { N := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], d := [(-2 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 1], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_c1m_c2 : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (1 : ℤ)], [(-1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1m_c2 : LCert := { N := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], d := [(-2 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 1], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_p_neg : Mults := ⟨[[(-1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_neg : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ)]], d := [(-2 : ℤ), (-3 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [1, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_c_neginf : Mults := ⟨[[(-1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_c_neginf : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-2 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 0], hexp := [1, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_c1p_m2c0 : Mults := ⟨[[(-2 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1p_m2c0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [1, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_p_3inf_nofib : Mults := ⟨[], [(3 : ℤ)]⟩
def LC_p_3inf_nofib : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [], hexp := [], gexp := [], L := [], Linf := [] }

def M_s_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(0 : ℤ), (0 : ℤ)]⟩
def LC_s_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_infs : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(1 : ℤ), (1 : ℤ)]⟩
def LC_s_infs : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_3infp : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(3 : ℤ), (0 : ℤ)]⟩
def LC_s_3infp : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_infp_minfm : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(1 : ℤ), (-1 : ℤ)]⟩
def LC_s_infp_minfm : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_mix : Mults := ⟨[[(2 : ℤ), (0 : ℤ)]], [(2 : ℤ), (-1 : ℤ)]⟩
def LC_s_mix : LCert := { N := [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]], d := [(1 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2], hexp := [0], gexp := [2], L := [[]], Linf := [] }

def M_s_red0 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(-1 : ℤ), (0 : ℤ)]⟩
def LC_s_red0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_e_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_e_3P0 : Mults := ⟨[[(3 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_3P0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2, 0], hexp := [0, 0], gexp := [2, 0], L := [[], []], Linf := [] }

def M_e_P0_minf : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_e_P0_minf : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_e_2P0_m2inf : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ)]], [(-2 : ℤ)]⟩
def LC_e_2P0_m2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_e_P1 : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_P1 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], dexp := [0, 1], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_e_mix : Mults := ⟨[[(5 : ℤ)], [(-1 : ℤ)]], [(1 : ℤ)]⟩
def LC_e_mix : LCert := { N := [[ofList [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [3, 0], hexp := [0, 1], gexp := [3, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_drop_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_drop : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_extra_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_extra : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(3 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_move_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_move : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ), (1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_mix_timespi0_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [2, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_divpi0_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_divpi0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [4, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_timespi0_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [2, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_P1_allpi1_dadj_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_p_P1_allpi1_dadj : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [0, 2], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_F_c_mix_nonreduced_M : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_c_mix_nonreduced : LCert := { N := [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], dexp := [1, 0, 1], hexp := [0, 1, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_F_c_P2_drop_M : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_c_P2_drop : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 1], hexp := [0, 0, 0], gexp := [0, 0, 1], L := [[], [], []], Linf := [] }

def M_F_p_4inf_wrongD_M : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(4 : ℤ)]⟩
def LC_F_p_4inf_wrongD : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_F_c_2inf_wrongD_M : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(2 : ℤ)]⟩
def LC_F_c_2inf_wrongD : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_F_p_mix_timesrho_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timesrho : LCert := { N := [[ofList [(-2 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), (0 : PQ)], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_allpi0_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_allpi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [4, 2], hexp := [0, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_fib0_m_allpi0_dadj_M : Mults := ⟨[[(-1 : ℤ), (-1 : ℤ)], [(0 : ℤ)]], [(6 : ℤ)]⟩
def LC_F_p_fib0_m_allpi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_c_P0_allpi0_dadj_M : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_c_P0_allpi0_dadj : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_F_c_mix_allpi1_dadj_M : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_c_mix_allpi1_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(2 : ℤ), (2 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [1, 1, 1], hexp := [0, 0, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_F_p_mix_timespi1_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi1_dadj : LCert := { N := [[ofList [(-1 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

end Risch.GC
```

### LinvW.lean

```lean
namespace Risch.GC
open CompPoly
def LCL_c_zero : LCert := { LC_c_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P0 : LCert := { LC_c_P0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_2inf : LCert := { LC_c_2inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P1p_minf : LCert := { LC_c_P1p_minf with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ)]] }
def LCL_c_negP0 : LCert := { LC_c_negP0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P2 : LCert := { LC_c_P2 with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_mix : LCert := { LC_c_mix with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_p_zero : LCert := { LC_p_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_P01 : LCert := { LC_p_P01 with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]] }
def LCL_p_3inf : LCert := { LC_p_3inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_4inf : LCert := { LC_p_4inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_p_8inf : LCert := { LC_p_8inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_P0w : LCert := { LC_p_P0w with L := [[[(0 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (1/3 : ℚ), (1/3 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_P1 : LCert := { LC_p_P1 with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_fib0_m : LCert := { LC_p_fib0_m with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_mix : LCert := { LC_p_mix with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_red0 : LCert := { LC_p_red0 with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_redP01 : LCert := { LC_p_redP01 with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)]] }
def LCL_p_notred : LCert := { LC_p_notred with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_c_redP1p : LCert := { LC_c_redP1p with L := [[[(0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (1 : ℚ)]] }
def LCL_c_c1p_c2 : LCert := { LC_c_c1p_c2 with L := [[[(-1/2 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ)]], [[(-1/4 : ℚ), (1 : ℚ)], [(1/4 : ℚ), (1 : ℚ)]], [[(-1/4 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_c_c1m_c2 : LCert := { LC_c_c1m_c2 with L := [[[(-1/2 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (1/2 : ℚ)]], [[(1 : ℚ), (-1/4 : ℚ)], [(-1 : ℚ), (-1/4 : ℚ)]], [[(-1/4 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/4 : ℚ), (-1/4 : ℚ), (-1/4 : ℚ), (-1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ)]]], Linf := [[(-1 : ℚ), (-1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_p_neg : LCert := { LC_p_neg with L := [[[(0 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (1/3 : ℚ), (1/3 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_c_neginf : LCert := { LC_c_neginf with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_c_c1p_m2c0 : LCert := { LC_c_c1p_m2c0 with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_p_3inf_nofib : LCert := { LC_p_3inf_nofib with L := [], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_s_zero : LCert := { LC_s_zero with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_s_infs : LCert := { LC_s_infs with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_s_3infp : LCert := { LC_s_3infp with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1/2 : ℚ), (0 : ℚ)]] }
def LCL_s_infp_minfm : LCert := { LC_s_infp_minfm with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1/2 : ℚ), (0 : ℚ)]] }
def LCL_s_mix : LCert := { LC_s_mix with L := [[[(1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ)]]], Linf := [[(1/2 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (-1 : ℚ)]] }
def LCL_s_red0 : LCert := { LC_s_red0 with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ)]] }
def LCL_e_zero : LCert := { LC_e_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_3P0 : LCert := { LC_e_3P0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_P0_minf : LCert := { LC_e_P0_minf with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_e_2P0_m2inf : LCert := { LC_e_2P0_m2inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_P1 : LCert := { LC_e_P1 with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_mix : LCert := { LC_e_mix with L := [[[(0 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_drop : LCert := { LC_F_p_8inf_drop with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_extra : LCert := { LC_F_p_8inf_extra with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_move : LCert := { LC_F_p_8inf_move with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi0 : LCert := { LC_F_p_mix_timespi0 with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_divpi0 : LCert := { LC_F_p_mix_divpi0 with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi0_dadj : LCert := { LC_F_p_mix_timespi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_P1_allpi1_dadj : LCert := { LC_F_p_P1_allpi1_dadj with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (3/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (3/4 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_mix_nonreduced : LCert := { LC_F_c_mix_nonreduced with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/2 : ℚ), (0 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ), (1 : ℚ), (-3 : ℚ)], [(1/2 : ℚ), (-3/2 : ℚ), (1 : ℚ), (-1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_P2_drop : LCert := { LC_F_c_P2_drop with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_p_4inf_wrongD : LCert := { LC_F_p_4inf_wrongD with L := [[[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_F_c_2inf_wrongD : LCert := { LC_F_c_2inf_wrongD with L := [[[(0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_p_mix_timesrho : LCert := { LC_F_p_mix_timesrho with L := [[[(-1/6 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_allpi0_dadj : LCert := { LC_F_p_mix_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_fib0_m_allpi0_dadj : LCert := { LC_F_p_fib0_m_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_P0_allpi0_dadj : LCert := { LC_F_c_P0_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_c_mix_allpi1_dadj : LCert := { LC_F_c_mix_allpi1_dadj with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(5/23 : ℚ), (-28/23 : ℚ)], [(-3/23 : ℚ), (-20/23 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi1_dadj : LCert := { LC_F_p_mix_timespi1_dadj with L := [[[(-1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
end Risch.GC
```

### Tests.lean

```lean
/-! # Appendix B: tests (`#guard`s; data from `prod.py`, untrusted; L from the checker's own bands) -/

namespace Risch.GC

open CompPoly IsDedekindDomain

/-! ## Sanity: the definitions are not vacuous -/

section Sanity

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- `0 ∈ L(D)` for every `D`; `1 ∈ L(0)`
example (D : Divisor C) : (0 : FF C) ∈ LSpace C D := fun p => by
  cases p <;> simp [Place.val]
example : (1 : FF C) ∈ LSpace C 0 := fun p => by
  cases p <;> simp [Place.val]
-- `D = D + (1)`; `0` has no divisor
example (D : Divisor C) : PrincipalRel C D D 1 :=
  ⟨one_ne_zero, fun p => by cases p <;> simp [Place.val]⟩
example (D E : Divisor C) : ¬ PrincipalRel C D E 0 := fun h => h.1 rfl

end Sanity

-- the curves at infinity (E = 2 for the cusp, E = 2 for the Picard curve y³ = x⁴ + 1)
#guard C_cusp.infExp == 2 && C_cusp.atInf.low == [ofList [0, -1], 0]
#guard C_pic.infExp == 2 && C_pic.atInf.low == [ofList [0, 0, -1, 0, 0, 0, -1], 0, 0]
-- `recip`, `piPow`, `iget`, `resCoords`
#guard recip (ofList [1, 2]) 3 == ofList [0, 0, 2, 1]
#guard piPow [pX, ofList [-1, 1]] [2, 1] == pX ^ 2 * ofList [-1, 1]
#guard iget [1, 2] (-1) == 0 && iget [1, 2] 1 == 2
#guard resCoords (ofList [1, 1, 1]) (ofList [0, 0, 1]) == [-1, -1]
#guard leftInv [[1, 0], [0, 1]] [[1, 0], [0, 1]] && !leftInv [[1, 0], [0, 1]] [[1, 0], [0, 0]]

/-! ## Supports (G1/G2 data: maximal orders, the local order at `t`, fibres) -/

#guard checkSupp C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp
#guard checkSupp C_pic B_pic MC_pic Bi_pic MCi_pic S_pic
-- a support with a fibre listed twice (not distinct) is refused
#guard !checkSupp C_pic B_pic MC_pic Bi_pic MCi_pic ⟨[FW_pic0, FW_pic0, FW_pic1], FWi_pic⟩
-- forgery: a checked fibre of `C.atInf` over `t − 1` (two finite places of `FF C`) passed off as
-- the fibre at infinity; only the `π = t` conjunct refuses it
#guard checkFibre C_cusp.atInf Bi_cusp FWt1_cusp
#guard !checkSupp C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp ⟨S_cusp.fins, FWt1_cusp⟩
-- a finite fibre with a place missing; an empty fibre at infinity
#guard !checkSupp C_pic B_pic MC_pic Bi_pic MCi_pic
  ⟨[{ FW_pic0 with places := FW_pic0.places.take 1, sep := [] }, FW_pic1], FWi_pic⟩
#guard !checkSupp C_pic B_pic MC_pic Bi_pic MCi_pic ⟨S_pic.fins, { FWi_pic with places := [] }⟩

/-! ## G3b: honest `L(D)` certificates (ℓ = Σ max(0, dⱼ + 1); expected values from Riemann–Roch,
genus 0 (cusp) and 3 (Picard curve), or worked by hand) -/

def ellOf (lc : LCert) : ℕ := (lc.d.map fun dj => (dj + 1).toNat).sum

#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_zero LCL_c_zero && ellOf LCL_c_zero == 1
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P0 LCL_c_P0 && ellOf LCL_c_P0 == 2
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_2inf LCL_c_2inf && ellOf LCL_c_2inf == 3
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P1p_minf LCL_c_P1p_minf && ellOf LCL_c_P1p_minf == 1
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_negP0 LCL_c_negP0 && ellOf LCL_c_negP0 == 0
-- a place of degree 4 (over x² − 2, residue field ℚ(2^{1/4})): ℓ = 4 + 1
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P2 LCL_c_P2 && ellOf LCL_c_P2 == 5
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_mix LCL_c_mix && ellOf LCL_c_mix == 4
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_zero LCL_p_zero && ellOf LCL_p_zero == 1
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P01 LCL_p_P01 && ellOf LCL_p_P01 == 1
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_3inf LCL_p_3inf && ellOf LCL_p_3inf == 2
-- the canonical class 4∞ of the smooth plane quartic: ℓ = g = 3
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_4inf LCL_p_4inf && ellOf LCL_p_4inf == 3
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_8inf LCL_p_8inf && ellOf LCL_p_8inf == 6
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P0w LCL_p_P0w && ellOf LCL_p_P0w == 1
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P1 LCL_p_P1 && ellOf LCL_p_P1 == 2
-- 6∞ − (x)₀ ~ 3∞
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_fib0_m LCL_p_fib0_m && ellOf LCL_p_fib0_m == 2
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix LCL_p_mix && ellOf LCL_p_mix == 3
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_red0 LCL_p_red0 && ellOf LCL_p_red0 == 0
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_redP01 LCL_p_redP01 && ellOf LCL_p_redP01 == 0
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_notred LCL_p_notred && ellOf LCL_p_notred == 1
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_redP1p LCL_c_redP1p && ellOf LCL_c_redP1p == 1
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1p_c2 LCL_c_c1p_c2 && ellOf LCL_c_c1p_c2 == 0
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1m_c2 LCL_c_c1m_c2 && ellOf LCL_c_c1m_c2 == 0
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_neg LCL_p_neg && ellOf LCL_p_neg == 0
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_neginf LCL_c_neginf && ellOf LCL_c_neginf == 0

-- an empty finite support (D = 3∞ listed with no finite fibres; δ = h = g = 1)
#guard checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic_nofib M_p_3inf_nofib LCL_p_3inf_nofib &&
  ellOf LCL_p_3inf_nofib == 2
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1p_m2c0 LCL_c_c1p_m2c0 && ellOf LCL_c_c1p_m2c0 == 0

-- v2 (review L-2): y² = x⁶ + 1 (genus 2; two rational places at infinity, ∞₊ and ∞₋, with a
-- separator; its curve at infinity is itself) and y² = x³ + x (genus 1; a ramified rational place
-- at x = 0 whose expansion y = s(1 + s⁴)^{1/2} does not terminate; a place of degree 2 over x − 1)
#guard checkSupp C_six B_six MC_six Bi_six MCi_six S_six && C_six.atInf.low == C_six.low
#guard checkSupp C_ell B_ell MC_ell Bi_ell MCi_ell S_ell
#guard checkL C_six B_six MC_six Bi_six MCi_six S_six M_s_zero LCL_s_zero && ellOf LCL_s_zero == 1
-- (x)_∞ = ∞₊ + ∞₋: ℓ = 2 (1, x)
#guard checkL C_six B_six MC_six Bi_six MCi_six S_six M_s_infs LCL_s_infs && ellOf LCL_s_infs == 2
-- deg 3 > 2g − 2: ℓ = 3 − 2 + 1
#guard checkL C_six B_six MC_six Bi_six MCi_six S_six M_s_3infp LCL_s_3infp && ellOf LCL_s_3infp == 2
#guard checkL C_six B_six MC_six Bi_six MCi_six S_six M_s_infp_minfm LCL_s_infp_minfm && ellOf LCL_s_infp_minfm == 0
#guard checkL C_six B_six MC_six Bi_six MCi_six S_six M_s_mix LCL_s_mix && ellOf LCL_s_mix == 2
#guard checkL C_six B_six MC_six Bi_six MCi_six S_six M_s_red0 LCL_s_red0 && ellOf LCL_s_red0 == 0
#guard checkL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_zero LCL_e_zero && ellOf LCL_e_zero == 1
#guard checkL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_3P0 LCL_e_3P0 && ellOf LCL_e_3P0 == 3
-- P0 − ∞ is 2-torsion, not 0; 2P0 − 2∞ = (x)
#guard checkL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_P0_minf LCL_e_P0_minf && ellOf LCL_e_P0_minf == 0
#guard checkL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_2P0_m2inf LCL_e_2P0_m2inf && ellOf LCL_e_2P0_m2inf == 1
#guard checkL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_P1 LCL_e_P1 && ellOf LCL_e_P1 == 2
#guard checkL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_mix LCL_e_mix && ellOf LCL_e_mix == 4
-- (x) = 2·P0 − 2∞ on y² = x³ + x (the ramified place's order read from the non-terminating series)
#guard checkPrin C_ell B_ell MC_ell Bi_ell MCi_ell S_ell ⟨[[2], [0]], [0]⟩ ⟨[[0], [0]], [2]⟩
  ⟨[pX, 0], [0, 0], [1, 0], [1, 0]⟩
-- (x) = P01 + P0m − ∞₊ − ∞₋ on y² = x⁶ + 1; 0 is reduced along ∞₊
#guard checkPrin C_six B_six MC_six Bi_six MCi_six S_six ⟨[[1, 1]], [0, 0]⟩ ⟨[[0, 0]], [1, 1]⟩
  ⟨[pX, 0], [0], [1, 0], [1]⟩
#guard checkRed C_six B_six MC_six Bi_six MCi_six S_six ⟨[[0, 0]], [0, 0]⟩ (true, 0, 0) LCL_s_red0
-- M-3's control: on y² = x⁶ + 1 one witness of the finite place (0, 1) passes as a place of
-- C.atInf = C too; D-S7 (v2) dispatches on A.1, so the place it names is on A's side
#guard checkPlace C_six B_six pX PW_six_s01 && checkPlace C_six.atInf Bi_six pX PW_six_s01

/-! ## G3b: forgeries (rule 9b; every witness rebuilt, L from the forged data's own bands) -/

-- a basis missing an element (dⱼ − 1), an extra element (dⱼ + 1), an element moved (Σ d kept)
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_drop_M LCL_F_p_8inf_drop
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_extra_M LCL_F_p_8inf_extra
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_move_M LCL_F_p_8inf_move
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_P2_drop_M LCL_F_c_P2_drop
-- v₀·π (not spanning at π), v₀/π (not in the ideal), v₀·π with d₀ − deg π (∞ kept consistent),
-- all vⱼ/π with d + deg π
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi0_M LCL_F_p_mix_timespi0
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_divpi0_M LCL_F_p_mix_divpi0
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi0_dadj_M LCL_F_p_mix_timespi0_dadj
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_P1_allpi1_dadj_M LCL_F_p_P1_allpi1_dadj
-- all vⱼ/π with d + deg π (the elements leave the ideal at π; ∞ consistent)
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_allpi0_dadj_M LCL_F_p_mix_allpi0_dadj
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_fib0_m_allpi0_dadj_M LCL_F_p_fib0_m_allpi0_dadj
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_P0_allpi0_dadj_M LCL_F_c_P0_allpi0_dadj
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_mix_allpi1_dadj_M LCL_F_c_mix_allpi1_dadj
-- v₀·(x − 1), d₀ − 3, and the left inverse for the second fibre left out (so its K2 and K5 would
-- be skipped)
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi1_dadj_M
  { LCL_F_p_mix_timespi1_dadj with L := LCL_F_p_mix_timespi1_dadj.L.take 1 }
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi1_dadj_M LCL_F_p_mix_timespi1_dadj
-- v₀·(x − 2), d₀ − 1: a prime outside the support divides v₀; the infinite side stays consistent
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timesrho_M LCL_F_p_mix_timesrho
-- a non-reduced basis (v₀ += x^big v₁)
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_mix_nonreduced_M LCL_F_c_mix_nonreduced
-- the certificate of D checked (with L rebuilt) for D + P
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_4inf_wrongD_M LCL_F_p_4inf_wrongD
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_2inf_wrongD_M LCL_F_c_2inf_wrongD
-- the honest certificate of D checked for another divisor (L not rebuilt)
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_8inf LCL_p_4inf
-- a perturbed left inverse; wrong shapes. `g = 1` for a divisor with a positive finite part: K4g is a
-- proof-route conjunct (D-S4 holds without it), guarded so the route's witness stays checked
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with Linf := (LCL_p_mix.Linf.modify 0 fun r => r.modify 0 (· + 1)) }
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with L := LCL_p_mix.L.modify 0 fun M => M.modify 0 fun r => r.modify 0 (· + 1) }
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with gexp := [0, 0] }
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with d := [1, 0] }
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 0]], [0]⟩ LCL_p_P01
-- an empty left inverse
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with Linf := [] }
-- a zero column of N (the K4 relation fails)
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with N := LCL_p_mix.N.map fun r => r.modify 0 fun _ => 0 }
-- δ one power too small (vⱼ's denominators not covered)
#guard !checkL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with dexp := LCL_p_mix.dexp.modify 0 (· - 1) }

/-! ## G4a: principal divisors (Picard curve: fibres [x: P01, P0w], [x − 1: P1]; ∞ rational, e = 3) -/

-- (x) = P01 + P0w − 3∞
def PC_x : PCert := ⟨[pX, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩
#guard checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
-- (y − 1) = 4·P01 − 4∞; (y − 1)⁻¹ = (y² + y + 1)/x⁴
def PC_y1 : PCert := ⟨[-1, 1, 0], [0, 0], [1, 1, 1], [4, 0]⟩
#guard checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[4, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [4]⟩ PC_y1
-- ((y − 1)/x) = 3·P01 − P0w − ∞
def PC_y1x : PCert := ⟨[-1, 1, 0], [1, 0], [1, 1, 1], [3, 0]⟩
#guard checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[3, 0], [0]], [0]⟩ ⟨[[0, 1], [0]], [1]⟩ PC_y1x
-- wrong multiplicities (finite; infinite)
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[2, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [2]⟩ PC_x
-- the wrong denominator (claims (y − 1)/x's divisor for y − 1)
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[3, 0], [0]], [0]⟩ ⟨[[0, 1], [0]], [1]⟩
  { PC_y1x with aexp := [0, 0] }
-- forgery: a = x − 2 has a zero off the listed fibres (over x = 2); every listed order is right
-- (0 at P01, P0w, P1; −3 at ∞), so only the inverse check refuses it
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩
  ⟨[ofList [-2, 1], 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩
-- an honest control: a nonzero constant has divisor 0
#guard checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 2], [5]], [-1]⟩ ⟨[[1, 2], [5]], [-1]⟩
  ⟨[2, 0, 0], [0, 0], [1/2, 0, 0], [0, 0]⟩
-- multiplicity lists shorter than the places: P0w (resp. ∞) dropped, so (x) = P01 + P0w (resp.
-- (x) = P01 + P0w with ∞ unlisted) would go unchecked there
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1], [0]], [0]⟩ ⟨[[0], [0]], [3]⟩ PC_x
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], []⟩ ⟨[[0, 0], [0]], []⟩ PC_x
-- an order beyond the precision: a = x³⁰ has order 30 at P01 and P0w (|ys| = 24); read as a lower
-- bound it would be "24"
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[24, 24], [0]], [0]⟩ ⟨[[0, 0], [0]], [90]⟩
  ⟨[pX ^ 30, 0, 0], [0, 0], [1, 0, 0], [30, 0]⟩
-- forgery: a = 0 (with any claimed inverse)
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [0]⟩
  ⟨[0, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩

/-! ## G4b: reduced representatives -/

-- along A = ∞ (pic): 0 and P01 are reduced; P01 + P0w is not (ℓ(P01 + P0w − ∞) = ℓ(2∞) = 1)
#guard checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_red0
#guard checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_redP01
#guard !checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ (true, 0, 0) LCL_p_notred
-- not effective (−P01; its L(D − A) = 0 certificate is honest)
#guard !checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[-1, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_neg
-- along A = c0 on the cusp (genus 0): 0 is reduced, c1p is not
#guard checkRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 0], [0]], [0]⟩ (false, 0, 0) LCL_c_negP0
#guard !checkRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩ (false, 0, 0) LCL_c_redP1p
-- not effective at infinity (cusp, along c0: −∞; its L(D − A) = 0 certificate is honest)
#guard !checkRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 0], [0]], [-1]⟩ (false, 0, 0) LCL_c_neginf
-- a false claim with a certificate for another divisor (P01 + P0w is not reduced; L(−∞)'s certificate)
#guard !checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ (true, 0, 0) LCL_p_red0
-- A out of range
#guard !checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 1) LCL_p_red0

/-! ## Path test (G1 → G2 → G3 → G4 on the Picard curve): `4·P01 ~ 4∞` (via `(y − 1)⁻¹`), and `0` is
maximally reduced along `∞`: the class of `4·P01 − 4∞` in `Pic⁰` is `0`, represented by `0 + 4∞`. -/

def PC_y1inv : PCert := ⟨[1, 1, 1], [4, 0], [-1, 1, 0], [0, 0]⟩
#guard checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [4]⟩ ⟨[[4, 0], [0]], [0]⟩ PC_y1inv
#guard checkRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_red0

/-! ## The statement-level control for D-S8's effectivity (`IsReducedAlong`'s `0 ≤ D`), machine-checked
pieces: on the cusp along `A = c0`, `D₂ = c1p − c0` has `L(D₂ − A) = 0` and `D₂ = 0 + (a)` with
`a = (y − x²)/(x·…)` given by coordinates, so `D₁ = 0` and `D₂` (both with `r = 0`) are equivalent and
distinct; only `D₂ ≥ 0` fails. -/

def PC_c0 : PCert := ⟨[pX, -1], [1, 0, 0], [pX, 1], [0, 1, 0]⟩
#guard checkPrin C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[-1], [1, 0], [0]], [0]⟩
  ⟨[[0], [0, 0], [0]], [0]⟩ PC_c0
#guard LCL_c_c1p_m2c0.d.all (· < 0)

/-! ## The statement-level control for D-S8's `hA` (machine-checked pieces): on the cusp (genus 0),
the degree-4 place `A = c2`: `D₁ = c1p` and `D₂ = c1m` are effective, `L(Dᵢ − A) = 0`, and
`D₁ = D₂ + (a)` with `a = (y − x)/(y + x)`, yet `D₁ ≠ D₂`. Only `A`'s rationality fails. -/

def PC_c : PCert := ⟨[ofList [1, 1], -2], [0, 1, 0], [ofList [1, 1], 2], [0, 1, 0]⟩
#guard checkPrin C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩
  ⟨[[0], [0, 1], [0]], [0]⟩ PC_c
#guard (LCL_c_c1p_c2.d.all (· < 0)) && (LCL_c_c1m_c2.d.all (· < 0))
#guard !checkRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩ (false, 2, 0) LCL_c_c1p_c2
#guard !checkRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 1], [0]], [0]⟩ (false, 2, 0) LCL_c_c1m_c2

end Risch.GC

/-! # v2: the review's forgeries and controls (`~/scratch/review-adr29/lean/Forge29.lean` and
`Extra29.lean`, verbatim; permanent tests, review M-1, M-2, M-3) -/

/-! # Review of ADR 0029 draft v1: forgeries for the "required" and "equivalent" survivors
(the reviewer's; appended to Appendices A and B). Each forged input is refused by the draft as
committed, and is refused by exactly one conjunct, named on each block. Every witness is the
forger's: supports and place witnesses (checked by G2's own `checkFibre`), multiplicities, `LCert`
or `PCert`. -/

namespace Risch.GC

open CompPoly

/-! ## S1 (`checkMax`): reachable. The power basis `{1, y}` of the cusp spans `ℚ[x, y]`, which is not
maximal at `x = 0`. With no finite fibre listed, `B` is read only at infinity, and the certificate
`v = (1, y)`, `d = (0, −1)` claims `L(∞) = span{1}`. But `y/x` has no finite pole and `ord_∞ = −1`,
so `ℓ(∞) = 2` (the honest certificate below, on G1's maximal basis `{1, y/x}`). -/

def S_cusp_noF : WSupp := ⟨[], FWi_cusp⟩
def LC_c_inf1 : LCert := ⟨[[1, 0], [0, 1]], [0, 0], [[1, 0], [0, 1]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ LC_c_inf1 &&
  ellOf LC_c_inf1 == 2
def LC_F_c_inf1_powB : LCert :=
  ⟨[[1, 0], [0, 1]], [0, -1], [[1, 0], [0, 1]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard ellOf LC_F_c_inf1_powB == 1
#guard !checkMax C_cusp (powB 2) MC_cusp
#guard !checkL C_cusp (powB 2) MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ LC_F_c_inf1_powB

/-! ## B1 (the denominator's order exact): reachable. On the cusp at `c0` (`T = 28`), the honest
certificate of `L(10·c0)` (`v = (1/x⁵, (y/x)/x⁵)`, `d = (5, 4)`, `ℓ = 11`), with `N` and `δ` padded
by `x¹⁰` (the same elements: `δ = x¹⁵` has order 30 at `c0`), claimed for `8·c0` (`ℓ = 9`). A saturated
`sord` reads `δ`'s order as 28, so the band start is `22` instead of `24`: K2 and K5 then examine
the bands of `L(10·c0)`, and `1/x⁵` (order −10) is certified to lie in `L(8·c0)`. -/

def S_cusp_c0 : WSupp := ⟨[FW_cusp0], FWi_cusp⟩
def LC_c_10c0 : LCert := ⟨[[1, 0], [0, 1]], [5, 4], [[pX ^ 5, 0], [0, pX ^ 5]], [5], [0], [5],
  [[[1, 0], [0, 1]]], [[1, 0], [0, 1]]⟩
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[10]], [0]⟩ LC_c_10c0 &&
  ellOf LC_c_10c0 == 11
def LC_F_c_8c0_pad : LCert := ⟨[[pX ^ 10, 0], [0, pX ^ 10]], [5, 4], [[pX ^ 5, 0], [0, pX ^ 5]], [15],
  [0], [4], [[[1, 0], [0, 1]]], [[1, 0], [0, 1]]⟩
#guard (finBand C_cusp B_cusp (pX ^ 15) PW_cusp_c0 8 [pX ^ 10, 0]).1 == 22
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[8]], [0]⟩ LC_F_c_8c0_pad

/-! ## P5 (the infinite order exact): reachable. A shorter witness of the Picard curve's place at
infinity, `|ys| = 5` (`w = s² + s⁵Z`, Hensel at `s⁹`: `h(Z) = 3Z`), passes G2's `checkFibre`. The
numerator of `x` at infinity is `t³ = s⁹`, beyond the precision, so `sord` saturates at 5: read as
exact, `ord_∞ x = 5 − 3·4 = −7`, and `(x) = P01 + P0w − 7∞` is certified (truly `−3∞`). -/

def PW_pic_pinf5 : PlaceW :=
  { PW_pic_pinf with ys := PW_pic_pinf.ys.take 5, M := 9, z0 := 0, dinv := ofList [(1/3 : ℚ)] }
def FWi_pic5 : FibreW := ⟨FWi_pic.π, [PW_pic_pinf5], []⟩
def S_pic5 : WSupp := ⟨S_pic.fins, FWi_pic5⟩
#guard checkFibre C_pic.atInf Bi_pic FWi_pic5 && checkSupp C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5
#guard ordInf C_pic B_pic 1 PW_pic_pinf5 PC_x.u == none && ordInf C_pic B_pic 1 PW_pic_pinf PC_x.u == some (-3)
#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [7]⟩ PC_x

/-! ## L8a (the length of `d`): not equivalent. `checkRed` and D-S5 read `d` with `List.all`, not
through `getD`. The honest `L(0)` certificate of the cusp with its columns swapped (`v = (y/x, 1)`,
`d = (−1, 0)`), then `d` truncated to `[−1]`: the check reads the missing `d₁` as `0` (as `basisL`
does), so `1 ∈ L(0)` is in the certified basis, while `d.all (· < 0)` holds. Without the length
conjunct, `checkRed` accepts "`∞` is maximally reduced along `∞`" (false: `L(∞ − ∞) = L(0) ∋ 1`). -/

def LC_c_zero_sw : LCert := ⟨[[0, 1], [1, 0]], [-1, 0], [[0, 1], [1, 0]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [0]⟩ LC_c_zero_sw &&
  ellOf LC_c_zero_sw == 1
def LC_F_c_zero_trunc : LCert := { LC_c_zero_sw with d := [-1] }
#guard LC_F_c_zero_trunc.d.all (· < 0)
#guard !checkL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [0]⟩ LC_F_c_zero_trunc
#guard !checkRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ (true, 0, 0) LC_F_c_zero_trunc

/-! ## D-S7: one witness, two places. On `y² = x⁶ + 1` the curve at infinity is the curve itself, so
a witness of the finite place `(0, 1)` is also a valid witness of `C.atInf`'s place `(t, w) = (0, 1)`,
i.e. `∞₊`. D-S7 matches on `p`, not on `A.1`, so its `∃ p` may be `.inr ∞₊` when `A` names `(0, 1)`. -/

def C6 : Curve := ⟨2, [ofList [-1, 0, 0, 0, 0, 0, -1], 0]⟩
def PW6 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], M := 8, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }
#guard C6.atInf.n == C6.n && C6.atInf.low == C6.low
#guard checkPlace C6 (powB 2) pX PW6 && checkPlace C6.atInf (powB 2) pX PW6

end Risch.GC

/-! # Reviewer's extra control (appended after Forge29.lean): the "precision too short" degenerate
row machine-checked. With the short infinite witness of the Picard curve (`|ys| = 5`), the honest
relation `(x) = P01 + P0w − 3∞` is refused (sound, not complete), as the ADR's row argues. -/

namespace Risch.GC
open CompPoly

#guard !checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
#guard checkPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x

end Risch.GC
```

## Build record: G3 (G3a + G3b), branch `gc-g3` (2026-11-14)

**Proved** (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`), statements verbatim
from Appendix A: D-S0 `phiInf_unique`, D-S1 `wdiv_exists`, D-S2 `val_bridge`, D-S3 `val_bridge_inf`
(G3a); D-S4 `L_basis`, D-S5 `L_eq_bot` (G3b). No statement or encoding changed (T2 not reached).

**Files** (`Risch/GC/Div/`): G3a `Defs` (all of Appendix A's definitions, G3 and G4), `Bridge`, `G3a`
(724 lines); G3b `Key` (the key lemma), `LinAlg`, `Band` (B1–B4, finite band ↔ series),
`FibreLocal` (`localData_fin`), `InfLocal` (`phiInf` transport, `phiInf_basis`), `InfBand` (P1–P5,
`localData_inf`), `G3b` (specs, membership, completeness, independence, D-S4/D-S5) (2,450 lines).

**Estimates and triggers.**
- G3a: 724 lines (estimate 600–1,000). T3: the bridge (`Bridge` + `G3a`'s bridge lemmas) under 600
  lines, using only S7's `IsPlaceValuation`.
- G3b: 2,450 lines (estimate 1,900–2,500); T6 not reached (cap 3,750).
- **T4 (band ↔ expansion correspondence over 1,200 lines): did not fire** (the lead, 2026-11-14).
  The correspondence is `Band` + `FibreLocal` + `InfBand`, 923 lines. `InfLocal` (284 lines) holds
  the `phiInf` transport, the stage table's separate item, and does not count toward T4. No series
  division was needed.
- T5: `Test/Adr29Checks.lean` 41 s, peak RSS 3.9 GB (`/usr/bin/time -v`). T1: every forgery in
  Appendix B (with the review's v2 forgeries) is refused; all `#guard`s pass.

**Required listings discharged** (item 8's build-stage debts): each mutant applied to
`Risch/GC/Div/Defs.lean`, then `lake build Risch.GC.Div.G3b`:
- I1 (`lo + w.e ≤ N` → `true`): fails at `InfBand.lean` (both band lemmas: `omega` cannot bound the
  band index by `|ys|`).
- B2 (the conjunct removed): fails first on the destructuring pattern; with only the pattern adapted,
  fails at `Band.lean` (both band lemmas: `omega` cannot bound the band index by `|ys|`).
- S2 (equivalent, a proof-route note): removing `checkMaxAt C.atInf Bi mci` breaks `wdiv_exists`'s
  pattern and the infinite bridge's use of `hBi`; not a debt.

**Tests and statement checks** (new; trust base, **signed off by the lead, 2026-11-14**):
`Test/Adr29Statements.lean` (D-S0–D-S5 verbatim, `type_of%` `rfl`, `#same_binders`),
`scripts/test_adr29_statements.py` (2 positive, 16 negative controls), the `fullsuite.sh` step for
it (one line, as ADR 0025/0027/0028), and `Test/Adr29Checks.lean` (Appendix B verbatim). Lemma map:
RISCH-170 (D-S0–D-S5), RISCH-171 (the key lemma and `localData_fin`/`localData_inf`).

**Commands run** (on `gc-g3` after merging `origin/main` at `dc3681d`):
- `lake build`: `Build completed successfully (3768 jobs).`
- `scripts/check_axioms.sh`: `axiom audit passed (14657 declarations, 25 CompPoly bridge declarations)`
- `python3 scripts/check_imports.py`: `import check passed (461 files under Risch/, all imported)`
- `python3 scripts/check_lemma_map.py`: `lemma-map check passed (228 proved rows, 24 superseded rows,
  22 headlines checked, 324 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`
- `scripts/ci_local/preflight.sh`: `preflight: passed`
- `python3 scripts/test_adr29_statements.py`: `Adr29Statements negative control passed (2 positive, 16 negative controls)`
- `#print axioms Risch.GC.L_basis` / `Risch.GC.L_eq_bot`: `[propext, Classical.choice, Quot.sound]`

**Sign-off (the lead, 2026-11-14):** `Test/Adr29Statements.lean`, `scripts/test_adr29_statements.py`
and the `fullsuite.sh` step signed off; T4 did not fire (reading above). Next: the gate
(`gate_merge.sh gc-g3`), then G4a and G4b.

## Build record: G4 (G4a + G4b), branch `gc-g3` (2026-11-14)

**Proved** (standard axioms only), statements verbatim from Appendix A: D-S6 `prin_sound` (G4a);
D-S7 `reduced_of_check`, D-S8 `reduced_unique`, D-S9 `reduced_principal` (G4b). No statement or
encoding changed (T2 not reached).

**Proof routes.**
- D-S6 (`Risch/GC/Div/G4a.lean`): `prodCoords` is G1's `cmul`, so `vecL_cmul` and `vecL_one` give
  `a·a′ = 1`; an exact `ordFin` is the true order (`order_eq_of_sord` on the numerator, `order_qSer`
  on the denominator, `orderTop_eq_of_mul`); an exact `ordInf` likewise through `phiInf_basis` on the
  one-column matrix `u`; at unlisted places `a` and `a′` are both integral, so `v(a) = 1`.
- D-S8, D-S9 (`G4b.lean`): the **residue lemma** (an element with `v_A ≤ 1` at a rational place is
  congruent to a rational, from Mathlib's `exists_valuation_sub_lt_of_integer`) makes `L(D) = ℚ` for
  `D` maximally reduced (`D(A) = 0`, `z − q ∈ L(D − A) = 0`). D-S8: `r₁ > r₂` transports
  `1 ∈ L(D₁ + (r₁ − r₂ − 1)A)` into `L(D₂ − A) = 0`, so `a = 0`; then `a ∈ L(D₂)` is a nonzero
  constant. D-S9: `r < 0` puts `a⁻¹` in `L(D − A)`; `r ≥ 0` puts `a` in `L(−rA) ⊆ L(D)`. The
  sketch's `ℓ(D) ≤ ℓ(D − A) + 1` is used only in this residue form; `L(−A) = 0` (the constants
  lemma) is not needed. **T7 not reached**: no Riemann–Roch, genus or constants lemma.
- D-S7: rationality from `deg μ = 1` (the expansion's constant coefficient lies in `ℚ(θ) = ℚ`); the
  place `A` names by `fibre_place` on `A.1`'s side; `wdivFun (m.subA A) = wdivFun m − A` place by
  place (`placeIs_inj`, `placeIs_disjoint`), so `L(D − A) = 0` is D-S5 on `m.subA A`.

**Estimates and triggers.** G4a 277 lines (estimate 700–1,300); G4b 528 lines (estimate
1,300–2,200). T6 not reached; T8 not reached (no new curve needed). T5: `Test/Adr29Checks.lean`
35 s, peak RSS 3.9 GB after G4. T1: the Appendix B guards and forgeries for `checkPrin` and
`checkRed` all pass.

**Statement check** grown as its signed-off docstring provides (G4a: D-S6; G4b: D-S7–D-S9):
12 more perturbations (2 positive, 28 negative). Lemma map: RISCH-172.

**Commands run** (on `gc-g3` at the G4 commits):
- `lake build`: `Build completed successfully (3770 jobs).`
- `scripts/check_axioms.sh`: `axiom audit passed (14703 declarations, 25 CompPoly bridge declarations)`
- `python3 scripts/check_imports.py`: `import check passed (463 files under Risch/, all imported)`
- `python3 scripts/check_lemma_map.py`: `lemma-map check passed (229 proved rows, 24 superseded rows,
  22 headlines checked, 328 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`
- `scripts/ci_local/preflight.sh`: `preflight: passed`
- `python3 scripts/test_adr29_statements.py`: `Adr29Statements negative control passed (2 positive, 28 negative controls)`
- `#print axioms` for the four: `[propext, Classical.choice, Quot.sound]`

**Gates.** G3 is gated on `gc-g3-milestone` (`gc-g3` at `0e00a05`, before G4), so the G3 merge
carries G3 only; G4 is gated from `gc-g3` after that merge lands.


## Amendment 1: the exact constant field (signed off 2026-11-15)

**Status:** **signed off by the lead, 2026-11-15**: "Signed off: Amendment 1 (D-S10, D-S11), with
the certificate form at infinity added; build it as stage G4c (statement check, tests, the
sq2_control), merging through gate_merge.sh." D-S12 (below, "Statements") is that form, written at
the build from D-S11 and D-S3's shape; it is new text the lead has not seen verbatim. Assigned by the
lead (2026-11-14) to this ADR's owner.
Proposed by the integration spike (`spike/gc-integrate`, 08a3ec4, REPORT.md §2.5), which will cite it.

### Why

G1 certifies irreducibility of `f` over `ℚ(x)` only. The semantic statements of the integration track
(ADRs 0009–0011) read the function field inside realizations with algebraically closed constants, so
`f` must stay irreducible there: the constant field of `FF C` (the algebraic closure of `ℚ` in it)
must be exactly `ℚ`. Otherwise "no zeros or poles ⇒ constant" and residue-free Liouville fail:
`y² − 2x²` is irreducible over `ℚ(x)` and splits over `ℚ(√2)(x)`.

### Statements for sign-off

No new definitions: `IsAlgebraic` is Mathlib's; `Place`, `Place.IsRational`, `checkMax`,
`checkFibre`, `fibre_place` are this ADR's and ADR 0025's.

```lean
/-- **D-S10.** A rational place certifies that the constant field of `FF C` is exactly `ℚ`:
every element algebraic over `ℚ` is a rational constant. -/
theorem constField_eq_rat (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q

/-- **D-S11.** The certificate form: a checked fibre (maximal basis) with a witnessed place of
residue degree 1 (`deg μ = 1`). -/
theorem constField_of_checkFibre (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q

/-- **D-S12.** The certificate form at infinity: the fibre at infinity, checked against a basis
checked by `checkMaxAt` on `C.atInf`, with a witnessed place of residue degree 1 (added at the
lead's sign-off, 2026-11-15). -/
theorem constField_of_checkFibre_inf (Bi : OrderBasis) (mci : MaxCert)
    (hBi : checkMaxAt C.atInf Bi mci = true) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf Bi fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q
```

(in `section` with `variable (C : Curve) [Fact (Irreducible C.toPolyK)]`, as Appendix A.)

### Proof route (prototype proved, standard axioms; draft below)

Shorter than §2.5's route (no embedding of the algebraic closure into residue fields):
1. An element algebraic over `ℚ` is integral over `ℚ[x]`, so it lies in `OC C`; its image under
   `phiInf` is algebraic too, so it lies in `OC C.atInf`. Hence `v_p(z) ≤ 1` at every place.
2. G4b's residue lemma (`Place.exists_rat_sub_lt_one`: Mathlib's `exists_valuation_sub_lt_of_integer`
   plus rationality) gives `q` with `v_A(z − q) < 1`.
3. `w = z − q` is algebraic; if `w ≠ 0`, so is `w⁻¹`, hence `v_A(w⁻¹) ≤ 1`, contradicting `v_A(w) < 1`.

D-S11: `fibre_place` gives the prime and its expansion; G4b's `rational_of_deg_one` makes it rational.
Prototype: 81 lines (`~/scratch/adr29amend/Amend.lean`), against the spike's guess of 300–700.
D-S10 is stated for any place, finite or infinite; D-S11 for finite fibres only (see open question).

### Pre-sign-off checklist

1. **Rule 9c.** D-S11's inputs `B`, `mc`, `fw`, `i` are witnesses, each checked (`checkMax`,
   `checkFibre`) or a decidable condition on witness data (`hdeg`). `C` is problem data. `z`, `hz` are
   the claim's quantifier, not inputs. No sub-problem is cited.
2. **Degenerate settings.** Characteristic `p`, zero derivation: not applicable (constants `ℚ`, no
   derivation). `z = 0` and `z` rational: the conclusion holds with `q = z` (the proof covers them; no
   case split). A curve with no rational place: D-S10's hypothesis is unsatisfiable, as intended
   (control below). Degenerate witnesses: an empty fibre has no index `i`; `deg μ = 1` with a
   non-maximal basis is excluded by `hB` (see controls).
3. **Honest-input control.** On the cusp (Appendix B), `checkMax C_cusp B_cusp MC_cusp`,
   `checkFibre C_cusp B_cusp FW_cusp0`, and a place of `FW_cusp0` with `deg μ = 1` all pass
   (`#guard`, checked 2026-11-15), so D-S11 applies to a real curve.
4. **No unstated signatures.** Every step is a lemma in the draft.
5. **Path coverage.** Not applicable: no algorithm stage; the consumer is the integration track.
6. **Stand-ins.** None.
7. **Failure-site table.** Not applicable: no checker exits.
8. **Mutation table.** Not applicable: no new checker (D-S11 reuses `checkMax` and `checkFibre`
   unchanged; `hdeg` is a statement hypothesis). Its hypotheses are covered by the statement-level
   controls.

### Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| D-S10 | `hA` (a rational place) | **machine-checked** (`sq2_control`, standard axioms): on `C_sq2 : y² = 2x²` (with irreducibility over `ℚ(x)` as an instance hypothesis; true, as `2x²` is not a square in `ℚ(x)`), `y/x` satisfies `z² = 2`, so it is algebraic and not rational |
| D-S11 | `hdeg` | the same curve: its places have residue field `ℚ(√2)` (so no witnessed place has `deg μ = 1`), while the conclusion fails (argued from `sq2_control`; no G2 witnesses produced for `C_sq2`) |
| D-S11 | `hB` (`checkMax`) | **argued:** S7/S8 need a maximal basis; a non-maximal order's fibre need not be a place (ADR 0025, M-27), so its "residue degree 1" says nothing |

### The lead's answers (2026-11-15)

1. **The infinite side:** added (D-S12).
2. **Where it lands:** stage G4c of this ADR, merged through `gate_merge.sh`.

### The Lean draft (`~/scratch/adr29amend/Amend.lean`, `Control.lean`, verbatim; compiled against `main`)

```lean
import Risch.GC.Div.G4b

/-! Scratch prototype for ADR 0029's exact-constant-field amendment (not for the repo yet). -/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

section

variable {D : Curve} [Fact (Irreducible D.toPolyK)]

/-- Integral over `ℚ` gives integral over `ℚ[x]`. -/
lemma isIntegral_polyQ {z : FF D} (hz : IsIntegral ℚ z) : IsIntegral (Polynomial ℚ) z := by
  obtain ⟨p, hpm, hp⟩ := hz
  refine ⟨p.map Polynomial.C, hpm.map _, ?_⟩
  rw [eval₂_map]
  have : (algebraMap (Polynomial ℚ) (FF D)).comp Polynomial.C = algebraMap ℚ (FF D) := Subsingleton.elim _ _
  rw [this]; exact hp

lemma val_le_one_of_isIntegral_rat (v : HeightOneSpectrum (OC D)) {z : FF D} (hz : IsIntegral ℚ z) :
    v.valuation (FF D) z ≤ 1 :=
  v.valuation_le_one (K := FF D) (⟨z, isIntegral_polyQ hz⟩ : OC D)

end

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma isIntegral_phiInf {z : FF C} (hz : IsIntegral ℚ z) : IsIntegral ℚ (phiInf C z) := by
  obtain ⟨p, hpm, hp⟩ := hz
  refine ⟨p, hpm, ?_⟩
  have := congrArg (phiInf C : FF C →+* FF C.atInf) hp
  rw [map_zero, hom_eval₂] at this
  rwa [show (phiInf C : FF C →+* FF C.atInf).comp (algebraMap ℚ (FF C)) = algebraMap ℚ (FF C.atInf) from
    Subsingleton.elim _ _] at this

/-- An element algebraic over `ℚ` has no poles. -/
lemma Place.val_le_one_of_isAlgebraic (p : Place C) {z : FF C} (hz : IsAlgebraic ℚ z) : Place.val C p z ≤ 1 := by
  cases p with
  | inl v => exact val_le_one_of_isIntegral_rat v hz.isIntegral
  | inr w => exact val_le_one_of_isIntegral_rat w.1 (isIntegral_phiInf C hz.isIntegral)

/-- **Draft D-S10.** A rational place certifies that the constant field of `FF C` is exactly `ℚ`:
every element algebraic over `ℚ` is a rational constant. -/
theorem constField_eq_rat (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  obtain ⟨q, hq⟩ := Place.exists_rat_sub_lt_one C A hA z (Place.val_le_one_of_isAlgebraic C A hz)
  refine ⟨q, ?_⟩
  by_contra hne
  set w := z - algebraMap ℚ (FF C) q
  have hw : w ≠ 0 := sub_ne_zero.2 hne
  have halg : IsAlgebraic ℚ w := hz.sub (isAlgebraic_algebraMap q)
  have h1 := Place.val_le_one_of_isAlgebraic C A halg.inv
  rw [Place.val_inv] at h1
  have hx0 : Place.val C A w ≠ 0 := by
    cases A with
    | inl v => exact (Valuation.ne_zero_iff _).2 hw
    | inr v => exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hw)
  have : (1 : WithZero (Multiplicative ℤ)) < 1 :=
    calc (1 : WithZero (Multiplicative ℤ)) = Place.val C A w * (Place.val C A w)⁻¹ := (mul_inv_cancel₀ hx0).symm
      _ ≤ Place.val C A w * 1 := mul_le_mul' le_rfl h1
      _ = Place.val C A w := mul_one _
      _ < 1 := hq
  exact lt_irrefl _ this

/-- **Draft D-S11.** The certificate form: a checked fibre (maximal basis) with a witnessed place of
residue degree 1 (`deg μ = 1`). -/
theorem constField_of_checkFibre (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) (i : Fin fw.places.length)
    (hdeg : (fw.places.get i).μ.natDegree = 1) (z : FF C) (hz : IsAlgebraic ℚ z) :
    ∃ q : ℚ, z = algebraMap ℚ (FF C) q := by
  obtain ⟨v, ε, hε, -, -, hbr, -⟩ := fibre_place B mc (checkMaxAt_of_checkMax hB) fw h i
  have pcw := placeCheck_of ((checkFibre_spec h).1 _ (List.get_mem _ i))
  have : Fact (Irreducible (CPolynomial.toPoly (fw.places.get i).μ)) := ⟨irreducible_of_checkIrrQ _ _ pcw.μIrr⟩
  rw [CPolynomial.natDegree_toPoly] at hdeg
  exact constField_eq_rat C (.inl v) (rational_of_deg_one (monic_of_checkIrrQ pcw.μIrr) hdeg hε v hbr) z hz

end Risch.GC
```

```lean
import Risch.GC.Div.G4b

namespace Risch.GC
open Polynomial CompPoly

/-- Generic half: on any curve where `y² = 2x²`, `y/x` is algebraic over `ℚ` and not rational. -/
theorem not_constField_of_sq2 (C : Curve) [Fact (Irreducible C.toPolyK)]
    (h : yF C ^ 2 = 2 * xF C ^ 2) :
    ∃ z : FF C, IsAlgebraic ℚ z ∧ ∀ q : ℚ, z ≠ algebraMap ℚ (FF C) q := by
  have hx := xF_ne_zero C
  set z := yF C / xF C
  have hz : z ^ 2 = 2 := by rw [div_pow, h]; field_simp
  refine ⟨z, ⟨X ^ 2 - 2, by
      intro h0; have := congrArg (Polynomial.coeff · 2) h0; simp at this,
    by simp only [map_sub, map_pow, aeval_X, hz, map_ofNat, sub_self]⟩, fun q hq => ?_⟩
  rw [hq, ← map_pow] at hz
  have h2 : q ^ 2 = 2 := (algebraMap ℚ (FF C)).injective (by rw [hz, map_ofNat])
  have : IsSquare (2 : ℚ) := ⟨q, by rw [← h2, sq]⟩
  rw [Rat.isSquare_iff] at this
  rw [show (2 : ℚ).num = 2 from rfl] at this
  exact absurd this.1 (by decide +kernel)

/-- The curve `y² = 2x²`: irreducible over `ℚ(x)`, constant field `ℚ(√2)`. -/
def C_sq2 : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ)], (0 : PQ)]⟩

theorem toPoly_sq2 : C_sq2.toPoly = Polynomial.X ^ 2 + Polynomial.C (-2 * Polynomial.X ^ 2) := by
  have hp : CPolynomial.toPoly (ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ)]) = -2 * Polynomial.X ^ 2 := by
    simp only [ofList, List.length_cons, List.length_nil, List.range_succ, List.range_zero, List.nil_append,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, pC, pX,
      CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly, List.getD_cons_zero, List.getD_cons_succ]
    simp [map_ofNat Polynomial.C 2]
  simp [Curve.toPoly, C_sq2, Finset.sum_range_succ, hp, CPolynomial.toPoly_zero]

theorem sq2_eq [Fact (Irreducible C_sq2.toPolyK)] : yF C_sq2 ^ 2 = 2 * xF C_sq2 ^ 2 := by
  have e := eval₂_curve_yF C_sq2
  rw [toPoly_sq2] at e
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at e
  simp only [map_mul, map_neg, map_pow, map_ofNat] at e
  rw [xF_eq_algebraMap]
  linear_combination e

/-- **The control:** on `y² = 2x²` (irreducible over `ℚ(x)`), `y/x = √2` is algebraic over `ℚ` and not
rational, so `constField_eq_rat` is false without its rational place. -/
theorem sq2_control [Fact (Irreducible C_sq2.toPolyK)] :
    ∃ z : FF C_sq2, IsAlgebraic ℚ z ∧ ∀ q : ℚ, z ≠ algebraMap ℚ (FF C_sq2) q :=
  not_constField_of_sq2 C_sq2 sq2_eq

end Risch.GC
```


## Build record: G4c (Amendment 1), branch `adr29-constfield` (2026-11-15)

**Proved** (standard axioms only), statements as in Amendment 1: D-S10 `constField_eq_rat`, D-S11
`constField_of_checkFibre`, D-S12 `constField_of_checkFibre_inf`, in `Risch/GC/Div/G4c.lean`
(103 lines). D-S12's proof: `fibre_place` on `C.atInf`, `X ∈ v` from `hπ`, the infinite place
`⟨v, X⟩`, `rational_of_deg_one`, then D-S10. No other statement changed.

**Tests.**
- `Test/Adr29ConstField.lean`: `sq2_control` (the statement-level control for D-S10's `hA`) and its
  generic half `not_constField_of_sq2`, standard axioms; 2.4 s, peak RSS 3.8 GB.
- `Test/Adr29Checks.lean`: two honest-input `#guard`s (D-S11 on the cusp's fibre over `x = 0`; D-S12
  on its fibre at infinity); 27 s, peak RSS 3.9 GB.
- `Test/Adr29Statements.lean` grown with D-S10–D-S12; `scripts/test_adr29_statements.py` with 6 more
  perturbations (2 positive, 34 negative). D-S12's lines were wrapped so that the existing D-S3
  perturbation's pattern stays unique (no existing control was edited).
- Lemma map: RISCH-175.

**Commands run** (on `adr29-constfield` after merging `origin/main`):
- `lake build`: `Build completed successfully (3842 jobs).`
- `scripts/check_axioms.sh`: `axiom audit passed (15735 declarations, 25 CompPoly bridge declarations)`
- `python3 scripts/check_imports.py`: `import check passed (535 files under Risch/, all imported)`
- `python3 scripts/check_lemma_map.py`: `lemma-map check passed (232 proved rows, 24 superseded rows,
  22 headlines checked, 362 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`
- `scripts/ci_local/preflight.sh`: `preflight: passed`
- `python3 scripts/test_adr29_statements.py`: `Adr29Statements negative control passed (2 positive, 34 negative controls)`

## Mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0029-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr29/Draft.lean`), whose `import
Risch` redeclared it.

- **Draft:** 9 modules of `Risch/GC/Div/`, in dependency order: `Defs`, `LinAlg`, `Bridge`, `Band`,
  `G3a`, `FibreLocal`, `InfLocal`, `InfBand`, `G3b`.
  - All 45 mutant patterns are in `Defs`, each once.
  - `G3b` declares `L_basis`, which B2 and I1 are `required` by. The modules between `Defs` and
    `G3b` are listed because `G3b` imports them.
- **Tests:** `Test/Adr29Checks.lean`, with its `import Risch` narrowed to `import Risch.GC.Div.Defs`,
  a draft file, so the harness drops the import.
  - The file holds the scratch `Data.lean`, `LinvW.lean` and `Tests.lean`: all 132 of their
    `#guard`s, plus the review's 2 cusp forgeries (v2).
  - **Equivalence check:** the same messages and the same 242 constants with the same hashes. Peak
    memory went from 4585 MB to 4052 MB.
  - **Negative control:** the same check with `C_cusp`'s cubic coefficient changed from −1 to −2
    reports the two versions not equivalent.
- **Rule 12** sorries 117 library proofs in the executable phase and keeps none.
- **Result:** this run used main's harness (e2727aa7), at nice 19, in 23 min. It matches the table
  recorded at sign-off mutant for mutant: 37 caught, 6 equivalent, 2 required, exit 0, with no
  unexplained survivors, timeouts, or stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0029-mutants.json --strict-listings
proofs sorried (rule 12): 117; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (30.6 s)
S1 supp checkMax (S4): 1 #guard failures, 0 other errors -> caught
S2 supp checkMaxAt at infinity (S9): 0 #guard failures, 0 other errors -> survives (equivalent: (v2, review L-1) checkFibre C.atInf Bi uses Bi only through the expansions of unif, resgen and the separators, which certify normalized valuations, the residue degree and distinct places for any Bi with nonzero denominators; with Σ e·f = n the fundamental identity then lists every place over t. Maximality enters S9's proof only through zOC (membership in OC), not its conclusions. A proof-route debt: S9 (and so D-S3, D-S4) is proved with checkMaxAt; dropping it needs S9 re-proved without it)
S3 supp finite fibres check: 1 #guard failures, 0 other errors -> caught
S4 supp infinite fibre checks: 1 #guard failures, 0 other errors -> caught
S5 supp infinite fibre over t: 1 #guard failures, 0 other errors -> caught
S6 supp fibres distinct: 1 #guard failures, 0 other errors -> caught
S7 mults fibre count: 1 #guard failures, 0 other errors -> caught
S8 mults per-fibre length: 1 #guard failures, 0 other errors -> caught
S9 mults infinite length: 1 #guard failures, 0 other errors -> caught
B1 finite orders exact: 1 #guard failures, 0 other errors -> caught
B2 finite band within precision: 0 #guard failures, 0 other errors -> survives (required by L_basis: the finite band lies below the numerator's exact precision |ys| (G2's approx_elem_num). (v2, review M-1) Not reached: on the test curves the inexact window [N, T) is exact (the cusp's c0: y = s³ terminates) or one index at an unramified place, where the first-order error (∝ ∂F/∂y(P)·z₀) vanishes on πM, so the computed band is an invertible transform of the true one (argued, not machine-checked); the non-terminating ramified place of y² = x³ + x (v2, L-2) adds coverage)
B3 finite band misses delta's order: 27 #guard failures, 0 other errors -> caught
B4 K2 finite vanishing: 1 #guard failures, 0 other errors -> caught
B5 band one coefficient short: 43 #guard failures, 0 other errors -> caught
B6 Psi_pi only i = 0: 13 #guard failures, 0 other errors -> caught
I1 infinite band within precision: 0 #guard failures, 0 other errors -> survives (required by L_basis: the infinite band lies below |ys| (approx_elem_num on C.atInf). (v2, review M-1) Unreachable when every infinite place is totally ramified with ord w prime to e (the cusp, the Picard curve, y² = x³ + x): the order of Σ aᵢ(t)wⁱ is minᵢ(e·ord aᵢ + i·ord w) with a unique minimizing term needing only w's leading coefficient, so a band beyond T reads zeros, Ψ_∞ is singular and the check refuses. Reachable in principle with several infinite places (y² = x⁶ + 1, v2, L-2); no forgery found)
I2 K2 infinite vanishing: 1 #guard failures, 0 other errors -> caught
I3 infinite shift ignores d: 43 #guard failures, 0 other errors -> caught
I4 infinite band start: 46 #guard failures, 0 other errors -> caught
V1 leftInv row count: 0 #guard failures, 0 other errors -> survives (equivalent: a left inverse with fewer than c rows has L.getD a [] = [] for some a < c, so (L·Ψ)[a][a] = 0 ≠ 1 and leftInv fails anyway; extra rows are never read)
V2 leftInv diagonal only: 2 #guard failures, 0 other errors -> caught
L1 K4 N S = h delta I: 1 #guard failures, 0 other errors -> caught
L2 K4g g covers D: 1 #guard failures, 0 other errors -> caught
L3 K2 finite membership: 2 #guard failures, 0 other errors -> caught
L4 K5 left inverse at each fibre: 5 #guard failures, 0 other errors -> caught
L5 K2 infinite membership: 1 #guard failures, 0 other errors -> caught
L6 K6 left inverse at infinity: 5 #guard failures, 0 other errors -> caught
L7 shapes N: 0 #guard failures, 0 other errors -> survives (equivalent: N and S are read only through mget with default 0 (colN, mmul over n×n), by the check and by the meaning (vElem uses colN) alike, so a ragged or oversized N or S denotes the same elements the check examined)
L8a1 shape: d's length: 1 #guard failures, 0 other errors -> caught
L8a2 shapes: dexp, hexp, gexp: 0 #guard failures, 0 other errors -> survives (equivalent: dexp, hexp, gexp are read only through piPow's zip, by the check and by the meaning (vElem uses piPow) alike; a short gexp only weakens g, which is a proof-route witness (K4g; D-S4 holds without it). (v2, review M-2: d's length, L8a1, is split off))
L8b one left inverse per fibre: 1 #guard failures, 0 other errors -> caught
P1 prin a a^-1 = 1: 1 #guard failures, 0 other errors -> caught
P2 prin finite orders: 2 #guard failures, 0 other errors -> caught
P3 prin infinite orders: 3 #guard failures, 0 other errors -> caught
P4 prin finite order exact: 1 #guard failures, 0 other errors -> caught
P5 prin infinite order exact: 2 #guard failures, 0 other errors -> caught
P6 prin shapes: 0 #guard failures, 0 other errors -> survives (equivalent: u, u′, aexp, aexp′ are read through lget and piPow's zip by the check and by aElem alike)
R1 red effective (finite): 1 #guard failures, 0 other errors -> caught
R2 red effective (infinite): 1 #guard failures, 0 other errors -> caught
R3 red A in range: 0 #guard failures, 0 other errors -> survives (equivalent: an out-of-range A makes placeAt return the default PlaceW, whose μ = 0 has natDegree 0 ≠ 1, so the rationality conjunct (R4) refuses it)
R4 red A rational: 2 #guard failures, 0 other errors -> caught
R5 red L(D - A) certified: 1 #guard failures, 0 other errors -> caught
R6 red every d < 0: 2 #guard failures, 0 other errors -> caught
R7 subA infinite: 4 #guard failures, 0 other errors -> caught
R8 subA finite: 1 #guard failures, 0 other errors -> caught
summary: 37 caught, 6 equivalent, 2 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
