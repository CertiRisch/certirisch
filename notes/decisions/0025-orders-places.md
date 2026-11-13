# ADR 0025: orders and places on general curves (roadmap stages G1 and G2)

**Status:** **draft v1, reviewed: not ready** (2026-11-13). A sub-agent review (`notes/reviews/2026-11-13-adr25.md`) found S7 false for a reducible `π` (H-1), four medium findings and five lows; resolutions are proposed there, not applied, pending the lead. Nothing here is signed off; no
library code exists. The definitions and statements need sign-off (CLAUDE.md, "Definitions need
human sign-off"): they are new definitions that later headline statements will depend on.
- **Requested by the lead (2026-11-13):** "Draft the G1+G2 ADR first: the function-field and
  integral-basis definitions, the irreducibility certificate, places via Puiseux witnesses, and the
  checker interfaces, with sanity tests and the pre-sign-off checklist. Include as feasibility
  evidence a time-boxed, throwaway computable checker on ONE of the six curves (kernel-side timing).
  Also give the totality question its own section … since G5 inherits it. Then a fresh-context
  review, then stop for sign-off."
- **Number:** 0025. `notes/decisions/` on `main` ends at 0023. 0024 is in use by another
  session's unpushed draft, `0024-radicand-normalization.md` in `~/scratch/wt-adr24`.
- **Branch:** `adr25-orders-places`.
- **Lean draft:** Appendix A (`~/scratch/adr25/Draft.lean`, verbatim). It compiles against
  `main` (`ce9276f`, Mathlib v4.35.0).
  - The **definitions are complete and computable**.
  - The **statements S1–S9 are `sorry`**.
- **Tests:** Appendix B (`~/scratch/adr25/Tests.lean`, verbatim), compiled appended to Appendix A.
  - **82 `#guard`s, all passing**, in 5.4 s with peak 6.8 GB, which is the cost of `import Mathlib`.
  - The certificate data in it are **untrusted producer output**: `emit.py`, `places.py`,
    `forge_data.py`.
- **Basis:**
  - the roadmap (`notes/research/general-curves-roadmap.md`, a research note, not a signed-off
    plan);
  - the prototype on the backup branch `spike/general-curves`, with Lean (`MaxOrder.lean`,
    `Bridge.lean`, standard axioms) and Python (`maxcert.py`).

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

**What it adds.** The two foundations every later general-curve stage needs (G3–G5, the mixed
case). Constants are `ℚ`. A curve is `f(x, y) = yⁿ + a_{n−1}(x)y^{n−1} + … + a₀(x)`, monic in `y`.
1. **G1, the function field and its integral bases.**
   - **The function field:** `FF C = ℚ(x)[y]/(f)`, which is a field once `f` is certified
     irreducible.
   - **The irreducibility certificate:** specialize `x = a`, reduce mod a prime `q`, then Rabin's
     test with Bézout witnesses.
   - **The order basis:** `b_j = (Σᵢ num_{j,i} yⁱ)/den_j`.
   - **The maximality certificate:** Round 2, a local check at a squarefree `p`, plus a global
     form.
   - **The curve at infinity:** `t = 1/x`, computed from `f`.
2. **G2, places by checked Puiseux witnesses.**
   - **A place:** a truncated expansion `x = α + c·tᵉ`, `y = Σ_{i<N} ysᵢ tⁱ + t^N Z` over a
     residue field `ℚ(θ) = ℚ[z]/(μ)`. It carries a Hensel certificate (all low `t`-coefficients
     vanish, and `h(Z)` has a simple root), a uniformizer, and a residue-field generator.
   - **A fibre:** all places over an irreducible `π(x)`, with `Σ eᵢfᵢ = n` and separating elements.
     **Completeness of the fibre** comes from Mathlib's
     `Ideal.sum_ramification_inertia_eq_finrank` (see D6).

**The checker interfaces.** Every checker returns `Bool`, and only multiplies, compares and takes
remainders. None computes a gcd, a factorization or an HNF in the trusted base.

| checker | certifies (statement) |
|---|---|
| `checkIrr C a c`, `checkIrrQ g c` | `f` irreducible over `ℚ(x)` (S1); `g` irreducible over `ℚ` (S2) |
| `checkMaxAt C B c` | the span of `B` is `p`-maximal (S3) |
| `checkMax C B c` | the span of `B` is the integral closure of `ℚ[x]` (S4) |
| `Curve.atInf` (computed) | the curve at infinity defines the same function field (S5) |
| `checkPlace C B π w` | an embedding `FF C → ℚ(θ)((t))` (S6); with a maximal `B`, a maximal ideal over `(π)` with `e` and `f` (S7) |
| `checkFibre C B fw` | every prime over `(π)` exactly once (S8); at infinity through `atInf` (S9) |

**What the draft established.**
- **The definitions run:** 82 guards, including 22 adversarial forgeries. All tests are on 5
  curves:
  - the cusp `y² = x³`;
  - its curve at infinity `w² = t`;
  - the smooth plane quartic `y⁴ + x⁴ = 1` (genus 3, non-hyperelliptic);
  - the trigonal genus-3 curve `y³ = x⁴(x − 1)²(x + 1)(x + 2)(x + 3)` (non-hyperelliptic);
  - `y² = x²(x − 1)²(x + 2)`.
- **The mutation harness exits 0:** 44 mutants; 35 caught, 4 argued equivalent, 5 required by a
  statement ("Mutation table").
- **Kernel-side feasibility** (the throwaway check, "Feasibility"):
  - **the trigonal curve:** `decide +kernel` proves `checkMax … = true` in **55.5 s and about
    9.6 GB above the import baseline**;
  - **the cusp:** 0.9 s;
  - **compiled evaluation** (`#guard`) is below measurement noise.
- **A completeness gap in the irreducibility certificate** ("The irreducibility certificate's
  reach"). Rabin's test needs a Frobenius that is an `n`-cycle. When the Galois group of `f` has
  none, no certificate exists.
  - **Example:** `V₄`, for `√x + √(x+1)`.
  - It is sound, but it refuses. **Options are proposed for the lead.**

**The totality question** has its own section ("The totality question"). In short:
- **G1 and G2 are total except for the irreducibility gap above.** Round-2 certificates exist for
  every maximal order (*cited, unverified*), and Puiseux witnesses exist for every fibre.
- **G5's admissible-prime question is open in general.** It is provable in principle for
  geometrically simple Jacobians from classical facts not in Mathlib, as in ADR 0023's note. On
  general curves it has two new obstructions: the degree-1 place, and the projection `x`.

## Context

- **ADR 0023** (genus `g ≥ 2`, odd degree, built 2026-11-13) and its "Toward general curves"
  section. The general-curve route needs:
  - integral bases;
  - places with expansions;
  - Riemann–Roch spaces;
  - `Pic⁰` arithmetic along a degree-1 place;
  - the kernel theorem over general curves.
- **The roadmap** (`notes/research/general-curves-roadmap.md`) orders these as G1–G5. The lead
  made general curves a major track on 2026-11-13: "required for a complete algorithm (and by the
  mixed case); corpus reach is not the measure here".
- **The prototype** (`spike/general-curves`, scratch, not on `main`):
  - **the Round-2 lemma, the discriminant bound for any basis, and the radical lemma** (the
    radical of `pO` lies in the trace radical): proved, with `Maximal.eq_integralClosure`
    assembling them;
  - **the bridges** from the witness checks to the theorem's hypotheses (`smith_traceRad`,
    `inj_of_psi`, `prod_mem_of_gen`): proved;
  - all with standard axioms only;
  - `maxcert.py` certified 6 curves, and its control found the `g = 1` forgery.
- **Stage 2a and ADR 0023 work on `y² = P` with explicit places.** This ADR replaces explicit
  places by checked witnesses. It does not change any existing stage.

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Hess, *Computing Riemann–Roch spaces in algebraic function fields and related topics*, JSC 33 (2002) | §3.2 (orders, `Cl(k[x], F)`, `Cl(o∞, F)`), §4 (reduced bases, Cor. 4.3–4.4 p.430), Thm 5.1 p.431, §8 (Def. 8.1 p.437, Prop. 8.2 p.438), appendix pp.443–445 | text layer of the local PDF; printed page = PDF page + 424 (checked from the running heads) |
| van Hoeij, *An algorithm for computing an integral basis in an algebraic function field*, JSC 18 (1994) | §1–§2.4, pp.353–357: the triangular basis, termination by the discriminant, candidates `(Σ aᵢbᵢ)/(x − α)` decided by Puiseux expansions | page images (no text layer) |
| Pohst–Zassenhaus; Cohen, GTM 138 (the Round-2 criterion) | the criterion "O is p-maximal iff (I_p : I_p) = O" | **unverified** (not read). The direction we need is proved in the prototype; the converse (existence of certificates, "Totality") is cited, unverified |
| Rabin's irreducibility test | "`g` of degree `n` over `𝔽_q` is irreducible iff `g ∣ X^(qⁿ) − X` and `gcd(X^(q^(n/r)) − X, g) = 1` for every prime `r ∣ n`" | **unverified** (as recalled; its sufficiency is S2's proof obligation, from Mathlib's `GaloisField` and `FiniteField.roots_X_pow_card_sub_X`, both `#check`ed) |
| Castelnuovo–Severi | used only to say the trigonal test curve is not hyperelliptic | **unverified** (from memory) |
| Mathlib v4.35.0 | `Ideal.sum_ramification_inertia_eq_finrank`, `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `Ideal.LiesOver`, `IsIntegralClosure.isDedekindDomain`, `Polynomial.Monic.irreducible_of_irreducible_map`, `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`, `Polynomial.evalRingHom`, `HahnSeries.order`, `Field.henselian`, `Submodule.traceDual`, `differentIdeal`, `LinearMap.tensorKerEquiv` | `#check`ed (rule 1). **`Ideal.sum_ramification_inertia` is deprecated** on this Mathlib ("Use results of RingTheory.RamificationInertia.Basic"); D6 uses its replacement |

## Scope

**In:**
- curves `f ∈ ℚ[x][y]`, monic in `y`, of `y`-degree `n ≥ 2`;
- irreducibility over `ℚ(x)` by certificate;
- the integral closure of `ℚ[x]`, and its `t`-local counterpart at infinity;
- places over any irreducible `π(x)` and over `x = ∞`, with residue fields `ℚ(θ)` of any degree.

**Out:**
- **Constant fields beyond `ℚ`.** The theorems are stated over `ℚ`. The abstract lemmas
  (prototype) hold over any integrally closed domain, so `K[x]` with ADR 0012/0021 constants is a
  later extension.
- **Non-monic `f`.** The producer scales `y`.
- **Characteristic `p`** (G5 will need `𝔽_p[x]`; the Round-2 lemma is characteristic-free, the
  trace radical needs `(p)` radical).
- **Riemann–Roch spaces, `Pic⁰`, the kernel theorem:** G3–G5.
- **Any algorithm run, `risch` integration, or corpus answers:** no entry point changes.

## Decisions proposed

1. **D1. Representation.**
   - `Curve` holds `n` and the lower coefficients, as `Poly ℚ` (CompPoly).
   - Order bases are numerator lists over a denominator.
   - Certificates are plain data.
   - The Mathlib side is `FF C := AdjoinRoot C.toPolyK` over `RatFunc ℚ`. It is a field under
     `Fact (Irreducible C.toPolyK)`, which S1 supplies.
2. **D2. Irreducibility (G1-E2).**
   - `checkIrr C a c` specializes `x = a` and certifies `f(a, y)` irreducible over `ℚ`.
   - **The certificate:** a prime `q`; all coefficients `q`-integral; `f(a, y)` monic, so its
     degree is kept mod `q`; and Rabin's test on `ḡ = f(a, y) mod q`. The test is
     `ḡ ∣ X^(qⁿ) − X`, plus, for each prime `r ∣ n`, a Bézout pair with
     `s_r·(X^(q^(n/r)) − X mod ḡ) + t_r·ḡ = 1`.
   - **The proof route** (S1, *our reading*): Rabin gives `ḡ` irreducible over `𝔽_q`. Then
     `Monic.irreducible_of_irreducible_map` gives irreducibility over the `q`-integers, and Gauss
     gives it over `ℚ`. Specialization along `evalRingHom a` (same lemma) gives it over `ℚ[x]`, and
     Gauss (`Monic.irreducible_iff_irreducible_map_fraction_map`) over `ℚ(x)`.
   - **Its reach is limited** ("The irreducibility certificate's reach"). The lead decides the
     fallback.
3. **D3. Maximality (G1-E4): a witness-only Round-2 certificate.**
   - **The witnesses** (`maxcert.py`'s (c0)–(c5)):
     - (c0) `det B ≠ 0`, and the coordinates of `1`;
     - (c1) structure constants `m`;
     - (c2) `disc = a·w`, `a·a₂ = pᵉ`, `al′·w + be′·p = 1`, and `s·p + t·p′ = 1`;
     - (c3) Smith data `U T V = diag d`, `Vi·V = 1`, `p = gᵢhᵢ`, `alᵢp + beᵢdᵢ = gᵢ`;
     - (c4) `Iᵏ ⊆ pO` on generator products;
     - (c5) `Cw` and `Ψ` with `ΨΦ = 1 + pR`.
   - **The checker computes the rest itself:** the trace matrix `T`, the discriminant, the
     generators `G = V·diag(h)`, and `Φ`.
   - **`checkMax`** is `checkMaxAt` with a nonzero constant cofactor `w`, so that `p` carries every
     prime of the discriminant.
   - **Two witnesses of the prototype are dropped** as redundant. The mutation analysis found this,
     and the argument is in the definitions' docstring:
     - `U·Ui = 1`: `span G ⊆ rad` by (c4), `rad ⊆ traceRad` by the radical lemma, and
       `traceRad ⊆ span G` by `U T V = D`, `Vi V = 1` and the gcd Bézout, so all three are equal;
     - `dᵢ = gᵢδᵢ`: `gᵢ = alᵢp + beᵢdᵢ` already gives `dᵢc ∈ (p) ⇒ hᵢ ∣ c`.
4. **D4. Infinity (G1-E5).** `Curve.atInf` is computed from `f` (rule 9c):
   `f∞(t, w) = t^(nE) f(1/t, w/t^E)` with `E = max ⌈deg aᵢ/(n − i)⌉`. Its order at `t` is
   certified by `checkMaxAt` with `p = t`. S5 identifies the two function fields.
5. **D5. Places (G2-E6): Puiseux witnesses with a Hensel certificate.**
   - **Hensel, without Newton–Puiseux:** the expansion is certified by Hensel alone (`Field.henselian`
     for `ℚ(θ)⟦t⟧`, a local ring with residue field `ℚ(θ)`). Newton–Puiseux is never needed as a
     theorem: the producer finds the expansion, and the checker verifies:
     - `t^M ∣ f(x(t), Y_N + t^N Z)` as a polynomial in `Z`;
     - a simple root `z0` of `h(Z) = [t^M] f(…)`, with `h′(z0)·dinv = 1`;
     - a uniformizer (an element of `O` of `t`-order exactly 1), which makes the expansion
       primitive;
     - a residue-field generator (an element with value `θ` at `t = 0`).
   - **The residue field** `ℚ(θ) = ℚ[z]/(μ)` is certified by `checkIrrQ`. **The fibre** `π` is
     certified by `checkIrrQ` too.
6. **D6. Fibres (G2-E7): completeness through Mathlib's fundamental identity.**
   - **Lower bounds:** each place witness gives a maximal ideal `P` of `O` with `e(P) = e` and
     `f(P) = deg μ/deg π` (S7).
   - **The sum:** `Ideal.sum_ramification_inertia_eq_finrank` (the replacement for the deprecated
     `Ideal.sum_ramification_inertia`; it needs only `O` finite and flat over `ℚ[x]`, here free by
     the basis) gives `Σ_{P ∣ π} e(P)f(P) = n`.
   - **Distinctness:** separating elements (one per pair, in `Pᵢ`, a unit at `Pⱼ`).
   - So `Σ eᵢfᵢ = n` leaves no room for another place (S8).
   - *The lead's brief said "via `Ideal.sum_ramification_inertia`"; that name is deprecated on the
     pinned Mathlib, and the replacement is used.*
7. **D7. New definitions are new files.** When built: `Risch/GC/` (curves, irreducibility,
   orders) and `Risch/GC/Places/`. No edits to existing directories.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| G1-E1 | `Curve`, `Curve.Valid`, `Curve.toPoly`, `Curve.toPolyK`, `FF`, `xF`, `yF` | the curve's data (`n ≥ 2`, `n` lower coefficients), `f` over `ℚ[x]` and `ℚ(x)`, the function field, `x` and `y` in it |
| G1-E2 | `IrrCert`, `ofIntList`, `redQ`, `powMod`, `frob`, `rabinCheck`, `checkIrrQ`, `Curve.spec`, `checkIrr` | the irreducibility certificate and its checker (D2) |
| G1-E3 | `OrderBasis`, `OrderBasis.elem`, `OrderBasis.span` | `b_j = (Σᵢ num_{j,i} yⁱ)/den_j` in `FF C`, and the `ℚ[x]`-span |
| G1-E4 | `MaxCert`, `denExcept`, `m3`, `cmul`, `checkMaxAt`, `checkMax` | the maximality certificate and its checks (c0)–(c5) (D3) |
| G1-E5 | `Curve.infExp`, `recip`, `Curve.atInf` | the curve at infinity (D4) |
| G2-E6 | `PlaceW`, `PlaceW.xs`, `PlaceW.G`, `PlaceW.elemSeries`, `sord`, `nred`, `smul'`, `sadd`, `sevalQ`, `SZ`, `zget`, `zadd`, `zmul`, `checkPlace`, `PlaceW.xSeries` | place witnesses (D5); `xSeries` is the Mathlib Laurent series `α + c tᵉ` |
| G2-E7 | `FibreW`, `checkFibre` | fibre witnesses (D6) |
| G2-E8 | `OC`, `IsPlaceIdeal` | the integral closure as a ring; the zero locus of an expansion as an ideal |
| — | `pX`, `pC`, `ofList`, `lget`, `ladd`, `lneg`, `lscale`, `lmul`, `leqN`, `yreduce`, `Mat`, `mget`, `mmul`, `mid`, `meq`, `detAux`, `mdet` | list and matrix helpers, part of the checkers |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| S1 | `irreducible_of_checkIrr` | `checkIrr C a c = true` ⇒ `f` irreducible over `ℚ(x)` | G1 |
| S2 | `irreducible_of_checkIrrQ` | `checkIrrQ g c = true` ⇒ `g` irreducible over `ℚ` | G1 |
| S3 | `mem_span_of_checkMaxAt` | `checkMaxAt` ⇒ an integral `z` with `p^k z` in the span is in the span | G1 |
| S4 | `span_eq_integralClosure` | `checkMax` ⇒ span `=` integral closure of `ℚ[x]` | G1 |
| S5 | `irreducible_atInf`, `atInf_equiv` | the curve at infinity is irreducible, and `FF C ≃ FF C.atInf` with `x ↦ 1/t`, `y ↦ w/t^E` | G1 |
| S6 | `exists_expansion` | `checkPlace` ⇒ a ring hom `ε : FF C → ℚ(θ)((t))` with `ε x = α + c tᵉ` and `y`'s first `N` coefficients `ys` | G2 |
| S7 | `place_ideal` | with `checkMax`: `ε` and a maximal `P ⊆ O` (its zero locus) over `(π)`, `e(P) = e`, `f(P) = deg μ/deg π` | G2 |
| S8 | `fibre_complete` | with `checkMax`: injective place ideals `Pᵢ` over `(π)`, each an expansion's zero locus with its `e`, `f`; every prime over `(π)` is some `Pᵢ` | G2 |
| S9 | `fibre_complete_atInf` | the same at `t = 0` for `C.atInf`, with a basis maximal at `t` | G2 |

**Proof sketches** (*our reading*).
- **S1, S2:** D2's route.
  - Rabin's sufficiency over `𝔽_q`: an irreducible factor `h` of `ḡ` of degree `d` divides
    `X^(qⁿ) − X`, so `d ∣ n`. If `d < n`, then `d ∣ n/r` for some prime `r`, so `h` divides
    `X^(q^(n/r)) − X`, which contradicts the Bézout witness. `ḡ ∣ X^(qⁿ) − X` also makes `ḡ`
    squarefree.
  - The `q`-integral reduction uses ADR 0023's `exists_ratInt` (`Risch/Jac/Disc/Integral.lean`).
- **S3:** the prototype's `Round2.le_of_hyp`, `TraceRad.trace_mem_of_pow_mem` and `Bridge` lemmas.
  The hypotheses come from the checks:
  - `p^c S_p ⊆ O`: from `disc = a·w`, `a ∣ pᵉ` and `w` coprime to `p`, by Bézout;
  - the generators equal the trace radical: `smith_traceRad`, with the two simplifications of D3;
  - `Iᵏ ⊆ pO`: `prod_mem_of_gen`;
  - injectivity: `inj_of_psi`.
  - Still to write: the glue from coordinates to elements, `cmul` = the product, `mdet T` = the
    discriminant, the computable-to-Mathlib bridges of `CPolynomial`.
- **S4:** S3 with `w` constant. Every integral `z` has `disc·z ∈ O` (the prototype's
  `DiscBound.discr_smul_mem_span`), so `pᵉz ∈ O`, so `z` lies in `S_p`.
- **S5:** `t ↦ 1/x` is an automorphism of `ℚ(x)`, and the map sends `f` to `t^(−nE)·f∞`
  (coefficient reversal, `recip`). Irreducibility transfers along it.
- **S6:**
  - Hensel in `ℚ(θ)⟦t⟧`: `μ` is irreducible (S2), so `ℚ(θ)` is a field and `Field.henselian`
    applies. It gives `Z(t)` with `f(x(t), Y_N + t^N Z) = 0`.
  - `x ↦ α + c tᵉ` is transcendental over `ℚ`, which gives `RatFunc ℚ → ℚ(θ)((t))`
    (`RatFunc.liftRingHom`).
  - `AdjoinRoot.lift` sends `y` to the series.
- **S7:**
  - `O` maps into `ℚ(θ)⟦t⟧`: integral over `ℚ[x]`, whose image has order `≥ 0`, and valuation
    rings are integrally closed.
  - `P` is the kernel's preimage, prime, and nonzero (it contains `π`), so maximal (`O` is
    Dedekind).
  - The uniformizer makes `ord_t ∘ ε` the `P`-adic valuation. Its valuation ring dominates the DVR
    `O_P`, so they are equal; order 1 fixes the scale. So `e(P) = ord_t ε(π) = e`, as `π` has a
    simple root at `α`.
  - The residue field `O/P` embeds in `ℚ(θ)` (`t = 0`) and contains `θ` (the generator), so
    `f(P) = [ℚ(θ) : ℚ(α)] = deg μ/deg π`.
- **S8:**
  - `Pᵢ ≠ Pⱼ` by the separating elements.
  - `Ideal.sum_ramification_inertia_eq_finrank` with `finrank_{ℚ[x]} O = n`, `O` free (S4's
    basis) hence flat, and `Fintype (primesOver)` (finite, as `O` is finite over `ℚ[x]`).
  - Then `Σᵢ eᵢfᵢ = n = Σ_{all P} e f` and positivity leave no other prime.
- **S9:** S8 for `C.atInf` at `π = t`, where only `p = t` needs maximality. The fundamental
  identity is applied to the localization at `(t)`, or to the `t`-part of the sum.
  *A detail for the build:* the global `O` of `C.atInf` may not be maximal elsewhere, and S9's
  statement quantifies only over primes above `(t)`, so a `t`-local version of S7 is used.

**What the prototype proved and what remains.** Proved (scratch, standard axioms):
- the Round-2 lemma;
- the discriminant bound;
- the radical lemma;
- the bridges.

New proof work, *our estimate*:

| piece | lines |
|---|---|
| Rabin's sufficiency (S2) | 300–700 |
| the `q`-adic and specialization chains (S1) | 200–500 |
| the coordinate glue and `CPolynomial`↔Mathlib bridges (S3, S4) | 800–1,800 |
| the infinity isomorphism (S5) | 300–700 |
| expansions (S6) | 500–1,200 |
| the place ideal, `e` and `f` (S7, the heaviest) | 1,500–3,000 |
| the fibre (S8, S9) | 500–1,000 |
| **total** | **≈ 4,100–8,900** (≈ 450 done in the prototype) |

## Feasibility: kernel-side timing on one curve (throwaway)

The lead asked for a time-boxed, throwaway computable checker on one of the six curves, with
kernel-side timing.
- **What was measured:** Appendix A's own checker `checkMax`, which is already computable, run by
  `decide +kernel` on the **trigonal genus-3 curve**
  `y³ = x⁴(x − 1)²(x + 1)(x + 2)(x + 3)` (non-hyperelliptic; `n = 3`, `k = 3`, 27 products in
  (c4)).
- **The cusp** for scale.
- **How:** each file under the gate lock with `timeout 900`
  (`flock ~/scratch/ci-local/lock timeout 900 lake env lean …`). The files are in
  `~/scratch/adr25/kernel/`.

| file | content | wall time | peak RSS |
|---|---|---|---|
| `Base.lean` | Appendix A + the curves' data (the baseline: `import Mathlib`) | 4.20 s | 6.79 GB |
| `Guard.lean` | + `#guard checkMax C_tri …`, `#guard checkIrr C_tri …` (compiled evaluation) | 4.20 s | 6.78 GB |
| `KCusp.lean` | + `decide +kernel` on the cusp's `checkMax` | 5.10 s | 7.04 GB |
| `KTri.lean` | + `decide +kernel` on the trigonal curve's `checkMax` | **59.75 s** | **16.38 GB** |

**Reading** (*our reading*):
- **Compiled evaluation costs nothing measurable.**
- **Kernel checking is feasible but expensive:** about 55 s and about 9.6 GB beyond the baseline
  for one `n = 3` certificate. That is above the 6 GB per-test memory caps used elsewhere in the
  project.
- **Not profiled.** The (c4) products (`nᵏ` of them), Laplace `mdet` and `CPolynomial`'s
  normalization are the candidates.
- **For the build:**
  - keep `#guard` (compiled) for the checks in tests;
  - use `decide +kernel` only for small certificates;
  - or restructure (c4) as `I^{k}` by repeated squaring with witness bases (`O(k log k)` products,
    not `nᵏ`).

  That is a design option for G1's build, not this draft.

## The irreducibility certificate's reach

**The gap** (found while writing "Totality"; `v4check.py`; Appendix B's last guard).
- **Why it can fail:** Rabin's certificate exists only if, for some `a` and `q`, `f(a, y) mod q`
  is irreducible. Then Frobenius at `q` acts on the roots as an `n`-cycle, so the Galois group of
  `f(a, y)`, a subgroup of that of `f`, contains an `n`-cycle (*standard, unverified as cited*).
- **The example:** `f = y⁴ − 2(2x + 1)y² + 1`, the minimal polynomial of `√x + √(x + 1)`, is
  irreducible over `ℚ(x)`. Its Galois group is `V₄`, which has no 4-cycle.
  - `f(a, y)` is irreducible mod `q` for **no** `a ∈ [−10, 10]` and prime `q < 300`.
  - **The checker refuses** (sound).
- **Natural fallbacks, and their limits:**
  - **A single place with `e·f = n`** proves irreducibility: a factorization would split the
    fibre. In the example, `x = −½` has one place with residue field `ℚ(ζ₈)`. But certifying
    `μ = z⁴ + 1` irreducible over `ℚ` meets the same wall (its group is `V₄` too).
  - **A `q`-adic Newton polygon (Eisenstein after a shift) for `μ`** works here: `(z + 1)⁴ + 1`
    is Eisenstein at 2. It needs a totally ramified prime.
  - **A place at a branch point with inertia `C₂` and decomposition `V₄`** also works here:
    `x = −1`, one place, `e = 2`, `f = 2`, residue field `ℚ(i)`, which Rabin certifies.
  - **Even these can all fail** (*our reading*): a regular `C₂³` (triquadratic,
    `ℚ(x)(√a, √b, √c)`) has no 8-cycle and no transitive metacyclic subgroup.
- **Options for the lead:**
  - **(a)** Rabin only, refusing otherwise. This is the draft as written.
  - **(b)** Add the single-place certificate and the Newton-polygon/Eisenstein certificate for
    `ℚ`. Estimate 400–900 more lines.
  - **(c)** A general factor-exclusion certificate, `p`-adic lifting with a Mignotte-type bound
    (*unverified*). Large.
- **The recommendation is (b).** Curves from integrands with several square roots are ADR 0016's
  component route, not this one, so (a)'s gap matters little for corpus reach. But a complete
  algorithm (the lead's measure) would eventually need (c) or an equivalent.

## The totality question

The lead asked: does every non-torsion divisor have an admissible prime `p` and multiple `k`?
Known, provable, or open? G5 inherits it.

**G1 and G2 first** (their own completeness, *our reading*).
- **Maximality certificates exist** for every maximal order. The Round-2 criterion is an "iff"
  (Pohst–Zassenhaus, *unverified*), and the producer finds `I`, `k`, `Ψ` as the prototype does.
- **Place witnesses exist** for every fibre: Newton–Puiseux, a theorem for the producer only. For
  every place there is a precision `N` past which the Hensel condition holds (the expansion's
  singular part is finite).
- **Irreducibility certificates do not always exist** (the previous section).

**G5's question, N(D) for general curves.** Restated from ADR 0023's note
(`spike/jacobian/NOTE-totality.md` on `origin/spike/jacobian`), which treats odd-degree
hyperelliptic curves. Take a non-torsion `D ∈ Pic⁰(C_K)`. Is there:
- an odd good prime `p` with a degree-1 prime `𝔭`;
- a `k`;
- a run-computed shift `T`;

such that `B = red_A(kD + T)` is admissible, and `E = red_A((k + m)D + T) ≡ B mod 𝔭`? Here
`red_A` is maximal reduction along the degree-1 place `A` (Hess Prop. 8.2). Admissible means:
- `deg B ≤ g`;
- `B̄`'s points are distinct, off `Ā`, and over unramified, nonsingular points of `x mod p`;
- the matrix `[ωⱼ(P̄ᵢ)]` is invertible mod `p`.

**Status.**
- **Known?** Not as stated. ADR 0023's note found no statement of it in the local corpus (Coleman
  1985a/b, Serre–Tate, Silverman, Cassels–Flynn, Grant). Coleman's *Effective Chabauty* Prop. 5 is
  the nearest, in the opposite direction. Nothing found since is specific to general curves.
- **Provable?** In principle, for geometrically simple Jacobians with `d = g`, from the same three
  classical facts as in the note, none in Mathlib:
  1. the Zariski closure of `⟨D⟩` is a finite union of translates of an abelian subvariety, which
     is all of `J` when `J` is simple;
  2. Chebotarev, or Schur's theorem, for `B`'s points splitting mod `p`;
  3. a `p`-adic inverse function theorem on the reduced-divisor chart, which gives `E ≡ B`
     automatically when `d = g`.

  For general curves (1) also needs the special locus. The classes whose reduced representative
  has `ℓ > 1`, or meets the ramification of `x`, or `A`, form a proper closed subset. Its
  description is Riemann–Roch-level (G3), *our reading*.
- **Open in general.**
  - **False without shifts:** the bielliptic genus-3 family in ADR 0023's spike (`D_ell` multiples
    always contain a Weierstrass point, the `Δ` obstruction). This carries over to general curves.
  - **With shifts:** open.
  - **Two obstructions new to general curves:**
    - **No `K`-rational degree-1 place.** Then reduction is not unique (Hess Prop. 8.2: a
      projective space of reductions along `deg A > 1`), and `E ≡ B` certificates are unsound. The
      run must refuse, or extend the constants. This is a design limit, not an open question.
    - **The projection `x`.** `B̄`'s points must avoid `x`'s ramification mod `p`. This is generic,
      but it adds a closed condition that `⟨D⟩` might lie in, for non-simple `J`.

**Consequences.**
- **G5 makes no totality claim.** It keeps ADR 0023's design: a characterized `unknown` (bounded
  search, exact refusals), and the torsion side by enumeration.
- **The torsion side stays theorem-free and complete:** `nD` principal iff its maximal reduction
  along `A` is `0` (uniqueness, Hess Prop. 8.2), or, without `A`, iff `dim L(nD) = 1`, by G3's
  dimension theorem.
- **A totality theorem would be a research ADR,** restricted (for example `J` simple, `d = g`),
  with dependencies far from Mathlib, as ADR 0023 concluded.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| checker | input | witness or problem data |
|---|---|---|
| all | the curve `C` | problem data. Later stages compute it from `f`; G1/G2 have no run |
| `checkIrr` | `a`, `q`, Rabin pairs | witnesses. `f(a, y)`, `ḡ`, the Frobenius powers and the prime factors of `n` are computed |
| `checkMaxAt`/`checkMax` | `B` (basis), `one`, `m`, `p`, `e`, `a`, `a₂`, `w`, `al′`, `be′`, `s`, `t`, `U`, `V`, `Vi`, `d`, `g`, `h`, `al`, `be`, `k`, `Cw`, `Psi`, `R` | witnesses. `T`, `disc`, the generators `G`, `Φ` and the products in (c4) are computed. `B` is the object being certified; the statements say what it is |
| `Curve.atInf` | none | computed from `C` |
| `checkPlace` | `π` (the fibre), `μ`, `μIrr`, `α`, `e`, `c`, `cinv`, `ys`, `M`, `z0`, `dinv`, `unif`, `resgen` | `π` is the question asked; the rest are witnesses. `G(t, Z)`, `h(Z)` and the element series are computed |
| `checkFibre` | `π`, `πIrr`, `places`, `sep` | the same; the pairs, `Σ e f` and the separation orders are computed |

**No sub-problem is supplied.** The statements quantify over every passing witness.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `n = 0`, `n = 1`, wrong coefficient count | `Valid` false | guard |
| reducible `f` (`y² − x²`), `(y² + 1)(y² + 2)` (both factors irreducible mod 7), a missing Rabin witness | refused | guards |
| non-monic `g` that drops degree mod `q` (`25y² + 15y + 2`) | refused (forgery) | guard |
| `q`-adic denominators (`y² − 51/5·y + 2`) | refused (forgery) | guard |
| composite `q` (9) | refused | guard |
| zero denominator in `B`, singular `B` (`[1, 1]`, a forgery passing all else with `p = 1`) | refused | guards |
| `p = 1` with a nonconstant discriminant | refused (two forgeries) | guards |
| `p = x²` (not squarefree) | refused | guard |
| `k = 0`; `k` one too small; the empty certificate (`default`) | refused | guards |
| the claimed trace radical `pO` (`g = 1`, `D = 1`, `V = x`, `h` forged) | refused (four forgeries) | guards |
| a nonconstant cofactor used globally | refused (`C_two`, maximal at `x` only) | guards (local passes, global refused) |
| `e = 0`, `e` wrong, `c = 0`, `ys = []`, `M < N`, a wrong `z0`, a wrong fibre | refused | guards |
| `y` not on the curve below `t^M`; a double root `h(Z) = Z²` with no solution | refused (forgeries) | guards |
| a reducible residue field (`z² − 64`: two places merged) | refused (forgery) | guard |
| a missing place, a duplicated place, a bogus place, a non-separating element, a reducible `π` | refused | guards |
| a `V₄` curve (no `n`-cycle) | refused (the reach gap) | guard |
| characteristic `p`, a zero derivation | not applicable: constants `ℚ`, no derivations in G1/G2 | — |

### 3. Honest-input controls

Every refusal above has passing honest inputs:
- irreducibility on 4 curves;
- `checkMax` on 4 curves (the quartic's equation order is maximal although `p³ ∣ disc`);
- `checkMaxAt` on `C_two` at `x`;
- places on the cusp (over `0`, `1` and `∞`) and on the trigonal curve (over `0` with `e = 3`, and
  over `2` with `f = 3`);
- fibres for all of these.

### 4. No unstated signatures

Every checker has a stated lemma: S1/S2 (irreducibility), S3/S4 (maximality), S5 (infinity),
S6–S9 (places and fibres). The definitions' Mathlib side (`FF`, `OrderBasis.span`, `xSeries`,
`IsPlaceIdeal`) is in Appendix A.

### 5. Path coverage

There is no algorithm run in G1/G2. The path test follows the cusp through every checker:
- irreducibility;
- the maximal order;
- the fibres over `x = 0` (ramified) and `x = 1` (split);
- the curve at infinity, with its maximal order and its fibre.

The trigonal curve adds `e = 3` and `f = 3`. Every checker's honest path and its refusals are
exercised (§2, §3).

### 6. Stand-ins

None: every test's data comes from the producers, and every check is the draft's own.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a reducible `f` certified irreducible (degree drop mod `q`, `q`-adic denominators, composite `q`, missing or wrong Rabin witnesses, the Frobenius condition) | `irreducible_of_checkIrr`, `irreducible_of_checkIrrQ` |
| a residue field or fibre polynomial certified irreducible but reducible (two places merged) | `irreducible_of_checkIrrQ`, `place_ideal` |
| a singular or non-spanning basis, or one not closed under multiplication | `span_eq_integralClosure` |
| a non-maximal order with a too-small claimed trace radical (the `g = 1`, `D`, `V`, `h` forgeries) | `mem_span_of_checkMaxAt` |
| a discriminant prime missed by `p` (`p = 1`; a nonconstant cofactor) | `span_eq_integralClosure` |
| a wrong multiplication witness `Cw` or `Ψ` | `mem_span_of_checkMaxAt` |
| a wrong curve at infinity | `irreducible_atInf`, `atInf_equiv` |
| an expansion not on the curve, or without a Hensel lift | `exists_expansion` |
| a non-primitive expansion, a wrong `e` or `f` | `place_ideal` |
| a missing, duplicated or bogus place in a fibre | `fibre_complete` |
| places at infinity missed | `fibre_complete_atInf` |

`python3 scripts/check_failure_sites.py notes/decisions/0025-orders-places.md --section "Failure-site table" --draft ~/scratch/adr25/Draft.lean`:

```
ok   row a reducible `f` certified irreducible (degree drop mod `q`, `q`-adic denominators, composite `q`, missing or wrong Rabin witnesses, the Frobenius condition): irreducible_of_checkIrr, irreducible_of_checkIrrQ
ok   row a residue field or fibre polynomial certified irreducible but reducible (two places merged): irreducible_of_checkIrrQ, place_ideal
ok   row a singular or non-spanning basis, or one not closed under multiplication: span_eq_integralClosure
ok   row a non-maximal order with a too-small claimed trace radical (the `g = 1`, `D`, `V`, `h` forgeries): mem_span_of_checkMaxAt
ok   row a discriminant prime missed by `p` (`p = 1`; a nonconstant cofactor): span_eq_integralClosure
ok   row a wrong multiplication witness `Cw` or `Ψ`: mem_span_of_checkMaxAt
ok   row a wrong curve at infinity: irreducible_atInf, atInf_equiv
ok   row an expansion not on the curve, or without a Hensel lift: exists_expansion
ok   row a non-primitive expansion, a wrong `e` or `f`: place_ideal
ok   row a missing, duplicated or bogus place in a fibre: fibre_complete
ok   row places at infinity missed: fibre_complete_atInf
failure-site check passed (11 rows, draft /home/claude/scratch/adr25/Draft.lean)
(exit 0)
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr25/mutants.json` (spec beside the draft; 44 mutants,
helpers none):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 Valid n >= 1: 1 #guard failures, 0 other errors -> caught
M2 Valid length: 1 #guard failures, 0 other errors -> caught
M3 irr monic: 1 #guard failures, 0 other errors -> caught
M4 irr degree-1 shortcut widened: 7 #guard failures, 0 other errors -> caught
M5 irr q-integral: 1 #guard failures, 0 other errors -> caught
M6 rabin frobenius: 1 #guard failures, 0 other errors -> caught
M7 rabin bezout: 4 #guard failures, 0 other errors -> caught
M8 rabin witness count: 1 #guard failures, 0 other errors -> caught
M9 q prime: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrQ, irreducible_of_checkIrr: q prime: 𝔽_q = ZMod q is a field (Rabin's test, Monic.irreducible_of_irreducible_map into a domain))
M10 c0 den nonzero: 1 #guard failures, 0 other errors -> caught
M11 c0 det: 1 #guard failures, 0 other errors -> caught
M12 c0 one: 15 #guard failures, 0 other errors -> caught
M13 c1 closure: 1 #guard failures, 0 other errors -> caught
M14 c2 disc = a w: 1 #guard failures, 0 other errors -> caught
M15 c2 a a2 = p^e: 1 #guard failures, 0 other errors -> caught
M16 c2 w coprime to p: 0 #guard failures, 0 other errors -> survives (required by mem_span_of_checkMaxAt: w coprime to p gives the uniform bound p^e·z ∈ O for every integral z with some p^k·z ∈ O (the Round-2 lemma's p^c S ⊆ O); the Round-2 criterion is true without it (Noetherian), but S3's proof uses it)
M17 c2 p squarefree: 0 #guard failures, 0 other errors -> survives (required by mem_span_of_checkMaxAt: (p) radical: the lemma rad(pO) ⊆ traceRad (TraceRad.trace_mem_of_pow_mem) needs A/(p) reduced)
M18 c3 U T V = D: 1 #guard failures, 0 other errors -> caught
M20 c3 Vi V = 1: 1 #guard failures, 0 other errors -> caught
M21 c3 p = g h: 1 #guard failures, 0 other errors -> caught
M23 c3 gcd Bezout: 1 #guard failures, 0 other errors -> caught
M24 c4 I^k in pO: 2 #guard failures, 0 other errors -> caught
M25 c5 Cw coordinates: 1 #guard failures, 0 other errors -> caught
M26 c5 Psi Phi: 1 #guard failures, 0 other errors -> caught
M27 global: w constant: 1 #guard failures, 0 other errors -> caught
M28 place mu irreducible: 2 #guard failures, 0 other errors -> caught
M29 place e >= 1: 0 #guard failures, 0 other errors -> survives (equivalent: e = 0 makes x(t) = α + c a constant; Y(t) is then a root of f(x0, ·) ∈ ℚ(θ)[y] (monic, nonzero) in ℚ(θ)⟦t⟧, hence constant by the Hensel uniqueness the place check certifies, so every element's expansion is constant and the uniformizer conjunct (order exactly 1) fails)
M30 place pi(alpha) = 0: 1 #guard failures, 0 other errors -> caught
M31 place c invertible: 0 #guard failures, 0 other errors -> survives (equivalent: with μ certified irreducible, ℚ(θ) is a field, so a non-invertible c is c = 0; then x(t) is constant and the uniformizer conjunct fails as for M29)
M32 place N <= M: 0 #guard failures, 0 other errors -> survives (equivalent: if M < N the t^M-coefficient h(Z) of f(x(t), Y_N + t^N Z) does not involve Z (Z enters at t^N), so h′ = 0 and h′(z0)·dinv = 1 fails)
M33 place vanishing below M: 1 #guard failures, 0 other errors -> caught
M34 place h(z0) = 0: 1 #guard failures, 0 other errors -> caught
M35 place simple root: 1 #guard failures, 0 other errors -> caught
M36 place uniformizer order 1: 1 #guard failures, 0 other errors -> caught
M37 place residue generator: 1 #guard failures, 0 other errors -> caught
M38 fibre pi irreducible: 0 #guard failures, 0 other errors -> survives (required by fibre_complete: (π) a prime (maximal) ideal of ℚ[x]: Ideal.sum_ramification_inertia_eq_finrank sums over the primes over a prime p, and the LiesOver statements are about span{π})
M39 fibre places check: 2 #guard failures, 0 other errors -> caught
M40 fibre deg pi | deg mu: 0 #guard failures, 0 other errors -> survives (equivalent: π(α) = 0 is checked with π certified irreducible and α ∈ ℚ(θ), so ℚ(α) ≅ ℚ[x]/(π) embeds in ℚ(θ) and deg π ∣ deg μ by the tower law)
M41 fibre sum e f = n: 1 #guard failures, 0 other errors -> caught
M42 fibre sep count: 1 #guard failures, 0 other errors -> caught
M43 fibre sep in P_i: 1 #guard failures, 0 other errors -> caught
M44 fibre sep unit at P_j: 2 #guard failures, 0 other errors -> caught
M45 infExp floor: 2 #guard failures, 0 other errors -> caught
M46 place resgen order: 0 #guard failures, 0 other errors -> survives (required by place_ideal: the residue generator's value at t = 0 is computed within the truncation (order of the denominator < N), so θ ∈ image of O → ℚ(θ) holds for the true expansion; this gives the inertia degree lower bound)
summary: 35 caught, 4 equivalent, 5 required by a statement, 0 unexplained survivors []
```

**Exit code: 0.**
- **The 4 equivalent mutants** (reasons in the spec):
  - M29, `e ≥ 1`, and M31, `c` invertible: either makes `x(t)` constant, so the uniformizer check
    fails;
  - M32, `N ≤ M`: `h` would not involve `Z`;
  - M40, `deg π ∣ deg μ`: the tower law.
- **The 5 required listings** (rule 7; a build-stage debt each: remove the conjunct and confirm the
  named proof fails):
  - M9, `q` prime: S1, S2;
  - M16, `w` coprime to `p`: S3's uniform bound;
  - M17, `p` squarefree: the radical lemma;
  - M38, `π` irreducible: S8's prime `(π)`;
  - M46, the residue generator's precision: S7.
- **Two prototype witnesses were removed** from the definitions after the mutation analysis showed
  them redundant (D3): `U·Ui = 1` and `dᵢ = gᵢδᵢ`.

### 9. Corpus reach

**No corpus reach is claimed.** G1 and G2 add no entry point. The reach of the general-curve track
will be measured through the Lean entry points when G6/G7 exist (item 9).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox | risk |
|---|---|---|---|---|
| G1a | E1–E5 in `Risch/GC/`; S2 (Rabin), S1 | 500–1,200 | 3 days | medium (Rabin) |
| G1b | S3, S4 (the prototype's lemmas ported, plus the glue), S5 | 1,100–2,500 | 4 days | medium |
| G2a | E6–E8; S6 (expansions) | 500–1,200 | 2 days | medium |
| G2b | S7, S8, S9 (place ideals, `e` and `f`, the fundamental identity) | 2,000–4,000 | 5 days | **high** (the valuation ↔ maximal-ideal bridge) |
| **G1+G2** | | **4,100–8,900** | **caps 14 days** | |

**Merges:** G1a+G1b at a milestone through `gate_merge.sh`, then G2a+G2b.

**Stop triggers:**
- **T1:** a forgery passes a final checker.
- **T2:** a statement needs to change (stop and report).
- **T3:** Rabin's sufficiency over 1,000 lines.
- **T4:** S7's valuation bridge over 2,500 lines, or needing Newton–Puiseux as a theorem.
- **T5:** a `Test/` file over 300 s or 6 GB (kernel checks: see "Feasibility").
- **T6:** any stage over 1.5× its upper line estimate or its timebox.
- **T7:** the irreducibility fallback chosen by the lead (option (b) or (c)) is not buildable
  within its estimate.

## Open questions for the lead

1. **The irreducibility certificate's reach:** option (a), (b) or (c) (recommended: (b))?
2. **Kernel checks:** `#guard` (compiled) for the checks in tests, and `decide +kernel` only for
   small certificates? Or restructure (c4) for kernel checking now?
3. **The deprecated name:** D6 uses `Ideal.sum_ramification_inertia_eq_finrank` instead of the
   deprecated `Ideal.sum_ramification_inertia` named in the brief. Is that acceptable?
4. **The number 0025** (0024 is in use by an unpushed draft): confirm.
5. **Constants:** `ℚ` only in G1/G2, with `K[x]` (ADR 0012/0021 fields) as a later extension?

## Commands run (2026-11-13)

- `lake env lean ~/scratch/adr25/Draft.lean` (definitions and `sorry` statements; no errors);
  `lake env lean ~/scratch/adr25/All.lean` (Appendix A + B: 82 guards, no errors; 5.4 s, 6.8 GB
  peak).
- `~/venvs/risch/bin/python -I emit.py`, `emit.py --neg`, `places.py`, `forge_data.py`,
  `v4check.py` (the untrusted data, and the `V₄` check).
- `python3 scripts/mutate_common.py ~/scratch/adr25/mutants.json` (above).
- `python3 scripts/check_failure_sites.py …` (above).
- The kernel timings (above), each under
  `flock ~/scratch/ci-local/lock timeout 900 lake env lean …`.

## Appendix A: the Lean draft (`~/scratch/adr25/Draft.lean`, verbatim)

```lean
import Mathlib
import Risch.Rational.Poly

/-!
# ADR 0025 draft v1: orders and places on general curves (roadmap stages G1 and G2)

The definitions and statements for sign-off. Statements are `sorry`; definitions are complete.
Constants `ℚ`. A curve is `f(x, y) = yⁿ + a_{n-1}(x) y^{n-1} + … + a₀(x)`, monic in `y`.

* **G1-E1** `Curve`, `Curve.Valid`; the Mathlib side `Curve.toPolyK`, the function field `FF C`.
* **G1-E2** the irreducibility certificate `IrrCert`, `checkIrrQ`, `checkIrr` (specialize `x = a`,
  reduce mod a prime `q`, Rabin's test with Bézout witnesses).
* **G1-E3** the order basis `OrderBasis` (`b_j = (Σᵢ num_{j,i} yⁱ) / den_j`), `OrderBasis.elem`.
* **G1-E4** the maximality certificate `MaxCert`, `checkMaxAt` (local at a squarefree `p`),
  `checkMax` (global: the cofactor is a constant).
* **G1-E5** the curve at infinity `Curve.atInf` (computed from `f`).
* **G2-E6** place witnesses `PlaceW`, `checkPlace` (a truncated Puiseux expansion over
  `ℚ(θ) = ℚ[z]/(μ)` with a Hensel certificate, a uniformizer and a residue generator).
* **G2-E7** fibre witnesses `FibreW`, `checkFibre` (the places over an irreducible `π(x)`, their
  `Σ e·f = n`, and separating elements).

Statements S1–S9 (below).
-/

namespace Risch.GC

open CompPoly

/-- Polynomials over `ℚ` (in `x`, in `t`, or in the residue-field generator `z`). -/
abbrev PQ := Poly ℚ

/-! ## Helpers (part of the checker definitions) -/

def pX : PQ := CPolynomial.X
def pC (a : ℚ) : PQ := CPolynomial.C a

/-- A polynomial from its coefficient list (ascending). -/
def ofList (cs : List ℚ) : PQ := ((List.range cs.length).map fun i => pC (cs.getD i 0) * pX ^ i).sum

/-- Lists of polynomials as polynomials in a second variable (`y`, `Z` or `t`). -/
def lget (u : List PQ) (i : ℕ) : PQ := u.getD i 0
def ladd (u v : List PQ) : List PQ :=
  (List.range (max u.length v.length)).map fun i => lget u i + lget v i
def lneg (u : List PQ) : List PQ := u.map (- ·)
def lscale (a : PQ) (u : List PQ) : List PQ := u.map (a * ·)
def lmul (u v : List PQ) : List PQ :=
  (List.range (u.length + v.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum
/-- Equality as polynomials (trailing zeros ignored), compared up to length `n`. -/
def leqN (n : ℕ) (u v : List PQ) : Bool :=
  (List.range n).all (fun i => lget u i == lget v i) && u.length ≤ n && v.length ≤ n

/-- `u mod (yⁿ + Σ lowᵢ yⁱ)`, as a list of length `n`. -/
def yreduce (n : ℕ) (low : List PQ) (u : List PQ) : List PQ :=
  let w := (List.range (u.length - n)).foldl (fun w _ =>
      let d := w.length - 1
      let c := lget w d
      ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) u
  (List.range n).map (lget w)

/-- Matrices as row lists. -/
abbrev Mat := List (List PQ)
def mget (A : Mat) (i j : ℕ) : PQ := (A.getD i []).getD j 0
def mmul (A B : Mat) (r s c : ℕ) : Mat :=
  (List.range r).map fun i => (List.range c).map fun j =>
    ((List.range s).map fun t => mget A i t * mget B t j).sum
def mid (n : ℕ) : Mat := (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0
def meq (A B : Mat) (r c : ℕ) : Bool :=
  (List.range r).all fun i => (List.range c).all fun j => mget A i j == mget B i j
/-- Laplace expansion along the first remaining row. -/
def detAux (a : ℕ → ℕ → PQ) : List ℕ → List ℕ → PQ
  | [], _ => 1
  | r :: rs, cols => ((List.range cols.length).map fun j =>
      (if j % 2 = 0 then (1 : PQ) else -1) * a r (cols.getD j 0) * detAux a rs (cols.eraseIdx j)).sum
def mdet (A : Mat) (n : ℕ) : PQ := detAux (mget A) (List.range n) (List.range n)

/-! ## G1-E1: curves -/

/-- **G1-E1.** `f = yⁿ + Σ_{i<n} lowᵢ(x) yⁱ` over `ℚ[x]`. -/
structure Curve where
  n : ℕ
  low : List PQ
deriving Inhabited

/-- **G1-E1.** Validity: `n ≥ 2` and `n` lower coefficients. -/
def Curve.Valid (C : Curve) : Bool := 2 ≤ C.n && C.low.length == C.n

/-- **G1-E1.** `f` as a Mathlib polynomial over `ℚ[x]`. -/
noncomputable def Curve.toPoly (C : Curve) : Polynomial (Polynomial ℚ) :=
  Polynomial.X ^ C.n + ∑ i ∈ Finset.range C.n,
    Polynomial.C (CPolynomial.toPoly (C.low.getD i 0)) * Polynomial.X ^ i

/-- **G1-E1.** `f` over `ℚ(x)`. -/
noncomputable def Curve.toPolyK (C : Curve) : Polynomial (RatFunc ℚ) :=
  C.toPoly.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

/-- **G1-E1.** The function field `ℚ(x)[y]/(f)` (a field under `Fact (Irreducible C.toPolyK)`). -/
abbrev FF (C : Curve) := AdjoinRoot C.toPolyK

/-- `x` and `y` in the function field. -/
noncomputable def xF (C : Curve) : FF C := algebraMap (RatFunc ℚ) (FF C) RatFunc.X
noncomputable def yF (C : Curve) : FF C := AdjoinRoot.root C.toPolyK

/-! ## G1-E2: the irreducibility certificate -/

/-- **G1-E2.** Witnesses: a prime `q`, and for each prime `r ∣ deg g` (in `primeFactorsList`
order, deduplicated) a Bézout pair `(s_r, t_r)` with integer coefficients read mod `q`. -/
structure IrrCert where
  q : ℕ
  rabin : List (List ℤ × List ℤ)
deriving Inhabited

section ModQ
variable (q : ℕ) [Fact q.Prime]

/-- An integer list read as a polynomial over `𝔽_q`. -/
def ofIntList (cs : List ℤ) : Poly (ZMod q) :=
  ((List.range cs.length).map fun i =>
    CPolynomial.C ((cs.getD i 0 : ℤ) : ZMod q) * CPolynomial.X ^ i).sum

/-- `g mod q` (the coefficients must be `q`-integral: checked separately). -/
def redQ (g : PQ) : Poly (ZMod q) :=
  ((List.range (g.natDegree + 1)).map fun i =>
    CPolynomial.C (((g.coeff i).num : ZMod q) * ((g.coeff i).den : ZMod q)⁻¹) * CPolynomial.X ^ i).sum

/-- `bᵉ mod m` by binary powering. -/
def powMod (m b : Poly (ZMod q)) (e : ℕ) : Poly (ZMod q) :=
  Nat.binaryRec (1 % m) (fun bit _ acc => let a2 := (acc * acc) % m; if bit then (a2 * b) % m else a2) e

/-- `X^(q^k) mod m`. -/
def frob (m : Poly (ZMod q)) (k : ℕ) : Poly (ZMod q) :=
  (List.range k).foldl (fun w _ => powMod q m w q) (CPolynomial.X % m)

/-- Rabin's test with Bézout witnesses: `ḡ ∣ X^(q^n) − X`, and for each prime `r ∣ n`,
`s_r·(X^(q^(n/r)) − X mod ḡ) + t_r·ḡ = 1`. -/
def rabinCheck (g : Poly (ZMod q)) (n : ℕ) (w : List (List ℤ × List ℤ)) : Bool :=
  let rs := n.primeFactorsList.dedup
  frob q g n == CPolynomial.X % g &&
  rs.length == w.length &&
  (rs.zip w).all fun (r, st) =>
    ofIntList q st.1 * (frob q g (n / r) - CPolynomial.X % g) + ofIntList q st.2 * g == 1

end ModQ

/-- **G1-E2.** `g ∈ ℚ[y]` monic is certified irreducible: degree 1, or `q` prime, the coefficients
`q`-integral, and Rabin's test for `g mod q` (degree kept, as `g` is monic). -/
def checkIrrQ (g : PQ) (c : IrrCert) : Bool :=
  g.leadingCoeff == 1 && 1 ≤ g.natDegree &&
  (g.natDegree == 1 ||
    if h : Nat.Prime c.q then
      haveI : Fact c.q.Prime := ⟨h⟩
      (List.range (g.natDegree + 1)).all (fun i => (g.coeff i).den % c.q != 0) &&
      rabinCheck c.q (redQ c.q g) g.natDegree c.rabin
    else false)

/-- `f(a, y) ∈ ℚ[y]`. -/
def Curve.spec (C : Curve) (a : ℚ) : PQ :=
  pX ^ C.n + ((List.range C.n).map fun i => pC ((C.low.getD i 0).eval a) * pX ^ i).sum

/-- **G1-E2.** The curve's irreducibility certificate: a specialization point `a` and the
certificate for `f(a, y)`. -/
def checkIrr (C : Curve) (a : ℚ) (c : IrrCert) : Bool := C.Valid && checkIrrQ (C.spec a) c

/-! ## G1-E3: order bases -/

/-- **G1-E3.** `b_j = (Σᵢ num_{j,i} yⁱ) / den_j`, `j < n`. -/
structure OrderBasis where
  num : List (List PQ)
  den : List PQ
deriving Inhabited

/-- **G1-E3.** The basis element `b_j` in the function field. -/
noncomputable def OrderBasis.elem (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis)
    (j : Fin C.n) : FF C :=
  (∑ i ∈ Finset.range C.n,
      algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (CPolynomial.toPoly (lget (B.num.getD j []) i))) * yF C ^ i) *
    (algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (CPolynomial.toPoly (lget B.den j))))⁻¹

/-! ## G1-E4: the maximality certificate -/

/-- **G1-E4.** Witnesses (`maxcert.py`'s (c0)–(c5)). Coordinates are with respect to `b`. -/
structure MaxCert where
  /-- coordinates of `1` -/
  one : List PQ
  /-- structure constants: `b_i b_j = Σ_k m[i][j][k] b_k` -/
  m : List (List (List PQ))
  /-- the squarefree `p`; `disc = a·w` with `a·a₂ = p^e` (so `a ∣ p^e`) and `al'·w + be'·p = 1`
  (`w` coprime to `p`); `s·p + t·p′ = 1` -/
  p : PQ
  e : ℕ
  a : PQ
  a₂ : PQ
  w : PQ
  al' : PQ
  be' : PQ
  s : PQ
  t : PQ
  /-- Smith data: `U T V = diag d`, `Vi V = 1`; `p = gᵢ hᵢ`, `alᵢ p + beᵢ dᵢ = gᵢ` (so `gᵢ` is
  `gcd(p, dᵢ)`, and the trace radical is `V·diag(h)·Aⁿ`). `U` need not be invertible and `dᵢ`
  need not be divisible by `gᵢ` (v1 analysis of mutants M19, M22: redundant given (c4) and the
  radical lemma). -/
  U : Mat
  V : Mat
  Vi : Mat
  d : List PQ
  g : List PQ
  h : List PQ
  al : List PQ
  be : List PQ
  /-- `Iᵏ ⊆ pO` -/
  k : ℕ
  /-- `G·Cw[j][m] = b_m·G_j` (coordinates); `Ψ Φ = 1 + p R` -/
  Cw : List (List (List PQ))
  Psi : Mat
  R : Mat
deriving Inhabited

/-- `Π_{k ≠ j} den_k` (`j = n`: the full product). -/
def denExcept (B : OrderBasis) (n j : ℕ) : PQ :=
  ((List.range n).filter (· ≠ j)).foldl (fun a k => a * lget B.den k) 1

def m3 (c : MaxCert) (i j k : ℕ) : PQ := lget ((c.m.getD i []).getD j []) k

/-- The product of two elements given by coordinates. -/
def cmul (c : MaxCert) (n : ℕ) (u v : List PQ) : List PQ :=
  (List.range n).map fun s => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 c i j s).sum

/-- **G1-E4.** The local maximality check at `c.p` (no gcd, no factoring: multiplications,
comparisons, and remainders by `p` in (c4)). -/
def checkMaxAt (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  let n := C.n
  let num (j : ℕ) : List PQ := B.num.getD j []
  let dall := denExcept B n n
  -- (c0) shape, nonzero denominators, det ≠ 0, 1 in the span
  C.Valid && B.num.length == n && B.den.length == n &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  mdet ((List.range n).map fun i => (List.range n).map fun j => lget (num j) i) n != 0 &&
  leqN n ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B n j) (num j))) []) [dall] &&
  -- (c1) closure under multiplication
  (List.range n).all (fun i => (List.range n).all fun j =>
    leqN n (lscale dall (yreduce n C.low (lmul (num i) (num j))))
      (lscale (lget B.den i * lget B.den j) ((List.range n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B n k) (num k))) []))) &&
  -- (c2) trace matrix, discriminant, p squarefree, cofactor coprime to p
  (let trb := (List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum
   let T : Mat := (List.range n).map fun i => (List.range n).map fun j =>
     ((List.range n).map fun k => m3 c i j k * lget trb k).sum
   mdet T n == c.a * c.w && c.a * c.a₂ == c.p ^ c.e && c.al' * c.w + c.be' * c.p == 1 &&
   c.s * c.p + c.t * CPolynomial.derivative c.p == 1 &&
   -- (c3) Smith witnesses
   meq (mmul (mmul c.U T n n n) c.V n n n)
     ((List.range n).map fun i => (List.range n).map fun j => if i = j then lget c.d i else 0) n n &&
   meq (mmul c.Vi c.V n n n) (mid n) n n &&
   (List.range n).all (fun i => c.p == lget c.g i * lget c.h i &&
     lget c.al i * c.p + lget c.be i * lget c.d i == lget c.g i)) &&
  -- generators G_j = (column j of V)·h_j
  (let G (j : ℕ) : List PQ := (List.range n).map fun r => mget c.V r j * lget c.h j
   -- (c4) every product of k generators lies in pO
   (List.range (n ^ c.k)).all (fun code =>
     let idx := (List.range c.k).map fun t => code / n ^ t % n
     let prod := idx.foldl (fun acc j => cmul c n acc (G j)) c.one
     prod.all fun x => x % c.p == 0) &&
   -- (c5) Φ via Cw, and Ψ Φ = 1 + p R
   (List.range n).all (fun j => (List.range n).all fun mm =>
     let unit_mm := (List.range n).map fun t => if t = mm then (1 : PQ) else 0
     leqN n (cmul c n unit_mm (G j))
       ((List.range n).map fun r => ((List.range n).map fun l =>
          mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l).sum)) &&
   (let Phi : Mat := (List.range (n * n)).map fun jl =>
      (List.range n).map fun mm => lget ((c.Cw.getD (jl / n) []).getD mm []) (jl % n)
    meq (mmul c.Psi Phi n (n * n) n)
      ((List.range n).map fun i => (List.range n).map fun j =>
        (if i = j then (1 : PQ) else 0) + c.p * mget c.R i j) n n))

/-- **G1-E4.** Global maximality: the local check with a nonzero constant cofactor. -/
def checkMax (C : Curve) (B : OrderBasis) (c : MaxCert) : Bool :=
  checkMaxAt C B c && c.w.natDegree == 0 && c.w != 0

/-! ## G1-E5: the curve at infinity -/

/-- `⌈deg aᵢ / (n − i)⌉` maximized: the scaling exponent of `y` at infinity. -/
def Curve.infExp (C : Curve) : ℕ :=
  (List.range C.n).foldl (fun acc i =>
    let a := C.low.getD i 0
    if a == 0 then acc else max acc ((a.natDegree + (C.n - i) - 1) / (C.n - i))) 0

/-- `t^k · a(1/t)` for `deg a ≤ k` (coefficient reversal with padding). -/
def recip (a : PQ) (k : ℕ) : PQ :=
  ((List.range (k + 1)).map fun j => pC (a.coeff (k - j)) * pX ^ j).sum

/-- **G1-E5.** `f∞(t, w) = t^(n·E) f(1/t, w/t^E)`, `E = infExp`: the curve at infinity, computed
from `f` (rule 9c). Its places over `t = 0` are the places of `f` at `x = ∞`. -/
def Curve.atInf (C : Curve) : Curve :=
  ⟨C.n, (List.range C.n).map fun i => recip (C.low.getD i 0) ((C.n - i) * C.infExp)⟩

/-! ## G2-E6: place witnesses (truncated Puiseux expansions with a Hensel certificate) -/

/-- Elements of `ℚ(θ) = ℚ[z]/(μ)` as polynomials in `z`, reduced mod `μ`. Truncated series in
`t` are lists of such elements; polynomials in `Z` over series are lists of series. -/
def nred (μ a : PQ) : PQ := a % μ
def smul' (μ : PQ) (T : ℕ) (u v : List PQ) : List PQ :=
  (List.range T).map fun k => nred μ (((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum)
def sadd (T : ℕ) (u v : List PQ) : List PQ := (List.range T).map fun k => lget u k + lget v k
/-- `a(x(t))` for `a ∈ ℚ[x]` (Horner), `x(t)` a truncated series. -/
def sevalQ (μ : PQ) (T : ℕ) (a : PQ) (xs : List PQ) : List PQ :=
  (List.range (a.natDegree + 1)).reverse.foldl (fun acc i =>
    sadd T (smul' μ T acc xs) [pC (a.coeff i)]) []

/-- Polynomials in `Z` with truncated-series coefficients. -/
abbrev SZ := List (List PQ)
def zget (u : SZ) (i : ℕ) : List PQ := u.getD i []
def zadd (T : ℕ) (u v : SZ) : SZ := (List.range (max u.length v.length)).map fun i => sadd T (zget u i) (zget v i)
def zmul (μ : PQ) (T : ℕ) (u v : SZ) : SZ :=
  (List.range (u.length + v.length - 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => sadd T acc (smul' μ T (zget u i) (zget v (k - i)))) []

/-- **G2-E6.** A place witness over a fibre `π(x) = 0` of the curve with order basis `B`:
* `μ` (monic, certified irreducible by `μIrr`): the residue field `ℚ(θ) = ℚ[z]/(μ)`;
* `α ∈ ℚ(θ)` with `π(α) = 0`; `x = α + c·tᵉ`, `c` invertible (`cinv`);
* `y = Σ_{i<N} ysᵢ tⁱ + t^N Z`: all `t^j`-coefficients (`j < M`) of `f(x(t), y)` vanish as
  polynomials in `Z`, and the `t^M`-coefficient `h(Z)` has the simple root `z0` (`h′(z0)·dinv = 1`);
* `unif`, `resgen`: coordinates (over `ℚ[x]`, in the basis `B`) of a uniformizer (order 1) and of
  an element with value `θ` at `t = 0`. -/
structure PlaceW where
  μ : PQ
  μIrr : IrrCert
  α : PQ
  e : ℕ
  c : PQ
  cinv : PQ
  ys : List PQ
  M : ℕ
  z0 : PQ
  dinv : PQ
  unif : List PQ
  resgen : List PQ
deriving Inhabited

/-- `x(t) = α + c tᵉ`, truncated at `T`. -/
def PlaceW.xs (w : PlaceW) (T : ℕ) : List PQ :=
  (List.range T).map fun k => (if k = 0 then w.α else 0) + (if k = w.e then w.c else 0)

/-- `G(t, Z) = f(x(t), Σ ysᵢ tⁱ + t^N Z)`, `t`-truncated at `T`. -/
def PlaceW.G (C : Curve) (w : PlaceW) (T : ℕ) : SZ :=
  let N := w.ys.length
  let yz : SZ := [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = N then 1 else 0]
  let xs := w.xs T
  (List.range (C.n + 1)).foldl (fun acc i =>
    let a := if i = C.n then (1 : PQ) else C.low.getD i 0
    let ypow := (List.range i).foldl (fun p _ => zmul w.μ T p yz) [[1]]
    zadd T acc (ypow.map fun s => smul' w.μ T (sevalQ w.μ T a xs) s)) []

/-- The expansion of an element with coordinates `u` (over `ℚ[x]`, basis `B`): numerator and
denominator series, `t`-truncated at `T` (the numerator uses the truncated `y`). -/
def PlaceW.elemSeries (C : Curve) (B : OrderBasis) (w : PlaceW) (T : ℕ) (u : List PQ) :
    List PQ × List PQ :=
  let n := C.n
  let xs := w.xs T
  let yser := (List.range T).map (lget w.ys)
  let ypow (i : ℕ) := (List.range i).foldl (fun p _ => smul' w.μ T p yser) [1]
  let numPoly : List PQ := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  let numS := (List.range n).foldl (fun acc i =>
    sadd T acc (smul' w.μ T (sevalQ w.μ T (lget numPoly i) xs) (ypow i))) []
  (numS, sevalQ w.μ T (denExcept B n n) xs)

/-- The `t`-order of a truncated series (`T` if all coefficients vanish mod `μ`). -/
def sord (μ : PQ) (T : ℕ) (s : List PQ) : ℕ :=
  ((List.range T).find? fun k => nred μ (lget s k) != 0).getD T

/-- **G2-E6.** The place check. -/
def checkPlace (C : Curve) (B : OrderBasis) (π : PQ) (w : PlaceW) : Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  checkIrrQ w.μ w.μIrr && 1 ≤ w.e &&
  nred w.μ (sevalQ w.μ 1 π [w.α]).head! == 0 &&
  nred w.μ (w.c * w.cinv) == 1 &&
  N ≤ w.M &&
  (let G := w.G C T
   G.all (fun s => (List.range w.M).all fun j => nred w.μ (lget s j) == 0) &&
   (let hZ : List PQ := G.map fun s => lget s w.M
    let hv := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + lget hZ i * w.z0 ^ i) 0
    let hd := (List.range hZ.length).foldl (fun (a : PQ) (i : ℕ) => a + pC (i : ℚ) * lget hZ i * w.z0 ^ (i - 1)) 0
    nred w.μ hv == 0 && nred w.μ (hd * w.dinv) == 1)) &&
  -- uniformizer: ord = 1 (relative to the denominator), within the truncation
  (let (nu, de) := w.elemSeries C B T w.unif
   let o := sord w.μ T de
   o + 1 < N && sord w.μ T nu == o + 1) &&
  -- residue generator: value θ = z at t = 0
  (let (nu, de) := w.elemSeries C B T w.resgen
   let o := sord w.μ T de
   o < N && sord w.μ T nu ≥ o && nred w.μ (lget nu o - pX * lget de o) == 0)

/-! ## G2-E7: fibre witnesses -/

/-- **G2-E7.** All places over the irreducible `π(x)`: the place witnesses, and for each pair
`i < j` the coordinates of an element in `Pᵢ` that is a unit at `Pⱼ`. -/
structure FibreW where
  π : PQ
  πIrr : IrrCert
  places : List PlaceW
  sep : List (List PQ)
deriving Inhabited

/-- **G2-E7.** The fibre check: `π` monic irreducible, every place checks, `deg π ∣ deg μᵢ`,
`Σ eᵢ·(deg μᵢ / deg π) = n`, and the separating elements (one per pair `i < j`, in
lexicographic order): order `≥ 1` at `Pᵢ`, order `0` at `Pⱼ`. -/
def checkFibre (C : Curve) (B : OrderBasis) (fw : FibreW) : Bool :=
  let r := fw.places.length
  let dπ := fw.π.natDegree
  let pairs := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)
  checkIrrQ fw.π fw.πIrr &&
  fw.places.all (fun w => checkPlace C B fw.π w && w.μ.natDegree % dπ == 0) &&
  (fw.places.map fun w => w.e * (w.μ.natDegree / dπ)).sum == C.n &&
  pairs.length == fw.sep.length &&
  (pairs.zip fw.sep).all fun ((i, j), u) =>
    let wi := fw.places.getD i default
    let wj := fw.places.getD j default
    let Ti := max (wi.M + 1) (wi.ys.length + 1)
    let Tj := max (wj.M + 1) (wj.ys.length + 1)
    let (ni, di) := wi.elemSeries C B Ti u
    let (nj, dj) := wj.elemSeries C B Tj u
    let oi := sord wi.μ Ti di
    let oj := sord wj.μ Tj dj
    oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi &&
    oj < wj.ys.length && sord wj.μ Tj nj == oj


/-! ## Statements for sign-off -/

section Statements

open Polynomial

/-- **S1 (G1).** A passing curve certificate makes `f` irreducible over `ℚ(x)` (so `FF C` is a field).
Proof plan: Rabin (`ḡ` irreducible over `𝔽_q`) ⇒ `f(a, y)` irreducible over `ℤ_(q)` and then `ℚ`
(`Monic.irreducible_of_irreducible_map`, Gauss); specialization `x ↦ a`
(`Monic.irreducible_of_irreducible_map` along `evalRingHom a`) ⇒ over `ℚ[x]`; Gauss
(`Monic.irreducible_iff_irreducible_map_fraction_map`) ⇒ over `ℚ(x)`. -/
theorem irreducible_of_checkIrr (C : Curve) (a : ℚ) (c : IrrCert) (h : checkIrr C a c = true) :
    Irreducible C.toPolyK := by
  sorry

/-- **S2 (G1).** The same for a polynomial over `ℚ` (residue fields `μ`, fibres `π`). -/
theorem irreducible_of_checkIrrQ (g : PQ) (c : IrrCert) (h : checkIrrQ g c = true) :
    Irreducible (CPolynomial.toPoly g) := by
  sorry

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- The `ℚ[x]`-span of the basis. -/
noncomputable def OrderBasis.span (B : OrderBasis) : Submodule (Polynomial ℚ) (FF C) :=
  Submodule.span (Polynomial ℚ) (Set.range (B.elem C))

/-- **S3 (G1).** Local maximality: an integral element that a power of `p` brings into the span is
in the span. -/
theorem mem_span_of_checkMaxAt (B : OrderBasis) (c : MaxCert) (h : checkMaxAt C B c = true)
    (z : FF C) (hz : IsIntegral (Polynomial ℚ) z)
    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.span C) : z ∈ B.span C := by
  sorry

/-- **S4 (G1).** Global maximality: the span is the integral closure of `ℚ[x]`. -/
theorem span_eq_integralClosure (B : OrderBasis) (c : MaxCert) (h : checkMax C B c = true) :
    B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  sorry

/-- **S5 (G1).** The curve at infinity is irreducible, and its function field is that of `C`, with
`x ↦ 1/t` and `y ↦ w / t^E`. -/
theorem irreducible_atInf : Irreducible C.atInf.toPolyK := by
  sorry

theorem atInf_equiv [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by
  sorry

/-- The Laurent series `α + c·tᵉ` over `ℚ(θ)`. -/
noncomputable def PlaceW.xSeries (w : PlaceW) : LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)) :=
  HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.α)) +
    PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.c)) * PowerSeries.X ^ w.e)

/-- **S6 (G2).** A passing place witness gives an embedding of the function field into Laurent
series over `ℚ(θ)` with `x ↦ α + c tᵉ` and `y`'s first `N` coefficients `ys`. -/
theorem exists_expansion (B : OrderBasis) (π : PQ) (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      ε (xF C) = w.xSeries ∧
      ∀ i < w.ys.length, (ε (yF C)).coeff (i : ℤ) = AdjoinRoot.mk _ (CPolynomial.toPoly (lget w.ys i)) := by
  sorry

/-- The integral closure of `ℚ[x]` in the function field, as a ring. -/
noncomputable abbrev OC := integralClosure (Polynomial ℚ) (FF C)

/-- The place ideal of an expansion: elements of `O` with positive `t`-order. -/
def IsPlaceIdeal {R : Type} [CommRing R] (ε : FF C →+* LaurentSeries R) (P : Ideal (OC C)) : Prop :=
  ∀ z : OC C, z ∈ P ↔ (ε z.1 = 0 ∨ 0 < (ε z.1).order)

/-- **S7 (G2).** With a maximal basis, a passing place witness defines a maximal ideal `P` of `O`
over `(π)`: the zero locus of the expansion, with ramification index `e` and inertia degree
`deg μ / deg π`. -/
theorem place_ideal (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (π : PQ)
    (w : PlaceW) (h : checkPlace C B π w = true) (hdiv : w.μ.natDegree % π.natDegree = 0) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      ε (xF C) = w.xSeries ∧ IsPlaceIdeal C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial ℚ) = w.e ∧
      P.inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
  sorry

/-- **S8 (G2).** A passing fibre witness lists every place over `(π)` exactly once: the place
ideals are pairwise distinct, and every prime of `O` over `(π)` is one of them. (Proof:
`Ideal.sum_ramification_inertia_eq_finrank` with `finrank_{ℚ[x]} O = n`, the lower bounds of S7,
and `Σ eᵢ fᵢ = n`.) -/
theorem fibre_complete (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        ε (xF C) = (fw.places.get i).xSeries ∧ IsPlaceIdeal C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  sorry

/-- **S9 (G2).** Places at infinity: a fibre witness over `t` for the curve at infinity, with a
basis maximal at `t`, lists every place of `FF C` at `x = ∞` (through S5's isomorphism): every prime
of the integral closure of `ℚ[t]` in `FF C.atInf` over `(t)` is one of its place ideals. -/
theorem fibre_complete_atInf [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMaxAt C.atInf B mc = true) (hp : mc.p = pX) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C.atInf),
      Function.Injective P ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e) ∧
      ∀ Q : Ideal (OC C.atInf), Q.IsPrime → Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) →
        ∃ i, Q = P i := by
  sorry

end Statements

end Risch.GC
```

## Appendix B: the tests (`~/scratch/adr25/Tests.lean`, verbatim; compiled appended to Appendix A)

The certificate data are untrusted producer output (`emit.py`, `places.py`, `forge_data.py`).

```lean
namespace Risch.GC
open CompPoly

-- Generated by ~/scratch/adr25/emit.py; untrusted data for the checkers.

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩
def MC_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def IA_cusp : ℚ := (2 : ℚ)
def IC_cusp : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_tri : Curve := ⟨3, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-6 : ℚ), (1 : ℚ), (10 : ℚ), (0 : ℚ), (-4 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def B_tri : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)]]⟩
def MC_tri : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (6 : ℚ), (11 : ℚ), (6 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (-972 : ℚ), (-1620 : ℚ), (945 : ℚ), (2970 : ℚ), (999 : ℚ), (-1080 : ℚ), (-945 : ℚ), (-270 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(125/144 : ℚ), (-25/72 : ℚ), (-175/96 : ℚ), (-175/288 : ℚ)], t := ofList [(-1/6 : ℚ), (-85/144 : ℚ), (55/288 : ℚ), (35/72 : ℚ), (35/288 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (6 : ℚ), (11 : ℚ), (6 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }
def IA_tri : ℚ := (2 : ℚ)
def IC_tri : IrrCert := ⟨13, [([0, 0, 3], [7])]⟩

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩
def B_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_quart : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }
def IA_quart : ℚ := (2 : ℚ)
def IC_quart : IrrCert := ⟨13, [([0, 0, 0, 10], [7])]⟩

def C_cuspInf : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cuspInf : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_cuspInf : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def IA_cuspInf : ℚ := (2 : ℚ)
def IC_cuspInf : IrrCert := ⟨3, [([0, 2], [1])]⟩


def Beq_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MCeq_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def MCforge_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [(0 : PQ), (0 : PQ)], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_cusp0 : PlaceW := { μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], M := 7, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1p : PlaceW := { μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)]], M := 3, z0 := ofList [(-1/16 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1m : PlaceW := { μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)]], M := 3, z0 := ofList [(1/16 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_tri0 : PlaceW := { μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1/6 : ℚ)], cinv := ofList [(6 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/6 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/648 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-181/69984 : ℚ)], (0 : PQ), (0 : PQ)], M := 21, z0 := ofList [(-1085/22674816 : ℚ)], dinv := ofList [(12 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_tri2 : PlaceW := { μ := ofList [(-15 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 0, 10], [6])]⟩, α := ofList [(2 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (4 : ℚ)], ofList [(0 : ℚ), (287/45 : ℚ)], ofList [(0 : ℚ), (23831/8100 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (371303/874800 : ℚ)], dinv := ofList [(0 : ℚ), (1/720 : ℚ)], unif := [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ)] }

def PW_cuspInf : PlaceW := { μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)]], M := 3, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def IRRforge5 : PQ := ofList [-2, 0, -2, 1, 0, 1]
def ICforge5 : IrrCert := ⟨7, [([5, 5, 6, 1, 1], [5, 3, 4, 5])]⟩
def PW_forgeMu : PlaceW := { μ := ofList [(-64 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(4 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/8 : ℚ)], ofList [(0 : ℚ), (3/128 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (-1/1024 : ℚ)], dinv := ofList [(0 : ℚ), (1/128 : ℚ)], unif := [ofList [(-4 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]] }


/-! # Appendix B: tests (`#guard`s; data from `emit.py` and `places.py`, untrusted) -/

/-! ## Sanity: the definitions are not vacuous -/

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

-- f(2, y) for the cusp y² − x³ is y² − 8
#guard C_cusp.spec 2 == ofList [-8, 0, 1]
-- y² ≡ x³ mod f on the cusp; y³ ≡ x³·y
#guard yreduce 2 C_cusp.low [0, 0, 1] == [ofList [0, 0, 0, 1], 0]
#guard yreduce 2 C_cusp.low [0, 0, 0, 1] == [0, ofList [0, 0, 0, 1]]
-- the curve at infinity of the cusp is w² − t (E = 2); of the smooth quartic, w⁴ + 1 − t⁴ (E = 1)
#guard C_cusp.infExp == 2 && C_cusp.atInf.low == [ofList [0, -1], 0]
#guard C_quart.infExp == 1 && C_quart.atInf.low == [ofList [1, 0, 0, 0, -1], 0, 0, 0]
-- a 2×2 determinant and the identity
#guard mdet [[ofList [1], ofList [2]], [ofList [3], ofList [4]]] 2 == ofList [-2]
#guard meq (mmul (mid 3) (mid 3) 3 3 3) (mid 3) 3 3
-- Rabin over 𝔽_5: X² − 2 is irreducible (2 is not a square mod 5); X² − 4 is not
-- (X^5 − X ≡ 3X mod X² − 2, and X·3X + 2·(X² − 2) = 5X² − 4 ≡ 1 mod 5)
#guard checkIrrQ (ofList [-2, 0, 1]) ⟨5, [([0, 1], [2])]⟩
#guard (List.range 5).all fun s => (List.range 5).all fun t =>
  !checkIrrQ (ofList [-4, 0, 1]) ⟨5, [([s], [t])]⟩

/-! ## G1: curves and irreducibility (honest inputs pass; out-of-class inputs fail) -/

#guard C_cusp.Valid && C_tri.Valid && C_quart.Valid && C_cuspInf.Valid
-- degenerate curves: n = 1, n = 0, and a coefficient list of the wrong length
#guard !(Curve.mk 1 [ofList [0, 1]]).Valid && !(Curve.mk 0 []).Valid && !(Curve.mk 2 [ofList [1]]).Valid
#guard checkIrr C_cusp IA_cusp IC_cusp
#guard checkIrr C_tri IA_tri IC_tri
#guard checkIrr C_quart IA_quart IC_quart
#guard checkIrr C_cuspInf IA_cuspInf IC_cuspInf
-- reducible y² − x² = (y − x)(y + x): no certificate at any small a, q, for any witness tried
#guard ((List.range 7).map (fun a => (a : ℚ) - 3)).all fun a => [3, 5, 7, 11].all fun q =>
  [([1], [0]), ([0], [1]), ([1], [1]), ([2, 1], [3])].all fun st =>
    !checkIrr ⟨2, [ofList [0, 0, -1], 0]⟩ a ⟨q, [st]⟩
-- Rabin forgery: y⁴ + 3y² + 2 = (y² + 1)(y² + 2), both factors irreducible mod 7; its Frobenius
-- condition X^(7⁴) ≡ X holds, so only the r = 2 Bézout condition rejects it
#guard frob 7 (redQ 7 (ofList [2, 0, 3, 0, 1])) 4 == CPolynomial.X % redQ 7 (ofList [2, 0, 3, 0, 1])
#guard (List.range 7).all fun s => (List.range 7).all fun t =>
  !checkIrrQ (ofList [2, 0, 3, 0, 1]) ⟨7, [([s, 1], [t])]⟩
-- … and with the r = 2 witness omitted
#guard !checkIrrQ (ofList [2, 0, 3, 0, 1]) ⟨7, []⟩
-- a non-prime q, a non-monic g, a q dividing a denominator
#guard !checkIrrQ (ofList [-2, 0, 1]) ⟨9, [([1], [0])]⟩
#guard !checkIrrQ (ofList [-2, 0, 2]) IC_cusp
#guard !checkIrrQ (ofList [-1/5, 0, 1]) ⟨5, [([1], [0])]⟩

/-! ## G1: maximality -/

#guard checkMax C_cusp B_cusp MC_cusp
#guard checkMax C_tri B_tri MC_tri
#guard checkMax C_quart B_quart MC_quart
#guard checkMax C_cuspInf B_cuspInf MC_cuspInf
-- the cusp's equation order (not maximal), with the producer's honest best certificate
#guard !checkMax C_cusp Beq_cusp MCeq_cusp
-- adversarial (rule 9b): the g = 1 forgery (claimed trace radical pO) on the equation order
#guard !checkMax C_cusp Beq_cusp MCforge_cusp
-- p missing the discriminant's prime; p = x², not squarefree (with a and a₂ kept consistent)
#guard !checkMax C_cusp B_cusp { MC_cusp with p := 1 }
#guard !checkMax C_cusp B_cusp { MC_cusp with p := ofList [0, 0, 1], a₂ := ofList [0, 0, 0, 1/4] }
-- degenerate witnesses: a zero denominator, a singular basis, k = 0, the empty certificate
#guard !checkMax C_cusp { B_cusp with den := [1, 0] } MC_cusp
#guard !checkMax C_cusp ⟨[[1], [1]], [1, 1]⟩ MC_cusp
#guard !checkMax C_cusp B_cusp { MC_cusp with k := 0 }
#guard !checkMax C_cusp B_cusp default
-- a basis that is not a ring: 1, y/x²
#guard !checkMax C_cusp ⟨[[1], [0, 1]], [1, ofList [0, 0, 1]]⟩ MC_cusp
-- the quartic with k one too small
#guard !checkMax C_quart B_quart { MC_quart with k := MC_quart.k - 1 }
-- an inconsistent cofactor w
#guard !checkMax C_cusp B_cusp { MC_cusp with w := ofList [1, 1] }


/-! ## G2: places and fibres -/

def FW_cusp0 : FibreW := ⟨ofList [0, 1], default, [PW_cusp0], []⟩
def FW_cusp1 : FibreW := ⟨ofList [-1, 1], default, [PW_cusp1p, PW_cusp1m], [[ofList [-1], ofList [0, 1]]]⟩
def FW_tri0 : FibreW := ⟨ofList [0, 1], default, [PW_tri0], []⟩
def FW_tri2 : FibreW := ⟨ofList [-2, 1], default, [PW_tri2], []⟩
def FW_cuspInf : FibreW := ⟨ofList [0, 1], default, [PW_cuspInf], []⟩

-- honest inputs: the cusp over x = 0 (e = 2), x = 1 (two places), ∞ (e = 2, on w² = t);
-- the trigonal genus-3 curve over x = 0 (e = 3) and x = 2 (f = 3: residue field ℚ(∛15))
#guard checkPlace C_cusp B_cusp (ofList [0, 1]) PW_cusp0
#guard checkPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
#guard checkPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1m
#guard checkPlace C_tri B_tri (ofList [0, 1]) PW_tri0
#guard checkPlace C_tri B_tri (ofList [-2, 1]) PW_tri2
#guard checkFibre C_cusp B_cusp FW_cusp0
#guard checkFibre C_cusp B_cusp FW_cusp1
#guard checkFibre C_tri B_tri FW_tri0
#guard checkFibre C_tri B_tri FW_tri2
#guard C_cusp.atInf.low == C_cuspInf.low
#guard checkFibre C_cuspInf B_cuspInf FW_cuspInf

-- wrong ramification, a zero c, no expansion terms, M < N, a wrong root, a wrong fibre
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with e := 1 }
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with e := 0 }
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with c := 0, cinv := 0 }
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [] }
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with M := 2 }
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with z0 := 1 }
#guard !checkPlace C_cusp B_cusp (ofList [-2, 1]) PW_cusp1p
-- the uniformizer witness must have order 1 (x has order 2 at the cusp's place over 0)
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with unif := [ofList [0, 1], 0] }
-- the residue generator must have value θ (ℚ(∛15): 0 is not θ)
#guard !checkPlace C_tri B_tri (ofList [-2, 1]) { PW_tri2 with resgen := [0, 0, 0] }
-- a residue field claimed of degree 3 whose μ is reducible (z³ − 8 = (z − 2)(z² + 2z + 4))
#guard !checkPlace C_tri B_tri (ofList [-2, 1]) { PW_tri2 with μ := ofList [-8, 0, 0, 1] }
-- a fibre missing a place (Σ e f = 1 ≠ 2), and the same place listed twice
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p], sep := [] }
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p] }
-- a separating element that does not separate (x − 1 vanishes at both places)
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with sep := [[ofList [-1, 1], 0]] }
-- a fibre over a reducible π (x² − 1)
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with π := ofList [-1, 0, 1] }


/-! ## Adversarial forgeries (rule 9b): each satisfies every conjunct but one, and claims something
false. Each is a permanent test; the mutation table records which conjunct it pins. -/

-- G1-E2, monic (M3): 25y² + 15y + 2 = (5y + 1)(5y + 2); mod 5 it is the constant 2, which passes
-- Rabin vacuously (degree drop)
#guard !checkIrrQ (ofList [2, 15, 25]) ⟨5, [([0], [3])]⟩
-- G1-E2, q-integrality (M5): y² − (51/5)y + 2 = (y − 1/5)(y − 10); reading 1/5 as 0 mod 5 gives the
-- irreducible y² + 2
#guard !checkIrrQ (ofList [2, -51/5, 1]) ⟨5, [([0, 4], [3])]⟩
-- G1-E2, Frobenius (M6): (y² + 1)(y³ − 2), factors irreducible mod 7 of degrees 2 and 3, so
-- X^7 − X is coprime to it; only X^(7⁵) ≢ X rejects it
#guard !checkIrrQ IRRforge5 ICforge5

/-- The cusp's equation order's structure constants (basis 1, y). -/
def mEq : List (List (List PQ)) := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 0, 1], 0]]]
/-- `Cw[j][m] = m[m][j]`: the coordinates when the generators are a multiple of the identity. -/
def CwEq : List (List (List PQ)) := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 0, 1], 0]]]
def xP : PQ := ofList [0, 1]

/-- A certificate claiming the cusp's equation order is maximal with `p = 1` (no prime at all). -/
def MCp1 : MaxCert :=
  { one := [1, 0], m := mEq, p := 1, e := 0, a := 1, a₂ := 1, w := 1, al' := 1, be' := 0,
    s := 1, t := 0, U := mid 2, V := mid 2, Vi := mid 2, d := [2, ofList [0, 0, 0, 2]],
    g := [1, 1], h := [1, 1], al := [1, 1], be := [0, 0], k := 1, Cw := CwEq,
    Psi := [[0, 0, 0, 0], [0, 0, 0, 0]], R := [[-1, 0], [0, -1]] }
-- c2, disc = a·w (M14): disc = 4x³ but a·w = 1
#guard !checkMax C_cusp Beq_cusp MCp1
-- c2, a·a₂ = p^e (M15): a := disc, but a·a₂ = 4x³ ≠ 1 = p⁰
#guard !checkMax C_cusp Beq_cusp { MCp1 with a := ofList [0, 0, 0, 4] }

/-- The `I = pO` family at `p = x` on the equation order (the claimed trace radical too small). -/
def MCpO : MaxCert :=
  { one := [1, 0], m := mEq, p := xP, e := 3, a := ofList [0, 0, 0, 1], a₂ := 1, w := 4,
    al' := ofList [1/4], be' := 0, s := 0, t := 1, U := mid 2, V := mid 2, Vi := mid 2,
    d := [1, 1], g := [1, 1], h := [xP, xP], al := [0, 0], be := [1, 1], k := 1, Cw := CwEq,
    Psi := [[1, 0, 0, 0], [0, 1, 0, 0]], R := [[0, 0], [0, 0]] }
-- c3, U T V = D (M18): D claimed to be the identity
#guard !checkMax C_cusp Beq_cusp MCpO
-- c3, Vi V = 1 (M20): V = x·1 (not invertible), D = T·x, g = (x, x), h = (1, 1)
#guard !checkMax C_cusp Beq_cusp { MCpO with V := [[xP, 0], [0, xP]], d := [ofList [0, 2], ofList [0, 0, 0, 0, 2]], g := [xP, xP], h := [1, 1], al := [1, 1], be := [0, 0] }
-- c3, p = g h (M21): honest Smith data (g = (1, x)), h forged to (x, x) instead of (x, 1)
#guard !checkMax C_cusp Beq_cusp { MCpO with d := [2, ofList [0, 0, 0, 2]], g := [1, xP], al := [0, 1], be := [1/2, 0] }
-- c5, Cw (M25): honest trace radical (x, y), k = 2; Cw[0][1] forged to (0, 1) (claims y·x = y)
#guard !checkMax C_cusp Beq_cusp { MCpO with d := [2, ofList [0, 0, 0, 2]], g := [1, xP], h := [xP, 1], al := [0, 1], be := [1/2, 0], k := 2, Cw := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 1], 0]]] }

-- c0, det (M11): the singular "basis" (1, 1) with the algebra ℚ[x] × ℚ[x] as structure: every
-- other conjunct passes with p = 1, on any curve with n = 2
#guard !checkMax C_cusp ⟨[[1], [1]], [1, 1]⟩
  { one := [1, 0], m := [[[1, 0], [0, 1]], [[0, 1], [0, 1]]], p := 1, e := 0, a := 1, a₂ := 1,
    w := 1, al' := 1, be' := 0, s := 1, t := 0, U := [[1, -1], [-1, 2]], V := mid 2, Vi := mid 2,
    d := [1, 1], g := [1, 1], h := [1, 1], al := [1, 1], be := [0, 0], k := 1,
    Cw := [[[1, 0], [0, 1]], [[0, 1], [0, 1]]], Psi := [[0, 0, 0, 0], [0, 0, 0, 0]],
    R := [[-1, 0], [0, -1]] }

/-- `y² = x²(x − 1)²(x + 2)` with the order `ℚ[x][y/x]`: maximal at `x`, not at `x − 1`. -/
def C_two : Curve := ⟨2, [ofList [0, 0, -2, 3, 0, -1], 0]⟩
def B_two : OrderBasis := ⟨[[1], [0, 1]], [1, xP]⟩
def MC_two : MaxCert :=
  { one := [1, 0], m := [[[1, 0], [0, 1]], [[0, 1], [ofList [2, -3, 0, 1], 0]]], p := xP, e := 0,
    a := 1, a₂ := 1, w := ofList [8, -12, 0, 4], al' := ofList [1/8], be' := ofList [3/2, 0, -1/2],
    s := 0, t := 1, U := mid 2, V := mid 2, Vi := mid 2, d := [2, ofList [4, -6, 0, 2]],
    g := [1, 1], h := [xP, xP], al := [0, ofList [3/2, 0, -1/2]], be := [1/2, 1/4], k := 1,
    Cw := [[[1, 0], [0, 1]], [[0, 1], [ofList [2, -3, 0, 1], 0]]],
    Psi := [[1, 0, 0, 0], [0, 1, 0, 0]], R := [[0, 0], [0, 0]] }
-- honest: the order is maximal at x
#guard checkMaxAt C_two B_two MC_two
-- global (M27): the cofactor w = 4(x − 1)²(x + 2) is not a constant, so x − 1 is never checked
#guard !checkMax C_two B_two MC_two

-- G2, μ irreducible (M28): the cusp over x = 4 has two rational places (y = ±8); one "place" with
-- the reducible μ = z² − 64 (claimed f = 2) passes every other check, and makes a one-place fibre
#guard !checkPlace C_cusp B_cusp (ofList [-4, 1]) PW_forgeMu
#guard !checkFibre C_cusp B_cusp ⟨ofList [-4, 1], default, [PW_forgeMu], []⟩
-- G2, vanishing below M (M33): y = 2t³ is not on the cusp (t⁶ coefficient 3), h(Z) = 4Z
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [0, 0, 0, 2], dinv := ofList [1/4] }

/-- `(y − x)² = x⁵`: at `x = 0` one place with `e = 2`; a forged `e = 1` expansion `y = t + t²Z`
has `h(Z) = Z²`, a double root, and no solution. -/
def C_tac : Curve := ⟨2, [ofList [0, 0, 1, 0, 0, -1], ofList [0, -2]]⟩
def B_eq2 : OrderBasis := ⟨[[1], [0, 1]], [1, 1]⟩
-- G2, simple root (M35)
#guard !checkPlace C_tac B_eq2 (ofList [0, 1])
  { μ := ofList [0, 1], μIrr := default, α := 0, e := 1, c := 1, cinv := 1, ys := [0, 1], M := 4,
    z0 := 0, dinv := 0, unif := [xP, 0], resgen := [0, 0] }

-- G2, fibre: a bogus place (y = 5 at x = 1) in place of the true second place (M39)
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] }
-- the same place twice, with no separating element (M42) and with one that is a unit at both (M43)
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [] }
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] }

-- Completeness gap of G1-E2 (refusal, not a soundness issue): f = y⁴ − 2(2x + 1)y² + 1, the
-- minimal polynomial of √x + √(x + 1), is irreducible over ℚ(x) with Galois group V₄ (no 4-cycle),
-- so f(a, y) is reducible mod every prime and Rabin's test never applies (v4check.py: 0 hits for
-- a ∈ [−10, 10], q < 300). The checker refuses; ADR 0025 "The irreducibility certificate's reach".
def C_v4 : Curve := ⟨4, [1, 0, ofList [-2, -4], 0]⟩
#guard ((List.range 5).map (fun a => (a : ℚ) - 2)).all fun a => [3, 5, 7, 11, 13].all fun q =>
  !checkIrr C_v4 a ⟨q, [([1], [0])]⟩ && !checkIrr C_v4 a ⟨q, [([0, 1], [1])]⟩

end Risch.GC
```
