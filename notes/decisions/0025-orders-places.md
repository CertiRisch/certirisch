# ADR 0025: orders and places on general curves (roadmap stages G1 and G2)

**Status:** **accepted** (the lead, 2026-11-13).
- **Signed off:** v2's S7–S9 and the definitions G2-E6 to G2-E8, with `IsExpansion` including the
  `z0` coefficient (sign-off review L-2).
- **Conditional on** the five sign-off conditions, all applied ("Sign-off and its conditions").
- **No library code exists yet;** the build follows "Stages".
- **History:** draft v2 (`77f38d9`) was reviewed for sign-off by the lead, in
  `notes/reviews/2026-11-13-adr25-signoff.md`.
- **Draft v1** (`ccf2aaa`) was reviewed by a sub-agent (`notes/reviews/2026-11-13-adr25.md`). The
  verdict was not ready: S7 was false for a reducible `π` (H-1), with four mediums and five lows.
- **The lead's decisions (2026-11-13):**
  - H-1 is fixed in the checker; M-4 is approved in principle, with the texts back for sign-off;
  - all other resolutions are to be applied;
  - option (c) is not moved up, but its concrete form is recorded;
  - compiled `#guard` in tests, and `decide +kernel` only for small certificates;
  - the lead runs the sign-off review;
  - ADR numbers are reserved in `notes/decisions/RESERVED.md`.
- **The changes are listed in "Changes in v2"**, and the checklist was re-run on v2 and again after
  the sign-off conditions. The definitions and statements need sign-off (CLAUDE.md, "Definitions need
human sign-off"): they are new definitions that later headline statements will depend on.
- **Requested by the lead (2026-11-13):** "Draft the G1+G2 ADR first: the function-field and
  integral-basis definitions, the irreducibility certificate, places via Puiseux witnesses, and the
  checker interfaces, with sanity tests and the pre-sign-off checklist. Include as feasibility
  evidence a time-boxed, throwaway computable checker on ONE of the six curves (kernel-side timing).
  Also give the totality question its own section … since G5 inherits it. Then a fresh-context
  review, then stop for sign-off."
- **Number:** 0025, reserved in `notes/decisions/RESERVED.md` on `main` (`72d0baf`; CLAUDE.md rule
  14b). 0024 is another session's draft.
- **Branch:** `adr25-orders-places`.
- **Lean draft:** Appendix A (`~/scratch/adr25/Draft.lean`, verbatim). It compiles against
  `main` (`ce9276f`, Mathlib v4.35.0).
  - The **definitions are complete and computable**.
  - The **statements S1–S9 are `sorry`**.
- **Tests:** Appendix B (`~/scratch/adr25/Tests.lean`, verbatim), compiled appended to Appendix A.
  - **97 `#guard`s, all passing** (v1: 82; v2: 93; plus the sign-off review's F1 and F2), in 15.7 s
    with peak 6.8 GB, which is the cost of `import Mathlib`.
  - The certificate data in it are **untrusted producer output**: `emit.py`, `places.py`,
    `forge_data.py`.
- **Basis:**
  - the roadmap (`notes/research/general-curves-roadmap.md`, a research note, not a signed-off
    plan);
  - the prototype on the backup branch `spike/general-curves`, with Lean (`MaxOrder.lean`,
    `Bridge.lean`, standard axioms) and Python (`maxcert.py`).

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Sign-off and its conditions (the lead, 2026-11-13)

**Signed off:** S7–S9 and the definitions G2-E6 to G2-E8, with `IsExpansion` including the `z0`
coefficient. The conditions, as applied:

| condition | applied |
|---|---|
| copy the review into `notes/reviews/` verbatim, with resolutions (rule 10) | `notes/reviews/2026-11-13-adr25-signoff.md` |
| **M-1′:** reclassify M46, R-X2, R-X3, R-X5 (and R-X1, with the reviewer's support argument) as equivalent; keep the conjuncts, documented as defensive; re-run the harness | done: the spec's reasons cite `Probe.lean`'s `rfl` and `resgen_prec` (the reviewer's) and, for R-X1, the support argument. The conjuncts stay in Appendix A. The harness was re-run ("Mutation table") |
| **L-1:** F1 and F2 as permanent guards | Appendix B, "Sign-off review of v2": each refused over a grid of 75 witnesses, as a place and as a fibre |
| **L-2:** `(ε (yF C)).coeff N = AdjoinRoot.mk _ (toPoly w.z0)` in `IsExpansion`; re-run the tests | done (Appendix A); 97 guards pass, none broken |
| **N-1 to N-5** | N-1: the totals read 10,400. N-2: checklist §4 names `IsExpansion`, `IsPlaceValuation`. N-3: the typo is fixed. N-4: the sentence after the S9 sketch. N-5: S9's docstring says the link is `φ` and `ε ∘ φ`, and that the extra conjunct follows |

## Changes in v2 (the review of v1; the lead's decisions, 2026-11-13)

| finding | change | statement or definition changed? |
|---|---|---|
| **H-1** S7 false for a reducible `π` | `PlaceW` gains `πIrr`, and `checkPlace` checks `checkIrrQ π w.πIrr`, so S7 holds for **every** passing input (the lead's preference). S7 loses its `hdiv` hypothesis, which now follows by the tower law. `FibreW.πIrr` is dropped: each place certifies `π`, and a fibre with no places fails `Σ e f = n`. New guards: the reviewer's two forgeries, a forged `πIrr`, and the honest control over the irreducible `x² − 2` (one place, `f = 2`, residue field `ℚ(2^(1/4))`). Rule 9c table and failure-site table amended | **yes**: G2-E6, G2-E7, S7 |
| **M-4** S7–S9 too weak for G3 (approved in principle; texts here for sign-off) | New `IsExpansion` (S6's coefficient clause, reused) and `IsPlaceValuation` (replaces v1's `IsPlaceIdeal`: `z ∈ Pᵏ ⟺ ε z = 0 ∨ ord_t ε(z) ≥ k`, the valuation identity, from which the zero locus is `k = 1`). S7 and S8 carry both. S9 has S8's conjuncts, the isomorphism `φ` of S5, and `ε(φ x)·(α + c tᵉ) = 1`, which relates the places at infinity to `FF C` | **yes**: G2-E8, S6–S9 |
| **M-1** untested conjuncts | New guards: the X6 (`q`-adic denominator) and X8 (only the smallest `r`) forgeries; an honest `n = 6` certificate (`y⁶ + xy + 1`; `r ∈ {2, 3}`); a 3-place fibre (`y³ − y − x` over `x = 0`) and the non-transitive forgery (places `(−1, 0, −1)`). The reviewer's 10 mutants are merged into the spec. The precision conjuncts were listed as required (X1, X2, X3, X5) or equivalent (X4); at sign-off they were reclassified as equivalent (M-1′) | tests and spec |
| **M-2** the reach gap also blocks residue fields and fibres | "The irreducibility certificate's reach" and "Totality" are restated: G2 is total only where `μ` and `π` are certifiable. The options are re-evaluated (the reviewer's `ℚ(√3, √5)` defeats (b)). Option (c)'s concrete form and the mod-`p` impossibility (`x⁴ − 10x² + 1`) are recorded; (c) is not moved up (lead) | text |
| **M-3** `Field.henselian` does not apply | Citation corrected. S6 needs a hand-written Newton/Hensel lemma for a non-monic `G̃(t, Z)` with a simple root mod `t` over `K⟦t⟧` (Mathlib's `HenselianLocalRing` needs monic, and no instance for `ℚ⟦X⟧` was found). S6's estimate is +300–700, and T4 covers it | text, estimate, T4 |
| **L-1** M16 | Reclassified as equivalent (S3 is true without it), with a proof-route note | spec |
| **L-2** dropped Smith witnesses | "What the prototype proved" says `smith_traceRad` is re-proved in the new form (no `Ui`, no `δ`); the reverse inclusion rests on the radical lemma and (c4) | text |
| **L-3** Hess p.438 | The projective-space remark is cited as "p.438, before Prop. 8.2" | text |
| **L-4** the `V₄` guard | Labelled illustrative; the evidence is `v4check.py` | test comment |
| **L-5** kernel timing | Repeated runs with the load recorded; `checkFibre` on the trigonal curve timed; the conclusion is limited to what was measured. The lead's decision: compiled `#guard` in tests, `decide +kernel` only for small certificates | text and measurement |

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
| `checkPlace C B π w` | `π` irreducible (v2); an embedding `FF C → ℚ(θ)((t))` with the witnessed coefficients (S6); with a maximal `B`, a maximal ideal over `(π)` whose valuation is `ord_t ∘ ε`, with `e` and `f` (S7) |
| `checkFibre C B fw` | every prime over `(π)` exactly once, with S7's data (S8); at infinity through `atInf`, related to `FF C` by S5 (S9) |

**What the draft established.**
- **The definitions run:** 93 guards, including 27 adversarial forgeries. All tests are on 5
  curves:
  - the cusp `y² = x³`;
  - its curve at infinity `w² = t`;
  - the smooth plane quartic `y⁴ + x⁴ = 1` (genus 3, non-hyperelliptic);
  - the trigonal genus-3 curve `y³ = x⁴(x − 1)²(x + 1)(x + 2)(x + 3)` (non-hyperelliptic);
  - `y² = x²(x − 1)²(x + 2)`.
- **The mutation harness:** 54 mutants (the v1 reviewer's 10 merged); 41 caught, 11 argued equivalent, 2 required by a statement, exit 0 (after the sign-off review's M-1′) ("Mutation table").
- **Kernel-side feasibility** (the throwaway check, "Feasibility"):
  - **the trigonal curve:** `decide +kernel` on `checkMax … = true` costs **about 100–110 s under load (3 runs; v1's single run on a lighter machine: 55.5 s)** and about
    9.5 GB above the import baseline;
  - **the cusp:** a few seconds;
  - **`checkFibre`** on the trigonal curve: about 40 s and 2.9 GB above the baseline (3 runs);
  - **the lead's decision:** compiled `#guard` in tests, `decide +kernel` only for small
    certificates.
- **A completeness gap in the irreducibility certificate** ("The irreducibility certificate's
  reach"). Rabin's test needs a Frobenius that is an `n`-cycle. When the Galois group has none, no
  certificate exists.
  - **Example:** `V₄`, for `√x + √(x+1)`.
  - **It affects `f`, and (v2, review M-2) also the residue fields `μ` and fibre polynomials `π`**,
    so a place or fibre can be uncertifiable.
  - It is sound, but it refuses. Option (c)'s concrete form is recorded, not scheduled (lead).

**The totality question** has its own section ("The totality question"). In short:
- **G1 is total except for the irreducibility gap.** Round-2 certificates exist for every maximal
  order (*cited, unverified* when written; **since proved in Lean** by ADR 0065 C1's `round2_total` and
  `round2_total_at`, on valid curves with nonzero discriminants over a field of characteristic 0: see
  "Source check: Cohen").
- **G2 is total only for fibres whose `π` and residue fields are Rabin-certifiable** (v2,
  M-2).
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
| Pohst–Zassenhaus; Cohen, GTM 138 (the Round-2 criterion) | the criterion "O is p-maximal iff (I_p : I_p) = O" | **Cohen: checked against the page images, 2026-12-15** (local copy; "Source check: Cohen" below): Theorem 6.1.3, p. 298, proof pp. 298–299, for the ℤ form only. Pohst–Zassenhaus: not checked for this (their book is local, §4.6). It was *unverified (not read)* until then. The direction we need is our own proof (RISCH-164). Totality (certificates exist) no longer rests on any citation: it is proved in Lean (`round2_total`, `round2_total_at`, `absIrrDecide_complete`; ADR 0065 C1, RISCH-0065-1, -5). Cohen is background only ("Source check: Cohen") |
| Rabin's irreducibility test | "`g` of degree `n` over `𝔽_q` is irreducible iff `g ∣ X^(qⁿ) − X` and `gcd(X^(q^(n/r)) − X, g) = 1` for every prime `r ∣ n`" | **unverified** (as recalled; its sufficiency is S2's proof obligation, from Mathlib's `GaloisField` and `FiniteField.roots_X_pow_card_sub_X`, both `#check`ed) |
| Castelnuovo–Severi | used only to say the trigonal test curve is not hyperelliptic | **unverified** (from memory) |
| Mathlib v4.35.0 | `Ideal.sum_ramification_inertia_eq_finrank`, `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `Ideal.LiesOver`, `IsIntegralClosure.isDedekindDomain`, `Polynomial.Monic.irreducible_of_irreducible_map`, `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`, `Polynomial.evalRingHom`, `HahnSeries.order`, `HahnSeries.map`, `Submodule.traceDual`, `differentIdeal`, `LinearMap.tensorKerEquiv` | `#check`ed (rule 1). **`Ideal.sum_ramification_inertia` is deprecated** on this Mathlib ("Use results of RingTheory.RamificationInertia.Basic"); D6 uses its replacement. **v2 (review M-3):** `Field.henselian` (v1's citation) is about a field, not `ℚ(θ)⟦t⟧`. No `HenselianLocalRing` or `IsAdicComplete` instance for `ℚ⟦X⟧` was found (the reviewer's `inferInstance` checks), and `HenselianLocalRing.is_henselian` needs a monic polynomial |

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
   - **Hensel, without Newton–Puiseux:** the expansion is certified by Hensel alone. Newton–Puiseux
     is never needed as a theorem: the producer finds the expansion, and the checker verifies the
     conditions below. **v2 (review M-3):** the Hensel step is a hand-written Newton iteration for
     a polynomial `G̃(t, Z)` over `ℚ(θ)⟦t⟧` (not necessarily monic in `Z`) with a simple root mod
     `t`. Mathlib's `HenselianLocalRing` needs a monic polynomial, and no instance for power series
     was found. The checker verifies:
     - `t^M ∣ f(x(t), Y_N + t^N Z)` as a polynomial in `Z`;
     - a simple root `z0` of `h(Z) = [t^M] f(…)`, with `h′(z0)·dinv = 1`;
     - a uniformizer (an element of `O` of `t`-order exactly 1), which makes the expansion
       primitive;
     - a residue-field generator (an element with value `θ` at `t = 0`).
   - **The residue field** `ℚ(θ) = ℚ[z]/(μ)` is certified by `checkIrrQ`. **The fibre polynomial**
     `π` is certified by `checkIrrQ` **in the place check itself** (v2, H-1), so every statement
     about a passing place holds for every input.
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
| G2-E6 | `PlaceW` (v2: with `πIrr`), `PlaceW.xs`, `PlaceW.G`, `PlaceW.elemSeries`, `sord`, `nred`, `smul'`, `sadd`, `sevalQ`, `SZ`, `zget`, `zadd`, `zmul`, `checkPlace`, `PlaceW.xSeries` | place witnesses (D5); `xSeries` is the Mathlib Laurent series `α + c tᵉ` |
| G2-E7 | `FibreW`, `checkFibre` | fibre witnesses (D6); v2: no `πIrr` (each place certifies `π`) |
| G2-E8 | `OC`, `IsExpansion`, `IsPlaceValuation` | the integral closure as a ring; the witnessed expansion (`x ↦ α + c tᵉ`, `y`'s first `N` coefficients); the place and its valuation (`z ∈ Pᵏ ⟺ ε z = 0 ∨ ord_t ε(z) ≥ k`). v2: replaces `IsPlaceIdeal` (review M-4) |
| — | `pX`, `pC`, `ofList`, `lget`, `ladd`, `lneg`, `lscale`, `lmul`, `leqN`, `yreduce`, `Mat`, `mget`, `mmul`, `mid`, `meq`, `detAux`, `mdet` | list and matrix helpers, part of the checkers |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| S1 | `irreducible_of_checkIrr` | `checkIrr C a c = true` ⇒ `f` irreducible over `ℚ(x)` | G1 |
| S2 | `irreducible_of_checkIrrQ` | `checkIrrQ g c = true` ⇒ `g` irreducible over `ℚ` | G1 |
| S3 | `mem_span_of_checkMaxAt` | `checkMaxAt` ⇒ an integral `z` with `p^k z` in the span is in the span | G1 |
| S4 | `span_eq_integralClosure` | `checkMax` ⇒ span `=` integral closure of `ℚ[x]` | G1 |
| S5 | `irreducible_atInf`, `atInf_equiv` | the curve at infinity is irreducible, and `FF C ≃ FF C.atInf` with `x ↦ 1/t`, `y ↦ w/t^E` | G1 |
| S6 | `exists_expansion` | `checkPlace` ⇒ a ring hom `ε : FF C → ℚ(θ)((t))` with `IsExpansion` (`ε x = α + c tᵉ`, `y`'s first `N` coefficients `ys`) | G2 |
| S7 | `place_ideal` | with `checkMax`: `ε` with `IsExpansion`, and a maximal `P ⊆ O` over `(π)` with `IsPlaceValuation` (`v_P = ord_t ∘ ε`), `e(P) = e`, `f(P) = deg μ/deg π`. **v2:** no `hdiv`; `π` certified by the check; the coefficient and valuation clauses (H-1, M-4) | G2 |
| S8 | `fibre_complete` | with `checkMax`: injective place ideals `Pᵢ` over `(π)`, each with S7's `IsExpansion`, `IsPlaceValuation`, `e`, `f`; every prime over `(π)` is some `Pᵢ` (v2: M-4's clauses) | G2 |
| S9 | `fibre_complete_atInf` | S8's conjuncts at `t = 0` for `C.atInf` (basis maximal at `t`), with S5's `φ : FF C ≃ FF C.atInf` and `ε(φ x)·(α + c tᵉ) = 1` (v2, M-4) | G2 |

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
  - Hensel in `ℚ(θ)⟦t⟧`: `μ` is irreducible (S2), so `ℚ(θ)` is a field. A hand-written Newton
    iteration for `G̃(t, Z) = t^{−M} f(x(t), Y_N + t^N Z)`, which has a simple root `z0` mod `t`,
    gives `Z(t)` (v2, M-3: `Field.henselian` does not apply, and Mathlib's Hensel needs monic).
  - `x ↦ α + c tᵉ` is transcendental over `ℚ`, which gives `RatFunc ℚ → ℚ(θ)((t))`
    (`RatFunc.liftRingHom`).
  - `AdjoinRoot.lift` sends `y` to the series.
- **S7:**
  - `π` is irreducible by the place check (v2), so `(π)` is maximal and `deg π ∣ deg μ` (tower law).
  - `O` maps into `ℚ(θ)⟦t⟧`: integral over `ℚ[x]`, whose image has order `≥ 0`, and valuation
    rings are integrally closed.
  - `P` is the kernel's preimage, prime, and nonzero (it contains `π`), so maximal (`O` is
    Dedekind).
  - The uniformizer makes `ord_t ∘ ε` the `P`-adic valuation. Its valuation ring dominates the DVR
    `O_P`, so they are equal; order 1 fixes the scale. That is `IsPlaceValuation`: `Pᵏ` is the
    `k`-th valuation ideal in the Dedekind `O`. So `e(P) = ord_t ε(π) = e`, as `π` has a simple root
    at `α`.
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

**The hypotheses of S7–S9 are stronger than their proofs use** (sign-off review N-4, *the
reviewer's reading*).
- **What the proofs use:** only that `B` spans an order ((c0), (c1)), so that `unif`, `resgen` and
  the separators are integral.
- **Why:** `OC` is the integral closure whatever `B` is, and the fundamental identity is applied to
  `OC`. The same holds for S9's `checkMaxAt` at `t` and `hp`.
- **The exceptions:** the M-1′ precision argument and L-2's uniqueness argument use maximality.
- **The cost:** every consumer of places must carry a full maximality certificate, which in the
  kernel is the 100 s and 16 GB of "Feasibility".
- **The statements are kept as signed off.** A weaker variant can be added at G3 if that cost
  matters.

**What the prototype proved and what remains.** Proved (scratch, standard axioms):
- the Round-2 lemma;
- the discriminant bound;
- the radical lemma;
- the bridges.

**v2 (review L-2):** `Bridge.smith_traceRad` was proved with the two witnesses that D3 drops
(`U·Ui = 1`, `dᵢ = gᵢδᵢ`). It is re-proved in the new form. Only `traceRad ⊆ span G` is needed:
`dᵢu ∈ (p)` gives `gᵢu = p(alᵢu + beᵢt)`, so `u = hᵢ(alᵢu + beᵢt)`. The reverse inclusion now rests
on the radical lemma and (c4).

New proof work, *our estimate*:

| piece | lines |
|---|---|
| Rabin's sufficiency (S2) | 300–700 |
| the `q`-adic and specialization chains (S1) | 200–500 |
| the coordinate glue and `CPolynomial`↔Mathlib bridges (S3, S4) | 800–1,800 |
| the infinity isomorphism (S5) | 300–700 |
| expansions (S6), with the hand-written non-monic Hensel (v2, M-3: +300–700) | 800–1,900 |
| the place ideal, the valuation identity, `e` and `f` (S7, the heaviest; v2 adds the `Pᵏ` clause) | 1,700–3,400 |
| the fibre (S8, S9; v2: S9 with S8's conjuncts and S5's link) | 700–1,400 |
| **total** | **≈ 4,800–10,400** (≈ 450 done in the prototype; sign-off review N-1: v2 said 10,700, misadded) |

## Feasibility: kernel-side timing on one curve (throwaway)

The lead asked for a time-boxed, throwaway computable checker on one of the six curves, with
kernel-side timing.
- **What was measured:** Appendix A's own checkers, which are already computable, run by
  `decide +kernel` on the **trigonal genus-3 curve** `y³ = x⁴(x − 1)²(x + 1)(x + 2)(x + 3)`
  (non-hyperelliptic; `n = 3`, `k = 3`). The cusp is included for scale.
- **How:** each file under the gate lock with `timeout 900`
  (`flock ~/scratch/ci-local/lock timeout 900 lake env lean …`). The files are in
  `~/scratch/adr25/kernel/`.
- **v2 (review L-5):** each file was run three times, with the load average recorded, and
  `checkFibre` on the trigonal curve was added (`KFib.lean`: both fibres, `x = 0` with `M = 21`,
  and `x = 2` with `f = 3`).

Three runs each, load average 10–14 on 32 cores (other sessions running), `~/scratch/adr25/kernel/timings.out`:

| file | content | wall time (3 runs) | peak RSS |
|---|---|---|---|
| `Base.lean` | Appendix A + the curves' and places' data (the baseline: `import Mathlib`) | 5.5, 6.2, 8.9 s | 6.79 GB |
| `Guard.lean` | + compiled `#guard`s: the trigonal curve's `checkMax`, `checkIrr`, and both fibres' `checkFibre` | 10.5, 9.9, 9.5 s | 6.79 GB |
| `KCusp.lean` | + `decide +kernel` on the cusp's `checkMax` | 11.9, 11.6, 12.2 s | 7.05 GB |
| `KTri.lean` | + `decide +kernel` on the trigonal curve's `checkMax` | **107.7, 119.3, 113.8 s** | **16.42 GB** |
| `KFib.lean` | + `decide +kernel` on the trigonal curve's two fibres (`x = 0`, `M = 21`; `x = 2`, `f = 3`) | **48.0, 45.8, 48.1 s** | **9.70 GB** |

v1's single runs (lighter load): `Base` 4.2 s, `KTri` 59.8 s, the same memory.

**Reading** (*our reading*, limited to what was measured):
- **Compiled evaluation** adds a few seconds: `Guard` minus `Base`, about 1–5 s under this load,
  for `checkMax`, `checkIrr` and two fibres. v1's "no measurable time" was a single `checkMax`
  run, and is corrected here.
- **Kernel checking `checkMax`** on the `n = 3` curve costs tens of seconds and about 9.5 GB
  beyond the baseline (v1's single run: 55.5 s; the reviewer's run on a loaded machine: 109 s).
  That is above the 6 GB per-test caps used elsewhere.
- **Kernel checking `checkFibre`:** about 40 s and 2.9 GB above the baseline (3 runs), so cheaper than `checkMax` but not small.
- **Not profiled.** The candidates are the (c4) products, Laplace `mdet`, and `CPolynomial`'s
  normalization.
- **The lead's decision (2026-11-13):** compiled `#guard` for the checks in tests; `decide +kernel`
  only for small certificates.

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
- **v2 (review M-2): the gap also blocks places and fibres.** Every place checks `μ`'s
  irreducibility, and (v2) `π`'s, with the same certificate.
  - **The reviewer's first example:** `f = y⁴ + x·y + 1` is certifiable (`a = −5`, `q = 11`). But
    its fibre over `x = 0` is one place with residue field `ℚ(ζ₈)`, and `z⁴ + 1` is irreducible mod
    no prime (`V₄`).
  - **The second example:** `y⁴ − 16y² + 4 + x·y` over `x = 0` has residue field `ℚ(√3, √5)`.
    There `μ = z⁴ − 16z² + 4` is irreducible mod no prime below 3000, and (the reviewer's
    reasoning, *unverified*) no prime is totally ramified, so the Eisenstein option does not help
    either.
  - **So G2 is total only for fibres whose `π` and residue fields have Rabin certificates.** G3–G5
    need places on arbitrary fibres (poles, the discriminant), so this gap will be met.
- **The options, re-evaluated in v2:**
  - **(a) Rabin only, refusing otherwise.** This is the draft, kept in v2.
  - **(b) Add the single-place and the Newton-polygon/Eisenstein certificates.** Partial:
    `ℚ(√3, √5)` defeats it. Recorded, not scheduled.
  - **(c) A general factor-exclusion certificate.** Not moved up (the lead, 2026-11-13). Its
    concrete form is recorded here (*our reading*; the bound below is *unverified*):
    1. A prime `p` with `ḡ = g mod p` squarefree, and its factorization into irreducibles
       `ḡ = Π ḡⱼ` over `𝔽_p`, each `ḡⱼ` certified by Rabin.
    2. Hensel lifting to `g ≡ Π gⱼ mod p^k`, with the lift checked by multiplication.
    3. `k` large enough that `p^k` exceeds twice a coefficient bound (Mignotte-type) for the
       factors of `g` over `ℤ`, after clearing denominators.
    4. **Exhaustive recombination:** for every nonempty proper subset `S` of the lifted factors,
       the checker computes the symmetric-remainder representative of `lc·Π_{j∈S} gⱼ mod p^k` and
       verifies that it does not divide `lc·g` over `ℤ`. A divisibility failure is witnessed by a
       nonzero remainder.
    - The checker multiplies, divides and compares. Its size is exponential in the number of
      modular factors (`2^r` subsets), so practical only for small `r`.
    - **Mod-`p` methods alone cannot be complete.** `x⁴ − 10x² + 1`, the minimal polynomial of
      `√2 + √3`, is irreducible over `ℚ` but reducible mod every prime. `modp_check.py` confirms
      this for every `p < 5000`. So (c) needs the recombination step; a factor-degree argument is
      not enough.
- **The recommendation:** keep (a) in G1/G2, with the refusals stated (the reach gap). Record (b)
  and (c) as follow-ups for a later irreducibility ADR, which G3 will likely force, since it needs
  arbitrary fibres.

## The totality question

The lead asked: does every non-torsion divisor have an admissible prime `p` and multiple `k`?
Known, provable, or open? G5 inherits it.

**G1 and G2 first** (their own completeness, *our reading*).
- **Maximality certificates exist** for every maximal order. The Round-2 criterion is an "iff"
  (Pohst–Zassenhaus, *unverified* when written; Cohen's Theorem 6.1.3, p. 298, checked for ℤ on
  2026-12-15), and the producer finds `I`, `k`, `Ψ` as the prototype does. **Since proved in Lean**
  (ADR 0065 C1, `round2_total`, `round2_total_at`): see "Source check: Cohen".
- **Place witnesses exist** for every fibre, *as expansions*: Newton–Puiseux, a theorem for the
  producer only. For every place there is a precision `N` past which the Hensel condition holds
  (the expansion's singular part is finite). **But the place check also certifies `π` and `μ`**
  (v2), so a witness exists only if those have Rabin certificates.
- **Irreducibility certificates do not always exist**, for `f`, `π` or `μ` (the previous section).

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
    - **No `K`-rational degree-1 place.** Then reduction is not unique (Hess p.438, the remark before Prop. 8.2: a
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
| `checkPlace` | `π` (the fibre), `πIrr`, `μ`, `μIrr`, `α`, `e`, `c`, `cinv`, `ys`, `M`, `z0`, `dinv`, `unif`, `resgen` | `π` is the question asked, and **v2 (H-1): certified irreducible by the check (`πIrr`), so no statement assumes it**. The rest are witnesses. `G(t, Z)`, `h(Z)` and the element series are computed |
| `checkFibre` | `π`, `places`, `sep` | the same; the pairs, `Σ e f` and the separation orders are computed |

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
| v2: a reducible `π` at a place (`(x − 2)³`, `(x − 2)(x − 3)(x − 5)`; H-1's forgery), and a forged `πIrr` | refused | guards |
| v2: a `q`-adic denominator read as numerator only (X6); a witness for only the smallest `r ∣ n` (X8) | refused (forgeries) | guards |
| v2: a non-transitive separation (places `(−1, 0, −1)` on `y³ − y − x`) | refused (forgery) | guard |
| a `V₄` curve (no `n`-cycle) | refused (the reach gap) | guard |
| characteristic `p`, a zero derivation | not applicable: constants `ℚ`, no derivations in G1/G2 | — |

### 3. Honest-input controls

Every refusal above has passing honest inputs (v2 adds: the cusp over the irreducible quadratic
`x² − 2`, with `f = 2`; `n = 6` irreducibility, `r ∈ {2, 3}`; a 3-place fibre):
- irreducibility on 4 curves;
- `checkMax` on 4 curves (the quartic's equation order is maximal although `p³ ∣ disc`);
- `checkMaxAt` on `C_two` at `x`;
- places on the cusp (over `0`, `1` and `∞`) and on the trigonal curve (over `0` with `e = 3`, and
  over `2` with `f = 3`);
- fibres for all of these.

### 4. No unstated signatures

Every checker has a stated lemma: S1/S2 (irreducibility), S3/S4 (maximality), S5 (infinity),
S6–S9 (places and fibres). The definitions' Mathlib side (`FF`, `OrderBasis.span`, `xSeries`,
`IsExpansion`, `IsPlaceValuation`) is in Appendix A.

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
| v2 (H-1): a place over a reducible `π`, so a wrong `f` and a non-prime `(π)` | `place_ideal`, `irreducible_of_checkIrrQ` |
| a singular or non-spanning basis, or one not closed under multiplication | `span_eq_integralClosure` |
| a non-maximal order with a too-small claimed trace radical (the `g = 1`, `D`, `V`, `h` forgeries) | `mem_span_of_checkMaxAt` |
| a discriminant prime missed by `p` (`p = 1`; a nonconstant cofactor) | `span_eq_integralClosure` |
| a wrong multiplication witness `Cw` or `Ψ` | `mem_span_of_checkMaxAt` |
| a wrong curve at infinity | `irreducible_atInf`, `atInf_equiv` |
| an expansion not on the curve, or without a Hensel lift (v2: a non-monic Newton iteration) | `exists_expansion` |
| v2 (M-4): an expansion whose valuation is not the `P`-adic one, or whose coefficients are not the witnessed ones | `place_ideal`, `fibre_complete` |
| a non-primitive expansion, a wrong `e` or `f` | `place_ideal` |
| a missing, duplicated or bogus place in a fibre | `fibre_complete` |
| places at infinity missed | `fibre_complete_atInf` |

`python3 scripts/check_failure_sites.py notes/decisions/0025-orders-places.md --section "Failure-site table" --draft ~/scratch/adr25/Draft.lean`:

```
ok   row a reducible `f` certified irreducible (degree drop mod `q`, `q`-adic denominators, composite `q`, missing or wrong Rabin witnesses, the Frobenius condition): irreducible_of_checkIrr, irreducible_of_checkIrrQ
ok   row a residue field or fibre polynomial certified irreducible but reducible (two places merged): irreducible_of_checkIrrQ, place_ideal
ok   row v2 (H-1): a place over a reducible `π`, so a wrong `f` and a non-prime `(π)`: place_ideal, irreducible_of_checkIrrQ
ok   row a singular or non-spanning basis, or one not closed under multiplication: span_eq_integralClosure
ok   row a non-maximal order with a too-small claimed trace radical (the `g = 1`, `D`, `V`, `h` forgeries): mem_span_of_checkMaxAt
ok   row a discriminant prime missed by `p` (`p = 1`; a nonconstant cofactor): span_eq_integralClosure
ok   row a wrong multiplication witness `Cw` or `Ψ`: mem_span_of_checkMaxAt
ok   row a wrong curve at infinity: irreducible_atInf, atInf_equiv
ok   row an expansion not on the curve, or without a Hensel lift (v2: a non-monic Newton iteration): exists_expansion
ok   row v2 (M-4): an expansion whose valuation is not the `P`-adic one, or whose coefficients are not the witnessed ones: place_ideal, fibre_complete
ok   row a non-primitive expansion, a wrong `e` or `f`: place_ideal
ok   row a missing, duplicated or bogus place in a fibre: fibre_complete
ok   row places at infinity missed: fibre_complete_atInf
failure-site check passed (13 rows, draft /home/claude/scratch/adr25/Draft.lean)
(exit 0)
```

### 8. Mutation table (the shared harness)

`python3 scripts/mutate_common.py ~/scratch/adr25/mutants.json` (spec beside the draft; 54 mutants,
the v1 reviewer's 10 merged as `R-X…`; helpers none; re-run after the sign-off conditions):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 Valid n >= 1: 1 #guard failures, 0 other errors -> caught
M2 Valid length: 1 #guard failures, 0 other errors -> caught
M3 irr monic: 1 #guard failures, 0 other errors -> caught
M4 irr degree-1 shortcut widened: 8 #guard failures, 0 other errors -> caught
M5 irr q-integral: 1 #guard failures, 0 other errors -> caught
M6 rabin frobenius: 1 #guard failures, 0 other errors -> caught
M7 rabin bezout: 5 #guard failures, 0 other errors -> caught
M8 rabin witness count: 2 #guard failures, 0 other errors -> caught
M9 q prime: 0 #guard failures, 0 other errors -> survives (required by irreducible_of_checkIrrQ, irreducible_of_checkIrr: q prime: 𝔽_q = ZMod q is a field (Rabin's test, Monic.irreducible_of_irreducible_map into a domain))
M10 c0 den nonzero: 1 #guard failures, 0 other errors -> caught
M11 c0 det: 1 #guard failures, 0 other errors -> caught
M12 c0 one: 15 #guard failures, 0 other errors -> caught
M13 c1 closure: 1 #guard failures, 0 other errors -> caught
M14 c2 disc = a w: 1 #guard failures, 0 other errors -> caught
M15 c2 a a2 = p^e: 1 #guard failures, 0 other errors -> caught
M16 c2 w coprime to p: 0 #guard failures, 0 other errors -> survives (equivalent: (v2, review L-1) S3 stays true without it: the Round-2 criterion holds for Noetherian orders without the uniform bound; S3's planned proof uses the bound (al′·w + be′·p = 1 gives p^e·S_p ⊆ O), a proof-route debt, not a statement requirement)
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
M36 place uniformizer order 1: 3 #guard failures, 0 other errors -> caught
M37 place residue generator: 3 #guard failures, 0 other errors -> caught
M39 fibre places check: 4 #guard failures, 0 other errors -> caught
M40 fibre deg pi | deg mu: 0 #guard failures, 0 other errors -> survives (equivalent: π(α) = 0 is checked with π certified irreducible and α ∈ ℚ(θ), so ℚ(α) ≅ ℚ[x]/(π) embeds in ℚ(θ) and deg π ∣ deg μ by the tower law)
M41 fibre sum e f = n: 1 #guard failures, 0 other errors -> caught
M42 fibre sep count: 1 #guard failures, 0 other errors -> caught
M43 fibre sep in P_i: 2 #guard failures, 0 other errors -> caught
M44 fibre sep unit at P_j: 2 #guard failures, 0 other errors -> caught
M45 infExp floor: 2 #guard failures, 0 other errors -> caught
M46 place resgen order: 0 #guard failures, 0 other errors -> survives (equivalent: (sign-off review M-1′) elemSeries' denominator series and T are the same for every element of a place (Probe.lean: rfl), so o is one number per place; the conjunct is kept as defensive; the residue generator's o < N is implied by the uniformizer's o + 1 < N (Probe.lean's resgen_prec, proved), and its numerator order ≥ o by R-X4's argument)
M38 place pi irreducible (v2, H-1): 3 #guard failures, 0 other errors -> caught
R-X1 unif precision o+1<N: 0 #guard failures, 0 other errors -> survives (equivalent: (sign-off review M-1′; the reviewer's support argument, not machine-checked) S7 needs the uniformizer only to exclude a non-primitive expansion; a non-primitive x = α + c tᵉ has y ∈ ℚ(θ)((t^m)), m ≥ 2, m | e, so ys and every computed numerator and denominator series are supported on mℤ; o ∈ mℤ and the computed coefficient at o + 1 is 0, and with the residue generator's o < N kept, o + 1 < T, so sord nu = o + 1 still fails; for a primitive expansion S7's conclusions do not depend on unif's order. Kept as defensive)
R-X2 sep precision at P_i: 0 #guard failures, 0 other errors -> survives (equivalent: (sign-off review M-1′) elemSeries' denominator series and T are the same for every element of a place (Probe.lean: rfl), so o is one number per place; the conjunct is kept as defensive; checkFibre's oi + 1 < N_i is implied by place i's own checkPlace (run by checkFibre, same T_i and series))
R-X3 sep precision at P_j: 0 #guard failures, 0 other errors -> survives (equivalent: (sign-off review M-1′) elemSeries' denominator series and T are the same for every element of a place (Probe.lean: rfl), so o is one number per place; the conjunct is kept as defensive; checkFibre's oj < N_j is implied by place j's o + 1 < N)
R-X4 resgen numerator order >= o: 0 #guard failures, 0 other errors -> survives (equivalent: elements in the span of an integral basis are integral at P, so the true numerator order is ≥ the denominator order o; with o < N (kept) the coefficients below o are computed exactly from the truncation, so the conjunct always holds for passing data)
R-X5 resgen precision o<N only: 0 #guard failures, 0 other errors -> survives (equivalent: (sign-off review M-1′) elemSeries' denominator series and T are the same for every element of a place (Probe.lean: rfl), so o is one number per place; the conjunct is kept as defensive; implied by the uniformizer's o + 1 < N (resgen_prec))
R-X6 redQ ignores denominators: 1 #guard failures, 0 other errors -> caught
R-X8 rabin only smallest prime r: 2 #guard failures, 0 other errors -> caught
R-X10 c4 only n products: 1 #guard failures, 0 other errors -> caught
R-X12 fibre sep adjacent pairs only: 1 #guard failures, 0 other errors -> caught
R-X13 sep strict order at P_i: 2 #guard failures, 0 other errors -> caught
summary: 41 caught, 11 equivalent, 2 required by a statement, 0 unexplained survivors []
```

**Exit code: 0.**
- **The 11 equivalent mutants** (reasons in the spec):
  - M29, `e ≥ 1`, and M31, `c` invertible: either makes `x(t)` constant, so the uniformizer check
    fails;
  - M32, `N ≤ M`: `h` would not involve `Z`;
  - M40, `deg π ∣ deg μ`: the tower law, with `π` certified (v2);
  - M16, `w` coprime to `p` (v1 review L-1): S3 is true without it, and the planned proof's use of
    it is a proof-route debt;
  - R-X4, the residue generator's numerator order: span elements are integral at `P`;
  - **at sign-off (M-1′):** M46, R-X5 (the residue generator's precision), and R-X2, R-X3 (the
    separators' precision). The denominator series and `T` are one per place (the reviewer's
    `Probe.lean`: `rfl`, and `resgen_prec`, proved), so the uniformizer's `o + 1 < N` implies them;
  - **at sign-off (M-1′):** R-X1 (the uniformizer's precision), on the reviewer's support argument
    (not machine-checked). A non-primitive expansion is supported on `mℤ`, so the computed
    coefficient at `o + 1` is 0 anyway.
  - The conjuncts of M46 and R-X1 to R-X5 **are kept in the checkers, documented as defensive**.
- **The 2 required listings** (rule 7; a build-stage debt each: remove the conjunct and confirm the
  named proof fails):
  - M9, `q` prime: S1, S2;
  - M17, `p` squarefree: the radical lemma (S3).
- **Changes from v1:**
  - **M38** (v1: the fibre's `π` irreducible, required) now mutates the place check's `πIrr`
    conjunct. It is **caught** by H-1's forgery guards.
  - The reviewer's X6, X8, X10, X12 and X13 are **caught**.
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
| G2a | E6–E8; S6 (expansions, with the non-monic Hensel lemma) | 800–1,900 | 3 days | medium |
| G2b | S7, S8, S9 (place ideals, the valuation identity, `e` and `f`, the fundamental identity, S9's link) | 2,400–4,800 | 6 days | **high** (the valuation ↔ maximal-ideal bridge) |
| **G1+G2** | | **4,800–10,400** | **caps 16 days** | |

**Merges:** G1a+G1b at a milestone through `gate_merge.sh`, then G2a+G2b.

**Stop triggers:**
- **T1:** a forgery passes a final checker.
- **T2:** a statement needs to change (stop and report).
- **T3:** Rabin's sufficiency over 1,000 lines.
- **T4:** S7's valuation bridge over 2,500 lines, or needing Newton–Puiseux as a theorem, or (v2,
  M-3) the non-monic Hensel lemma for S6 over 700 lines.
- **T5:** a `Test/` file over 300 s or 6 GB (kernel checks: see "Feasibility").
- **T6:** any stage over 1.5× its upper line estimate or its timebox.
- **T7:** the irreducibility fallback chosen by the lead (option (b) or (c)) is not buildable
  within its estimate.

## Open questions for the lead

The v1 questions are answered (lead, 2026-11-13; "Changes in v2"). For sign-off:
1. **The v2 texts of S7, S8, S9** (M-4, approved in principle), and of **G2-E6, G2-E7, G2-E8**
   (H-1: `πIrr` moved into the place check; `IsExpansion`, `IsPlaceValuation`).

## Commands run (2026-11-13; v2 re-runs)

- `lake env lean ~/scratch/adr25/Draft.lean` (definitions and `sorry` statements; no errors);
  `lake env lean ~/scratch/adr25/All.lean` (Appendix A + B: v2, 93 guards, no errors; 13.6 s,
  6.8 GB peak).
- `~/venvs/risch/bin/python -I modp_check.py` (`x⁴ − 10x² + 1`: irreducible over `ℚ`, reducible
  mod every prime below 5000).
- `~/venvs/risch/bin/python -I emit.py`, `emit.py --neg`, `emit.py --six`, `places.py`, `forge_data.py`,
  `v4check.py` (the untrusted data, and the `V₄` check).
- `python3 scripts/mutate_common.py ~/scratch/adr25/mutants.json` (above).
- `python3 scripts/check_failure_sites.py …` (above).
- The kernel timings (above), each under
  `flock ~/scratch/ci-local/lock timeout 900 lake env lean …`.

## Appendix A: the Lean draft (`~/scratch/adr25/Draft.lean`, verbatim; accepted)

```lean
import Mathlib
import Risch.Rational.Poly

/-!
# ADR 0025 (accepted, v2 with the sign-off conditions): orders and places on general curves (roadmap stages G1 and G2)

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
* `πIrr`: a certificate that the fibre polynomial `π` is irreducible (v2, review H-1: the place check
  certifies `π` itself, so S7 holds for every passing input);
* `μ` (monic, certified irreducible by `μIrr`): the residue field `ℚ(θ) = ℚ[z]/(μ)`;
* `α ∈ ℚ(θ)` with `π(α) = 0`; `x = α + c·tᵉ`, `c` invertible (`cinv`);
* `y = Σ_{i<N} ysᵢ tⁱ + t^N Z`: all `t^j`-coefficients (`j < M`) of `f(x(t), y)` vanish as
  polynomials in `Z`, and the `t^M`-coefficient `h(Z)` has the simple root `z0` (`h′(z0)·dinv = 1`);
* `unif`, `resgen`: coordinates (over `ℚ[x]`, in the basis `B`) of a uniformizer (order 1) and of
  an element with value `θ` at `t = 0`. -/
structure PlaceW where
  πIrr : IrrCert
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
  checkIrrQ π w.πIrr && checkIrrQ w.μ w.μIrr && 1 ≤ w.e &&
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

/-- **G2-E7.** All places over the irreducible `π(x)`: the place witnesses (each certifies `π`
irreducible, v2), and for each pair `i < j` the coordinates of an element in `Pᵢ` that is a unit
at `Pⱼ`. -/
structure FibreW where
  π : PQ
  places : List PlaceW
  sep : List (List PQ)
deriving Inhabited

/-- **G2-E7.** The fibre check: every place checks (including `π`'s irreducibility), `deg π ∣ deg μᵢ`,
`Σ eᵢ·(deg μᵢ / deg π) = n`, and the separating elements (one per pair `i < j`, in
lexicographic order): order `≥ 1` at `Pᵢ`, order `0` at `Pⱼ`. -/
def checkFibre (C : Curve) (B : OrderBasis) (fw : FibreW) : Bool :=
  let r := fw.places.length
  let dπ := fw.π.natDegree
  let pairs := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)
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

/-- The witnessed expansion: `x ↦ α + c tᵉ`, `y`'s first `N` coefficients are `ys`, and its
coefficient at `t^N` is the Hensel root `z0` (sign-off review L-2: this pins `ε` uniquely). -/
def IsExpansion {R : Type} [CommRing R] (w : PlaceW) (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R)
    (ε : FF C →+* LaurentSeries R) : Prop :=
  ε (xF C) = HahnSeries.map w.xSeries ι.toRingHom ∧
    (∀ i < w.ys.length, (ε (yF C)).coeff (i : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly (lget w.ys i)))) ∧
    (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0))

/-- **S6 (G2).** A passing place witness gives an embedding of the function field into Laurent
series over `ℚ(θ)` with `x ↦ α + c tᵉ` and `y`'s first `N` coefficients `ys`. -/
theorem exists_expansion (B : OrderBasis) (π : PQ) (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε := by
  sorry

/-- The integral closure of `ℚ[x]` in the function field, as a ring. -/
noncomputable abbrev OC := integralClosure (Polynomial ℚ) (FF C)

/-- **G2-E8 (v2, review M-4).** `P` is the place of the expansion `ε`, with its valuation: for every
`k`, `z ∈ Pᵏ` iff `ε z = 0` or `ord_t ε(z) ≥ k`. (For `k = 1`: the zero locus.) -/
def IsPlaceValuation {R : Type} [CommRing R] (ε : FF C →+* LaurentSeries R) (P : Ideal (OC C)) :
    Prop :=
  ∀ (z : OC C) (k : ℕ), z ∈ P ^ k ↔ (ε z.1 = 0 ∨ (k : ℤ) ≤ (ε z.1).order)

/-- **S7 (G2).** With a maximal basis, a passing place witness gives the expansion `ε` (S6's
coefficients) and a maximal ideal `P` of `O` over `(π)` whose valuation is `ord_t ∘ ε`, with
ramification index `e` and inertia degree `deg μ / deg π`. (v2: no divisibility hypothesis, and
`π`'s irreducibility is certified by the place check, review H-1.) -/
theorem place_ideal (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (π : PQ)
    (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial ℚ) = w.e ∧
      P.inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
  sorry

/-- **S8 (G2).** A passing fibre witness lists every place over `(π)` exactly once: the place
ideals (with S7's expansion, valuation, `e` and `f`) are pairwise distinct, and every prime of `O`
over `(π)` is one of them. (Proof: `Ideal.sum_ramification_inertia_eq_finrank` with
`finrank_{ℚ[x]} O = n`, S7, and `Σ eᵢ fᵢ = n`.) -/
theorem fibre_complete (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  sorry

/-- **S9 (G2).** Places at infinity: a fibre witness over `t` for the curve at infinity, with a
basis maximal at `t`, lists every place of `C.atInf` over `t = 0` exactly once, with S8's
expansions, valuations, `e` and `f`. The link to `FF C` is the isomorphism `φ` (S5) in the same
statement: `ε ∘ φ` is the expansion of `FF C` at the place. The conjunct `ε(φ x) · (α + c tᵉ) = 1`
records `x ↦ 1/t` and follows from `IsExpansion` and `φ x = t⁻¹` (sign-off review N-5). (v2, review
M-4: the same conjuncts as S8.) -/
theorem fibre_complete_atInf [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMaxAt C.atInf B mc = true) (hp : mc.p = pX) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree) ∧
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

def C_cub : Curve := ⟨3, [ofList [(0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)], (0 : PQ)]⟩
def B_cub : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_cub : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]]]], p := ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1/4 : ℚ)], t := ofList [(0 : ℚ), (1/8 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [ofList [(4/27 : ℚ)], ofList [(0 : ℚ), (1/3 : ℚ)], ofList [(-2/9 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(-2/3 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(2/3 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], ofList [(27 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(2/3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(2/3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(-9/4 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)]], [ofList [(-3/2 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(4/9 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }
def IA_cub : ℚ := (1 : ℚ)
def IC_cub : IrrCert := ⟨3, [([1], [0])]⟩


def Beq_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MCeq_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def MCforge_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [(0 : PQ), (0 : PQ)], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def C_six : Curve := ⟨6, [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]⟩
def IA_six : ℚ := (1 : ℚ)
def IC_six : IrrCert := ⟨13, [([12, 7, 6, 4, 1, 4], [5, 7, 3, 10, 12]), ([11, 9, 12, 10, 1, 11], [9, 11, 6, 11, 7])]⟩

def PW_cusp0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], M := 7, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)]], M := 3, z0 := ofList [(-1/16 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)]], M := 3, z0 := ofList [(1/16 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_tri0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1/6 : ℚ)], cinv := ofList [(6 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/6 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/648 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-181/69984 : ℚ)], (0 : PQ), (0 : PQ)], M := 21, z0 := ofList [(-1085/22674816 : ℚ)], dinv := ofList [(12 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_tri2 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-15 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 0, 10], [6])]⟩, α := ofList [(2 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (4 : ℚ)], ofList [(0 : ℚ), (287/45 : ℚ)], ofList [(0 : ℚ), (23831/8100 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (371303/874800 : ℚ)], dinv := ofList [(0 : ℚ), (1/720 : ℚ)], unif := [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ)] }

def PW_cuspInf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)]], M := 3, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)]], M := 4, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def PW_cubm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(1/2 : ℚ)]], M := 4, z0 := ofList [(105/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_cub0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), ofList [(-1 : ℚ)]], M := 4, z0 := (0 : PQ), dinv := ofList [(-1 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_cubp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/2 : ℚ)]], M := 4, z0 := ofList [(-105/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def IRRforge5 : PQ := ofList [-2, 0, -2, 1, 0, 1]
def ICforge5 : IrrCert := ⟨7, [([5, 5, 6, 1, 1], [5, 3, 4, 5])]⟩
def PW_forgeMu : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-64 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(4 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/8 : ℚ)], ofList [(0 : ℚ), (3/128 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (-1/1024 : ℚ)], dinv := ofList [(0 : ℚ), (1/128 : ℚ)], unif := [ofList [(-4 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]] }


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

def FW_cusp0 : FibreW := ⟨ofList [0, 1], [PW_cusp0], []⟩
def FW_cusp1 : FibreW := ⟨ofList [-1, 1], [PW_cusp1p, PW_cusp1m], [[ofList [-1], ofList [0, 1]]]⟩
def FW_tri0 : FibreW := ⟨ofList [0, 1], [PW_tri0], []⟩
def FW_tri2 : FibreW := ⟨ofList [-2, 1], [PW_tri2], []⟩
def FW_cuspInf : FibreW := ⟨ofList [0, 1], [PW_cuspInf], []⟩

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
#guard !checkFibre C_cusp B_cusp ⟨ofList [-4, 1], [PW_forgeMu], []⟩
-- G2, vanishing below M (M33): y = 2t³ is not on the cusp (t⁶ coefficient 3), h(Z) = 4Z
#guard !checkPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [0, 0, 0, 2], dinv := ofList [1/4] }

/-- `(y − x)² = x⁵`: at `x = 0` one place with `e = 2`; a forged `e = 1` expansion `y = t + t²Z`
has `h(Z) = Z²`, a double root, and no solution. -/
def C_tac : Curve := ⟨2, [ofList [0, 0, 1, 0, 0, -1], ofList [0, -2]]⟩
def B_eq2 : OrderBasis := ⟨[[1], [0, 1]], [1, 1]⟩
-- G2, simple root (M35)
#guard !checkPlace C_tac B_eq2 (ofList [0, 1])
  { πIrr := default, μ := ofList [0, 1], μIrr := default, α := 0, e := 1, c := 1, cinv := 1, ys := [0, 1], M := 4,
    z0 := 0, dinv := 0, unif := [xP, 0], resgen := [0, 0] }

-- G2, fibre: a bogus place (y = 5 at x = 1) in place of the true second place (M39)
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] }
-- the same place twice, with no separating element (M42) and with one that is a unit at both (M43)
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [] }
#guard !checkFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] }

-- Completeness gap of G1-E2 (refusal, not a soundness issue). ILLUSTRATIVE ONLY (review L-4): the
-- guard tries two fixed witnesses; the evidence that no certificate exists is v4check.py. f = y⁴ − 2(2x + 1)y² + 1, the
-- minimal polynomial of √x + √(x + 1), is irreducible over ℚ(x) with Galois group V₄ (no 4-cycle),
-- so f(a, y) is reducible mod every prime and Rabin's test never applies (v4check.py: 0 hits for
-- a ∈ [−10, 10], q < 300). The checker refuses; ADR 0025 "The irreducibility certificate's reach".
def C_v4 : Curve := ⟨4, [1, 0, ofList [-2, -4], 0]⟩
#guard ((List.range 5).map (fun a => (a : ℚ) - 2)).all fun a => [3, 5, 7, 11, 13].all fun q =>
  !checkIrr C_v4 a ⟨q, [([1], [0])]⟩ && !checkIrr C_v4 a ⟨q, [([0, 1], [1])]⟩


/-! ## v2 tests (review of draft v1) -/

-- H-1: the place check certifies π. The honest trigonal place over x = 2 with a reducible π
-- ((x − 2)³, (x − 2)(x − 3)(x − 5)) passed v1's checkPlace; S7 would then claim f = 1 (true: 3)
#guard !checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) PW_tri2
#guard !checkPlace C_tri B_tri (ofList [-30, 31, -10, 1]) PW_tri2
#guard !checkPlace C_tri B_tri (ofList [-8, 12, -6, 1]) { PW_tri2 with πIrr := ⟨5, [([1], [0])]⟩ }
-- honest control for the new conjunct: the cusp over the irreducible π = x² − 2: one place,
-- e = 1, residue field ℚ(2^(1/4)) (α = θ²), f = 4/2 = 2
#guard checkPlace C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard checkFibre C_cusp B_cusp ⟨ofList [-2, 0, 1], [PW_cusp2], []⟩

-- M-1 (review X6): q-adic denominators read as num only: (y − 1/2)(y − 1) would pass
#guard !checkIrrQ (ofList [1/2, -3/2, 1]) ⟨3, [([0, 2], [1])]⟩
-- M-1 (review X8): n = 6 needs witnesses for r = 2 and r = 3; (y² + 1)(y² + y + 2)(y² + 2y + 2),
-- three irreducible quadratics mod 3, passes the r = 2 condition alone
#guard !checkIrrQ (ofList [4, 6, 10, 9, 7, 3, 1]) ⟨3, [([0, 1, 0, 2], [1])]⟩
-- honest control with two prime factors of n: y⁶ + x·y + 1
#guard C_six.Valid && checkIrr C_six IA_six IC_six

-- M-1: a fibre with three places (y³ − y − x over x = 0: y ≈ −1, 0, 1), and a non-transitive
-- forgery (review X12): places (−1, 0, −1) with separators valid for the pairs (0,1) and (1,2)
-- only; the true place y ≈ 1 is missing
#guard checkMax C_cub B_cub MC_cub
#guard checkFibre C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp],
  [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩
#guard !checkFibre C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubm],
  [[1, 1, 0], [0, 1, 0], [0, 1, 0]]⟩


/-! ## Sign-off review of v2: L-1's forgeries (permanent guards)

Each makes a false fibre claim: one place over `x = 1` on the cusp, which has two. Each passes every
`checkPlace` conjunct but one (verified by the reviewer against `checkPlace` without that conjunct),
and is refused here for a grid of 75 witnesses. -/

def gridSO : List (List PQ) :=
  ([-2, -1, 0, 1, 2].flatMap fun a => [-2, -1, 0, 1, 2].flatMap fun b => [-1, 0, 1].map fun c =>
    [ofList [a, b], ofList [c]])
-- F1 (inflated e): x = 1 + t², y = 1 + (3/2)t² + (3/8)t⁴ + t⁵Z, h(Z) = 2Z, z0 = 0 (a valid Hensel
-- certificate); every computed series is even, so only the uniformizer conjunct refuses it
def PW_F1 : PlaceW := { PW_cusp1p with e := 2, ys := [1, 0, 3/2, 0, 3/8], M := 5, z0 := 0, dinv := ofList [1/2] }
#guard gridSO.all fun u => !checkPlace C_cusp B_cusp (ofList [-1, 1]) { PW_F1 with unif := u }
#guard gridSO.all fun u => !checkFibre C_cusp B_cusp ⟨ofList [-1, 1], [{ PW_F1 with unif := u }], []⟩
-- F2 (inflated f): the rational place over x = 1 written over ℚ(√2) (μ = z² − 2, certified), so
-- f = 2; every value is rational, so only the residue generator refuses it
def PW_F2 : PlaceW := { PW_cusp1p with μ := ofList [-2, 0, 1], μIrr := ⟨5, [([0, 1], [2])]⟩ }
#guard gridSO.all fun u => !checkPlace C_cusp B_cusp (ofList [-1, 1]) { PW_F2 with resgen := u }
#guard gridSO.all fun u => !checkFibre C_cusp B_cusp ⟨ofList [-1, 1], [{ PW_F2 with resgen := u }], []⟩

end Risch.GC
```

## Build record: G1a (2026-11-13)

**Branch:** `gc-g1a` (worktree `~/scratch/wt-gc-g1a`, from `main` `a637803`). Stage G1a per
"Stages": E1–E5 in `Risch/GC/`, S2 (Rabin), S1. No stop trigger fired.

**Built:**
- **`Risch/GC/Defs.lean` (303 lines):** G1-E1 to G1-E5, with `OrderBasis.span` and the helpers.
  - Copied verbatim from Appendix A. A script checked the text against this file on `main`: both
    the G1 block and `OrderBasis.span` are substrings of the library file.
  - It uses specific Mathlib imports, not `import Mathlib`.
- **`Risch/GC/Irreducible.lean` (307 lines).**
  - **`rabin`:** Rabin's test, sufficiency, about 45 lines. Its core is Mathlib's
    `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, so T3's 1,000-line cap is far off.
  - **The checker bridge:** `toPoly_mod_monic`, `toPoly_powMod`, `toPoly_frob` and
    `rabinCheck_spec`.
  - **The `q`-adic lift:** `exists_lift`, through ADR 0023's `Risch.Jac.Padic.exists_ratInt`.
  - **S2, `irreducible_of_checkIrrQ`:** irreducible over `𝔽_q`, then over `ℤ_[q]`, then `ℚ_[q]`
    (Gauss), then `ℚ`.
  - **S1, `irreducible_of_checkIrr`:** specialization along `evalRingHom a`, then Gauss from
    `ℚ[x]` to `ℚ(x)`.
  - S1, S2 and `rabin` depend on `propext`, `Classical.choice` and `Quot.sound` only.
- **`Test/Adr25Statements.lean`:** S2 and S1, verbatim from Appendix A (script-checked), each with
  `type_of%` `rfl` and `#same_binders`.
  - **The negative control** is `scripts/test_adr25_statements.py`, modeled on ADR 0023's. It
    passed: 2 positive and 6 negative controls (weaker, stronger, a different conclusion, binder
    kinds).
- **`Test/GCChecks.lean`:** Appendix B's G1 tests, 54 guards, all passing against the library
  (7.2 s). The place and fibre tests come with G2a.
  - **One change from Appendix B:** `Fact (Nat.Prime 7)` is proved by `decide`, not `norm_num`.
    `norm_num`'s primality extension is not in scope under `import Risch`.
- **The lemma map:** RISCH-162 (S1, S2) and RISCH-163 (Rabin, source *unverified*).

**Lines:** 610 Lean in `Risch/` (estimate 500–1,200), plus 282 in tests and 99 in Python.

**Checks run** (from `~/scratch/wt-gc-g1a`):

| check | result |
|---|---|
| `lake build Risch` | green (3,524 jobs) |
| `lake env lean Test/Adr25Statements.lean` | no errors |
| `python3 scripts/test_adr25_statements.py` | passed (2 positive, 6 negative) |
| `lake env lean Test/GCChecks.lean` | 54 guards, no errors |
| `scripts/check_axioms.sh` | passed (12,984 declarations) |
| `python3 scripts/check_lemma_map.py` | passed (220 proved rows, 259 signed-off statements, 0 warnings) |
| `python3 scripts/check_imports.py` | passed (409 files) |
| `scripts/ci_local/preflight.sh` | passed |

**Not yet done:**
- **No merge.** Per "Stages", G1a and G1b merge together at a milestone.
- **`scripts/test_adr25_statements.py` is not wired into `scripts/fullsuite.sh`.** That is a change
  to a CI script, and needs the lead's sign-off.

## Build record: G1b (2026-11-13)

**Branch:** `gc-g1a` (the same worktree as G1a, `~/scratch/wt-gc-g1a`; G1a and G1b merge together).
Stage G1b per "Stages": S3, S4 (the prototype's lemmas ported, plus the glue) and S5. No stop
trigger fired, and no signed-off statement needed a change (T2).

**Built:**
- **`Risch/GC/Round2.lean` (470 lines):** the prototype's abstract lemmas, ported unchanged in
  substance.
  - The Round-2 lemma (`Round2.le_of_hyp`) and the discriminant bound
    (`DiscBound.discr_smul_mem_span`).
  - The radical lemma (`TraceRad.trace_mem_of_pow_mem`).
  - The bridges: `smith_traceRad` in the v2 form (no `Ui`, no `δ`), `inj_of_psi` and
    `prod_mem_of_gen`.
  - The local assembly `Maximal.mem_of_local`. It derives `p^e S_p ⊆ O` from `disc = a·w`,
    `a·a₂ = pᵉ` and `al′·w + be′·p = 1`.
- **`Risch/GC/OrderGlue.lean` (328 lines):** coordinate lists against Mathlib.
  - `toPolyY`, `yval` and `yreduce` (reduction by `f` is evaluation at `y`).
  - Square and rectangular list matrices (`toMat`, `toMatR`), with products, `meq`, `mid`, and
    `mdet` as `Matrix.det`.
- **`Risch/GC/Maximal.lean` (1,012 lines):** `checkMaxAt` read in `FF C`.
  - **The order:**
    - (c0) and (c1) give the products and `1` (`OrderFacts`);
    - `det N ≠ 0` gives independence over `ℚ(x)`;
    - the span is a subalgebra `ord`, with bases `bO` over `ℚ[x]` and `bK` over `ℚ(x)`;
    - traces, and `discr = κ(mdet T)`.
  - **(c2)–(c5)** (`CertFacts`):
    - the trace radical in coordinates;
    - the Smith inclusion into the span of `G_l = Σ_r V_rl h_l b_r`;
    - `(p)` radical from `s p + t p′ = 1`;
    - (c4) through digit codes (`codeOf`), giving `hk`;
    - (c5) giving `hinj`: `b_m G_j` from `Cw`, the `G_l` independent (`Vi V = 1`, `h_l ≠ 0`), and
      `inj_of_psi`.
  - **S3, `mem_span_of_checkMaxAt`:** `Maximal.mem_of_local`, applied to these.
  - **S4, `span_eq_integralClosure`:** S3 with `w` a nonzero constant. Every integral `z` has
    `disc·z` in the span, hence `pᵉz`.
- **`Risch/GC/Infinity.lean` (253 lines):** S5.
  - `σ : x ↦ 1/x` is `Risch.G0.substRF`. It is stated over a generic field, to avoid the two
    `Algebra ℚ (RatFunc ℚ)` instances.
  - Coefficient reversal: `ι (recip a k) = xᵏ σ(ι a)` for `deg a ≤ k`. The bound
    `deg aᵢ ≤ (n − i)E` comes from `infExp`.
  - The identity `f∞ = C(x^{nE}) · (f^σ).comp (C(x^{−E}) W)`.
  - **`irreducible_atInf`:** `mapEquiv σ`, then `algEquivCMulXAddC`, then a unit factor.
  - **`atInf_equiv`:** `AdjoinRoot.lift` in both directions, inverse on `of` and `root`.
- **`Risch.lean`:** imports the four new modules.
- **`Test/Adr25Statements.lean`:** adds S3, S4 and S5 (both theorems), verbatim from
  Appendix A, each with `type_of%` `rfl` and `#same_binders`.
  - **The negative control** (`scripts/test_adr25_statements.py`) adds 8 perturbations: S3 without
    `hz`; S3 without `hk`; S3 with `z` implicit; S4 from `checkMaxAt`; S4 as `≤`; S5 over `ℚ[t]`;
    S5 with `x ↦ t`; S5 with `E + 1`.
  - It passed: 2 positive and 14 negative controls.
- **The lemma map:**
  - RISCH-162 now names S3–S5.
  - New row RISCH-164: the Round-2 local core. The Pohst–Zassenhaus/Cohen attribution stays
    *unverified*.
  - RISCH-163: see the next item.
- **The Rabin citation (the lead: "verify … against a source if available"):** only partly
  verifiable.
  - **Rabin's paper is not available locally,** so the statement of the test stays *unverified*.
  - **Checked against the page images of Geddes–Czapor–Labahn (local copy):**
    - the fact the proof rests on (`x^(q^r) − x` is the product of the monic irreducibles of
      degree dividing `r`; Thm 8.14, p. 368);
    - the reference (M. O. Rabin, "Probabilistic Algorithms in Finite Fields", *SIAM J.
      Computing* 9 (1980), pp. 273–280; Ch. 8 references, no. 16, p. 388).
  - GCL does not state the test itself. The Lean proof uses Mathlib's
    `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, not either source.

**Lines:** 2,063 Lean in `Risch/` (estimate 1,100–2,500; T6's cap 3,750), plus 42 lines of tests
and 32 of Python. G1a+G1b total: 2,673 (estimate 1,600–3,700).

**Checks run** (from `~/scratch/wt-gc-g1a`, at `5aade28`):

| check | result |
|---|---|
| `lake build` | green (3,529 jobs) |
| `#print axioms` on S3, S4, `irreducible_atInf`, `atInf_equiv` | `propext`, `Classical.choice`, `Quot.sound` |
| `lake env lean Test/Adr25Statements.lean` | no errors |
| `python3 scripts/test_adr25_statements.py` | passed (2 positive, 14 negative) |
| `lake env lean Test/GCChecks.lean` | 54 guards, no errors (7.6 s) |
| `scripts/check_axioms.sh` | passed (13,260 declarations) |
| `python3 scripts/check_lemma_map.py` | passed (221 proved rows, 263 signed-off statements, 0 warnings) |
| `python3 scripts/check_imports.py` | passed (413 files) |
| `scripts/ci_local/preflight.sh` | passed |
| `scripts/fullsuite.sh` | **FAILED, one step (`tests`)**: `Test/M2ISplit364.lean` and `Test/M2ISplit368.lean` timed out at their 300 s limits (TIMED tier). Every other step passed, `adr25 statements negative control` included. 1-minute load 14.7 at the start of the tests step (the owner's Ollama server at about 340 % CPU) |

**The full-suite failure is timing only, and not from this branch.**
- Both files import `Risch.M2I.Run`, which does not depend on `Risch/GC`. The branch changes
  neither file nor `run_tests.py`.
- ADR 0018 F8 records them as load-sensitive: 185.5 s and 192.8 s alone on a quiet machine, and
  already timed out once under load.
- **The diagnostic re-run,** alone under the gate lock at load about 12: `M2ISplit364` passed in
  508 s (3.26 GB), about 2.7× its quiet time. `M2ISplit368` did not finish within the remaining
  limit.
- **So no merge yet:** the lead required a full suite before the milestone merge. It waits for a
  re-run of `scripts/fullsuite.sh` on a quiet machine.

**Incidents:**
- **The backup branch was overwritten for about a minute.** A backup push to
  `spike/general-curves` was written as a force-push of `gc-g1a`. That branch keeps its own
  history of scratch copies. The push replaced its head `6bb2a36` with `gc-g1a`'s `ba2dcc1`.
  - It was noticed at once, and `6bb2a36` was force-pushed back (verified:
    `origin/spike/general-curves` is `6bb2a36` again).
  - The backup was then made the usual way, by copying into its worktree
    (`~/scratch/wt-spike-general`, commit `3a75b73`).
  - Nothing was lost.

**Noticed, not changed** (a trust-base script; rule "Checker scripts"):
`scripts/test_adr25_statements.py` names its scratch directory `test_adr23_statements-XXXX`.
The prefix was copied from ADR 0023's script. Cosmetic: the directory is per-run and removed on a
pass.

## Build record: G2a (2026-11-14)

**Branch:** `gc-g2` (worktree `~/scratch/wt-gc-g2`, from `gc-g1a` `7a7e901`; taken over on
2026-11-14 from the previous higher-genus session). Stage G2a per "Stages": E6–E8 and S6. No stop
trigger fired, and no signed-off statement needed a change (T2).

**Built:**
- **`Risch/GC/Places/Defs.lean` (183 lines):** G2-E6 to G2-E8 verbatim from Appendix A. A script
  (`~/scratch/adr25/g2/verbatim.py`) checked that the three G2 blocks of Appendix A are substrings of
  the file; its negative control (one perturbed conjunct, `1 ≤ w.e` → `0 ≤ w.e`) FAILED as intended.
- **`Test/GCChecks.lean`:** now all of Appendix B (97 guards; G1a had ported the 54 G1 guards), with
  the one change G1a made (`Fact (Nat.Prime 7)` by `decide`). No errors, 5.0 s, 3.66 GB peak. Two
  inverted guards appended to a scratch copy both fail.
- **`Risch/GC/Places/Hensel.lean` (139 lines):** Hensel's lemma without monicity (review M-3). The
  pinned Mathlib does have `IsAdicComplete (span {X}) (PowerSeries R)`
  (`RingTheory/AdicCompletion/Completeness.lean`), contrary to v2's "no instance was found", and
  the Newton proof of `IsAdicComplete.henselianRing` never uses its monicity hypothesis. So
  `exists_isRoot_of_isAdicComplete` is that proof copied without the hypothesis, and
  `PowerSeries.exists_root_hensel` is the `K⟦t⟧` case. T4's 700-line cap for this lemma is far off.
- **`Risch/GC/Places/Series.lean` (312 lines):** the checker's truncated series read in `K⟦t⟧`,
  `K = ℚ[z]/(μ)`. `ev` (the residue map; `nred` does not change it), `Approx`/`ZApprox` (the first `T`
  coefficients agree), and each computable operation against its ring operation. `zapprox_G`:
  `PlaceW.G C w T` approximates `f(x(t), Y_N(t) + t^N Z)` to order `T`.
- **`Risch/GC/Places/Expansion.lean` (259 lines): S6, `exists_expansion`.** `F = f(x(t), Y_N + t^N Z)`
  is `t^M F̃`; `F̃ mod t` is the computed `h`; Hensel gives `Z(t)`; `x(t)` is transcendental (`c ≠ 0`,
  `e ≥ 1`), so `RatFunc.liftRingHom` and `AdjoinRoot.lift` give `ε`, with `IsExpansion`. The `π`,
  uniformizer and residue-generator conjuncts are not used (they are S7's). The two `Algebra ℚ`
  instances on `K⟦t⟧` (from `AdjoinRoot` and from the field) meet once, bridged by `Subsingleton`
  of ring homs out of `ℚ`.
- **`Test/Adr25Statements.lean`:** S6 verbatim (script-checked against Appendix A, as is the
  library's statement), with `type_of%` `rfl` and `#same_binders`.
  - **`scripts/test_adr25_statements.py`, a trust-base script, gains 3 entries** (no logic change;
    the lead approved this pattern for S6–S9 on 2026-11-14): S6 without the place check, with a
    weaker conclusion, with `π` implicit. It passed: 2 positive and 17 negative controls.
- **The lemma map:** RISCH-162 gains S6; new row RISCH-165 (the non-monic Hensel lemma, Mathlib's
  proof).

**Lines:** 893 Lean in `Risch/GC/Places/` (estimate 800–1,900; T6's cap 2,850), of which about 90
are Mathlib's Newton proof.

**Checks run** (from `~/scratch/wt-gc-g2`, at `52bdff5`):

| check | result |
|---|---|
| `lake build` | green (3,533 jobs) |
| `#print axioms Risch.GC.exists_expansion` (and the two Hensel lemmas) | `propext`, `Classical.choice`, `Quot.sound` |
| `lake env lean Test/Adr25Statements.lean` | no errors |
| `python3 scripts/test_adr25_statements.py` | passed (2 positive, 17 negative) |
| `lake env lean Test/GCChecks.lean` | 97 guards, no errors (5.0 s, 3.66 GB) |
| `scripts/check_axioms.sh` | passed (13,403 declarations) |
| `python3 scripts/check_lemma_map.py` | passed (222 proved rows, 264 signed-off statements, 0 warnings) |
| `python3 scripts/check_imports.py` | passed (417 files) |
| `scripts/ci_local/preflight.sh` | passed |

**Not yet done:** no merge or gate. G2a and G2b merge together at the milestone, after `gc-g1a` is
on `main` (the main session is merging it).

## Build record: G2b (2026-11-14)

**Branch:** `gc-g2` (the same worktree as G2a, `~/scratch/wt-gc-g2`; G2a and G2b merge together).
Stage G2b per "Stages": S7, S8, S9. No stop trigger fired, and no signed-off statement needed a
change (T2). In particular, S9's argument needed none: `OC` is the integral closure whatever the
basis is, so only the integrality of the witnessed elements depends on `B` (review N-4).

**Built:**
- **`Risch/GC/Places/Valuation.lean` (236 lines): the place of an expansion.**
  - `OC C` is Dedekind, finite and free over `ℚ[x]`, of rank `[FF C : ℚ(x)]`
    (`integralClosure.isDedekindDomain`, `IsIntegralClosure.finite`, `.module_free`, `.rank`).
  - For `ε : FF C → K((t))` sending `ℚ[x]` into `K⟦t⟧`, integral elements go to `K⟦t⟧` (`K⟦t⟧` is
    integrally closed), so `ε` restricts to `σ : O → K⟦t⟧`, and `P = σ⁻¹(t)` is prime; it is maximal
    once it holds a nonzero element of `ℚ[x]`.
  - **The valuation identity** (G2-E8, `isPlaceValuation_of_uniformizer`): with some `u ∈ O` of
    `t`-order exactly 1, `z ∈ Pᵏ ⟺ tᵏ ∣ σ(z)`. Our proof: `(u) = P·J` with `J ⊄ P` (else
    `u ∈ P²`, of order `≥ 2`); `s ∈ J \ P`; `sz = uz'`; induction on `k`, with `Pᵏ` primary. It
    needs no localization and no DVR theory.
- **`Risch/GC/Places/Elem.lean` (164 lines):** the checker's element series. The element with
  coordinates `u` times `D = Π denⱼ` is `yval(numPoly)` (`vecL_mul_den`). The numerator series is
  exact to precision `N` (`y` truncated at `N` terms), the denominator series to `T`. `sord` reads
  off `t`-orders (`sord_approx`).
- **`Risch/GC/Places/Place.lean` (260 lines):** a passing witness read through `σ`, for **any** `ε`
  with `IsExpansion` (so S7–S9 do not depend on how S6 built it). `σ(z_u)·ρ(D) = Σᵢ ρ(numᵢ) σ(y)ⁱ`.
  From the check's conjuncts: the uniformizer has order exactly 1, the residue generator has value
  `θ`, and the separators put `z_u` in `P` or outside it.
- **`Risch/GC/Places/Ideal.lean` (333 lines): S7, `place_ideal`.**
  - `π(α) = 0` (the check), and `π′(α) ≠ 0`, because `π` is irreducible over `ℚ`, hence separable.
    So `ρ(π) = π′(α)·c·tᵉ + O(t^{2e})` has order exactly `e` (`Polynomial.binomExpansion`).
  - `P` is maximal and lies over `(π)`. Its ramification index is `e`, by
    `Ideal.ramificationIdx'_spec` and `ramificationIdx'_eq_ramificationIdx` (Dedekind).
  - `O/P ≅ ℚ(θ)` through `z ↦ σ(z)(0)`, which is onto by the residue generator. So, by the tower law
    over `ℚ[x]/(π)`, the inertia degree is `deg μ / deg π`.
  - `place_ideal_of_checkMaxAt` needs only `checkMaxAt`, and S7 is it applied to `checkMax`.
- **`Risch/GC/Places/Fibre.lean` (289 lines): S8, `fibre_complete`, and S9,
  `fibre_complete_atInf`.**
  - Each place gets S7's ideal. The separators make the ideals distinct.
  - The check's `Σ eᵢfᵢ = n`, against `Ideal.sum_ramification_inertia_eq_finrank` (with `e_Q`,
    `f_Q ≥ 1`: `ramificationIdx_pos`, `inertiaDeg_pos`), leaves no other prime over `(π)`.
  - S9 is the same on `C.atInf` with `checkMaxAt`, S5's `φ`, and `ε(φ x)·xSeries = 1`.
- **`Test/Adr25Statements.lean`:** S7, S8 and S9 verbatim (script-checked against Appendix A, as are
  the library's statements), with `type_of%` `rfl` and `#same_binders`.
  - **`scripts/test_adr25_statements.py`, a trust-base script, gains 11 entries** (no logic change;
    the lead approved the pattern for S6–S9 on 2026-11-14).
    - S7: without `hB`, with `e + 1`, without the valuation clause, with `π` implicit.
    - S8: without injectivity, without completeness, from `checkMaxAt`, with `fw` implicit.
    - S9: without `hπ`, with `x ↦ t`, with `deg μ + 1`.
  - **One existing entry's pattern was lengthened, not its perturbation:** "S5 with x ↦ t" now
    matches from `∃ φ : FF C ≃+* FF C.atInf,`. S9's text contains the old pattern too, and the
    script requires exactly one occurrence. **Flagged for the lead.**
  - The script passed: 2 positive and 28 negative controls.
- **The lemma map:** RISCH-162 gains S7–S9; new row RISCH-166 (the place of an expansion and the
  valuation identity, our own proof).

**Lines:** 1,286 Lean in G2b (estimate 2,400–4,800; T6's cap 7,200). The valuation ↔ maximal-ideal
bridge (T4's cap 2,500) is about 1,000 lines over `Valuation`, `Elem`, `Place` and `Ideal`. G2 in
all: 2,179 (estimate 3,200–6,700).

**Observations** (no statement change; for the lead):
- **S9's `hp : mc.p = pX` is not used.** The proof needs only that `B` passes `checkMaxAt` at some
  `p`, which makes the witnessed elements integral. Likewise S7 and S8 use `checkMax` only through
  `checkMaxAt`. This is the sign-off review's N-4, now machine-checked. A weaker variant can be added
  at G3 if the kernel cost of `checkMax` matters.
- **The proofs use the conjuncts the mutation table argued redundant:**
  - `1 ≤ e` (M29) and `c` invertible (M31);
  - the uniformizer's `o + 1 < N` (R-X1);
  - the residue generator's `o < N` (R-X5);
  - the separators' precision conditions (R-X2, R-X3).

  This is consistent with keeping them as "defensive" (sign-off M-1′). It also means the
  equivalence arguments for those mutants remain unchecked by the proofs.

**Checks run** (from `~/scratch/wt-gc-g2`, at the commits above):

| check | result |
|---|---|
| `lake build` | green (3,601 jobs) |
| `#print axioms` on S6, S7, S8, S9 | `propext`, `Classical.choice`, `Quot.sound` |
| `lake env lean Test/Adr25Statements.lean` | no errors (2.1 s, 3.70 GB) |
| `python3 scripts/test_adr25_statements.py` | passed (2 positive, 28 negative) |
| `lake env lean Test/GCChecks.lean` | 97 guards, no errors (4.4 s, 3.72 GB) |
| `scripts/check_axioms.sh` | passed (13,514 declarations) |
| `python3 scripts/check_lemma_map.py` | passed (223 proved rows, 267 signed-off statements, 0 warnings) |
| `python3 scripts/check_imports.py` | passed (422 files) |
| `scripts/ci_local/preflight.sh` | passed |
| `scripts/fullsuite.sh` | passed on `6d530f0` (`main` at `26a2057` merged): tests fail=0 (293 parallel, 12 timed; max peak RSS 13,854 MB), every statement check's negative controls, array timing, both mutation tests |

**Merge (2026-11-14).** `gc-g1a` landed on `main` (`4196307`, record `1548e4d`); `main` was merged
into `gc-g2` (`6d530f0`, clean) and the full suite passed there (table above). `main` then moved by
code (`changegen`, `9d667c2`), so it was merged in again (`c3a784b`, clean; `lake build` green,
3,602 jobs; preflight passed). The full suite was not re-run on `c3a784b`; the gate's local CI covers
the exact merge result. `scripts/ci_local/gate_merge.sh gc-g2`: local CI **passed** on the merge
`e4f0631` (0 h 34 m; `Busy: yes`, mean 3.0 / max 5.9 busy cores of 32; container peak 18.6 GB),
pushed with its record as `cdec862` (`notes/ci-runs/e4f0631c82b7c6566ef55846e259e5e04ec3c65d.md`).
G2a+G2b are on `main`.

## Amendment after G2 (lead, 2026-11-14)

The lead signed off three items on G2's build record.

- **S9 (`fibre_complete_atInf`) drops `hp : mc.p = pX` (v3).** The proof never used it: a passing
  `checkMaxAt C.atInf B mc` and `fw.π = pX` suffice. Dropping a hypothesis strengthens the
  statement. Appendix A keeps the text as accepted on 2026-11-13; the signed-off S9 is now that text
  without `(hp : mc.p = pX)`.
  - Changed: `Risch/GC/Places/Fibre.lean` (the statement and its docstring) and
    `Test/Adr25Statements.lean` (the copy and its call).
  - `scripts/test_adr25_statements.py` (entries only, no logic change): the "S9 without the fibre
    being `t`" pattern now starts at `hB`, and a new control, "S9 with `hp` restored", must fail. It
    does, so the check pins the amended statement, not the old one.
- **The lengthened "S5 with x ↦ t" pattern** in `scripts/test_adr25_statements.py` (G2b's flag) is
  signed off: pattern only, no logic change.
- **The redundancy arguments remain arguments.** Sign-off M-1′ kept several conjuncts of the
  checks as "defensive", arguing they follow from the others:
  - `1 ≤ e` (M29) and `c` invertible (M31);
  - the uniformizer's `o + 1 < N` (R-X1);
  - the residue generator's `o < N` (R-X5);
  - the separators' precision conditions (R-X2, R-X3).

  G2's proofs use these conjuncts directly. So the arguments that the corresponding mutants are
  equivalent are still unchecked by any proof. They stay arguments, not proved facts.

**Checks run** (from `~/scratch/wt-gc-s9`):

| check | result |
|---|---|
| `lake build` | green (3,605 jobs) |
| `lake env lean Test/Adr25Statements.lean` | no errors (2.2 s, 3.81 GB) |
| `python3 scripts/test_adr25_statements.py` | passed (2 positive, 29 negative) |
| `scripts/check_axioms.sh` | passed (13,731 declarations) |
| `python3 scripts/check_lemma_map.py` | passed (224 proved rows, 298 signed-off statements, 0 warnings) |
| `scripts/ci_local/preflight.sh` | passed |

## Amendment 2: `checkIrrZ` beside `checkIrrQ` in the place check (ADR 0033 N3; lead, 2026-11-15)

**Status: drafting, under review with ADR 0033 draft v1** (`notes/decisions/0033-number-fields.md`,
branch `numfield-adr`). Recorded here at the lead's instruction (2026-11-15, answer 1 to ADR 0033
v1): the change is to this ADR's G2-E6.
- Proposed by the ADR 0033 session.
- Coordinated with the general-curves session, which owns ADRs 0025 and 0029.
- Built in ADR 0033's stage N3, after N1 (the certificate's soundness).

**Why.** "The irreducibility certificate's reach" above: `checkIrrQ` cannot certify a `π` or `μ`
whose Galois group has no `n`-cycle. Examples:
- `z⁴ + 1` at `x⁴ + y⁴ = 1`'s place at infinity (ADR 0029's T8);
- `y⁴ + xy + 1` and `y⁴ − 16y² + 4 + xy` over `x = 0` (v2's M-2);
- the Picard curve's fibre over `x⁴ + 1` (recorded refused in ADR 0032 draft v1).

ADR 0033's `checkIrrZ` (degree patterns plus Zassenhaus recombination) certifies all of them.

**The change** (Lean text: ADR 0033 Appendix A, namespace `Draft33`).
- **New, P1:** `checkIrrQZ g c z := checkIrrQ g c || (match z with | some z => checkIrrZ g z | none => false)`.
- **G2-E6, amended:**
  - `PlaceW` gains two fields `πZ μZ : Option Risch.NumField.ZCert := none`;
  - `checkPlace` uses `checkIrrQZ π w.πIrr w.πZ && checkIrrQZ w.μ w.μIrr w.μZ` in place of
    `checkIrrQ π w.πIrr && checkIrrQ w.μ w.μIrr`.
  - Every other conjunct is verbatim.
- **G2-E7:** text unchanged.
- **The proof-side structure `PlaceCheck`** (`Risch/GC/Places/Ideal.lean`): its fields `πIrr`,
  `μIrr` are restated with `checkIrrQZ`.
- **Producers** (the lead, answer 2): `πZ`/`μZ` are emitted only where the single-prime
  certificate fails.

**What does not change.**
- `checkIrrQ` (G1-E2) and S1/S2.
- The text of S6–S9 here, and of ADR 0029's statements. `Test/Adr25Statements.lean` and
  `Test/Adr29Statements.lean` compile unchanged on the trial branch.
- Which existing witnesses pass. With `πZ = μZ = none`, the amended checks equal the old ones
  (ADR 0033's S3b, S3d). This is machine-checked by 50 equality guards, one per
  `checkPlace`/`checkFibre` occurrence in the guards of `Test/GCChecks.lean` and
  `Test/Adr29Checks.lean`, forgeries included (ADR 0033 v2, review M-1).

**Cost** (ADR 0033's trial refactor, branch `numfield-trial`, not for merge):
- 66 changed proof lines in 11 GC files, all renames to `irreducible_of_checkIrrQZ` /
  `monic_of_checkIrrQZ`.
- `lake build` green; the GC tests pass.
- `test_adr25_statements.py`: 2 positive, 29 negative. `test_adr29_statements.py`: 2 positive,
  34 negative.
- On `x⁴ + y⁴ = 1`, `checkL` certifies `L(P∞)` with `ℓ = 3 = g`.

**Sign-off and build:** with ADR 0033 (its N3 stage and checklist). This section is updated with
the build record.

## Source check: Cohen, the Round-2 criterion (2026-12-15)

The lead added Cohen's *A Course in Computational Algebraic Number Theory* (GTM 138, Springer 1993,
the softcover reprint) to `~/sources-local/` and asked for this ADR's citation to be checked against
the text. The check used the page images, with the OCR text layer for searching only. The book is
recorded in `sources/SOURCES.md`.

- **What Cohen states** (§6.1.1 "The Pohst-Zassenhaus Theorem", pp. 297–299):
  - Definition 6.1.1 (p. 297): `O` is *p-maximal* if `[ℤ_K : O]` is not divisible by `p`. The *p-radical* is
    `I_p = {x ∈ O | ∃ m ≥ 1, xᵐ ∈ pO}`.
  - Proposition 6.1.2 (p. 298):
    - `I_p` is an ideal;
    - it is the product of the primes of `O` above `p`;
    - `I_pᵐ ⊆ pO` for some `m`.
  - **Theorem 6.1.3** (p. 298; proof pp. 298–299, its final part credited to D. Bernardi): let `O` be an order in
    a number field `K`, `p` a prime, and `O' = {x ∈ K | x·I_p ⊆ I_p}`. Then:
    - either `O' = O`, and then `O` is p-maximal;
    - or `O' ⊋ O`, and `p ∣ [O' : O] ∣ pⁿ`.
- **The ADR's wording "O is p-maximal iff (I_p : I_p) = O"** follows from Theorem 6.1.3 but is not printed
  as an iff:
  - one direction is the theorem's first case;
  - for the other, `O' ≠ O` gives `p ∣ [O' : O]`, and `[O' : O]` divides `[ℤ_K : O]` because `O'` is an order
    (shown in the proof), so `O` is not p-maximal.
- **How it relates to what we use (RISCH-164, S3):**
  - **Setting.** Cohen works over `ℤ` in a number field. We work over an integrally closed `A` (`ℚ[x]`) in a
    function field.
  - **The radical.** Cohen's `I_p` is the radical of `pO`. Our checks use the trace radical, which equals it on
    the checked data by the radical lemma together with (c4) (the S3 bridges, `smith_traceRad`).
  - **The form of the condition.** Our `o·I ⊆ p·I ⇒ o ∈ pO` (for `o ∈ O`) is `O' = O` restricted to
    `O' ⊆ (1/p)·O`, which Cohen's proof gives (`x ∈ O'` implies `xp ∈ I_p ⊆ O`).
- **Status:**
  - The criterion's attribution and its ℤ statement are now **verified** (Cohen, Theorem 6.1.3, p. 298).
  - The direction the library uses is still our own proof, over `A`.
  - The converse over `ℚ[x]` (the existence of certificates, "Totality" above) is not taken from Cohen,
    who proves only the ℤ case. See the next item.
  - The Pohst–Zassenhaus attribution was not checked in their own book.
  - The "unverified, not read" wording of the G1b build record is kept as history.
- **Lemma-map row RISCH-164 updated** (2026-12-16, with ADR 0065 amendment F's build, the next gated merge): its
  source cell now cites Cohen's Theorem 6.1.3, p. 298 (checked, ℤ form; background only) and says Pohst–Zassenhaus
  was not checked. Until then it said "Cohen, GTM 138: *unverified*, not read".
- **Totality rests on the Lean proofs; Cohen is background only** (the lead, 2026-12-15: check whether any
  Lean theorem depends on the `ℚ[x]` converse, or whether proved results cover totality). Checked on `main`
  (merge `05b9d446`), by reading the statements and searching `Risch/`:
  - **The totality is proved.** It is ADR 0065 C1's signed-off statements, `proved` in the lemma map and
    checked verbatim by `Test/Adr65Statements.lean`:
    - `Risch.GC.R2.round2_total` (RISCH-0065-1): for `[CharZero K]`, a valid curve (`2 ≤ C.n`,
      `C.low.length = C.n`) with nonzero power-basis discriminant, the finite run returns `(B, c)` with
      `checkMax C B c = true`;
    - `round2_total_at`: the same at infinity, `checkMaxAt` on `C.atInf`;
    - `Risch.GC.R2.absIrrDecide_complete` (RISCH-0065-5): an absolutely irreducible input is accepted with a
      certificate that passes `checkAccept`.
    Together with `checkMax`'s soundness (RISCH-164, and RISCH-0065-2 without irreducibility), this is the
    `ℚ[x]` statement "certificates exist for every maximal order" that this ADR cited. It holds on that
    domain: characteristic 0, nonzero discriminants. Curves with a zero discriminant are refused at Step 0,
    as before.
  - **No Lean theorem assumes the converse.**
    - No `Risch/` statement takes the existence of a passing `checkMax` certificate as a hypothesis (a search
      for hypotheses of the form `∃ … checkMax …` found none).
    - The users of certificate existence obtain it from `round2_total`: `R2Complete.absIrrDecide_rounds`,
      `C2/SupportC2`, `C3/Val`, `C4/ResInf`.
    - No Lean file cites Cohen or Pohst–Zassenhaus for Round 2.
  - **So the citation is background.** Cohen's Theorem 6.1.3 (verified, p. 298) is the source of the idea and
    the ℤ analogue. Neither the totality claim nor any proof depends on it.
