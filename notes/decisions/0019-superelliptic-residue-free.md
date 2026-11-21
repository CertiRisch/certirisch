# ADR 0019: residue-free integrands on superelliptic curves `yⁿ = T(x)`, `n ≥ 3`

Status: **built (S1–S4, 2026-11-11; see "Build")**; signed off as draft v2 (lead, 2026-11-11: the review's fixes, no definition or
statement changed; see "Review and sign-off"). Draft v1 (2026-11-10, `1e461ef`) was reviewed in
`notes/reviews/2026-11-11-adr19.md`. Branch `adr19-superelliptic`. Lean draft: Appendix A
(`~/scratch/adr19/Draft.lean`, verbatim; compiles; H1′a proved, the other 12 statements `sorry`).
Tests: Appendix B (62 guards and 3 statement-level controls, all pass). Follows the scoping note
`notes/research/superelliptic-scope.md` (cited **scope note**; approved by the lead 2026-11-10 with
decisions 1–4 as recommended) and ADR 0011 (stage 2a, built). Everything marked *our reading* is
this session's interpretation, not a statement of a source.

**Amended by** `0019-amendment-F-full-certificate.md` (amendment F, signed off 2026-11-20): E7′'s
`integral` identity integrates the `y⁰` component `a₀` by ADR 0011 amendment A's `baseInt`; E7′
takes `[CharZero C]`; H8′'s text is unchanged.

## Summary

- **What it answers.** Integrands `Σ_{k<n} a_k(x)·y^k` on `yⁿ = T(x)`, with `n ≥ 3` and
  `T ∈ ℚ[x]` squarefree of degree `≥ 2` (genus `≥ 1`). Each component `a_k·y^k`, `k = 1 … n−1`, is
  decided separately:
  - `integral` when every component has a checked algebraic antiderivative;
  - `notElementary` when some component is residue-free and has none.

  The rational component `a₀` is carried, not integrated, as stage 2a's even part.
- **How.** An untrusted producer supplies witnesses: a Bézout pair, and per component a Hermite
  part and a solution or inconsistency vector. The run computes everything else from the input:
  1. `c_k = (a_k − (h_k′ + (k/n)·h_k·T′/T))·T` must be a polynomial (no finite residues);
  2. the system `n·T·b′ + k·T′·b = n·c_k` with `deg b ≤ deg c_k + 1 − deg T`;
  3. a refutation also needs `n ∤ k·deg T`, so that there are no residues at infinity, by
     ramification. **No residue is ever computed** (the lead's decision 1).
- **The new mathematics** (scope note §2–§4):
  - **H4′, the eigen-splitting**: an integrand is elementary iff every component is. Proved with
    `y ↦ ζ·y`; `ζ_n` is in every realization's algebraically closed constants.
  - **H5′, residue-free Liouville on `yⁿ = T`**: ADR 0011's H5 proof on a uniform family of
    expansions, `x = α + tⁿ` and `x = t^{−n}`.
  - **H6′**: ADR 0011's H6 with `(2, 1, P)` replaced by `(n, k, T)`.
  - **H1′a, irreducibility of `Yⁿ − T` for every `n`** (composite `n` included): by Eisenstein at
    an irreducible factor of the squarefree `T`, then Gauss's lemma. Mathlib covers prime and odd
    `n` only, and `n = 4` is 58 of the 80 answers.
- **Corpus impact** (untrusted prototype `notes/research/superelliptic-proto.py`, run 2026-11-10):
  **80 answers, 15 `integral` and 65 `notElementary`, 0 differences from Rubi.**
  - The 65 are proved where Rubi's special-function answers only presume it.
  - The other 2 of the scope note's 82 are both `integral` entries with a branch-sensitive
    radicand `1 + 1/x²`; the front end refuses them (decision 2).
  - The lead's brief says "17 integral, 63 notElementary". The data give 15 and 65: see "Corpus
    impact".
- **Plan.** S1–S4, 2,200–5,500 Lean lines, caps summing to 9 working days after sign-off,
  calendar guess 4–7 days; stop triggers T0–T6.

## Context

- **Scope note** (merged as docs-only; lead, 2026-11-10). Its decisions:
  1. defer the residue at infinity `ρ_k`;
  2. the front end takes the radicand as a polynomial as written (ADR 0011's rule 1);
  3. `inv` for monomials only;
  4. a new directory `Risch/Super/` importing `Risch/Hyp/` and not editing it.

  The lead's (5): this is next on this track.
- **ADR 0011** (stage 2a): the pattern. Its E7 as amended by F3 (the `integral` meaning states
  the antiderivative) and by ADR 0013's F5-gen (the no-generator conjunct) is E7′'s template.
- **Sources** (scope note §0.1, pages read):
  - **Trager pp.49, 54–55** (H5′'s argument, for an arbitrary curve).
  - **Bronstein's tutorial §2.2, pp.14–15 and p.17**: for squarefree `T` the integral basis is
    `{1, y, …, y^{n−1}}` and is normal at infinity; Hermite reduction with respect to it always
    succeeds.
  - **Marchisotto–Zakeri p.304** (Chebyshev's theorem, an independent check only).
  - **Mathlib:** `irreducible_of_eisenstein_criterion`
    (`RingTheory/Polynomial/Eisenstein/Criterion.lean:175`),
    `Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`
    (`RingTheory/Polynomial/GaussLemma.lean:258`), and the names in scope note §0.1. They are found
    by `grep`, with statements read; the draft does not use them yet (statements `sorry`).
    **S1 `#check`s each before use** (rule 1).

## Scope

- **In:**
  - `yⁿ = T` with `n ≥ 3`, and `T ∈ ℚ[x]` squarefree of degree `≥ 2`;
  - a source `XYExpr` in `x`, `y`, whose inverses are of monomials `a·y^k`;
  - components that are residue-free:
    - finite residues are excluded by the Hermite check;
    - residues at infinity are excluded by `n ∤ k·deg T`, for refutations only.
  - Realizations: constants algebraically closed of characteristic 0.
- **Out (refused):**
  - nonzero residues (the superelliptic log part: later, over `ℚ(ζ_n)` and larger fields);
  - refutations of components with `n | k·deg T` (`residueAtInfinity`);
  - `T` not squarefree (Bronstein's basis (11): later);
  - `deg T ≤ 1` (genus 0: G0-Q) and `n ≤ 2` (ADRs 0009–0011, 0016);
  - non-monomial inverses, generators, several radicals.
- **Out (not attempted):** a Lean-executable producer (untrusted Python, as ADR 0011); routing
  through ADR 0017's `routeExpr2` (a follow-up ADR).

## Decisions proposed

1. **Store the integrand in the basis `{1, y, …, y^{n−1}}` and check it against the source**
   (`checkSrcS`, as `checkSrcH`).
2. **Decide components separately** (H4′):
   - **one refuted component suffices** for `notElementary`, whatever the others are (a
     component of an elementary integrand is elementary);
   - **`integral` needs every component.**

   The run takes the first refuted component, in order `k = 1 … n−1`. Its index is computed,
   not supplied.
3. **Witnesses, not instances** (rule 9c):
   - **The producer supplies:** `s`, `t`, and per component `h_k` and `b_k` or `λ_k`.
   - **The run computes from the input and `h_k`:** `c_k`, the columns `LopK(xʲ)`, the right side
     `n·c_k`, the bound, `infFree`, and the refuted index.
   - A missing component witness reads as `⟨0, sol 0⟩` and is checked like any other.
4. **No residue at infinity is computed** (the lead's decision 1):
   - a refutation needs `n ∤ k·deg T`; there the residue vanishes by ramification (scope note
     §3.3);
   - otherwise the component is refused, `residueAtInfinity`.

   `integral` never needs it: the antiderivative is differentiated. **Corpus cost: 0 answers.**
   ADR 0011's `resInfQ`, `checkInf` and H11 have no counterpart. H11′ is not used (numbering
   kept parallel to ADR 0011).
5. **`inv` of monomials only** (the lead's decision 3):
   - `(a·y^k)⁻¹ = (a⁻¹/T)·y^{n−k}`;
   - anything else (`1/(1 + y)`, `0⁻¹`) makes `toS` `none`, so `sourceMismatch`.
6. **The answer type** `SupResult`: `integral`, `notElementary k`, `refused (reason)`, with six
   reasons. There is no `unknown` and no internal error; the run is total.
7. **Places** (S2; scope note §3, *our reading*):
   - one family of expansions `L → C((t))`: `x = α + tⁿ` (every `α ∈ C`) and `x = t^{−n}`, with
     `y` any `n`-th root (Hensel, as `exists_sqrt_ps`);
   - not all are true places, which H5′'s interface does not need;
   - closed under `y ↦ ζ·y`;
   - finite residues of a Hermite-reduced component vanish because its expansions have no
     negative powers;
   - "no poles ⇒ constant" holds by projecting to a component and raising it to the `n`-th power.
8. **Code location** (the lead's decision 4): `Risch/Super/`, importing `Risch/Hyp/` (`Laurent`,
   `Places`' `expand`, `Field`'s `psi`/`iota`, `Bound`'s `combo_order`, `Split`'s `HasLF`), with
   **no edits to `Risch/Hyp/`** (T4).

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| E1′ | `SElt` (`get`, `mono`, `add`, `neg`, `mul`, `supp`, `inv?`, `pow`), `toS` | `Σ u_k·y^k` modulo `yⁿ − T`; a source expression in the basis | the meaning of the stored integrand (H2′) |
| E2′ | `SupInput`, `CompWit`, `SupCert` (`comp`), `ks` | problem data `n, T, src, a`; witnesses `s, t`, per component `h`, `lin` (ADR 0011's `LinWit`) | the problem a headline speaks about; the witness format (rule 9c) |
| E3′ | `checkCurve`, `checkSrcS`, `crK`, `LopK`, `degBoundK`, `checkLinK`, `infFree` | the checks (ADR 0011's `D0`, `isPoly`, `pdeg`, `pcoeff`, `xpow`, `LinWit.solVal` reused) | certificate language (checkers) |
| E4′ | `SupRefuse`, `CompV`, `compV`, `firstRefusal`, `SupResult` | per-component verdicts; the answer type | the answer type of a headline |
| E5′ | `rischSup` | the run, for any producer | the headlines are about it |
| E6′ | `SupRealization`, `SupRealization.srcVal`, `SupRealization.antideriv` | `L ⊇ C`, `x′ = 1`, `yⁿ = T(x)`, constants `C`, `L = C(x, y)`; the certificate's antiderivative `Σ (h_k + b_k)·y^k` | the meaning of the problem |
| E7′ | `SupResult.Holds` | `integral`: no generator and `srcVal = a₀ + (antideriv)′`; `notElementary`: no generator and no elementary integral with any constants; refusals claim nothing | the meaning of answers |

**Sanity tests** (Appendix B; CLAUDE.md "When proposing a definition"):
- **E1′.** `y⁴ = T`, `y⁵ = T·y`, `1/y = y³/T`, `1/y² = y/T` (on `n = 3`), `y·y⁻¹ = 1`. Refused:
  `(1 + y)⁻¹`, `(y − y)⁻¹`, a generator.
- **E3′.**
  - `checkCurve` passes `3x² + 2`, `x³ + 1`, `x² + 1` and `x² + 6x` with their Bézout pairs.
  - It refuses a wrong pair, `n ∈ {0, 1, 2}`, `T` constant, `T = 0`, `deg T = 1`, `x²(x + 1)`
    (including with the genuine identity `(1/T)·T + 0·T′ = 1`, whose `s` is not a polynomial),
    and `1/x³`.
  - `infFree` is true at `(4, 3x²+2, k=3)` and `(3, x²+1, k=2)`, false at `(4, 3x²+2, k=2)` and
    `(3, x³+1, k=1)`.
- **E5′.** Every exit is reached by an honest input and by a forgery (below).
- **E6′.** Non-vacuity is H10′, a statement.
- **E7′.** A source with a generator is refused (`sourceMismatch`), so no answer is claimed about
  it.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| **H1′a** | `irreducible_X_pow_sub_of_squarefree` | **for any field `K`, `n ≥ 1`, and `T ∈ K[x]` squarefree of positive degree, `Yⁿ − T` is irreducible over `K(x)`** (composite `n` included) |
| H1′ | `checkCurve_irreducible` | a checked curve: `n ≥ 3`; `T` squarefree over every field of characteristic 0, `deg ≥ 2`; `Yⁿ − T` irreducible over `K(x)` |
| H2′ | `toS_sound` | on a checked curve, a source's value is `Σ_{k<n} ev(u_k)·y^k` |
| H3′ | `SupRealization.deriv` | `ev` intertwines `d/dx`; `y′ = (T′/(nT))·y` |
| **H4′** | `hasElementaryIntegral_comp_iff` | `Σ a_k·y^k` has an elementary integral iff every component `k = 1 … n−1` has one; with and without new constants |
| **H5′** | `residueFree_algebraic` | **residue-free Liouville on `yⁿ = T`**: for a polynomial `cp` and `k ∈ ks` with `n ∤ k·deg T`, if `(cp/T)·y^k` has an elementary integral (new constants allowed), it has an antiderivative in `L` |
| H6′ | `antideriv_poly_bound` | if `v′ = (cp/T)·y^k`, then `v = a + b(x)·y^k` with `a ∈ C`, `b ∈ C[x]`, `n·T·b′ + k·T′·b = n·cp`, `deg b ≤ deg cp + 1 − deg T` |
| H7′ | `checkLinK_incons_sound` | on a checked curve, an accepted `λ` for component `k` excludes every such `b` over `C` |
| H8′ | `rischSup_sound` | every answer holds in every realization, for every producer |
| H8″ | `rischSup_hasElementaryIntegral` | an `integral` answer gives `HasElementaryIntegral L srcVal` |
| H9′ | `rischSup_refused_iff` | each refusal reason occurs exactly when the checks fail in the run's order |
| H10′ | `exists_supRealization` | a checked curve has realizations over every algebraically closed `C` of characteristic 0 |
| H12′ | `rischSup_consistent` | two producers never give `integral` and `notElementary` on one input |

**Proof sketches** (*our reading*; scope note §3–§4 has the details):
- **H1′a** (S1). Let `q` be an irreducible factor of `T` (`deg T ≥ 1`). Then `q | T` and
  `q² ∤ T` (squarefree), and `Yⁿ − T ∈ K[x][Y]` is monic, so primitive and Eisenstein at `(q)`
  (`irreducible_of_eisenstein_criterion`). Gauss's lemma
  (`IsPrimitive.irreducible_iff_irreducible_map_fraction_map`, `K[x]` a UFD with fraction field
  `K(x)`) moves irreducibility to `K(x)[Y]`. **No root of unity and no characteristic hypothesis
  are needed.** The scope note's valuation argument (§3.4) is replaced by this shorter one.
  **Proved in draft v2** (Appendix A): the reviewer's Lean proof (`~/scratch/review-adr19/w/H1a.lean`,
  35 lines, standard axioms), adopted verbatim with attribution; the statement is unchanged.
  **The hypotheses are needed** (Appendix B, three proved controls): `T = x²` and `T = 4` give
  `Y² − T = (Y − r)(Y + r)`, and at `n = 4` (review N-2) `Y⁴ − x² = (Y² − x)(Y² + x)`.
- **H1′** (S1). As ADR 0011's H1: the Bézout identity maps to every field of characteristic 0,
  giving squarefree and the degree; then H1′a.
- **H2′** (S1). Induction on the expression.
  - `mul`: `y^i·y^j = T·y^{i+j−n}` when `i + j ≥ n`.
  - `inv`: `(a·y^k)⁻¹ = (a⁻¹/T)·y^{n−k}`, using `yⁿ = T ≠ 0`, and `ev a ≠ 0` from `a ≠ 0` (`ev`
    is injective).
- **H3′** (S1). As H3: `n·yⁿ⁻¹·y′ = T′`.
- **H4′** (S3).
  - Take `ζ ∈ C` primitive (`HasEnoughRootsOfUnity` for algebraically closed `C`), and
    `σ : y ↦ ζ·y`. It is a differential automorphism, built by the `n`-coordinate `liftN` (S2),
    so `σ(f_k) = ζ^k·f_k`.
  - `π_k f = (1/n)·Σ_j ζ^{−jk}·σ^j f` (`IsPrimitiveRoot.geom_sum_eq_zero`). Liouville forms map
    by `σ` (`liouvilleForm_map`) and combine with constant coefficients (`HasLF.add`,
    `HasLF.const_mul`).
  - `a₀` always has one (`hasLF_psi`). The converse adds.
- **H5′** (S2, S3). ADR 0011's H5 proof (`residueFree_algebraic`, 251-line file) with three
  changes:
  1. **the family:** the uniform expansions, closed under `σ`;
  2. **residues:**
     - at a finite point, `ord(φ(c/T·y^k)·s_t) ≥ k − 1 ≥ 0` at a root and `≥ n − 1` elsewhere;
     - at infinity, `φ(·)·s_t` is `t^{−dk−1}` times a series in `tⁿ`, so its `t^{−1}`
       coefficient vanishes when `n ∤ dk`;
  3. **"no poles ⇒ constant":** each component `w_k·y^k` of a pole-free `w` is pole-free (by
     `σ`), so `w_kⁿ·T^k ∈ C(x)` is pole-free, hence constant. A simple root of `T` then forces
     `w_k = 0` for `0 < k < n`.
- **H6′** (S3).
  - Write `v = Σ v_j·y^j` (unique coordinates, from H1′). The components `j ≠ k` of `v′` vanish:
    `v_j·y^j` is constant, so `v_j = 0` for `j ≥ 1`, and `v₀ ∈ C`. Component `k` gives
    `n·T·b′ + k·T′·b = n·cp`.
  - **No poles of `b`.** A pole of order `j ≥ 1` at a non-root gives order `j + 1` on the left.
    At a simple root, the leading coefficient is `(k − n·j)·T′(α)·β ≠ 0`.
  - **Degree.** The leading coefficient is `(n·deg b + k·deg T)·lc ≠ 0`. ADR 0011's
    `combo_order` (the Euler operator) carries both arguments.
- **H7′** (S1). As H7, with `LopK`. The curve hypothesis makes `T` and the columns polynomials.
- **H8′** (S4).
  - `integral`: per component, `a_k·y^k = (h_k·y^k)′ + (c_k/T)·y^k` (the definition of `c_k`,
    H3′), and `(c_k/T)·y^k = (b_k·y^k)′` (the checked identity, H3′). Sum, then H2′.
  - `notElementary k`: if the source were elementary (any constants), so would be component `k`
    (H4′, H2′). Then `(c_k/T)·y^k`, shifted by a derivative, would be too. H5′ gives an algebraic
    antiderivative, H6′ a bounded `b`, and H7′ excludes it.
- **H8″** from H8′ (`hasElementaryIntegral_of_eq_deriv`).
- **H9′** is definitional.
- **H10′** (S4). `AdjoinRoot (Yⁿ − T)` over `RatFunc C` (a field by H1′a), with Mathlib's
  `Differential` instance on `AdjoinRoot` over the repo's `RatFunc` instance, itself over a local
  zero derivation on `C` (ADR 0016's construction, `Risch/Sqrt/Exists.lean`). The constants stay
  `C`. This is **more than `sqPol_constants` with `Yⁿ`** (review L-1): it needs the
  `n`-coordinate decomposition of `AdjoinRoot (Yⁿ − T)` and its uniqueness (a power basis of
  degree `n`, from H1′a), each coordinate's derivative, and the step "`v_k·y^k` constant ⇒
  `(v_k·y^k)ⁿ = v_kⁿ·T^k ∈ C(x)` constant ⇒ `v_k = 0`". S2's decomposition and `liftN` are stated
  for an abstract realization, so H10′ reuses them once the `AdjoinRoot` model is shown to be one.
- **H12′** (S4) from H8′ and H10′, as H12.

## Corpus impact

Source: `sources/rubi-algebraic/` (40 files, 5,309 parameter-free entries). Classes are from
`notes/research/v2-stage2b/sup_triage.py` (2b-note §9). Answers are from
`notes/research/superelliptic-proto.py` (scope note §6; self-test 24/0; corpus run 2026-11-10,
`~/scratch/superell/proto2.json`).

| superelliptic entries (215) | entries | Rubi elementary | Rubi special | this ADR |
|---|---|---|---|---|
| residue-free, radicand a polynomial as written | **80** | 15 → **`integral`** | 65 → **`notElementary`** | answered |
| residue-free, radicand `1 + 1/x²` (branch-sensitive) | 2 | 2 | 0 | refused by the front end (decision 2) |
| a finite residue | 132 | 90 | 42 | refused (`hermiteRejected`) |
| a residue at infinity only | 1 | 1 | 0 | refused (`residueAtInfinity`) |

- **The lead's brief said "80 answers: 17 integral, 63 notElementary".** The data say 15 and 65.
  The 2 entries decision 2 refuses are both `integral` entries (`(1 + 1/x²)^{1/3}/x³` and
  `(1 + 1/x²)^{5/3}/x³`, Rubi `1.1.3.2` lines 3077–3078). The 65 refutations are unaffected. Flagged
  for the lead; this ADR uses 15 + 65.
- **0 differences from Rubi** (rule 14, T3 expected quiet). **65 presumed → proved:**
  - 56 are `x^{2j}·(±2 ± 3x²)^{−1/4, −3/4}` on `y⁴ = ±(3x² ± 2)` (Rubi `1.1.2.2`, lines
    1179–1244);
  - 9 are `(2 + 3x)^{1,2,3}·(27x² + …)^{−1/3}` (Rubi `1.2.1.2`).

  All 65 are genus 1.
- **No refutation uses a component with `n | k·deg T`.** The only entries with `n | k·deg T` are
  `integral`: `(1 − x⁶)^{2/3}(1 + x^{−6})` here, and the 2 refused ones. So decision 4 costs
  nothing.
- **Independent checks** (scope note §6):
  - a generous ansatz with no Hermite step and no bound (82 of 82);
  - every antiderivative differentiates back;
  - Chebyshev's theorem (62 of 62 binomial-shaped entries);
  - Rubi's log-free elementary answers (17 of 17);
  - log terms in every Rubi elementary answer with residues (91 of 91).
- **Every component that occurs** has `k ∈ {1, 2, 3}`, and every entry has exactly one
  non-rational component.
- **Caveats.**
  - Residues and classes come from an untrusted triage and prototype. S4 re-runs every answer in
    Lean.
  - The radicand rule follows ADR 0011's rule 1 (branch-sensitive radicands refused), and S4's
    rule-3 numerical cross-check applies.
  - The genus-0 entries of index `≥ 3` (57) and the 31 collapsing to `N = 1` are not this ADR's
    (2b-note §9).

## What changes for users

- **A new entry point `rischSup`** for `yⁿ = T` integrands. It gives the first **proved**
  `notElementary` answers on superelliptic curves, such as `∫ dx/(3x² + 2)^{1/4}`, and
  `integral` answers with their algebraic antiderivative.
- **Refusals are not claims** (as ADR 0011):
  - `hermiteRejected` means a finite residue, or a producer failure;
  - `residueAtInfinity` means a refutation would need the residue at infinity, which this stage
    does not compute.
- The rational component `a₀` is carried, not integrated (as stage 2a's even part).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox (calendar) | uncertainty |
|---|---|---|---|---|
| **S0** | this draft; the checklist; an independent review; **sign-off** | ~560 (draft + tests, done) | — | low |
| **S1** | E1′–E7′ verbatim in `Risch/Super/Defs.lean`; H1′a, H1′, H2′, H3′, H7′, H9′; Appendix B as `Test/SupChecks.lean`; `Test/SupSignedOff.lean` (verbatim statements and the 2 controls) | 700–1,500 | **3 days** | low–medium (H1′a: Eisenstein and Gauss in Mathlib's forms) |
| **S2** | `n`-th roots of power series (Hensel); the `n`-coordinate decomposition and `liftN`; `σ` of order `n`; the uniform family, `ld_phi`, `res_deriv`, `res_logDeriv`; the finite and infinite residue bounds; "no poles ⇒ constant" | 600–1,500 | **2 days**; **T2 at 2,000 lines** | medium |
| **S3** | H4′, H5′, H6′ | 500–1,300 | 2 days | medium |
| **S4** | H8′, H8″, H10′, H12′; the front end and producer (from the prototype; rule-3 cross-check); the corpus runner and Lean corpus tests (time and peak memory measured before gating); README. H10′ reuses S2's `n`-coordinate decomposition (review L-1). The review's swapped-hyperelliptic model of `y³ = x² + 1` is kept as an independent non-vacuity check of H10′ (N-4), and its `(x·y²)′` certificates as path tests (N-3) | 400–1,200 (+ Python 500–900) | 2 days | medium (H10′'s constants proof, L-1) |

- **Total Lean: 2,200–5,500 lines; caps sum to 9 working days; calendar guess 4–7 days.** (Draft
  v2: S4's upper estimate raised by 200 for H10′, review L-1; H1′a is already proved.)
  Calibration: ADR 0011 built 3,441 lines in about two days against a 5,600–15,900 estimate.
  ADR 0013 built about 510 against 900–2,400. This stage is reuse-heavy throughout.
- **Merges:** S1–S2 through `gate_merge.sh` at a milestone, then S3–S4, as ADR 0011.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (sign-off areas).** Anything under `Risch/DifferentialAlgebra/`, or a global
    `Differential` instance: stop and report. **Exempt** (review L-2): H10′'s construction as ADR
    0016's, i.e. Mathlib's `AdjoinRoot` instance over the repo's `instDifferentialRatFunc`, with
    the zero derivation on `C` as a `let` or `local instance` inside the proof
    (`Risch/Sqrt/Exists.lean:201`, `Risch/Hyp/Exists.lean:27`); no new global instance.
  - **T2 (S2).** At 2,000 lines, or if the uniform family fails to give a property H5′ needs.
    Stop with options:
    1. continue, with a revised estimate;
    2. true places for the ramified points (ADR 0011's explicit kinds) behind the same
       interface;
    3. narrow to `n` prime (Mathlib's irreducibility; **drops the 58 `n = 4` answers**: not
       recommended);
    4. stop at S1 (checks only, no `notElementary`).
  - **T3 (rule 14).** Stop on any `integral` ↔ `notElementary` difference against Rubi. Record
    each presumed → proved entry (S4, `corpus/SUP_RESULTS.md`).
  - **T4 (scope).** Non-squarefree `T`, nonzero residues, a computed residue at infinity, number
    fields, genus 0, and **edits to `Risch/Hyp/`**: refuse or stop, never extend silently.
  - **T5 (memory, time).** Each new test file's time and peak memory (`/usr/bin/time -v`) before
    gating, against the 6,144 MB per-job cap, under `flock … timeout 900`.
  - **T6 (a false statement).** If any of H1′a–H12′ turns out false as stated, stop and report the
    counterexample before changing it.

## Follow-ups (recorded, not in this ADR)

- **The residue at infinity `ρ_k`** (scope note §3.3): refutations with `n | k·deg T`.
- **Non-squarefree `T`** (Bronstein's basis (11)).
- **The branch rule for radicands with denominators** (2 entries; ADR 0011's R6).
- **Routing** `rischSup` through ADR 0017's `routeExpr2` (a `toXY`-like computation for `yⁿ`).
- **The superelliptic log part** (133 entries; `ℚ(ζ_n)` first).
- **Lemma-map rows at S4:**
  - Trager pp.49, 54–55 → `residueFree_algebraic` (H5′);
  - Bronstein's tutorial §2.2 → H6′'s integral basis;
  - Eisenstein and Gauss (Mathlib) → H1′a.

## Review and sign-off (2026-11-11)

**Review:** `notes/reviews/2026-11-11-adr19.md` (independent top-level review of draft v1,
`1e461ef`): three medium findings (all gaps in the test set), two low, four notes; no statement
false (T6 did not fire); H1′a proved; corpus 80/80 under an independent check. **Draft v2** makes
the lead's resolutions (2026-11-11):

| finding | resolution in draft v2 |
|---|---|
| M-1 (`k/n` in `crK` unguarded; M10) | KEEP guards `sDxy2` (`integral`; forged `λ` → `linRejected`); M10 in the mutation table, caught (2 guards) |
| M-2 (`isPoly c.t` unguarded; M9) | KEEP guard (`T = x²`, `s = 0`, `t = 1/(2x)` → `notCurve`); M9 caught (1 guard) |
| M-3 (`isPoly inp.T` unguarded; M11) | KEEP guards (the identity, then `T = (x²+1)/x` → `notCurve`); M11 caught (1 guard) |
| L-1 (H10′'s constants proof under-estimated) | H10′'s sketch says what it needs; S4 reuses S2's `n`-coordinate decomposition; S4's estimate 400–1,200, uncertainty medium; total 2,200–5,500 |
| L-2 (T1 would fire on H10′'s construction) | T1 reworded: global `Differential` instances stop; ADR 0016's construction (local zero derivation on `C`, Mathlib's `AdjoinRoot` instance) is exempt |
| N-1 (branch lacks the scope note) | `origin/main` merged into the branch |
| N-2 (controls only at `n = 2`) | a third control, `Y⁴ − x² = (Y² − x)(Y² + x)` |
| N-3 (`(x·y²)′` as a path test) | S4 keeps the KEEP certificates as path tests |
| N-4 (the swapped-hyperelliptic model) | S4 keeps it as an independent non-vacuity check of H10′ |
| H1′a (answer 2: proved) | the reviewer's proof adopted verbatim with attribution (Appendix A); statement unchanged |

**No definition (E1′–E7′) or statement (H1′a–H12′) changed** between v1 and v2 (`diff` of the
drafts: two imports and H1′a's proof body). The corpus figure is **15 `integral` + 65
`notElementary` = 80** (decision 2 refuses the 2 `(1 + 1/x²)` entries, both `integral`; the review
confirmed 80/80). **Signed off as draft v2, 2026-11-11** (the lead's condition: no definition or
statement changed). S1–S4 follow, merged through `gate_merge.sh` at milestones.

## Build (S1–S4, 2026-11-11)

**Built in one session after sign-off**, under the 9-day cap. Every statement H1′a–H12′ is proved
in `Risch/Super/` with no `sorry`. `Test/SupSignedOff.lean` checks all thirteen verbatim; changing
H1′'s `3 ≤ inp.n` to `4 ≤ inp.n` makes it fail (1 error).

| stage | files | Lean lines | estimate | proved |
|---|---|---|---|---|
| S1 | `Defs.lean` (E1′–E7′ verbatim), `Checks.lean` | 812 | 700–1,500 | H1′a (the reviewer's proof), H1′, H2′ (with the wrap-around product `wrap_sum`), H3′, H7′, H9′ |
| S2 | `Field.lean`, `Sigma.lean`, `Places.lean`, `Explicit.lean`, `Units.lean` | 1,154 | 600–1,500 (T2 at 2,000: not reached) | `L ≅ C(X)[Y]/(Yⁿ − T)` (coordinates, `liftN`), `σ_ω`, the eigen-projection, the places and residues (`res_placeA`, `res_placeR`, `res_placeI`, `res_used`), `const_of_noPole` |
| S3 | `Bound.lean`, `Liouville.lean`, `Split.lean` | 640 | 500–1,300 | H4′, H5′, H6′ (`comboN_order`: stage 2a's coefficient identity with `(2, 1)` replaced by `(n, k)`) |
| S4 | `Sound.lean`, `Exists.lean` | 485 | 400–1,200 | H8′, H8″, H10′ (the `AdjoinRoot` model; constants by the power basis and `eq_zero_of_pow_mul_Tc`, review L-1), H12′ |
| total | 12 files | 3,091 | 2,200–5,500 | 13 statements |

Python (S4): `scripts/sup_frontend.py` (405 lines), `scripts/run_supcorpus.py`,
`scripts/test_sup_frontend.py`.

**Stop triggers:**
- **T0–T2 and T6** did not fire. T2: S2 is 1,154 lines, and the uniform family gave every
  property H5′ needs.
- **T1:** the only instances are H10′'s local zero derivation on `C` (`instDiffCS`,
  `instFactCS`), exempt under L-2. There is no global instance and nothing under
  `Risch/DifferentialAlgebra/`.
- **T3:** 0 differences from Rubi (see the corpus below).
- **T4:** `git diff origin/main -- Risch/Hyp Risch/DifferentialAlgebra` is empty. Stage 2a's
  generic lemmas are reused by import: `Laurent`, `expand`, `kap`, `ratFunc_const`,
  `poly_of_no_finite_poles`, `HasLF`, `euler`.
- **T5:** the measurements are in the table below.

**Checklist item 6 (stand-ins):** `Test/SupPath.lean` re-runs the three path tests with the
producer's computed certificates: Rubi 1.1.2.2:1181 and :1182 (`notElementary 3`) and
1.3.2:1691 (`integral`). It also runs the review's `(x·y²)′` on `y³ = x² + 1` (N-3). The
hand-written Appendix B certificates stay in `Test/SupChecks.lean` as unit tests.

**N-4:** `Test/SupSwapModel.lean` keeps the reviewer's swapped-hyperelliptic model of
`y³ = x² + 1` as an independent non-vacuity check, together with H8′'s meaning in that model.
A `decide` example of the run on the honest certificate took that file to 6.8 GB, over the
6,144 MB cap. I dropped it, because `Test/SupChecks.lean`'s KEEP guard checks the same run.

**The front end (rule 3):** the numerical cross-check found a bug in the triage that the prototype
inherited. `classify` dropped the radicand's constant content, so `(1 − x²)^{1/3}` was emitted as
`+y` on `y³ = x² − 1`, where it is `−y`.
- **The fix:** the content stays in `T` when the radicand is not a power (`y³ = 1 − x²`).
  Otherwise it is carried as a rational root, and the entry is refused when that root is
  irrational.
- **The answers were never affected:** elementarity is invariant under a constant factor, and
  the prototype's answers stand.
- **The negative controls** now include a sign-flipped translation, which rule 3 rejects.

**Corpus (S4, `scripts/run_supcorpus.py --write`; T3):**
- **The answers:** 215 superelliptic entries give **15 `integral` and 65 `notElementary`
  = 80**, ADR 0019's figure, with **0 differences from Rubi**. Each `notElementary` is a
  presumed → proved entry, listed in `corpus/SUP_RESULTS.md`.
- **The other entries:** 132 are refused by the producer for a nonzero finite residue. 2 are
  refused by the front end (decision 2: `(1 + 1/x²)^{1/3, 5/3}/x³`). 1 is refused by the run
  (`residueAtInfinity`).
- **Lean decides each answer:** `Test/SupCorpus1–3.lean` hold 81 guards, one per certificate.
- **Negative controls:** changing one expected answer fails (1 error), and so does prepending a
  coefficient to an inconsistency vector (1 error).
- **Entry count:** the scoping note's triage counted 218 superelliptic entries. This run counts
  215, because the content fix moves 3 entries out of the class (two radicands differing by a
  constant are now distinct fields). None of the 3 is among the 80 answers.
- **Rule 3, complex points:** 16 entries have a radicand negative on the whole real line
  (`(−2 − 3x²)^{1/4}`), so rule 3 samples complex points there. Every root is principal and
  `y` is the root of the radicand itself (`W = 1`). Tampered translations still fail there
  (a negative control in the self-test).
- **Front-end self-test:** 27 checks, 0 failures.

**T5 measurements** (`/usr/bin/time`, not under the gate lock; the cap is 6,144 MB):

| file | time | peak memory |
|---|---|---|
| `Test/SupChecks.lean` | 3.2 s | 3.59 GB |
| `Test/SupSignedOff.lean` | 2.0 s | 3.53 GB |
| `Test/SupSwapModel.lean` | 3.1 s | 3.73 GB |
| `Test/SupPath.lean` | 2.1 s | 3.57 GB |
| `Test/SupCorpus1.lean` | 5.7 s | 3.58 GB |
| `Test/SupCorpus2.lean` | 5.3 s | 3.58 GB |
| `Test/SupCorpus3.lean` | 2.1 s | 3.57 GB |

**Merges:**
- **S1–S2** went through `gate_merge.sh`: merge `606f415`, local CI passed in 21 min, record
  `bf7f120` on main.
- **S3–S4** follow in the same way.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1 and re-run on draft v2

### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `n`, `T`, `src` | all | **problem data** (the front end's translation of the user's integrand; S4's rule-3 numerical cross-check) | — |
| `a = [a₀, …]` | `checkSrcS`, `crK` | problem data, **checked against `src`** (`toS`) | — |
| `s`, `t` | `checkCurve` | witness (Bézout) | `s·T + t·T′ = 1` checked |
| `(c.comp k).h` | `crK`, `compV` | witness (Hermite part) | `c_k` computed |
| `(c.comp k).lin` (`sol b` / `incons λ`) | `checkLinK` | witness | columns `LopK(xʲ)`, right side `n·c_k`, bound `deg c_k + 1 − deg T` computed |
| refuted component `k` | `rischSup` | — | **computed** (`find?` over `ks`) |
| `infFree` | `compV` | — | computed from `n`, `k`, `deg T` |
| the components decided | `ks` | — | computed: `1 … n−1` |

No problem data is supplied beyond the problem's own statement (`n`, `T`, `src`). `a` is tied
to `src`. The answers' meanings speak about `src` (E7′).

**Witness dependence (rule 9c):**
- **H12′:** no two producers give opposite answers.
- **The verdict at infinity reads no witness** (`infFree` uses `n`, `k`, `deg T`). That is why
  ADR 0011's H11 has no counterpart.
- **A different Hermite witness can change a refutation into a refusal, never into `integral`**
  (H12′).

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| characteristic `p` | not in scope: realizations have `CharZero C`; H1′a holds in any characteristic (stated over any field) | H1′a's statement |
| the zero derivation | excluded by `x_deriv : x′ = 1` in E6′ | — (as ADR 0011) |
| the zero integrand (`src = 0`) | `integral`, antiderivative `0`, default witnesses | `run 4 T2 (.rat 0) …` |
| a rational integrand (`x²`, and `y⁴ = T`) | `integral` (no non-rational component) | two guards |
| `T` constant, `T = 0`, `deg T = 1` (genus 0) | `notCurve` | three guards |
| `T` not squarefree, with a genuine `s·T + t·T′ = 1` whose `s` is not a polynomial | `notCurve` | two guards (identity checked, then the run) |
| `T` not a polynomial (`1/x³`) | `notCurve` | one guard |
| `T` not a polynomial with a numerator of degree `≥ 2` (`(x² + 1)/x`) and a genuine polynomial Bézout pair (review M-3, ADR 0011's R1) | `notCurve` | two KEEP guards (identity, then the run) |
| `T = x²` not squarefree, with the genuine pair `s = 0`, `t = 1/(2x)` whose `t` is not a polynomial (review M-2) | `notCurve` | one KEEP guard |
| `n ∈ {0, 1, 2}` | `notCurve` | three guards |
| `T` of degree 0, or a square: `Yⁿ − T` reducible (H1′a's hypotheses) | H1′a needs them | **three proved controls** (`T = x²` and `T = 4` at `n = 2`; `T = x²` at `n = 4`) |
| a Hermite part at `k ≠ 1` (`(x·y²)′` on `y³ = x² + 1`, `h₂ = x`; review M-1) | `integral`; with a forged `λ`, `linRejected` | two KEEP guards |
| repeated factors | excluded by the Bézout check | above |
| `c_k = 0` with a negative bound | `b = 0` accepted | `run 4 T2 (.mul (.rat 0) sInvY) …` |
| zero witnesses: empty `λ`, `λ = [0]`, `b = 0` when `c_k ≠ 0`, missing component witnesses | `linRejected` / default witness checked | four guards |
| a witness at the wrong component index | read as the default at the right one: `linRejected` | one guard |
| `gcd(k, n) > 1` (`k = 2` on `y⁴`: the genus-0 `√T` component) | `integral` when solvable; a refutation is refused (`4 \| 2·2`): `∫ dx/√(3x²+2)` is elementary with a log at infinity | two guards |
| `n | k·deg T` with an honest non-elementary component (`(x³+1)^{1/3}`, Chebyshev) | refused, not refuted | one guard |
| `n = 6` | refutable when `6 ∤ k·deg T` | one guard |
| a non-monomial inverse, the inverse of `0`, a generator | `toS = none`: `sourceMismatch` | three `toS` guards, two run guards |
| stored components of the wrong length | `sourceMismatch` | one guard |

**Inputs outside the call-site shape** (item 2's last paragraph):
- **H5′–H7′ take any polynomial `cp` and any `k ∈ ks`,** not only a run's `c_k`. Their sketches
  use only that `cp` is a polynomial and `0 < k < n`.
- **H2′ takes any expression.** It needs only the curve check (for `T ≠ 0`).

### 3. Honest-input controls (every reject or "no" exit)

| exit | honest input that is not rejected |
|---|---|
| `notCurve` | `3x² + 2`, `x³ + 1`, `x² + 1`, `x² + 6x` with their pairs (all answers) |
| `sourceMismatch` | every honest run (stored = `toS src`) |
| `hermiteRejected` | `(y/x)′` with `h = 1/x` → `integral` (the same input with `h = 0` is rejected); `(x·y²)′` on `y³ = x² + 1` with `h₂ = x` → `integral` (KEEP) |
| `linRejected` | `x/(3x²+2)^{1/4}` with `b = 2/9` → `integral` |
| `residueAtInfinity` | `x²·(x³+1)^{1/3}` (same curve, `3 \| 1·3`) → `integral`: the exit applies only to refutations |
| `notElementary` | `x/(3x²+2)^{1/4}` and `(3+x)/(x²+6x)^{1/3}` → `integral` on curves where other inputs are refuted |
| `noCertificate` | — (the producer's absence) |

### 4. No unstated signatures

Every stage has a stated lemma:
- S1: H1′a, H1′, H2′, H3′, H7′, H9′;
- S2: the interface lemmas used by H5′ (S2's own lemmas, as ADR 0011's S2);
- S3: H4′–H6′;
- S4: H8′, H8″, H10′, H12′.

The producer is untrusted: no statement.

### 5. Path coverage

- **Branches.** On the target class (the scope note's 82), `rischSup` takes:
  - curve check → source check → per component: Hermite → system → (refutation) `infFree`;
  - then the first refuted component, else all integral, else the first refusal.

  Every branch is a stated exit of E5′, with its statement H8′/H9′.
- **Path tests on real Rubi entries:**
  - **`∫ x² dx/(3x² + 2)^{1/4}`** (`1.1.2.2` line 1181, special) goes through every check to
    `notElementary 3`. Its columns are `18x` and `30x² + 8`, the right side `4x²`, and
    `λ = (−30, 0, 8)`.
  - **`∫ (3 + x)/(x² + 6x)^{1/3}`** (`1.3.2` line 1691, elementary) goes to `integral` with
    `b = 3/4`.
  - **`∫ dx/(3x² + 2)^{1/4}`** (line 1182) goes to `notElementary 3`.
- **The README's claims:** the scope note's §6 numbers. S4 re-runs them in Lean.

### 6. Stand-ins

- **Every certificate in Appendix B is hand-written** (Bézout pairs, Hermite parts, `b`, `λ`).
- **S4 re-runs the path tests with the producer's computed certificates** (as ADR 0011's
  `Test/HypPath.lean`) before the stage's completeness is signed off.
- **The corpus numbers are the prototype's,** with no Lean yet.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| `Yⁿ − T` reducible for composite `n` (`n = 4`: Mathlib's lemmas do not apply) | coordinates not unique; components and `σ` ill-defined; a wrong answer | `irreducible_X_pow_sub_of_squarefree`, `checkCurve_irreducible` |
| `T` not squarefree, so `{1, y, …}` is not an integral basis | finite poles misjudged; a wrong `notElementary` | `checkCurve_irreducible`, `antideriv_poly_bound` |
| the stored components are not the source | an answer about another integrand | `toS_sound`, `rischSup_sound` |
| the wrap-around `y^{i+j} = T·y^{i+j−n}` or the monomial inverse wrong | the stored components describe another integrand | `toS_sound` |
| `y′` wrong (`T′/(nT)`, or `k/n` in `c_k`) | `c_k` and `LopK` describe another equation | `SupRealization.deriv`, `rischSup_sound` |
| one component refuted while the others are not decided | `notElementary` for the sum without justification | `hasElementaryIntegral_comp_iff`, `rischSup_sound` |
| the rational component changes the answer | `notElementary` when only the non-rational part was decided | `hasElementaryIntegral_comp_iff` |
| a nonzero finite residue passes | a log part ignored: a wrong `notElementary` | `residueFree_algebraic` (its hypothesis: the numerator is a polynomial), `rischSup_refused_iff` |
| a nonzero residue at infinity passes (a component refuted although `n` divides `k·deg T`) | a wrong `notElementary` (`∫ dx/√(3x²+2)`, the component `k = 2` on `y⁴ = 3x² + 2`) | `residueFree_algebraic` (hypothesis `infFree`), `rischSup_refused_iff` |
| the degree bound too small | a solution outside the searched range: a wrong `notElementary` | `antideriv_poly_bound`, `checkLinK_incons_sound` |
| an antiderivative with finite poles, or with other components, missed | a wrong `notElementary` | `antideriv_poly_bound` |
| an inconsistency vector that does not exclude solutions | a wrong `notElementary` | `checkLinK_incons_sound` |
| `T` not a polynomial, with the run reaching `checkLinK` (ADR 0011's R1) | `λ` kills the `ℚ(x)` columns without excluding a solution over `num T` | `checkCurve_irreducible`, `checkLinK_incons_sound` (with its curve hypothesis) |
| the verdict depends on the chosen witnesses (rule 9c) | two producers, two answers | `rischSup_consistent` |
| a source with a generator answered (`srcVal` reads generators as `0`) | an answer about another integrand | `rischSup_sound` (E7′'s no-generator conjunct) |
| realizations do not exist (vacuous answers) | every statement vacuously true | `exists_supRealization` |
| an `integral` answer without an elementary integral | the corollary lost | `rischSup_hasElementaryIntegral` |
| a refusal hides an answerable input without saying why | silent loss of coverage | `rischSup_refused_iff` |

`check_failure_sites.py` output:

```
ok   row `Yⁿ − T` reducible for composite `n` (`n = 4`: Mathlib's lemmas do not apply): irreducible_X_pow_sub_of_squarefree, checkCurve_irreducible
ok   row `T` not squarefree, so `{1, y, …}` is not an integral basis: checkCurve_irreducible, antideriv_poly_bound
ok   row the stored components are not the source: toS_sound, rischSup_sound
ok   row the wrap-around `y^{i+j} = T·y^{i+j−n}` or the monomial inverse wrong: toS_sound
ok   row `y′` wrong (`T′/(nT)`, or `k/n` in `c_k`): SupRealization.deriv, rischSup_sound
ok   row one component refuted while the others are not decided: hasElementaryIntegral_comp_iff, rischSup_sound
ok   row the rational component changes the answer: hasElementaryIntegral_comp_iff
ok   row a nonzero finite residue passes: residueFree_algebraic, rischSup_refused_iff
ok   row a nonzero residue at infinity passes (a component refuted although `n` divides `k·deg T`): residueFree_algebraic, infFree, rischSup_refused_iff
ok   row the degree bound too small: antideriv_poly_bound, checkLinK_incons_sound
ok   row an antiderivative with finite poles, or with other components, missed: antideriv_poly_bound
ok   row an inconsistency vector that does not exclude solutions: checkLinK_incons_sound
ok   row `T` not a polynomial, with the run reaching `checkLinK` (ADR 0011's R1): checkCurve_irreducible, checkLinK_incons_sound
ok   row the verdict depends on the chosen witnesses (rule 9c): rischSup_consistent
ok   row a source with a generator answered (`srcVal` reads generators as `0`): rischSup_sound
ok   row realizations do not exist (vacuous answers): exists_supRealization
ok   row an `integral` answer without an elementary integral: rischSup_hasElementaryIntegral
ok   row a refusal hides an answerable input without saying why: rischSup_refused_iff
failure-site check passed (18 rows, draft /home/claude/scratch/adr19/Draft.lean)
exit=0
```

Negative control (a row's `checkLinK_incons_sound` replaced by `checkLinK_incons_bogus`, `~/scratch/adr19/AdrMut.md`):

```
FAIL row the degree bound too small: names no theorem/lemma of the draft; undeclared: checkLinK_incons_bogus
exit=1
```

### Mutation controls (Appendix B's guards against checker mutants)

Each mutant of `Draft.lean`, compiled with Appendix B (`~/scratch/adr19/mut/`), must fail at least
one guard. Draft v2 adds the review's M9–M11 (M-1 to M-3), which changed answers and survived draft
v1's 57 guards; the KEEP guards catch them. Re-run on draft v2 (`~/scratch/adr19/mutate.py`, the
reviewer's script restricted to M1–M11 and pointed at draft v2; `~/scratch/adr19/mut.txt`):

```
M1 infFree always true: rc=1, 4 guards fail
M2 no Hermite polynomial check: rc=1, 4 guards fail
M3 checkCurve without n ≥ 3: rc=1, 2 guards fail
M4 inverse of any element: rc=1, 2 guards fail
M5 incons without the right-side test: rc=1, 4 guards fail   (v1: 3; the M10 KEEP forgery also)
M6 no wrap-around in mul: rc=1, 3 guards fail
M7 checkCurve without deg ≥ 2: rc=1, 1 guards fail
M8 LopK with 2 for n: rc=1, 3 guards fail
M9 checkCurve without isPoly c.t (review M-2): rc=1, 1 guards fail
M10 crK with 1/n for k/n (review M-1): rc=1, 2 guards fail
M11 checkCurve without isPoly inp.T (review M-3): rc=1, 1 guards fail
```

The review's other 15 mutants (M12–M26) were caught by draft v1's guards or are equivalent or
stricter (review §8: M13, M14, M15, M21); they are not re-run here.

## Commands run (2026-11-11, draft v2)

- `git merge origin/main` into the branch (review N-1; the scope note and prototype now resolve).
- `cat Draft.lean Tests.lean > Compiled.lean` (with `#print axioms` of H1′a appended),
  `/usr/bin/time -f '%e s %M KB' lake env lean`: no errors, 12 `declaration uses 'sorry'` warnings
  (the statements other than H1′a); `irreducible_X_pow_sub_of_squarefree` depends on
  `[propext, Classical.choice, Quot.sound]`; 3.6 s, 3.37 GB (not under the gate lock: another
  session's local CI held it; memory is not load-sensitive). 62 `#guard`s, 3 controls.
- `python3 ~/scratch/adr19/mutate.py`: above, 11 of 11 caught.
- `python3 scripts/check_failure_sites.py notes/decisions/0019-superelliptic-residue-free.md
  --section "7. Failure-site table" --draft ~/scratch/adr19/Draft.lean`: passed (18 rows), exit 0;
  the negative control (`~/scratch/adr19/AdrMut.md`, a row citing `checkLinK_incons_bogus`): exit 1.
- `diff` of draft v1 and v2: only the two Mathlib imports and H1′a's proof body (no definition or
  statement changed).

## Commands run (2026-11-10, draft v1)

- `lake build Risch.Hyp.Sound Risch.Hyp.Exists Risch.Hyp.Indep Risch.Hyp.LogSound
  Risch.Sqrt.Exists` in the worktree (rc 0).
- `cat Draft.lean Tests.lean > Compiled.lean; /usr/bin/time -f '%e s %M KB' lake env lean
  Compiled.lean`: no errors, 13 `declaration uses 'sorry'` warnings (the statements); 3.2 s,
  3.36 GB.
- The mutation runs above, and `check_failure_sites.py` above.
- The corpus numbers: scope note §6's commands.

## Appendix A: the Lean draft (`~/scratch/adr19/Draft.lean`, verbatim; draft v2)

```lean
import Risch.Hyp.Defs
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# ADR 0019 draft: residue-free integrands on superelliptic curves `yⁿ = T(x)`, `n ≥ 3`

Definitions E1′–E7′ (for sign-off) and statements H1′–H12′ (for sign-off; proofs `sorry` in this
draft except H1′a, proved in draft v2 by the reviewer's proof). The analogue of ADR 0011 (stage 2a) with `(2, 1, P)` replaced by `(n, k, T)`:
- the integrand `Σ_{k<n} a_k·y^k` (`a_k ∈ ℚ(x)`) is stored and tied to the user's source by
  `checkSrcS`;
- each component `k = 1 … n−1` has a witness: a Hermite part `h_k` and a linear-system witness. The
  run computes `c_k = (a_k − (h_k′ + (k/n)·h_k·T′/T))·T`, checks it is a polynomial (no finite
  residues), and checks the system `n·T·b′ + k·T′·b = n·c_k`, `deg b ≤ deg c_k + 1 − deg T`;
- a component with an accepted inconsistency vector is **refuted** only if `n ∤ k·deg T` (then
  its residues at infinity vanish by ramification); otherwise it is refused (`residueAtInfinity`).
  No residue at infinity is ever computed (the lead's decision 1 on the scoping note);
- `integral` when every component has a solution; `notElementary` when some component is refuted
  (H4′: a component of an elementary integrand is elementary).
-/

universe u

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-! ## E1′: elements of `ℚ(x)[y]/(yⁿ − T)` and the source -/

/-- **E1′.** `Σ_{k<n} u_k·y^k`, as the list `[u₀, …, u_{n−1}]` (missing entries read as `0`). -/
abbrev SElt := List (Lvl 0)

/-- The coefficient of `y^k`. -/
def SElt.get (u : SElt) (k : ℕ) : Lvl 0 := u.getD k 0

/-- `a·y^k` (`k < n`). -/
def SElt.mono (n k : ℕ) (a : Lvl 0) : SElt := (List.range n).map fun j => if j = k then a else 0

/-- **E1′.** Arithmetic modulo `yⁿ − T`. -/
def SElt.add (n : ℕ) (u v : SElt) : SElt := (List.range n).map fun j => u.get j + v.get j
def SElt.neg (n : ℕ) (u : SElt) : SElt := (List.range n).map fun j => -u.get j
/-- The product: `y^i·y^j = y^{i+j}` for `i + j < n`, `T·y^{i+j−n}` otherwise. -/
def SElt.mul (n : ℕ) (T : Lvl 0) (u v : SElt) : SElt :=
  (List.range n).map fun m =>
    ((List.range (m + 1)).map fun i => u.get i * v.get (m - i)).sum +
      T * ((List.range n).map fun i => if m < i then u.get i * v.get (m + n - i) else 0).sum
/-- The indices of the nonzero coefficients. -/
def SElt.supp (n : ℕ) (u : SElt) : List ℕ := (List.range n).filter fun j => u.get j ≠ 0
/-- The inverse of a **monomial** `a·y^k` (`a ≠ 0`): `a⁻¹` for `k = 0`, `(a⁻¹/T)·y^{n−k}`
otherwise; `none` for `0` and for every element with two or more nonzero coefficients (the lead's
decision 3 on the scoping note). -/
def SElt.inv? (n : ℕ) (T : Lvl 0) (u : SElt) : Option SElt :=
  match u.supp n with
  | [k] => if k = 0 then some (SElt.mono n 0 (u.get 0)⁻¹)
           else some (SElt.mono n (n - k) ((u.get k)⁻¹ / T))
  | _ => none
def SElt.pow (n : ℕ) (T : Lvl 0) (u : SElt) : ℕ → SElt
  | 0 => SElt.mono n 0 1
  | k + 1 => SElt.mul n T (SElt.pow n T u k) u

/-- **E1′.** A source expression (ADR 0009's `XYExpr`) in the basis `{1, y, …, y^{n−1}}`; `none`
on a generator or on the inverse of anything but a nonzero monomial. -/
def toS (n : ℕ) (T : Lvl 0) : XYExpr → Option SElt
  | .x => some (SElt.mono n 0 (Lvl.x 0))
  | .y => some (SElt.mono n 1 1)
  | .gen _ => none
  | .rat q => some (SElt.mono n 0 (q : Lvl 0))
  | .add a b => do pure (SElt.add n (← toS n T a) (← toS n T b))
  | .neg a => do pure (SElt.neg n (← toS n T a))
  | .mul a b => do pure (SElt.mul n T (← toS n T a) (← toS n T b))
  | .inv a => do SElt.inv? n T (← toS n T a)
  | .pow a k => do pure (SElt.pow n T (← toS n T a) k)

/-! ## E2′: the input and the witness -/

/-- **E2′.** The problem: the curve `yⁿ = T`, the user's source `src` (in `x`, `y`), and the
stored components `a = [a₀, …, a_{n−1}]`. All problem data, written by an untrusted front end. -/
structure SupInput where
  n : ℕ
  T : Lvl 0
  src : XYExpr
  a : List (Lvl 0)

/-- **E2′.** One component's witness: the Hermite part `h` and the linear-system witness (ADR
0011's `LinWit`). -/
structure CompWit where
  h : Lvl 0
  lin : LinWit

/-- **E2′.** The witness: a Bézout pair for `gcd(T, T′) = 1` and one `CompWit` per component
`k = 1 … n−1` (at index `k − 1`; a missing one reads as `⟨0, sol 0⟩`, which is then checked like
any other). Witnesses only (rule 9c): `c_k`, the system and the degree bound are computed by the
run. -/
structure SupCert where
  s : Lvl 0
  t : Lvl 0
  comps : List CompWit

/-- The witness of component `k`. -/
def SupCert.comp (c : SupCert) (k : ℕ) : CompWit := c.comps.getD (k - 1) ⟨0, .sol 0⟩

/-- The components the run decides: `k = 1 … n−1`. -/
def ks (inp : SupInput) : List ℕ := List.range' 1 (inp.n - 1)

/-! ## E3′: the checkers -/

/-- **E3′.** The curve: `n ≥ 3`; `T` a polynomial of degree `≥ 2` with `s·T + t·T′ = 1`, `s`, `t`
polynomials (`T` squarefree; genus `≥ 1`). -/
def checkCurve (inp : SupInput) (c : SupCert) : Bool :=
  decide (3 ≤ inp.n) && isPoly inp.T && decide (2 ≤ pdeg inp.T) && isPoly c.s && isPoly c.t &&
    decide (c.s * inp.T + c.t * D0 inp.T = 1)

/-- **E3′.** The stored components are the source, in the basis `{1, y, …, y^{n−1}}`. -/
def checkSrcS (inp : SupInput) : Bool :=
  match toS inp.n inp.T inp.src with
  | some u => decide (u = inp.a)
  | none => false

/-- **E3′.** Component `k`'s remainder numerator `c_k = (a_k − (h′ + (k/n)·h·T′/T))·T`, so that
`a_k·y^k − (h·y^k)′ = (c_k/T)·y^k`. Computed from the input and the witness `h`. -/
def crK (inp : SupInput) (c : SupCert) (k : ℕ) : Lvl 0 :=
  let h := (c.comp k).h
  (inp.a.getD k 0 - (D0 h + ((k : ℚ) / (inp.n : ℚ) : ℚ) * h * D0 inp.T / inp.T)) * inp.T

/-- The operator `b ↦ n·T·b′ + k·T′·b`. -/
def LopK (n k : ℕ) (T b : Lvl 0) : Lvl 0 := ((n : ℚ) : Lvl 0) * T * D0 b + ((k : ℚ) : Lvl 0) * D0 T * b

/-- The degree bound `deg c_k + 1 − deg T`. -/
def degBoundK (inp : SupInput) (c : SupCert) (k : ℕ) : ℤ :=
  (pdeg (crK inp c k) : ℤ) + 1 - pdeg inp.T

/-- **E3′.** Component `k`'s system `LopK b = n·c_k`, `b` a polynomial of degree `≤ N`
(ADR 0011's `checkLin` with `2P·b′ + P′·b = 2c_r` replaced):
- `sol b`: `b` a polynomial of degree `≤ N` (or `0`) and the identity holds;
- `incons λ`: `λ` annihilates every column `LopK xʲ` (`j ≤ N`) and not the right side. -/
def checkLinK (inp : SupInput) (c : SupCert) (k : ℕ) : Bool :=
  let cr := crK inp c k
  match (c.comp k).lin with
  | .sol b => isPoly b && decide ((pdeg b : ℤ) ≤ degBoundK inp c k ∨ b = 0) &&
      decide (LopK inp.n k inp.T b = ((inp.n : ℚ) : Lvl 0) * cr)
  | .incons lam =>
      let ev := fun g : Lvl 0 => ((lam.zipIdx).map fun p => p.1 * pcoeff g p.2).sum
      (List.range (degBoundK inp c k).toNat.succ).all (fun j =>
        decide (degBoundK inp c k < 0) || ev (LopK inp.n k inp.T (xpow j)) == 0) &&
      ev (((inp.n : ℚ) : Lvl 0) * cr) != 0

/-- **E3′.** Component `k` has no residue at the places over infinity, by ramification:
`n ∤ k·deg T` (scoping note §3.3; no residue is computed). -/
def infFree (inp : SupInput) (k : ℕ) : Bool := (k * pdeg inp.T) % inp.n != 0

/-! ## E4′–E5′: the answer and the run -/

/-- Why `rischSup` refused. A refusal makes no claim about the integrand. -/
inductive SupRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | linRejected
  | residueAtInfinity
  deriving DecidableEq, Repr

/-- **E4′.** A component's verdict, in the run's check order: the Hermite remainder, the system,
then (for an inconsistency vector) the residue at infinity. -/
inductive CompV where
  | integral
  | refuted
  | refused (why : SupRefuse)
  deriving DecidableEq, Repr

/-- **E4′.** Component `k`'s verdict. -/
def compV (inp : SupInput) (c : SupCert) (k : ℕ) : CompV :=
  if isPoly (crK inp c k) = false then .refused .hermiteRejected
  else if checkLinK inp c k = false then .refused .linRejected
  else match (c.comp k).lin with
    | .sol _ => .integral
    | .incons _ => if infFree inp k then .refuted else .refused .residueAtInfinity

/-- The first refusal among the components, if any. -/
def firstRefusal (inp : SupInput) (c : SupCert) : Option SupRefuse :=
  (ks inp).findSome? fun k => match compV inp c k with
    | .refused r => some r
    | _ => none

/-- **E4′.** The answer. `integral` carries every component's check; `notElementary` the refuted
component `k`. -/
inductive SupResult (inp : SupInput) where
  | integral (c : SupCert)
      (h : checkCurve inp c && checkSrcS inp && (ks inp).all (fun k => compV inp c k == .integral)
        = true)
  | notElementary (c : SupCert) (k : ℕ)
      (h : (checkCurve inp c && checkSrcS inp) = true ∧ k ∈ ks inp ∧ compV inp c k = .refuted)
  | refused (why : SupRefuse)

/-- **E5′.** The run, for any (untrusted) producer. A refuted component wins (H4′); otherwise every
component must be integral; otherwise the first component refusal. The order of the checks fixes
the refusal reason (H9′). -/
def rischSup (prod : SupInput → Option SupCert) (inp : SupInput) : SupResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hcur : checkCurve inp c = true then
      if hsrc : checkSrcS inp = true then
        match hf : (ks inp).find? (fun k => compV inp c k == .refuted) with
        | some k => .notElementary c k ⟨by simp [hcur, hsrc], List.mem_of_find?_eq_some hf,
            by simpa using List.find?_some hf⟩
        | none =>
          if hall : (ks inp).all (fun k => compV inp c k == .integral) = true then
            .integral c (by simp [hcur, hsrc, hall])
          else .refused ((firstRefusal inp c).getD .linRejected)
      else .refused .sourceMismatch
    else .refused .notCurve

/-! ## E6′–E7′: meaning -/

/-- **E6′.** A realization of the curve in `L` over the constants `C`: `x′ = 1`, `yⁿ = T(x)`,
`L = C(x, y)`. -/
structure SupRealization (inp : SupInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ inp.n = ev inp.T
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ev ∪ {y}) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The source integrand's value in a realization. -/
def SupRealization.srcVal {inp : SupInput} (R : SupRealization inp C L) : L :=
  inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)

/-- The certificate's antiderivative of the non-rational part: `Σ_k (h_k + b_k)·y^k`. -/
def SupRealization.antideriv {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) : L :=
  ((ks inp).map fun k => (R.ev (c.comp k).h + R.ev (c.comp k).lin.solVal) * R.y ^ k).sum

/-- **E7′.** What an answer means, about the **source** integrand evaluated in `x` and `y`
(ADR 0011's E7 as amended by F3; the no-generator conjunct as ADR 0013's F5-gen):
`integral`: no generator, and the source is the rational component plus the certificate's
antiderivative differentiated (`HasElementaryIntegral` is the corollary H8″); `notElementary`: no
generator, and no elementary integral with any constants. Refusals claim nothing. -/
def SupResult.Holds {inp : SupInput} (R : SupRealization inp C L) : SupResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = R.ev (inp.a.getD 0 0) + (R.antideriv c)′
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-! ## Statements for sign-off (H1′–H12′; `sorry` in the draft) -/

/-- **H1′a (the irreducibility lemma, composite `n`).** Over any field `K`, `Yⁿ − T` is irreducible
over `K(x)` for `T ∈ K[x]` squarefree of positive degree, for every `n ≥ 1`: Eisenstein at an
irreducible factor of `T`, then Gauss's lemma. Mathlib's `X_pow_sub_C_irreducible_of_prime` and
`…_iff_of_odd` do not cover `n = 4` (58 of the 80 answers). -/
theorem irreducible_X_pow_sub_of_squarefree {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {T : Polynomial K} (hT : Squarefree T) (hd : 1 ≤ T.natDegree) :
    Irreducible (Polynomial.X ^ n - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) T)) := by
  -- Proof by the ADR 0019 reviewer (`~/scratch/review-adr19/w/H1a.lean`, 2026-11-11), adopted
  -- verbatim; Eisenstein at an irreducible factor `q` of `T`, then Gauss.
  open Polynomial in (
  have hT0 : T ≠ 0 := fun h => by simp [h] at hd
  have hTu : ¬ IsUnit T := fun h => by
    rw [Polynomial.natDegree_eq_zero_of_isUnit h] at hd; omega
  obtain ⟨q, hq, hqT⟩ := WfDvdMonoid.exists_irreducible_factor hTu hT0
  set f : (Polynomial K)[X] := X ^ n - C T with hf
  have hmon : f.Monic := monic_X_pow_sub_C T (by omega)
  have hdeg : f.degree = n := degree_X_pow_sub_C (by omega) T
  have hP : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime
  have hirr : Irreducible f := by
    apply irreducible_of_eisenstein_criterion hP
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      exact fun h => hq.not_isUnit (isUnit_of_dvd_one h)
    · intro m hm
      rw [hdeg] at hm
      have hm' : m < n := by exact_mod_cast hm
      rw [hf, coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega), zero_sub]
      split_ifs
      · exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton.2 hqT)
      · simp
    · rw [hdeg]; exact_mod_cast (by omega : 0 < n)
    · rw [hf, coeff_sub, coeff_X_pow, coeff_C, if_neg (by omega), if_pos rfl, zero_sub,
        Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro h
      exact hq.not_isUnit (hT q (by rwa [← pow_two]))
    · exact hmon.isPrimitive
  have := (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc K)).1 hirr
  simpa [hf, Polynomial.map_sub, Polynomial.map_pow] using this
  )

/-- **H1′.** A checked curve: `T` squarefree over every field of characteristic 0, `deg T ≥ 2`,
`n ≥ 3`, and `Yⁿ − T` irreducible over `K(x)`. -/
theorem checkCurve_irreducible {inp : SupInput} {c : SupCert} (h : checkCurve inp c = true)
    (K : Type) [Field K] [CharZero K] :
    let Tk : Polynomial K := (Frac.toRFEquiv inp.T).num.map (algebraMap ℚ K)
    3 ≤ inp.n ∧ Squarefree Tk ∧ 2 ≤ Tk.natDegree ∧
      Irreducible (Polynomial.X ^ inp.n - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) Tk)) := by
  sorry

/-- **H2′.** The meaning of `toS`: on a checked curve, a source expression's value is
`Σ_{k<n} ev(u_k)·y^k`. -/
theorem toS_sound {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {e : XYExpr} {u : SElt} (h : toS inp.n inp.T e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0) =
      ((List.range inp.n).map fun k => R.ev (u.get k) * R.y ^ k).sum := by
  sorry

/-- **H3′.** `ev` intertwines `d/dx`; `y′ = (T′/(n·T))·y`. -/
theorem SupRealization.deriv {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) (g : Lvl 0) :
    (R.ev g)′ = R.ev (D0 g) ∧ R.y′ = R.ev (D0 inp.T / (((inp.n : ℚ) : Lvl 0) * inp.T)) * R.y := by
  sorry

/-- **H4′ (the eigen-splitting).** On a checked curve, `Σ_{k<n} a_k·y^k` has an elementary integral
iff every component `a_k·y^k`, `k = 1 … n−1`, has one; with and without new constants. (The
proof uses `y ↦ ζ·y`, `ζ ∈ C` a primitive `n`-th root of unity.) -/
theorem hasElementaryIntegral_comp_iff {inp : SupInput} {c : SupCert}
    (hc : checkCurve inp c = true) (R : SupRealization inp C L) (a : List (Lvl 0)) :
    (HasElementaryIntegral L ((List.range inp.n).map fun k => R.ev (a.getD k 0) * R.y ^ k).sum ↔
      ∀ k ∈ ks inp, HasElementaryIntegral L (R.ev (a.getD k 0) * R.y ^ k)) ∧
    (HasElementaryIntegralAnyConstants L
        ((List.range inp.n).map fun k => R.ev (a.getD k 0) * R.y ^ k).sum ↔
      ∀ k ∈ ks inp, HasElementaryIntegralAnyConstants L (R.ev (a.getD k 0) * R.y ^ k)) := by
  sorry

/-- **H5′ (residue-free Liouville on `yⁿ = T`).** On a checked curve, for a polynomial `cp` and a
component `k` with `n ∤ k·deg T`: if `(cp/T)·y^k` has an elementary integral (new constants
allowed), it has an antiderivative in `L`. -/
theorem residueFree_algebraic {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    (hinf : infFree inp k = true)
    (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.ev inp.T * R.y ^ k)) :
    ∃ v : L, v′ = R.ev cp / R.ev inp.T * R.y ^ k := by
  sorry

/-- **H6′ (the degree bound).** On a checked curve, if `v′ = (cp/T)·y^k` (`cp` a polynomial,
`0 < k < n`), then `v = a + b(x)·y^k` with `a ∈ C`, `b ∈ C[x]`, `n·T·b′ + k·T′·b = n·cp`, and
`deg b ≤ deg cp + 1 − deg T`. -/
theorem antideriv_poly_bound {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (R : SupRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {k : ℕ} (hk : k ∈ ks inp)
    {v : L} (hv : v′ = R.ev cp / R.ev inp.T * R.y ^ k) :
    ∃ (a : C) (b : Polynomial C),
      v = algebraMap C L a + (b.eval₂ (algebraMap C L) (R.ev (Lvl.x 0))) * R.y ^ k ∧
      (b = 0 ∨ (b.natDegree : ℤ) ≤ (pdeg cp : ℤ) + 1 - pdeg inp.T) ∧
      (inp.n : Polynomial C) * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) *
          Polynomial.derivative b
        + (k : Polynomial C) *
          Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) * b
        = (inp.n : Polynomial C) * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num := by
  sorry

/-- **H7′.** On a checked curve, an accepted inconsistency vector for component `k` excludes every
polynomial `b` over `C` within the bound. -/
theorem checkLinK_incons_sound {inp : SupInput} {c : SupCert} {k : ℕ} {lam : List ℚ}
    (hc : checkCurve inp c = true) (hk : k ∈ ks inp)
    (hl : (c.comp k).lin = .incons lam) (hlin : checkLinK inp c k = true) (b : Polynomial C)
    (hb : b = 0 ∨ (b.natDegree : ℤ) ≤ degBoundK inp c k) :
    (inp.n : Polynomial C) * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) *
        Polynomial.derivative b
      + (k : Polynomial C) *
        Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.T).num) * b
      ≠ (inp.n : Polynomial C) *
        Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv (crK inp c k)).num := by
  sorry

/-- **H8′ (soundness).** Every answer holds in every realization, for every producer. -/
theorem rischSup_sound (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) : (rischSup prod inp).Holds R := by
  sorry

/-- **H8″.** An `integral` answer gives an elementary integral of the source. -/
theorem rischSup_hasElementaryIntegral (prod : SupInput → Option SupCert) (inp : SupInput)
    (R : SupRealization inp C L) {c : SupCert}
    {h : checkCurve inp c && checkSrcS inp && (ks inp).all (fun k => compV inp c k == .integral)
      = true}
    (he : rischSup prod inp = .integral c h) : HasElementaryIntegral L R.srcVal := by
  sorry

/-- **H9′.** Each refusal reason occurs exactly when the checks fail in the run's order. -/
theorem rischSup_refused_iff (prod : SupInput → Option SupCert) (inp : SupInput) :
    (rischSup prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (∀ c, prod inp = some c →
      (rischSup prod inp = .refused .notCurve ↔ checkCurve inp c = false) ∧
      (rischSup prod inp = .refused .sourceMismatch ↔
        checkCurve inp c = true ∧ checkSrcS inp = false) ∧
      (∀ r, r ≠ .noCertificate → r ≠ .notCurve → r ≠ .sourceMismatch →
        (rischSup prod inp = .refused r ↔
          checkCurve inp c = true ∧ checkSrcS inp = true ∧
          (∀ k ∈ ks inp, compV inp c k ≠ .refuted) ∧ firstRefusal inp c = some r))) := by
  sorry

/-- **H10′ (non-vacuity).** A checked curve has realizations over every algebraically closed `C`
of characteristic 0. -/
theorem exists_supRealization {inp : SupInput} {c : SupCert} (hc : checkCurve inp c = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (SupRealization inp C L) := by
  sorry

/-- **H12′ (consistency).** Two producers never give `integral` and `notElementary` on one input. -/
theorem rischSup_consistent (prod₁ prod₂ : SupInput → Option SupCert) (inp : SupInput)
    {c₁ : SupCert} {h₁ : _} (he₁ : rischSup prod₁ inp = .integral c₁ h₁)
    {c₂ : SupCert} {k : ℕ} {h₂ : _} : rischSup prod₂ inp ≠ .notElementary c₂ k h₂ := by
  sorry

end Risch.Super
```

## Appendix B: the tests (`~/scratch/adr19/Tests.lean`, verbatim; draft v2; compiled appended to Appendix A)

```lean

/-! # ADR 0019 draft tests (Appendix B): compiled appended to `Draft.lean`

Every exit of `rischSup` with an honest input, the forgeries (rule 9b), the degenerate rows
(checklist item 2), and path tests on real Rubi entries. Certificates are written by hand
(stand-ins, checklist item 6); S4's producer computes them. -/

namespace Risch.Super.Tests

open Risch Risch.G0 Risch.Hyp Risch.Super

local notation "X" => Lvl.x 0

def kind {inp : SupInput} : SupResult inp → String
  | .integral .. => "integral"
  | .notElementary _ k _ => s!"notElementary {k}"
  | .refused r => s!"refused {repr r}"

def R (r : SupRefuse) : String := s!"refused {repr r}"

/-- The run with the stored components computed by `toS` (an honest front end). -/
def run (n : ℕ) (T : Lvl 0) (s : XYExpr) (c : SupCert) : String :=
  kind (rischSup (fun _ => some c) ⟨n, T, s, ((toS n T s).getD [])⟩)

/-- The run with stored components given explicitly (a forged front end). -/
def runA (n : ℕ) (T : Lvl 0) (s : XYExpr) (a : List (Lvl 0)) (c : SupCert) : String :=
  kind (rischSup (fun _ => some c) ⟨n, T, s, a⟩)

-- curves and Bézout pairs s·T + t·T′ = 1
def T2 : Lvl 0 := 3 * X ^ 2 + 2           -- y⁴ = 3x² + 2 (genus 1), Rubi 1.1.2.2's 56 entries
def bz2 : Lvl 0 × Lvl 0 := (1 / 2, -X / 4)
def T3 : Lvl 0 := X ^ 3 + 1               -- y³ = x³ + 1 (genus 1)
def bz3 : Lvl 0 × Lvl 0 := (1, -X / 3)
def Q2 : Lvl 0 := X ^ 2 + 1               -- y³ = x² + 1 (genus 1)
def bzq : Lvl 0 × Lvl 0 := (1, -X / 2)

def cert (bz : Lvl 0 × Lvl 0) (w : List CompWit) : SupCert := ⟨bz.1, bz.2, w⟩
/-- `k − 1` default witnesses, then `w` at component `k`. -/
def at_ (k : ℕ) (w : CompWit) : List CompWit := List.replicate (k - 1) ⟨0, .sol 0⟩ ++ [w]

-- sources
def sInvY : XYExpr := .inv .y                                   -- 1/y
def sXInvY : XYExpr := .mul .x (.inv .y)                        -- x/y
def sX2InvY : XYExpr := .mul (.pow .x 2) (.inv .y)              -- x²/y
def sInvY2 : XYExpr := .inv (.pow .y 2)                         -- 1/y²
def sX2Y : XYExpr := .mul (.pow .x 2) .y                        -- x²·y

/-! ## Sanity of E1′ (`toS`): the basis and the wrap-around -/

#guard toS 4 T2 .y == some [0, 1, 0, 0]
#guard toS 4 T2 (.pow .y 4) == some [T2, 0, 0, 0]                       -- y⁴ = T
#guard toS 4 T2 (.pow .y 5) == some [0, T2, 0, 0]
#guard toS 4 T2 sInvY == some [0, 0, 0, 1 / T2]                         -- 1/y = y³/T
#guard toS 3 T3 sInvY2 == some [0, 1 / T3, 0]                           -- 1/y² = y/T
#guard toS 4 T2 (.mul .y (.inv .y)) == some [1, 0, 0, 0]
#guard toS 4 T2 (.inv (.add .y (.rat 1))) == none                       -- non-monomial: refused
#guard toS 4 T2 (.inv (.add .y (.neg .y))) == none                      -- inverse of 0
#guard toS 4 T2 (.gen 0) == none

/-! ## Honest inputs: every answer -/

-- ∫ dx/(3x²+2)^{1/4} (Rubi 1.1.2.2 line 1182, special): component 3, c = 1, N = −1, λ = [1]
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .incons [1]⟩)) == "notElementary 3"
-- ∫ x dx/(3x²+2)^{1/4}: b = 2/9 (`((2/9)·y³)′ = x·y³/T`)
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .sol (2/9)⟩)) == "integral"
-- path test (Rubi 1.1.2.2 line 1181, special): ∫ x² dx/(3x²+2)^{1/4}; columns 18x, 30x²+8;
-- right side 4x²; λ = (−30, 0, 8)
#guard run 4 T2 sX2InvY (cert bz2 (at_ 3 ⟨0, .incons [-30, 0, 8]⟩)) == "notElementary 3"
-- path test (Rubi 1.3.2 line 1691, elementary): ∫ (3 + x)/(x² + 6x)^{1/3} = (3/4)(x² + 6x)^{2/3}:
-- 1/y = y²/T, component 2, c = 3 + x, N = 0, b = 3/4; Bézout s = −1/9, t = (x + 3)/18
def T6 : Lvl 0 := X ^ 2 + 6 * X
#guard run 3 T6 (.mul (.add (.rat 3) .x) (.inv .y))
  (cert (-1 / 9, (X + 3) / 18) (at_ 2 ⟨0, .sol (3/4)⟩)) == "integral"
-- ∫ dx/(x²+1)^{2/3} on y³ = x² + 1: 1/y² = y/T, component 1, refuted (Chebyshev agrees)
#guard run 3 Q2 sInvY2 (cert bzq (at_ 1 ⟨0, .incons [1]⟩)) == "notElementary 1"
-- ∫ x²·(x³+1)^{1/3} = (x³+1)^{4/3}/4: component 1 with 3 | 1·3, integral needs no residue check
#guard run 3 T3 sX2Y (cert bz3 (at_ 1 ⟨0, .sol (T3 / 4)⟩)) == "integral"
-- ∫ (x³+1)^{1/3} (not elementary, Chebyshev), but 3 | 1·3: a refutation is refused
#guard run 3 T3 .y (cert bz3 (at_ 1 ⟨0, .incons [2, 0, 0, -1]⟩)) == R .residueAtInfinity
-- the Hermite part: (y/x)′ on y⁴ = T2 is (3/(2T))·y − y/x²; h = 1/x leaves c = 0
def sDyx4 : XYExpr := .add (.mul (.rat (3/2)) (.mul .y (.inv (.add (.mul (.rat 3) (.pow .x 2)) (.rat 2)))))
                          (.neg (.mul .y (.inv (.pow .x 2))))
#guard run 4 T2 sDyx4 (cert bz2 (at_ 1 ⟨1 / X, .sol 0⟩)) == "integral"
-- … and without it, the remainder is not a polynomial
#guard run 4 T2 sDyx4 (cert bz2 (at_ 1 ⟨0, .sol 0⟩)) == R .hermiteRejected
-- a finite residue: ∫ dx/(x·(x³+1)^{1/3}) (residues ζʲ at the places over 0): no Hermite part works
#guard run 3 T3 (.inv (.mul .x .y)) (cert bz3 (at_ 2 ⟨0, .incons [1]⟩)) == R .hermiteRejected
#guard run 3 T3 (.inv (.mul .x .y)) (cert bz3 (at_ 2 ⟨1 / X, .incons [1]⟩)) == R .hermiteRejected
-- no certificate
#guard kind (rischSup (fun _ => none) ⟨4, T2, sInvY, [0, 0, 0, 1 / T2]⟩) == R .noCertificate

/-! ## H4′ in the run: one refuted component decides, whatever the others are -/

-- 1/y + 1/(x·y²) on y⁴ = T2: component 2 (1/(x·T)·y²) has a finite residue, component 3 is refuted
def sMix : XYExpr := .add sInvY (.inv (.mul .x (.pow .y 2)))
#guard run 4 T2 sMix (cert bz2 [⟨0, .sol 0⟩, ⟨0, .sol 0⟩, ⟨0, .incons [1]⟩]) == "notElementary 3"
-- … and an integral component plus a refused one is refused, not integral
def sMix2 : XYExpr := .add sXInvY (.inv (.mul .x (.pow .y 2)))
#guard run 4 T2 sMix2 (cert bz2 [⟨0, .sol 0⟩, ⟨0, .sol 0⟩, ⟨0, .sol (2/9)⟩]) == R .hermiteRejected

/-! ## Forgeries (rule 9b) -/

-- the curve
#guard run 4 T2 sInvY (cert (1, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve          -- wrong Bézout
#guard run 2 T2 sInvY (cert bz2 (at_ 1 ⟨0, .incons [1]⟩)) == R .notCurve              -- n = 2 (stage 2a)
#guard run 4 (X ^ 2 * (X + 1)) sInvY (cert (1, -X / 3) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
#guard run 4 (1 / X ^ 3) sInvY (cert (X ^ 3, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
-- a "Bézout pair" with non-polynomial entries for a non-squarefree T (ADR 0011's probe p1)
-- a genuine identity s·T + t·T′ = 1 with s = 1/T, t = 0 for the non-squarefree T = x²(x+1)
#guard decide ((1 / (X ^ 2 * (X + 1))) * (X ^ 2 * (X + 1)) + 0 * D0 (X ^ 2 * (X + 1)) = 1)
#guard run 4 (X ^ 2 * (X + 1)) sInvY (cert (1 / (X ^ 2 * (X + 1)), 0) (at_ 3 ⟨0, .incons [1]⟩))
  == R .notCurve
-- the source
#guard runA 4 T2 sInvY [0, 0, 0, 2 / T2] (cert bz2 (at_ 3 ⟨0, .incons [1]⟩)) == R .sourceMismatch
#guard runA 4 T2 sInvY [0, 0, 1 / T2] (cert bz2 (at_ 3 ⟨0, .incons [1]⟩)) == R .sourceMismatch  -- short list
#guard runA 4 T2 (.gen 0) [0, 0, 0, 0] (cert bz2 []) == R .sourceMismatch
#guard runA 4 T2 (.inv (.add .y (.rat 1))) [0, 0, 0, 0] (cert bz2 []) == R .sourceMismatch
-- the system
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .sol 1⟩)) == R .linRejected               -- wrong b
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .sol (1 / X)⟩)) == R .linRejected         -- b not a polynomial
#guard run 4 T2 sXInvY (cert bz2 (at_ 3 ⟨0, .incons [0, 1]⟩)) == R .linRejected       -- solvable: no λ works
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .incons [0]⟩)) == R .linRejected           -- λ kills the right side
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .incons []⟩)) == R .linRejected            -- empty λ
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨0, .sol 0⟩)) == R .linRejected                -- b = 0 but c ≠ 0
-- a witness for the wrong component index is a default witness for the right one
#guard run 4 T2 sInvY (cert bz2 (at_ 1 ⟨0, .incons [1]⟩)) == R .linRejected
-- the Hermite part moving residues: a nonzero h on an honest refutation keeps c polynomial or not
#guard run 4 T2 sInvY (cert bz2 (at_ 3 ⟨X, .incons [1]⟩)) != "integral"

/-! ## Degenerate settings (checklist item 2) -/

-- the zero integrand: every component 0, default witnesses: integral (antiderivative 0)
#guard run 4 T2 (.rat 0) (cert bz2 []) == "integral"
-- a rational integrand (only component 0): integral (the rational part is not integrated here)
#guard run 4 T2 (.mul .x .x) (cert bz2 []) == "integral"
-- y⁴ itself is rational: y⁴ = T
#guard run 4 T2 (.pow .y 4) (cert bz2 []) == "integral"
-- T constant, T of degree 1 (genus 0: G0-Q), T = 0
#guard run 4 2 sInvY (cert (1 / 2, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
#guard run 4 (X + 1) sInvY (cert (1, -X) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
#guard run 4 0 sInvY (cert (0, 0) (at_ 3 ⟨0, .incons [1]⟩)) == R .notCurve
-- n = 0, 1
#guard run 0 T2 (.rat 1) (cert bz2 []) == R .notCurve
#guard run 1 T2 (.rat 1) (cert bz2 []) == R .notCurve
-- a negative degree bound with b = 0 and c = 0
#guard run 4 T2 (.mul (.rat 0) sInvY) (cert bz2 (at_ 3 ⟨0, .sol 0⟩)) == "integral"
-- a component with gcd(k, n) > 1: k = 2 on y⁴ = T2 is √T2 (genus 0 component), 4 | 2·2:
-- ∫ dx/√(3x²+2) is elementary with a log at infinity: a refutation must be refused
#guard run 4 T2 (.inv (.pow .y 2)) (cert bz2 (at_ 2 ⟨0, .incons [1]⟩)) == R .residueAtInfinity
-- … and x/√(3x²+2) = (√(3x²+2)/3)′ is integral: b = 1/3 at k = 2
#guard run 4 T2 (.mul .x (.inv (.pow .y 2))) (cert bz2 (at_ 2 ⟨0, .sol (1/3)⟩)) == "integral"
-- n = 6 (Rubi has one entry): y⁶ = T2, 1/y = y⁵/T, k = 5, 6 ∤ 10: refutable
#guard run 6 T2 sInvY (cert bz2 (at_ 5 ⟨0, .incons [1]⟩)) == "notElementary 5"

/-! ## infFree -/

#guard infFree ⟨4, T2, .x, []⟩ 3 == true      -- 4 ∤ 6
#guard infFree ⟨4, T2, .x, []⟩ 2 == false     -- 4 | 4
#guard infFree ⟨3, T3, .x, []⟩ 1 == false     -- 3 | 3
#guard infFree ⟨3, Q2, .x, []⟩ 2 == true      -- 3 ∤ 4

/-! ## Reviewer's KEEP guards (review 2026-11-11, M-1 to M-3; mutants M9, M10, M11 change answers
and survived draft v1's guards). Copied from `~/scratch/review-adr19/Tests-keep.lean`. -/

-- KEEP (M9, `isPoly c.t`): T = x² (not squarefree) with the genuine identity 0·T + (1/(2x))·T′ = 1
#guard run 4 (X ^ 2) (.mul .y (.inv (.pow .x 2))) (cert (0, 1 / (2 * X)) (at_ 1 ⟨0, .incons [1]⟩))
  == R .notCurve
-- KEEP (M11, `isPoly inp.T`): T = (x²+1)/x with polynomial s = x³/2, t = −x⁴/2 − x²
#guard decide ((X ^ 3 / 2) * ((X ^ 2 + 1) / X) + (-X ^ 4 / 2 - X ^ 2) * D0 ((X ^ 2 + 1) / X) = 1)
#guard run 3 ((X ^ 2 + 1) / X) (.rat 0) (cert (X ^ 3 / 2, -X ^ 4 / 2 - X ^ 2) []) == R .notCurve
-- KEEP (M10, the k/n in c_k): (x·y²)′ on y³ = x² + 1, a Hermite part at k = 2 with k ≠ 1
def sDxy2 : XYExpr :=
  .mul (.add (.rat 1) (.mul (.rat (4/3)) (.mul (.pow .x 2) (.inv (.add (.pow .x 2) (.rat 1))))))
    (.pow .y 2)
#guard run 3 Q2 sDxy2 (cert bzq [⟨0, .sol 0⟩, ⟨X, .sol 0⟩]) == "integral"
#guard run 3 Q2 sDxy2 (cert bzq [⟨0, .sol 0⟩, ⟨X, .incons [7, 0, -3]⟩]) == R .linRejected

end Risch.Super.Tests

namespace Risch.Super.Controls

/-! ## H1′a's hypotheses are needed (statement-level controls) -/

open Polynomial in
/-- `T = x²` (not squarefree): `Y² − x²` factors. -/
example : ¬ Irreducible (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) := by
  intro h
  set r := algebraMap ℚ[X] (RatFunc ℚ) X
  have e : (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) =
      (X - C r) * (X + C r) := by rw [map_pow, C_pow]; ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;>
    · have := natDegree_eq_zero_of_isUnit h1
      simp at this

open Polynomial in
/-- `T = 4` (degree 0, squarefree as a unit): `Y² − 4` factors. -/
example : ¬ Irreducible (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) 4) : (RatFunc ℚ)[X]) := by
  intro h
  have e : (X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) 4) : (RatFunc ℚ)[X]) =
      (X - C 2) * (X + C 2) := by
    rw [show (4 : ℚ[X]) = 2 ^ 2 by norm_num, map_pow, C_pow, map_ofNat]; ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;>
    · have := natDegree_eq_zero_of_isUnit h1
      simp at this

open Polynomial in
/-- `n = 4`, `T = x²` (not squarefree; review N-2): `Y⁴ − x² = (Y² − x)(Y² + x)` factors. -/
example : ¬ Irreducible (X ^ 4 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) := by
  intro h
  set r := algebraMap ℚ[X] (RatFunc ℚ) X
  have e : (X ^ 4 - C (algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2)) : (RatFunc ℚ)[X]) =
      (X ^ 2 - C r) * (X ^ 2 + C r) := by rw [map_pow, C_pow]; ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;>
    · have := natDegree_eq_zero_of_isUnit h1
      simp [natDegree_sub_C, natDegree_add_C] at this

end Risch.Super.Controls
```
