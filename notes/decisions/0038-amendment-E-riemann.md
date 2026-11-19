# ADR 0038 amendment E: G5c's third milestone (C1 + C3: Riemann's inequality, `red(D)` torsion on `C̄`)

**Status:** v2, **signed off by the lead (2026-11-19)**: E-D1–E-D4 and E-S1–E-S5, with review L-1
option (a) (`PrinK`'s support conjunct). The review is `notes/reviews/2026-11-19-adr38E.md` (of v1,
`d36464d3`); v2 folds in its findings (§Changes in v2). Milestone 3 is built on branch `g5c-m3` under
E-T1–E-T5.

- **Branch:** `adr38-amendE` (`~/scratch/wt-adr38e`).
- **Scratch:** `~/scratch/adr38e/` (`Draft.lean`, `Tests.lean`, `mutants.json`, logs).
- **Inputs:**
  - the re-projection after milestone 2 (amendment D, §Re-projection after milestone 2; working file
    `~/scratch/g5c-scope/REPROJECT-M3.md`);
  - milestone 2's code on `main` (`Risch/G5/Red*.lean`).
- **Draft environment:**
  - The draft imports `Risch.G5.RedDeg` and `Risch.G5.RedPrincipal` (milestone 2).
  - v1 was compiled in `~/scratch/wt-g5c-m2` (`e7c3241b`), whose `Risch/` is identical to the gate's
    merge result. v2 is compiled in `~/scratch/wt-g5c-m3` (`aeabe41f`, `main`), and also imports
    `Mathlib.NumberTheory.Real.Irrational` (for the review's `rev_not_ratK_sqrt2`).

## The lead's decision (2026-11-19), verbatim

> Agreed: milestone 3 = C1 + C3 (ending at red(D) torsion on C̄),
> starting with amendment E (L-space on the ordK side, linear
> equivalence on C̄, the Frobenius action on points, ordK's invariance
> under automorphisms, red(D)'s Frobenius stability; one generic
> Riemann core serving ℚ via D-S2 and F_q via Frobenius orbits);
> milestone 4 = C4 + C5 with amendment F. Your stop triggers, as
> proposed. [...] After the gate: draft amendment E with the full
> checklist (--strict-listings) and stop for my review brief.

## The lead's answers on v1 (2026-11-19), verbatim

> Answers: (1) keep the p-integral witness hypothesis on E-S4/E-S5,
> recording "C5 chooses p past the bound" as C5's obligation; (2) E-S2
> for any place A; (3) E-S1's "r linearly independent elements" is
> acceptable if C3's counting needs only that (the review will check).
> Also: W as its own milestone, agreed; record ZCert completeness
> (Zassenhaus) as W's prerequisite, to be scoped before W is planned.
> The review is starting.

(Recorded in amendment D on `main`, `aeabe41f`.)

## The lead's sign-off (2026-11-19), verbatim

> ADR 0038 amendment E review: copy ~/scratch/review-adr38E/REPORT.md
> verbatim into notes/reviews/ with the provenance check. Signed off:
> E-D1–E-D4 and E-S1–E-S5, with L-1 option (a): add the conjunct
> ∀ P, D P ≠ 0 → onCurveK n F P to PrinK, with rev_linEqK_offcurve as
> its control. Fold in: L-2 rev_lkq_nonrational; L-3 the corrected
> reason for embeddings ("what C1c counts; on algebraically closed K
> they agree with automorphisms"), with rev_not_ratK_sqrt2; L-4 drop or
> annotate the monic conjunct (C5's obligation is the three polyInt
> conjuncts); L-5 the re-derived rows (C1a, C1c, C3c; total
> 2,875–6,290; E-T5 stays at 7,850), and add "a point over every place"
> to C1d's list. The two nits. Record the sign-off, merge the amendment
> (docs-only, under the lock), and build milestone 3 under E-T1–E-T5.

## Changes in v2

| finding | change |
|---|---|
| L-1 (option (a)) | `PrinK` gains the conjunct `∀ P, D P ≠ 0 → onCurveK n F P`. `rev_linEqK_offcurve` now states the off-curve degree-1 divisor is **not** `∼ 0` and is the conjunct's control; mutant P13 (the conjunct dropped) is caught by it by value. `prinK_x`, `prinK_one` and `prinK_b_ne_zero` re-proved (the support of `div(x)` checked). |
| L-2 | `rev_ordK_x2p1_I`, `rev_lkq_nonrational` added to the tests (`k = ℚ ⊆ ℂ`, `1 ∉ LKq` with `q₀ = x² + 1`); Y2 caught by value. |
| L-3 | The reason for embeddings corrected (§Definitions); `rev_minpoly_sqrt2`, `rev_not_ratK_sqrt2` added to the tests; Y1 caught by value (false under Y1: the reviewer's `rev_ratK_sqrt2_underY1`). |
| L-4 | The monic conjunct dropped from E-S4/E-S5's `hint` (implied by `checkSupp`: `rev_hint_monic_of_checkSupp`, added to the tests). C5's obligation is the three `polyInt` conjuncts. |
| L-5 | C1a, C1c and C3c re-derived at 0.85× (§Estimate); total 2,875–6,290; E-T5 stays at 7,850. The ultrametric inequality dropped from C1b; `inR_of_regular` and the unwitnessed-place degree count dropped from C1d; "a point over every place" added to C1d. |
| nit 1 | `lkq_q0`'s control row says the step to `b = 0` (`nrmK b = 0 ⇒ b = 0`, `yⁿ − F` irreducible) is argued. |
| nit 2 | The embedding count C1c uses: `Field.finSepDegree_eq_finrank_of_isSeparable` with `IntermediateField.card_algHom_adjoin_integral` (Reuse). |
| spec | `mutants.json`: P2, P3 re-anchored on the new `PrinK` text; P13 added; the review's Y1–Y7 added. 20 mutants, 20 caught, exit 0 (§8). |

The reviewer's `RevE.lean` is appended to the tests verbatim apart from its header, its three
`L-?` labels, and `rev_linEqK_offcurve` (negated, as above).

## Summary

- **What milestone 3 delivers to C4/C5:**
  - **(i)** over `ℚ`, every divisor class has a maximally reduced representative along any place
    (`exists_reduced`, C1). This gives `X = red_A(m·D)`.
  - **(ii)** at a good prime, `red(D)` of a degree-0 `D` is torsion on `C̄` (`redDiv_torsion`, C3).
    This gives the `m` with `m·D̄ ∼ 0`.
- **One Riemann core, two consumers (the lead's decision).** `riemann_core` (E-S1) is Riemann's
  inequality `ℓ_k(D) ≥ deg D − g + 1` on `yⁿ = F` over an algebraically closed `K`, counted over a
  perfect coefficient field `k ⊆ K`, for `D` defined over `k` (E-D3).
  - Over `ℚ` (`K = 𝕂`), it reaches `Place C` through D-S2: all points over a place have the same
    order, and their number is the place's degree (D-S3b).
  - Over `F_p` (`K = 𝓀[𝕂]`), the classes are Frobenius orbits: `ordK_map` (E-S3) and `redDiv_frob`
    (E-S4) make `red(D)` defined over `F_p`.
- **Why counting over `k` matters.** The pigeonhole of C3 needs the representatives `D′_N` of
  `N·D̄ + g∞̄` to be defined over `F_p`, so that only finitely many occur. Riemann's inequality over
  `𝓀[𝕂]` alone would give no finiteness. Over `F_p`, `D′_N` is an effective divisor of degree `g`
  defined over `F_p`, so it is supported on points over `F_{p^j}`, `j ≤ g`. Then `D′_N = D′_M` gives
  `(N − M)·D̄ ∼ 0` directly; uniqueness of reduced representatives on `C̄` is not needed. The base point
  is `∞̄`, which is always rational (`gcd(n, d) = 1`), so C3 needs no `A`.
- **Riemann's inequality, not Riemann–Roch.** Only the lower bound is stated, as in the standard
  proof:
  - the coordinate vectors of weight `≤ N` (`ordK ≥ −N` at `∞`) span at least `N − g + 1`
    dimensions (the Weierstrass semigroup `⟨n, d⟩` has `g` gaps; G5b's `holoIdx` count);
  - each zero condition of order `c` at a point whose field has degree `d_P` over `k` costs at most
    `c·d_P` dimensions over `k`;
  - the conditions at a class are those at one point (C1b, C1c).
- **Evidence.**
  - The definitions are not computable, so the evidence is proved lemmas.
  - **22 sanity lemmas in the draft** (below), including a full divisor computation on an instance
    (`prinK_x`: `div(x) = (0, 1) + (0, −1) − 2∞` on `y² = x + 1`).
  - Two statement-level controls in the tests, and the review's six guards (v2).
  - The shared harness, proofs on: **20 mutants** (§8).
- **Estimate (re-derived in v2, review L-5):** C1 1,565–3,585, C3 1,110–2,305, tests 200–400;
  **2,875–6,290**.

## Definitions for sign-off (`~/scratch/adr38e/Draft.lean`, Appendix A)

| # | names | content | status |
|---|---|---|---|
| E-D1 | `cstK`, `PrinK`, `LinEqK` | `cstK n q`: the coordinate vector of `q ∈ K[x]` (on `y⁰`). `PrinK n F D b q`: `q ≠ 0`, `D` supported on the curve (v2, L-1), and at every point of `yⁿ = F`, `ordK b = ordK (cstK q) + D` (`D = div(b/q)`; D-S3e's form). `LinEqK n F D E`: `D − E` is principal | **signed off** (v2) |
| E-D2 | `LKq` | `q₀·L(D)` over `k`: the `b ∈ k[x]ⁿ` with `ordK (cstK q₀) − D ≤ ordK b` at every point of the curve over `K` | **signed off** |
| E-D3 | `RatK` | `D` is defined over `k`: for every affine `(ξ, η)` and every `k`-embedding `σ : k(ξ, η) → K`, `D(σξ, ση) = D(ξ, η)` | **signed off** |
| E-D4 | `frobPt` | Frobenius on points: `(ξ, η) ↦ (ξ^p, η^p)`, `∞ ↦ ∞` (Mathlib's `frobenius`) | **signed off** |

- **Why `RatK` is stated with embeddings, not automorphisms of `K`** (corrected in v2, review L-3).
  - Embeddings are what C1c counts: the class of `P` is the set of images of `P` under the
    `k`-embeddings of `k(P)`, and their number is `[k(P) : k]`.
  - On algebraically closed `K` they agree with automorphisms: every `k`-embedding of a finitely
    generated subfield extends to an automorphism of `K`. Every statement here has `K` algebraically
    closed, so stating `RatK` with automorphisms (the review's mutant Y1) would be equivalent on every
    use. v1's reason ("an automorphism of `ℚ̄_p` fixes `ℚ_p`") was wrong: `ℚ̄_p ≅ ℂ` abstractly, and
    automorphisms need not preserve `ℚ_p`.
  - The definition as written is pinned on a `K` no statement uses: over `ℝ ⊇ ℚ`, `{(√2, 0)}` is
    not `RatK` (`rev_not_ratK_sqrt2`), while it would be under Y1 (`ℝ` has no nontrivial
    automorphisms).
  - Over `F_p ⊆ 𝓀[𝕂]`, the `F_p`-embeddings of a finite field are the powers of Frobenius. So E-D4
    gives E-D3 for Frobenius-stable divisors (a proof step of `redDiv_torsion`).
- **Why `LKq` has a fixed denominator.** No function field is built on the `ordK` side. With `q₀`
  fixed, `LKq` is a `Set` of `k[x]ⁿ`, and E-S1 counts linearly independent elements of it. E-S1's
  proof produces them as a basis of a common kernel of linear maps on the weight-`≤ N` space, so no
  ultrametric inequality for `ordK` is needed (review L-5). When `q₀` clears `D`'s affine poles
  (E-S1's `hpole`), `LKq = q₀·L(D)`.
- **`D` supported on the curve in `PrinK`** (v2, review L-1 option (a)). `PrinK`'s equation reads only
  points of the curve; without the conjunct, `D`'s values off the curve were unconstrained and a
  degree-1 divisor at an off-curve point was principal. `rev_linEqK_offcurve` is the control.
- **`b ≠ 0` is not in `PrinK`.** It follows from `q ≠ 0`, because `ordK (cstK q)` is finite at `∞`
  (`prinK_b_ne_zero`). Stating it would be a dead conjunct.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| E-S1 | `riemann_core` | `K` algebraically closed, `k` perfect, `(n : K) ≠ 0`, `n ≥ 2`, `F ∈ k[x]` separable over `K`, `gcd(n, deg F) = 1`; `D` defined over `k` (`RatK`), supported on the curve; `q₀ ≠ 0` clearing `D`'s affine poles ⇒ `r` `k`-independent elements of `LKq k n F q₀ D` with `deg D − g + 1 ≤ r`, `g = (n − 1)(deg F − 1)/2` | C1a–C1c |
| E-S2 | `exists_reduced` | `superF C = some f`, Bézout pair, `gcd(n, deg f) = 1`, any place `A`, any `D : Divisor C` ⇒ `∃ E r a`, `IsReducedAlong C A E` and `PrincipalRel C D (E + r·A) a` | C1d |
| E-S3 | `ordK_map` | `σ : K →+* L`, `(n : K) ≠ 0` ⇒ `ordK n (σF) (σb) (σP) = ordK n F b P` | C3a |
| E-S4 | `redDiv_frob` | `goodRed5`, `gcd = 1`, `checkSupp`, `checkMults`, finite witnesses `p`-integral (`μ`, `α`, `ys₀` `p`-integral; `μ` monic is implied by `checkSupp`, v2 L-4), `D = wdivFun s m` ⇒ `redDiv D (frobPt p P̄) = redDiv D P̄` | C3b |
| E-S5 | `redDiv_torsion` | E-S4's hypotheses and `degE s m + Σ_{at ∞} mult·deg μ = 0` (amendment C's `degW`; D-S3c's right side) ⇒ `∃ N ≥ 1, LinEqK n f̄ (N·redDiv D) 0` | C3 |

All five are **signed off** (2026-11-19); E-S4/E-S5 in v2's form (L-4).

**Sanity lemmas (proved, in the draft):**
- **E-D1:**
  - `ordK_zero'` (`ordK 0 = ⊤`), `ordK_cstK_one` (`ordK 1 = 0` everywhere);
  - `nrmK_x2`, `ordK_x2_zero`, `ordK_x2_ne`, `ordK_x2_branch`;
  - **`prinK_x`** (`div(x) = (0,1) + (0,−1) − 2∞` on `y² = x + 1`, `2 ≠ 0`: every point of the curve
    checked);
  - `prinK_one`, `not_prinK_q0`, `prinK_b_ne_zero`, `linEqK_refl`, `linEqK_divx`.
- **E-D2:** `ordK_aff_nonneg`, `one_mem_LKq` (`1 ∈ L(0)`), `x_not_mem_LKq` (`x ∉ L(0)`, its pole at
  `∞`), `x_mem_LKq` (`x ∈ L(2∞)`), `inv_x_not_mem_LKq` (`1/x ∉ L(0)`: the denominator is read).
- **E-D3** (over `ℂ`, `k = ℚ`, with complex conjugation): `not_ratK_I` (`{(i, 0)}` is not defined
  over `ℚ`), `not_ratK_I2` (`{(0, i)}`: the second coordinate is moved too), `ratK_I_pair`
  (`{(i, 0), (−i, 0)}` is defined over `ℚ`).
- **E-D4:** `frobPt_some`, `frobPt_none`.

**The review's guards (proved, in the tests, v2):** `rev_linEqK_offcurve` (E-D1, L-1),
`rev_ordK_x2p1_I` and `rev_lkq_nonrational` (E-D2 with `k ≠ K`, L-2), `rev_minpoly_sqrt2` and
`rev_not_ratK_sqrt2` (E-D3 on `ℝ`, L-3), `rev_hint_monic_of_checkSupp` (L-4).

**Proof sketches** (*our reading*):

- **E-S1 (C1a–C1c).**
  - **(a) Weights.** `ordK` at `∞` of `Σ bₖ yᵏ` is `−max_k (n·deg bₖ + k·d)` (`natDegree_nrmK_eq`,
    milestone 2, generic in `K`). The exponents `n·i + d·k` (`k < n`) are distinct, so the
    coordinate vectors of weight `≤ N` have dimension `#{(i, k) : n·i + d·k ≤ N} ≥ N − g + 1` (the
    semigroup `⟨n, d⟩` has `g` gaps; G5b's `holoIdx` count).
  - **(b) Conditions.**
    - `{b : ordK b P ≥ c}` is cut out by `c` `K`-linear functionals on `b`. These are the Taylor
      coefficients of the branch sum at `η ≠ 0`, and the `n·i + k` weights at a branch point, where
      `ordK = min_k (n·ord_ξ bₖ + k)` (`f` has a simple root there, so `y` is a uniformizer: the
      weight argument of (a) at `ξ`).
    - For `b` over `k`, a functional with values in `k(P)` (degree `d_P` over `k`) gives at most
      `d_P` `k`-linear conditions.
  - **(c) One point per class.**
    - `RatK` and `ordK_map` (applied to the `k`-embeddings of `k(P)`) make `ordK b` constant on the
      class of `P`, which has `[k(P) : k]` points (`k` perfect).
    - Impose `ordK b P ≥ ordK q₀ P − D(P)` at one point per class: at most `Σ_P (ordK q₀ P − D(P))`
      conditions in total over the affine points. That total is `n·deg q₀ − Σ_aff D` (the fibre
      identity, `ordK_fibre`).
    - Take `N = n·deg q₀ + D(∞)` and count:
      `(N − g + 1) − (n·deg q₀ − Σ_aff D) = deg D − g + 1`.
- **E-S2 (C1d).**
  - Pull `D` back to `𝕂`-points: `D_𝕂(P) = D(v)` for `P` over `v`.
  - **A point over every place** (v2, review L-5): `κ(v)` is finite over `ℚ` and embeds in `𝕂`, so
    every place has a `𝕂`-point over it. `ordK_bridge` is applied at `v` through such a point, and
    `#pts(A) ≥ 1` makes `deg (D + r·A)_𝕂` grow with `r`.
  - `D_𝕂` is `RatK ℚ`: a `ℚ`-embedding `σ` of `ℚ(P)` preserves the evaluation kernel on `R`
    (`z(σP) = σ(z(P))`), so `σP` lies over the same place; points over no place go to such points.
  - Only one direction is used: `b ∈ LKq ℚ n f q₀ D_𝕂` gives `b/q₀ ∈ LSpace C D` (`ordK_bridge`).
    No `inR_of_regular` and no degree count at unwitnessed places (review L-5).
  - "`L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0`" on the `ordK` side (any `z` as `(Σ bₖ yᵏ)/q`) bounds `r` the other way.
    Take the largest `r` with `L(D − r·A) ≠ 0` and `z ≠ 0` in it: `E = D − r·A + (z)` is effective
    with `L(E − A) ≅ L(D − (r + 1)·A) = 0` (`mul_mem_of_rel`); `PrincipalRel C D (E + r·A) z⁻¹`.
- **E-S3 (C3a).**
  - At `η ≠ 0`: a branch over `K` maps to a branch over `L` with constant term `ση`, and branches
    are unique (`n` invertible), so `σ(brK) = brK^σ`. `PowerSeries.map` preserves order (`σ`
    injective).
  - At branch points: `nrmK` commutes with `σ` (a determinant).
  - At `∞`: `natDegree` is preserved.
- **E-S4 (C3b).**
  - By the L-1 point description (`overPl_iff_root`), the points over a witnessed `v` are
    `(α(θ), Y₀(θ))` for the roots `θ` of `μ` in `𝕂`, each once.
  - With `μ` monic and `p`-integral and `α`, `Y₀` `p`-integral, `redPt` sends them to
    `(ᾱ(θ̄), Ȳ₀(θ̄))`.
  - The reductions `θ̄` are the roots of `μ̄ ∈ F_p[z]` with multiplicity (the root count under
    reduction used for D-S1 at branch points).
  - Frobenius permutes them, so `ptsRed v` is Frobenius-stable. `∞` is fixed.
- **E-S5 (C3).**
  - E-S4 and Frobenius generating `Gal(F_{p^j}/F_p)` give `RatK (ZMod p) (red D)`.
  - `deg red D = 0` (D-S3c and `hdeg`).
  - For each `N`, E-S1 over `k = F_p` with `D_N = N·red D + g·∞̄` gives a nonzero `b_N`. Then
    `D′_N = div(b_N/q₀) + D_N ≥ 0` is defined over `F_p`, of degree `g` (the degree of a principal
    divisor is `0`: the fibre identity plus `∞`; `PrinK`'s divisors lie on the curve, v2), and its
    points lie over `F_{p^j}`, `j ≤ g`. `red D` lies on `C̄` (`redPt` lands on `C̄` or at `∞̄`), which
    is E-S1's `hDc` for `D_N`. These
    are finitely many, so `D′_N = D′_M` for some `N > M`, which gives `(N − M)·red D ∼ 0`.
  - `LinEqK` is closed under the needed sums: `PrinK` of a product is the sum of the divisors, which
    is `ordK`'s additivity (`ordK_mul`, milestone 2, generic part).

## Reuse

| from | what | used for |
|---|---|---|
| amendment D (milestone 2) | `ordK` (D-D1), `natDegree_nrmK_eq` (weights at `∞`, generic), `ordK_fibre` (fibre identity, generic), `ordK_mul` (additivity), D-S2 (`ordK_bridge`, `overPl_unique`), D-S3b (`overPl_card`), D-S3c (`redDiv_deg`), the L-1 description (`overPl_iff_root`), `overPl_finite` | E-S1, E-S2, E-S4, E-S5 |
| ADR 0038 G5b | `holoIdx`, `length_holoIdx` (`g` gaps) | E-S1 (a) |
| ADR 0029 (G4b) | `LSpace`, `PrincipalRel`, `IsReducedAlong`, `LSpace_mono`, `mul_mem_of_rel` | E-S2 |
| ADR 0027 K6 | the root count under reduction (`newton_poly`), `ResAlgClosed` (`𝓀[𝕂]` algebraically closed) | E-S4, E-S5 |
| Mathlib | `IntermediateField.adjoin`, `AlgHom`, `frobenius`, `PerfectField`, `LinearIndependent`, finite fields (`FiniteField.frobenius_pow`, Galois group of `F_{p^j}/F_p` generated by Frobenius); the embedding count `Field.finSepDegree_eq_finrank_of_isSeparable` with `IntermediateField.card_algHom_adjoin_integral` (both `#check`ed by the review; nit 2) | E-D3, E-D4, E-S1 (c), E-S5 |

## Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| E-S1 | `q₀ ≠ 0` | **machine-checked (`lkq_q0`):** with `q₀ = 0` every element of `LKq` has `ordK = ⊤` at every point of the curve, while the conclusion asks for `deg D − g + 1` independent elements (`≥ 1` for `D = 0`). The step from there to `b = 0` (`nrmK b = 0 ⇒ b = 0`, which needs `yⁿ − F` irreducible) is argued, not machine-checked (review nit 1) |
| E-S1 | `hDc` (support on the curve) | **machine-checked (`lkq_offcurve`):** a point off the curve changes `degK D` but not `LKq`, so without `hDc` the bound grows with no change in the space |
| E-S1 | `hpole` (`q₀` clears `D`'s affine poles) | on `y² = x` (`g = 0`), `D = (0, 0)`, `q₀ = 1`: `LKq` is the constants (no affine poles allowed, `ordK ≥ 0` at `∞`) but `ℓ(D) = 2`. Argued |
| E-S1 | `RatK k D` | over `k = ℚ`, `D = (P)` for a non-rational `P`: a `ℚ`-function with a simple pole at `P` has one at each conjugate, so `ℓ_ℚ(D) = 1 < 2 − g` on a genus-0 curve. `RatK` is not vacuous (`not_ratK_I`, `ratK_I_pair`) and reads embeddings (`rev_not_ratK_sqrt2`, v2). Argued |
| E-S1 | `LKq` read at points that are not `k`-rational | **machine-checked (`rev_lkq_nonrational`, v2):** over `ℚ ⊆ ℂ`, `1 ∉ LKq` with `q₀ = x² + 1`: the order at `(i, η)` is read |
| E-D1 (`PrinK`) | `D` supported on the curve | **machine-checked (`rev_linEqK_offcurve`, v2):** on `y² = x + 1`, the off-curve `(0, 0)` with multiplicity `1` is not `∼ 0`; without the conjunct it was |
| E-S1 | `gcd(n, deg F) = 1` | `ordK` at `∞` is not one place's order (milestone 2's controls `ordK_x_inf_x4`, `ordK_ysubx2_inf_x4`); the weight count (a) needs distinct exponents. Argued |
| E-S1 | `F` separable | **not needed (corrected after the build, 2026-11-19).** E-S1 holds without it, with the arithmetic genus `g = (n − 1)(deg F − 1)/2` (on a singular curve the geometric genus is smaller, so the bound is weaker than the true one, not false); the proof (`riemann_core`) never uses `hF`, only `(x − ξ) ∣ F` at branch points. v1's argued row ("the count fails at singular points") was wrong. `hF` stays as signed off; it is unused and droppable by a later amendment |
| E-S1 | `(n : K) ≠ 0` | `brK` is not unique, and `yⁿ = F` is inseparable over `K(x)`. Argued |
| E-S1 | `k` perfect | needed for the class of `P` to have `[k(P) : k]` points. `ℚ` and `F_p` are perfect. Argued |
| E-S2 | Bézout (`f` squarefree) | the proof's `inR_of_regular` and D-S2 need it. The statement itself probably holds without it (normalization), but this is not claimed |
| E-S2 | `gcd = 1` | inherited from D-S2 |
| E-S4, E-S5 | `p`-integral witnesses (`hint`) | a proof convenience: E-S4 is true without it (reduction commutes with Galois), but the proof through `μ`'s roots needs it, and without it the proof would need E-T2's decomposition-group action (review answer 3). **Kept (the lead, answer 1); C5's obligation: choose `p` past the bound, for the three `polyInt` conjuncts.** The monic conjunct is dropped in v2: `checkSupp` implies it (`rev_hint_monic_of_checkSupp`) |
| E-S5 | `hdeg` (degree `0`) | a degree-1 `D` (amendment C's `RevC.lean` §5 instance): `N·red D` has degree `N ≠ 0`, and principal divisors on `C̄` have degree `0`. Argued |
| E-S5 | `goodRed5` | `C̄` must be smooth and irreducible for `Pic⁰(C̄)` (amendment D's M-2 control `rev_ordK_reducible`) |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

No checker or certificate is added.
- E-S1–E-S5 are mathematical statements used inside C5-S1's proof. Their inputs (`K`, `k`, `F`,
  `D`, `q₀`, `σ`, the place `A`, `f`, the support `s` and multiplicities `m`, `p`) are universally
  quantified.
- `s` and `m` are the certificate's witnessed support, used only through `checkSupp`, `checkMults`,
  `wdivFun` and `degE`, as in D-S3. Nothing is supplied by a producer.

### 2. Degenerate settings

| setting | result | where |
|---|---|---|
| `b = 0` | `ordK = ⊤` everywhere; excluded from `PrinK` by `q ≠ 0` | `ordK_zero'`, `prinK_b_ne_zero` |
| `q = 0` in `PrinK` | would make every divisor principal; excluded | `not_prinK_q0` (machine-checked) |
| `q₀ = 0` in `LKq` | the space is `{0}`; E-S1 assumes `q₀ ≠ 0` | `lkq_q0` (machine-checked) |
| constant `b` | divisor `0` | `ordK_cstK_one`, `prinK_one` |
| `D = 0` | `L(0)` contains the constants; E-S1 gives `ℓ ≥ 1 − g` | `one_mem_LKq` |
| a pole at `∞` | `x ∉ L(0)`, `x ∈ L(2∞)` | `x_not_mem_LKq`, `x_mem_LKq` |
| an affine pole | `1/x ∉ L(0)` | `inv_x_not_mem_LKq` |
| `D` off the curve | not seen by `LKq`; excluded by `hDc` | `lkq_offcurve` (machine-checked) |
| `D` off the curve in `PrinK` | excluded by the support conjunct (v2) | `rev_linEqK_offcurve` (machine-checked) |
| `k = K` | every divisor is `RatK` (only the identity embedding); E-S1 is Riemann over `K` | argued |
| `k ≠ K` in `LKq` | points over non-`k`-rational coordinates are read | `rev_lkq_nonrational` (machine-checked, v2) |
| a transcendental point | infinitely many images under embeddings, so a finitely supported `RatK` divisor is `0` there | argued |
| characteristic `p` | E-S1 needs `(n : K) ≠ 0`; `p ∤ n` from `p ≡ 1 (mod n)` (goodRed5) | argued |
| Frobenius on `F_p` itself | the identity; E-D4 is pinned by value (`frobPt_some`) | `frobPt_some` |
| `n = 1` or `deg F = 0` | out of scope (`n ≥ 2`; `gcd(n, 0) = n ≠ 1`) | hypotheses |
| `D` of degree `≠ 0` in E-S5 | `hdeg` | argued (above) |

### 3. Honest-input controls

There are no reject exits (no checker). The sanity lemmas give honest values for honest inputs: a
divisor computed at every point (`prinK_x`), membership and non-membership in `L`-spaces, a rational
and a non-rational divisor.

### 4. No unstated signatures

E-S1–E-S5 and the sanity lemmas are stated. The internal pieces (C1a–C1d, C3a–C3c) are fixed at
build. None needs a definition beyond E-D1–E-D4: the ultrametric inequality, the Taylor functionals
and the class count are lemmas. That restriction is stop trigger E-T6 (below).

### 5. Path coverage

C5-S1's non-torsion path:
1. T20′ (prime);
2. **E-S5** (`N` with `N·D̄ ∼ 0`, through E-S1 over `F_p`, E-S3, E-S4);
3. **E-S2** (`X = red_A(N·D)`, through E-S1 over `ℚ` and D-S2);
4. D-S3e (`red(N·D) = red X + div(ā)`);
5. C4 (`Ē = dĀ`);
6. W (witnesses for `E`'s places);
7. C4-S1 (the certificate).

No end-to-end test exists (C4, C5 and W are not built).

### 6. Stand-ins

None.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| no reduced representative over `ℚ` (C4's `X` missing) | `exists_reduced`, `riemann_core` |
| too few functions over `F_p` for the pigeonhole | `riemann_core`, `redDiv_torsion` |
| `ordK` differs across a class (counts over `k` wrong) | `ordK_map` |
| `red(D)` not defined over `F_p` (pigeonhole infinite) | `redDiv_frob` |
| `red(D)` not torsion (C3's `m` missing) | `redDiv_torsion` |
| every divisor principal (`q = 0`) | `not_prinK_q0` |
| `div` with the wrong sign or index | `prinK_x`, `prinK_one`, `linEqK_divx` |
| `L`-space ignores poles at `∞` or the denominator | `x_not_mem_LKq`, `x_mem_LKq`, `inv_x_not_mem_LKq` |
| "defined over `k`" vacuous or too strong | `not_ratK_I`, `not_ratK_I2`, `ratK_I_pair`, `rev_not_ratK_sqrt2` |
| Frobenius on points wrong | `frobPt_some`, `frobPt_none` |
| a degree-1 divisor off the curve counted as principal (v2, L-1) | `rev_linEqK_offcurve` |
| `L`-space read only at `k`-rational points (v2, L-2) | `rev_lkq_nonrational` |

`check_failure_sites.py` output: §Commands run. In v2 it is run with the draft and the tests together
(`chkT.lean`, Appendices A and B), since the two new rows cite the review's guards in the tests.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr38e/mutants.json`, copied to `notes/decisions/0038E-mutants.json`.
- The definitions are not computable, so there are no `#guard` mutants; there are **20
  `prop_mutants`** (proofs on): v1's P1–P12 (P2 and P3 re-anchored on v2's `PrinK` text), P13 (v2:
  `PrinK`'s support conjunct dropped), and the review's Y1–Y7 (from its `spec_E_ext_rev.json`).
- Command (in `~/scratch/wt-g5c-m3`, `aeabe41f`, `main`'s harness, nice 19, no lock):
  `python3 scripts/mutate_common.py ~/scratch/adr38e/mutants.json --root ~/scratch/wt-g5c-m3 --strict-listings`.
- Printed table and exit code, verbatim (v2):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.3 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (3.3 s)
P1 PrinK sign of D: 0 #guard failures, 3 other errors -> caught (proofs on)
P2 PrinK without q ≠ 0: 0 #guard failures, 4 other errors -> caught (proofs on)
P3 PrinK off the curve too: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 cstK on the y-coordinate: 0 #guard failures, 12 other errors -> caught (proofs on)
P5 LinEqK D + E: 0 #guard failures, 2 other errors -> caught (proofs on)
P6 LKq sign of D: 0 #guard failures, 1 other errors -> caught (proofs on)
P7 LKq ignores q₀: 0 #guard failures, 6 other errors -> caught (proofs on)
P8 LKq inequality reversed: 0 #guard failures, 9 other errors -> caught (proofs on)
P9 RatK trivial: 0 #guard failures, 5 other errors -> caught (proofs on)
P10 RatK second coordinate unmoved: 0 #guard failures, 4 other errors -> caught (proofs on)
P11 frobPt the identity: 0 #guard failures, 1 other errors -> caught (proofs on)
P12 frobPt coordinates swapped: 0 #guard failures, 1 other errors -> caught (proofs on)
P13 PrinK without the support conjunct (L-1): 0 #guard failures, 1 other errors -> caught (proofs on)
Y1 RatK via automorphisms of K: 0 #guard failures, 11 other errors -> caught (proofs on)
Y2 LKq only at k-rational points: 0 #guard failures, 15 other errors -> caught (proofs on)
Y3 frobPt Frobenius twice: 0 #guard failures, 1 other errors -> caught (proofs on)
Y4 frobPt moves ∞: 0 #guard failures, 2 other errors -> caught (proofs on)
Y5 LKq strict: 0 #guard failures, 13 other errors -> caught (proofs on)
Y6 LKq affine points only: 0 #guard failures, 14 other errors -> caught (proofs on)
Y7 PrinK as div(b/q) ≥ D: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 20 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

v1's run (12 mutants, 12 caught, exit 0, on `~/scratch/wt-g5c-m2`'s harness) is in the review's
§Commands run, which reproduced it.

**Catches are by value** (item 12). The lemmas each mutant breaks were measured
(`~/scratch/adr38e/attrib.py`: each mutant applied to the draft plus tests, compiled, its errors
mapped to the enclosing declaration; `attrib_v2.txt`). In every case at least one broken lemma's
statement is false under the mutant (marked †):

| mutant | lemmas failing to compile |
|---|---|
| P1 | `prinK_x`† |
| P2 | `not_prinK_q0`†, `prinK_x`, `prinK_one`, `prinK_b_ne_zero` |
| P3 | `prinK_x`† (`(0, 2)` off the curve: `ordK x = 1`, `D = 0`) |
| P4 | `ordK_cstK_one`† (`y` has order `1` at a branch point), `mulMatK_cstK_one`, `nrmK_x2`, `ordK_x2_zero`, `ordK_x2_ne`, `prinK_b_ne_zero`, `rev_ordK_x2p1_I` |
| P5 | `linEqK_refl`† (`2D` is not principal for every `D`), `linEqK_divx` |
| P6 | `x_mem_LKq`† |
| P7 | `inv_x_not_mem_LKq`†, `rev_lkq_nonrational`†, `one_mem_LKq`, `x_not_mem_LKq`, `x_mem_LKq`, `lkq_q0` |
| P8 | `x_mem_LKq`†, `x_not_mem_LKq`, `inv_x_not_mem_LKq`, `lkq_q0`, `rev_lkq_nonrational` |
| P9 | `not_ratK_I`†, `not_ratK_I2`†, `rev_not_ratK_sqrt2`†, `ratK_I_pair` |
| P10 | `not_ratK_I2`†, `ratK_I_pair`, `rev_not_ratK_sqrt2` |
| P11, P12 | `frobPt_some`† |
| P13 (v2) | `rev_linEqK_offcurve`† (the conjunct's control) |
| Y1 | `rev_not_ratK_sqrt2`† (false under Y1: the review's `rev_ratK_sqrt2_underY1`); `not_ratK_I`, `not_ratK_I2`, `ratK_I_pair` by proof breakage only (they re-prove under Y1, review L-3) |
| Y2 | `rev_lkq_nonrational`†; `x_not_mem_LKq`, `x_mem_LKq`, `inv_x_not_mem_LKq`, `lkq_offcurve` by proof breakage (they re-prove under Y2, review L-2); `lkq_q0` |
| Y3 | `frobPt_some`† |
| Y4 | `frobPt_none`†, `frobPt_some` |
| Y5 | `one_mem_LKq`† (`0 < 0`), `x_not_mem_LKq`, `x_mem_LKq`, `inv_x_not_mem_LKq`, `lkq_q0`, `rev_lkq_nonrational` |
| Y6 | `x_not_mem_LKq`† (the pole at `∞` no longer read), `x_mem_LKq`, `inv_x_not_mem_LKq`, `lkq_offcurve`, `lkq_q0`, `rev_lkq_nonrational` |
| Y7 | `prinK_b_ne_zero`† (`b = 0` would pass) |

### 9. Corpus reach

None claimed.

### 10. Non-vacuity

- **E-S1's hypotheses** hold for:
  - `K = 𝕂`, `k = ℚ` on the test curves (e.g. `C_e31`, `y² = x³ + 1`: `gcd(2, 3) = 1`, separable);
  - `K = 𝓀[𝕂]`, `k = ZMod p` at a good prime.
- **`RatK`** holds for nonzero divisors (`ratK_I_pair`) and fails for others (`not_ratK_I`).
- **E-S4/E-S5's hypotheses** hold on ADR 0038's checked supports at good primes with `p`-integral
  witnesses (e.g. `S_e31` at `p = 7`: `goodRed5` guarded in `Test/Adr38Tests.lean`; its witnesses'
  integrality is a `#guard` to add at the build).
- `hdeg` holds for the cited `D`s of ADR 0035's torsion questions (degree `0` by construction).

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

Each mutant changes one clause: a sign, a dropped hypothesis, an index, a quantifier's range, a
coordinate. Each caught one breaks a lemma whose statement is a specific value or membership (§8).
The two machine-checked statement controls (`lkq_q0`, `lkq_offcurve`) are real instances of the
excluded settings. The review's guards (v2) catch Y1, Y2 and P13 by value where the v1 evidence
caught Y1 and Y2 only by proof breakage or incidentally (§8).

### 13. `ImplSound` and `ImplDecides`

No implementation changes. C1 and C3 serve C5-S1's proof, not an implementation.

### 14. Statement check in CI

At milestone 3's merge, `Test/Adr38Statements.lean` gains E-S1–E-S5, with negative controls in
`scripts/test_adr38_statements.py`. That is trust base: proposed for sign-off with the build.

## Estimate (milestone 3)

The calibration rule is recorded in amendment D, §Re-projection after milestone 2:
- 0.45× for reuse, ports and composition;
- 0.85× for new infrastructure;
- 2× for bridges;
- no ×2 for assembly.

| piece | content | kind | raw | calibrated |
|---|---|---|---|---|
| C1a | weights at `∞`, dimension `≥ N − g + 1`; relating `holoIdx`'s `g` to the gaps of `⟨n, d⟩` up to `N` (a new combinatorial lemma) | new (v2; v1: reuse) | 300–700 | 255–595 |
| C1b | Taylor functionals; the min formula at branch points (from `nrmK`); the coefficient-field count. No ultrametric inequality (v2) | new | 300–700 | 255–595 |
| C1c | E-S1's assembly: one point per class (`ordK` constant on the class through `ordK_map` twice, via `k(P)`; the embedding count), the fibre identity | new (v2; v1: composition) | 300–700 | 255–595 |
| C1d | E-S2: a point over every place (v2), `LKq → LSpace` through D-S2, the pullback divisor and its `RatK`, `exists_reduced`. No `inR_of_regular`, no degree count at unwitnessed places (v2) | bridge | 400–900 | 800–1,800 |
| C3a | E-S3 | new | 200–400 | 170–340 |
| C3b | E-S4 (L-1 description, roots under reduction) | bridge | 300–600 | 600–1,200 |
| C3c | E-S5: `redPoly f` as a polynomial over `ZMod p` (local `zmodK.toAlgebra`); `RatK (ZMod p)` from Frobenius; `red D` on `C̄`; a `q₀ ∈ F_p[x]` clearing `N·red D`'s poles; finiteness of effective `F_p`-rational divisors of degree `g`; `LinEqK`'s subtraction through the adjugate of `b_N`; the pigeonhole | new (v2; v1: composition, 300–600) | 400–900 | 340–765 |
| tests, statement check | | | 200–400 | 200–400 |
| **total** | | | | **2,875–6,290** |

v1 had C1a and C1c as reuse/composition (135–315 each) and C3c as composition (135–270), for
2,430–5,235, matching the re-projection exactly. The review (L-5) re-derived the three rows from what
their proofs contain; the lead adopted them (2026-11-19). C1 is 1,565–3,585 and C3 1,110–2,305.

## Stop triggers (milestone 3)

ADR 0038's T1–T10, amendment C's C-T1–C-T5 and amendment D's C2-T1–C2-T6 apply. In addition (the
re-projection's, agreed by the lead):
- **E-T1:** a bridge row (C1d, C3b) exceeds 2,000 lines.
- **E-T2:** Frobenius stability needs an automorphism of `𝕂` lifting Frobenius (a Galois action on
  `PadicAlgCl`).
- **E-T3:** the generic core cannot serve both `ℚ` (via D-S2) and `F_p`.
- **E-T4:** witnesses are needed outside `A`'s disc. This does not arise in milestone 3, which needs
  no witnesses beyond `s`. At milestone 4 it is replaced by W's triggers.
- **E-T5:** the milestone exceeds 7,850 lines (1.5× v1's upper figure 5,235; kept at 7,850 by the
  lead when the estimate was re-derived to 2,875–6,290).
- **E-T6** (as C2-T6): a new definition beyond E-D1–E-D4.

## Milestone 3 built (2026-11-19, branch `g5c-m3`)

All five signed-off statements are proved in `Risch/G5/`, with the signed-off text (checked by
`Test/Adr38Statements.lean`). `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for
each. The definitions E-D1–E-D4 are in `Risch/G5/RiemDefs.lean`, verbatim from Appendix A (v2); the
sanity lemmas, statement controls and the review's guards are in `Test/Adr38ETests.lean` (all proved;
2.8 s, 4.18 GB).

| stage | files | lines | v2 estimate |
|---|---|---|---|
| C1a weights at `∞` (`card_idxW_ge`) | `RiemWeight` | 185 | 255–595 |
| C1b linear conditions (`exists_cond`, `nrmK_dvd`) | `RiemCond` | 208 | 255–595 |
| C1c classes and E-S1 (`riemann_core`) | `RiemClass`, `RiemAux`, `RiemCore` | 899 | 255–595 |
| C1d E-S2 (`exists_reduced`) | `RiemPlace`, `RiemReduced` | 642 | 800–1,800 |
| C3a E-S3 (`ordK_map`) | `RiemMap` | 112 | 170–340 |
| C3b E-S4 (`redDiv_frob`) | `RiemFrob` | 206 | 600–1,200 |
| C3c E-S5 (`redDiv_torsion`) | `RiemProd`, `RiemTorsAux`, `RiemTors`, `RiemTorsRed` | 1,010 | 340–765 |
| definitions | `RiemDefs` | 66 | — |
| milestone 2's `RedInfDeg` made universe-polymorphic | `RedInfDeg` | +32 | — |
| tests and statement check | `Test/Adr38ETests`, `Test/Adr38Statements` (+92), the control script (+42) | 609 | 200–400 |
| **total** | | **3,972** | **2,875–6,290** |

- **Stop triggers.** None fired.
  - E-T1: the bridge rows came in under their estimates (C1d 642, C3b 206).
  - E-T2: no automorphism of `𝕂` is used. E-S4 counts roots of `μ̄`, and E-S5's `RatK` over `F_p`
    comes from `FiniteField.exists_forall_apply_eq_pow` on the finite field `F_p(ξ, η)`.
  - E-T3: one core serves both fields. E-S2 applies E-S1 over `ℚ ⊆ ℚ̄₂`; E-S5 over `F_p ⊆ 𝓀[𝕂]`.
  - E-T5: 3,972 against 7,850.
  - E-T6: no statement depends on a new definition. The proof-internal helper definitions are
    `idxW`, `tayK`, `oqZ`, `ConjK`, `ConjPt`, `conjSetoid`, `ptx`, `fibOver`, `ordZ`, `ptsK`, `liftDiv`,
    and the section-local instance `zmodAlg`, as milestone 2 had `mulMatG`, `shiftRH`, `zLift`.
- **Calibration (refined, the lead, 2026-11-19).** The bridges (C1d, C3b) came in under 2× because the
  bridge itself already existed: milestone 2's `ordK_bridge`, `overPl_iff_root` and `evIdeal` did most
  of the work, so they ran at the reuse rate. The rule is refined to: **2× for a new bridge between
  representations; the reuse rate (0.45×) for a bridge already built.** New infrastructure came in
  over 0.85×:
  - C1c: the classes of conjugate points, with symmetry through field ranges, and the transcendental
    case;
  - C3c: the orbit bound, the pigeonhole, and the adjugate inverse.
- **Observations for the lead.**
  1. **E-S1's separability hypothesis `hF` is not used by the proof.** The statement-level control
     row "`F` separable: singular points … the count fails" (argued) is wrong. The inequality holds
     with the arithmetic genus on any curve, and the proof only uses `(x − ξ) ∣ F` at branch points.
     The statement is kept as signed off; the controls row is corrected (§Statement-level controls).
  2. E-S4's `hgcd` and `hm` are not used by its proof (statement kept).
  - **Unused hypotheses (the lead, 2026-11-19):** `hF` (E-S1), `hgcd` and `hm` (E-S4) are recorded as
    unused, droppable by a later amendment. They stay in the signed-off text until then.
  3. E-S2 needed "a point over every place" (review L-5). It is proved for every place, witnessed or
     not: the residue field is finite over `ℚ` by Zariski's lemma
     (`finite_of_finite_type_of_isJacobsonRing`) and embeds in `𝕂`.
  4. `Risch/G5/RedInfDeg.lean` (milestone 2) now takes `K : Type*` in place of `K : Type`, so that
     E-S1 holds in every universe. It uses private universe-polymorphic copies of `Risch.GC`'s
     `coeff_ofPS_nat`, `coeff_ofPS_neg`, `orderTop_ofPS`; `Band.lean` is unchanged. No statement
     changed.
- **Statement check (checklist item 14; trust base; signed off by the lead, 2026-11-19, commit
  `820f5cdb`: E-S1–E-S5, nine negative controls, D-S3c's lengthened pattern).**
  - `Test/Adr38Statements.lean` gains E-S1–E-S5 at Appendix A's v2 text, each proved by the
    repository theorem, with `type_of%` `rfl` and `#same_binders`. For E-S1 and E-S3, which are
    universe-polymorphic, `type_of%` is compared at shared universe variables `.{u, v}`.
  - `scripts/test_adr38_statements.py` gains 9 negative controls (E-S1 without `RatK`; E-S1 with
    `+ 2`; E-S2 with `D` and `E` swapped; E-S3 with `σ` implicit; E-S3 at another point; E-S4 with
    Frobenius twice; E-S4 with the v1 monic conjunct; E-S5 with `N = 0`; E-S5 without `hdeg`).
  - One existing control's pattern changed, not its perturbation: D-S3c's pattern now starts at
    `degK (redDiv (p := p) C f D) =`, since its old pattern also occurs in E-S5.
  - Run: `Adr38Statements negative control passed (2 positive, 40 negative controls)`, exit 0,
    115 s.
- **Commands run** (in `~/scratch/wt-g5c-m3`, nice 19, no lock):
  - `lake build`: completed (4,772 jobs);
  - `scripts/ci_local/preflight.sh`: passed;
  - `python3 scripts/check_lemma_map.py`: passed (277 proved rows; the new row RISCH-0038-4);
  - `scripts/check_axioms.sh`: passed (22,604 declarations);
  - `python3 scripts/check_imports.py`: passed (814 files);
  - `python3 scripts/test_adr38_statements.py`: passed (above);
  - `lake env lean` on each new file, and `#print axioms` on E-S1–E-S5.

## Open questions for the lead (resolved)

1. **E-S4/E-S5's `p`-integral witnesses (`hint`).** Kept (the lead, answer 1). C5's obligation: choose
   `p` past the bound for the three `polyInt` conjuncts. The monic conjunct is dropped (L-4).
2. **E-S2 for any place `A`.** Kept general (answer 2); the review checked it uses only
   `#pts(A) ≥ 1`.
3. **E-S1's form** ("`r` linearly independent elements"). Accepted (answer 3) on the review's check:
   C3 needs one nonzero `b_N`, and E-S2 only "`L(D + r·A) ≠ 0` for `r ≫ 0`".

## Commands run (2026-11-19, v2)

All in `~/scratch/wt-g5c-m3` (`aeabe41f`, `main`; `.lake/build` copied from `~/scratch/wt-g5c-m2`,
then `lake build Risch.G5.RedDeg Risch.G5.RedPrincipal`: completed), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38e/chkT.lean` (v2 Draft + Tests) | compiles; 5 `sorry` warnings (E-S1–E-S5), no other message; 3.30 s, 4,304,476 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38e/mutants.json --root ~/scratch/wt-g5c-m3 --strict-listings` | 20 mutants, 20 caught, 0 listed, 0 unexplained, 0 stale; exit 0 (§8). A first run had P13 with an untyped binder (`∀ P, True → True`), caught by an elaboration error in `PrinK` itself; P13 was rewritten (`∀ P : PtK K, D P ≠ 0 → True`) and the run repeated |
| `python3 ~/scratch/adr38e/attrib.py` | the §8 attribution table (`~/scratch/adr38e/attrib_v2.txt`) |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38e/chkT.lean --root ~/scratch/wt-g5c-m3` | `failure-site check passed (12 rows, draft …/chkT.lean)`, exit 0 |
| the same with `--draft ~/scratch/adr38e/Draft.lean` | exit 1: the two v2 rows and `rev_not_ratK_sqrt2` cite the review's guards, which are in the tests; the other 9 rows `ok` |
| `python3 ~/scratch/adr38e/prov/prov38E.py <reviewer transcript>` | the review note's provenance check |
| `diff` of the review note's copy (between its `---` separators) with `~/scratch/review-adr38E/REPORT.md` | empty output (identical) |

## Commands run (2026-11-19, v1)

All in `~/scratch/wt-g5c-m2` (`e7c3241b`), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38e/Names.lean` | `IntermediateField.adjoin`, `LinearIndependent`, `frobenius`, `PerfectField`, `IsAlgClosed`, `AlgHom`, `Module.finrank`, `Field.finSepDegree`, `IntermediateField`, `Polynomial.map`, `PowerSeries.map`, `iterateFrobenius`, `FiniteField.frobenius_pow`, `Polynomial.Separable`, `Algebra.IsAlgebraic` exist; `IntermediateField.finrank_eq_card_algHom` and `PowerSeries.order_map` do not (not used) |
| `lake env lean` on Draft + Tests (`chkT.lean`) | compiles; 5 `sorry` warnings (E-S1–E-S5), no other message; 2.9 s, 4,089,500 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38e/mutants.json --root ~/scratch/wt-g5c-m2 --strict-listings` | 12 mutants, 12 caught, 0 listed, 0 unexplained, 0 stale; exit 0 (§8). Re-run with `--keep`: identical verdicts, exit 0 |
| `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site" --draft ~/scratch/adr38e/Draft.lean --root ~/scratch/wt-g5c-m2` | `failure-site check passed (10 rows, draft …/Draft.lean)`, exit 0 (every row `ok`) |

## Appendix A: the Lean draft (`~/scratch/adr38e/Draft.lean`, verbatim; v2)

```lean
import Risch.G5.RedDeg
import Risch.G5.RedPrincipal
import Mathlib.NumberTheory.Real.Irrational

/-!
# ADR 0038 amendment E (G5c milestone 3: C1 + C3), v2 (signed off by the lead, 2026-11-19)

Definitions for sign-off:
* **E-D1** `PrinK`, `LinEqK`: principal divisors and linear equivalence on `yⁿ = F` over a field `K`
  (on `C̄` with `K = 𝓀[𝕂]`), in `ordK`'s terms (D-D1).
* **E-D2** `LKq`: `q₀·L(D)` over a coefficient field `k ⊆ K`: the coordinate vectors over `k` whose
  quotient by `q₀` has order `≥ −D` at every point of the curve over `K`.
* **E-D3** `RatK`: a divisor on the `K`-points is defined over `k`: invariant under every
  `k`-embedding of the field generated by a point's coordinates.
* **E-D4** `frobPt`: the Frobenius on points.

Sanity lemmas (proved; the definitions' evidence for the proofs-on mutants): `ordK_zero'`,
`ordK_cstK_one`, `nrmK_x2`, `ordK_x2_zero`, `ordK_x2_ne`, `ordK_x2_branch`, **`prinK_x`** (`div(x)` on
`y² = x + 1`), `prinK_one`, `not_prinK_q0`, `prinK_b_ne_zero`, `linEqK_refl`, `linEqK_divx`,
`ordK_aff_nonneg`, `one_mem_LKq`, `x_not_mem_LKq`, `x_mem_LKq`, `inv_x_not_mem_LKq`, `not_ratK_I`,
`not_ratK_I2`, `ratK_I_pair` (over `ℂ`, `k = ℚ`), `frobPt_some`, `frobPt_none`.

Statements for sign-off (every `sorry` is a proof to be written at milestone 3):
* **E-S1** `riemann_core` (C1a–C1c): Riemann's inequality over `k`, generic.
* **E-S2** `exists_reduced` (C1d): reduced representatives exist over `ℚ` (`red_A(D)`).
* **E-S3** `ordK_map` (C3a): `ordK` is invariant under field embeddings.
* **E-S4** `redDiv_frob` (C3b): `red(D)` is Frobenius-stable.
* **E-S5** `redDiv_torsion` (C3): `red(D)` is torsion on `C̄`.
-/

namespace Risch.G5

open Polynomial Valued Risch.GC

section GenericE

variable {K : Type*} [Field K]

/-- The constant-in-`y` coordinate vector of `q ∈ K[x]`. -/
noncomputable def cstK (n : ℕ) (q : K[X]) : Fin n → K[X] := fun k => if (k : ℕ) = 0 then q else 0

/-- **E-D1.** `D = div(b/q)` on the points of `yⁿ = F`: `q ≠ 0`, `D` is supported on the curve, and
at every point of the curve `ordK b = ordK q + D`. On `C̄` (`F = redPoly f`, `K = 𝓀[𝕂]`) this is
D-S3e's form. (`b ≠ 0` follows: `ordK q` is finite at `∞`, `prinK_b_ne_zero`.) The support conjunct
is review L-1's option (a), signed off by the lead: without it the equation says nothing off the
curve, and a degree-1 divisor off the curve would be principal (`rev_linEqK_offcurve`). -/
def PrinK (n : ℕ) (F : K[X]) (D : PtK K →₀ ℤ) (b : Fin n → K[X]) (q : K[X]) : Prop :=
  q ≠ 0 ∧ (∀ P, D P ≠ 0 → onCurveK n F P) ∧ ∀ P, onCurveK n F P → ordK n F b P = ordK n F (cstK n q) P + ((D P : ℤ) : WithTop ℤ)

/-- **E-D1.** Linear equivalence: `D − E` is principal. -/
def LinEqK (n : ℕ) (F : K[X]) (D E : PtK K →₀ ℤ) : Prop :=
  ∃ (b : Fin n → K[X]) (q : K[X]), PrinK n F (D - E) b q

variable (k : Type*) [Field k] [Algebra k K]

/-- **E-D2.** `q₀·L(D)` over `k`: coordinate vectors `b` over `k` with `div(b/q₀) ≥ −D` at every
point of `yⁿ = F` over `K`. When `q₀` clears `D`'s affine poles this is `q₀·L(D)` (E-S1's `hpole`). -/
def LKq (n : ℕ) (F q₀ : k[X]) (D : PtK K →₀ ℤ) : Set (Fin n → k[X]) :=
  {b | ∀ P, onCurveK n (F.map (algebraMap k K)) P →
    ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) P + ((-D P : ℤ) : WithTop ℤ) ≤
      ordK n (F.map (algebraMap k K)) (fun i => (b i).map (algebraMap k K)) P}

/-- **E-D3.** `D` is defined over `k`: for every affine point `(ξ, η)` and every `k`-embedding `σ` of
`k(ξ, η)` into `K`, `D(σξ, ση) = D(ξ, η)`. (`∞` is fixed by every embedding.) -/
def RatK (D : PtK K →₀ ℤ) : Prop :=
  ∀ (ξ η : K) (σ : IntermediateField.adjoin k ({ξ, η} : Set K) →ₐ[k] K),
    D (some (σ ⟨ξ, IntermediateField.subset_adjoin k _ (by simp)⟩,
      σ ⟨η, IntermediateField.subset_adjoin k _ (by simp)⟩)) = D (some (ξ, η))

/-- **E-D4.** The Frobenius on points of a curve over a field of characteristic `p`. -/
def frobPt (p : ℕ) [ExpChar K p] : PtK K → PtK K
  | some (ξ, η) => some (frobenius K p ξ, frobenius K p η)
  | none => none

end GenericE

section SanityE
variable {K : Type*} [Field K]

lemma ordK_zero' (n : ℕ) (hn : 0 < n) (F : K[X]) (P : PtK K) : ordK n F 0 P = ⊤ := by
  have hN : nrmK n F 0 = 0 := by
    have hM : mulMatK n F 0 = 0 := by ext i j; simp [mulMatK]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [nrmK, hM, Matrix.det_zero]
  rcases P with _ | ⟨ξ, η⟩
  · simp [ordK, hN]
  · simp only [ordK]
    split_ifs
    · simp [shiftK, ofENat]; rfl
    · simp [hN, shiftK, ofENat]; rfl

lemma mulMatK_cstK_one (n : ℕ) (F : K[X]) : mulMatK n F (cstK n 1) = 1 := by
  ext i j
  simp only [mulMatK, cstK, Matrix.one_apply]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

lemma nrmK_cstK_one (n : ℕ) (F : K[X]) : nrmK n F (cstK n 1) = 1 := by
  rw [nrmK, mulMatK_cstK_one, Matrix.det_one]

lemma ordK_cstK_one (n : ℕ) (hn : 0 < n) (F : K[X]) (P : PtK K) : ordK n F (cstK n 1) P = 0 := by
  rcases P with _ | ⟨ξ, η⟩
  · simp [ordK, nrmK_cstK_one]
  · simp only [ordK]
    split_ifs
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [cstK, shiftK, ofENat]; rfl
      · intro k _ hk
        have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
        simp [cstK, this, shiftK]
      · simp
    · simp [nrmK_cstK_one, shiftK, ofENat]; rfl

/-- Order `0` for a power series with a nonzero constant term. -/
lemma order_zero_of_coeff0 {φ : PowerSeries K} (h : PowerSeries.coeff 0 φ ≠ 0) : φ.order = 0 := by
  exact_mod_cast PowerSeries.order_eq_nat.2 ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- The norm of `x` on `y² = F` is `x²`. -/
lemma nrmK_x2 (F : K[X]) : nrmK 2 F (cstK 2 X) = X ^ 2 := by
  simp [nrmK, Matrix.det_fin_two, mulMatK, cstK]; ring

/-- `x` on `y² = F` at an affine non-branch point over `ξ = 0`: order `1`. -/
lemma ordK_x2_zero (F : K[X]) (η : K) (hη : η ≠ 0) : ordK 2 F (cstK 2 X) (some (0, η)) = 1 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin 2, shiftK (cstK 2 X k) 0 * brK 2 F 0 η ^ (k : ℕ)) = PowerSeries.X := by
    simp [Fin.sum_univ_two, cstK, shiftK]
  rw [hsum, PowerSeries.order_X]; rfl

/-- `x` on `y² = F` at an affine non-branch point over `ξ ≠ 0`: order `0`. -/
lemma ordK_x2_ne (F : K[X]) (ξ η : K) (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    ordK 2 F (cstK 2 X) (some (ξ, η)) = 0 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin 2, shiftK (cstK 2 X k) ξ * brK 2 F ξ η ^ (k : ℕ)) =
      ((X + C ξ : K[X]) : PowerSeries K) := by
    simp [Fin.sum_univ_two, cstK, shiftK]
  rw [hsum, order_zero_of_coeff0 (by simpa [Polynomial.coeff_coe] using hξ)]; rfl

/-- `x` on `y² = F` at a branch point `(ξ, 0)`, `ξ ≠ 0`: order `0`. -/
lemma ordK_x2_branch (F : K[X]) (ξ : K) (hξ : ξ ≠ 0) :
    ordK 2 F (cstK 2 X) (some (ξ, 0)) = 0 := by
  simp only [ordK, ne_eq, not_true_eq_false, ite_false, nrmK_x2]
  rw [order_zero_of_coeff0]
  · rfl
  · simpa [shiftK, Polynomial.coeff_coe] using pow_ne_zero 2 hξ

/-- **E-D1 on an instance: `div(x) = (0, 1) + (0, −1) − 2∞` on `y² = x + 1`** (`2 ≠ 0`). -/
lemma prinK_x (h2 : (2 : K) ≠ 0) :
    PrinK 2 (X + 1 : K[X])
      (Finsupp.single (some ((0 : K), (1 : K))) 1 + Finsupp.single (some ((0 : K), (-1 : K))) 1 +
        Finsupp.single none (-2)) (cstK 2 X) 1 := by
  have h1 : (1 : K) ≠ -1 := fun h => h2 (by linear_combination h)
  refine ⟨one_ne_zero, ?_, ?_⟩
  · rintro (_ | ⟨ξ, η⟩) hD
    · trivial
    · by_contra hc
      apply hD
      have h01 : (some ((0 : K), (1 : K)) : PtK K) ≠ some (ξ, η) := by
        intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp [onCurveK] at hc
      have h0m : (some ((0 : K), (-1 : K)) : PtK K) ≠ some (ξ, η) := by
        intro h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp [onCurveK] at hc
      simp [h01, h0m]
  rintro (_ | ⟨ξ, η⟩) hP
  · simp only [ordK, nrmK_x2, nrmK_cstK_one, pow_ne_zero 2 X_ne_zero, one_ne_zero, ite_false,
      natDegree_X_pow, natDegree_one]
    simp
  · rw [ordK_cstK_one 2 (by norm_num), zero_add]
    simp only [onCurveK, eval_add, eval_X, eval_one] at hP
    by_cases hη : η = 0
    · subst hη
      have hξ : ξ = -1 := by linear_combination -hP
      subst hξ
      rw [ordK_x2_branch _ _ (neg_ne_zero.2 one_ne_zero)]
      simp
    · by_cases hξ : ξ = 0
      · subst hξ
        rw [ordK_x2_zero _ _ hη]
        have : η = 1 ∨ η = -1 := by
          have : (η - 1) * (η + 1) = 0 := by linear_combination hP
          rcases mul_eq_zero.1 this with h | h
          · exact Or.inl (by linear_combination h)
          · exact Or.inr (by linear_combination h)
        rcases this with rfl | rfl
        · simp [h1]
        · simp [h1.symm]
      · rw [ordK_x2_ne _ _ _ hξ hη]
        simp [hξ]

/-- **E-D1:** the constant `1` has divisor `0`. -/
lemma prinK_one (n : ℕ) (hn : 0 < n) (F : K[X]) : PrinK n F 0 (cstK n 1) 1 :=
  ⟨one_ne_zero, fun P h => by simp at h, fun P _ => by simp [ordK_cstK_one n hn]⟩

/-- **E-D1:** `q = 0` is excluded: otherwise `b = 0`, `q = 0` would make every divisor principal. -/
lemma not_prinK_q0 (n : ℕ) (F : K[X]) (D : PtK K →₀ ℤ) (b : Fin n → K[X]) : ¬ PrinK n F D b 0 :=
  fun h => h.1 rfl

/-- **E-D1:** `b ≠ 0` follows (`ordK q` is finite at `∞`). -/
lemma prinK_b_ne_zero (n : ℕ) (hn : 0 < n) (F : K[X]) (D : PtK K →₀ ℤ) (b : Fin n → K[X]) (q : K[X])
    (h : PrinK n F D b q) : b ≠ 0 := by
  rintro rfl
  have hinf := h.2.2 none trivial
  rw [ordK_zero' n hn] at hinf
  have hN : nrmK n F (cstK n q) ≠ 0 := by
    have : mulMatK n F (cstK n q) = Matrix.diagonal fun _ => q := by
      ext i j
      simp only [mulMatK, cstK, Matrix.diagonal_apply]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rw [nrmK, this, Matrix.det_diagonal, Finset.prod_const]
    exact pow_ne_zero _ h.1
  simp only [ordK, hN, ite_false] at hinf
  exact WithTop.top_ne_coe (hinf.trans (WithTop.coe_add _ _).symm)

/-- **E-D1:** linear equivalence is reflexive. -/
lemma linEqK_refl (n : ℕ) (hn : 0 < n) (F : K[X]) (D : PtK K →₀ ℤ) : LinEqK n F D D :=
  ⟨cstK n 1, 1, by rw [sub_self]; exact prinK_one n hn F⟩

/-- **E-D1:** `div(x) ∼ 0` on `y² = x + 1`. -/
lemma linEqK_divx (h2 : (2 : K) ≠ 0) :
    LinEqK 2 (X + 1 : K[X])
      (Finsupp.single (some ((0 : K), (1 : K))) 1 + Finsupp.single (some ((0 : K), (-1 : K))) 1 +
        Finsupp.single none (-2)) 0 :=
  ⟨cstK 2 X, 1, by rw [sub_zero]; exact prinK_x h2⟩

lemma map_id_K (P : K[X]) : P.map (algebraMap K K) = P := by
  rw [Algebra.algebraMap_self, Polynomial.map_id]

/-- At an affine point every polynomial `b` has order `≥ 0`. -/
lemma ordK_aff_nonneg (n : ℕ) (F : K[X]) (b : Fin n → K[X]) (ξ η : K) :
    0 ≤ ordK n F b (some (ξ, η)) := by
  have h : ∀ o : ℕ∞, (0 : WithTop ℤ) ≤ ofENat o := fun o => by
    induction o using ENat.recTopCoe with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.2 (Int.natCast_nonneg k)
  simp only [ordK]; split_ifs <;> exact h _

/-- **E-D2:** constants lie in `L(0)`. -/
lemma one_mem_LKq (n : ℕ) (F : K[X]) : cstK n 1 ∈ LKq (K := K) K n F 1 0 := by
  intro P _
  have e : (fun i => (cstK n (1 : K[X]) i).map (algebraMap K K)) = cstK n 1 := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K]
  simp

/-- **E-D2:** `x ∉ L(0)` on `y² = x + 1` (its pole at `∞`). -/
lemma x_not_mem_LKq : cstK 2 X ∉ LKq (K := K) K 2 (X + 1) 1 0 := by
  intro h
  have := h none trivial
  have e : (fun i => (cstK 2 (X : K[X]) i).map (algebraMap K K)) = cstK 2 X := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K] at this
  simp only [ordK, nrmK_x2, nrmK_cstK_one, pow_ne_zero 2 X_ne_zero, one_ne_zero, ite_false,
    natDegree_X_pow, natDegree_one] at this
  simp at this
  exact absurd (WithTop.coe_le_coe.1 this) (by norm_num)

/-- **E-D2:** `x ∈ L(2∞)` on `y² = x + 1`. -/
lemma x_mem_LKq : cstK 2 X ∈ LKq (K := K) K 2 (X + 1) 1 (Finsupp.single none 2) := by
  intro P _
  have e : (fun i => (cstK 2 (X : K[X]) i).map (algebraMap K K)) = cstK 2 X := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K, ordK_cstK_one 2 (by norm_num)]
  rcases P with _ | ⟨ξ, η⟩
  · simp only [ordK, nrmK_x2, pow_ne_zero 2 X_ne_zero, ite_false, natDegree_X_pow]
    simp
  · simpa using ordK_aff_nonneg 2 _ (cstK 2 X) ξ η

/-- **E-D2:** the denominator is read: `1/x ∉ L(0)` on `y² = x + 1` (its pole at `(0, 1)`). -/
lemma inv_x_not_mem_LKq : cstK 2 1 ∉ LKq (K := K) K 2 (X + 1) X 0 := by
  intro h
  have := h (some (0, 1)) (by simp [onCurveK])
  have e : (fun i => (cstK 2 (1 : K[X]) i).map (algebraMap K K)) = cstK 2 1 := by
    funext i; rw [map_id_K]
  rw [e, map_id_K, map_id_K, ordK_x2_zero _ _ one_ne_zero, ordK_cstK_one 2 (by norm_num)] at this
  simp at this
  exact absurd (WithTop.coe_le_coe.1 this) (by norm_num)

end SanityE

section SanityRat

open Complex

/-- The conjugation of `ℂ` restricted to a `ℚ`-subfield. -/
noncomputable def conjOn (L : IntermediateField ℚ ℂ) : L →ₐ[ℚ] ℂ :=
  ((Complex.conjAe.toAlgHom).restrictScalars ℚ).comp L.val

/-- **E-D3:** `{(i, 0)}` is not defined over `ℚ` (conjugation moves it). -/
lemma not_ratK_I : ¬ RatK ℚ (Finsupp.single (some (I, (0 : ℂ))) (1 : ℤ)) := by
  intro h
  have := h I 0 (conjOn _)
  simp [conjOn, Finsupp.single_apply, Complex.ext_iff] at this
  norm_num at this

/-- **E-D3:** `{(0, i)}` is not defined over `ℚ` (the second coordinate is moved too). -/
lemma not_ratK_I2 : ¬ RatK ℚ (Finsupp.single (some ((0 : ℂ), I)) (1 : ℤ)) := by
  intro h
  have := h 0 I (conjOn _)
  simp [conjOn, Finsupp.single_apply, Complex.ext_iff] at this
  norm_num at this

lemma sq_eq_neg_one_C {z : ℂ} (h : z ^ 2 = -1) : z = I ∨ z = -I := by
  have : (z - I) * (z + I) = 0 := by ring_nf; rw [I_sq]; linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- **E-D3:** `{(i, 0), (−i, 0)}` is defined over `ℚ`. -/
lemma ratK_I_pair :
    RatK ℚ (Finsupp.single (some (I, (0 : ℂ))) (1 : ℤ) + Finsupp.single (some (-I, (0 : ℂ))) 1) := by
  intro ξ η σ
  set a : IntermediateField.adjoin ℚ ({ξ, η} : Set ℂ) := ⟨ξ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set b : IntermediateField.adjoin ℚ ({ξ, η} : Set ℂ) := ⟨η, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hinj : Function.Injective σ := σ.toRingHom.injective
  -- `σ` fixes `0` and `−1`; `σ a` squares to `−1` iff `ξ` does
  have key : ∀ c : ℂ, (σ a = c ∧ σ b = 0) → (c = I ∨ c = -I) → (ξ ^ 2 = -1 ∧ η = 0) := by
    rintro c ⟨hc, hb⟩ hcI
    have hc2 : c ^ 2 = -1 := by rcases hcI with rfl | rfl <;> simp [I_sq]
    refine ⟨?_, ?_⟩
    · have : σ (a ^ 2) = σ (-1) := by rw [map_pow, hc, hc2, map_neg, map_one]
      have := congrArg Subtype.val (hinj this)
      simpa [a] using this
    · have : σ b = σ 0 := by rw [hb, map_zero]
      simpa [b] using congrArg Subtype.val (hinj this)
  have hI : I ≠ -I := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  by_cases hP : ξ ^ 2 = -1 ∧ η = 0
  · obtain ⟨hξ, hη⟩ := hP
    have hσa : (σ a) ^ 2 = -1 := by
      rw [← map_pow]
      have : a ^ 2 = -1 := Subtype.ext (by simp [a, hξ])
      rw [this, map_neg, map_one]
    have hσb : σ b = 0 := by
      have : b = 0 := Subtype.ext (by simp [b, hη])
      rw [this, map_zero]
    have e1 : σ ⟨ξ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ a := rfl
    have e2 : σ ⟨η, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ b := rfl
    rw [e1, e2, hσb]
    rcases sq_eq_neg_one_C hξ with h1 | h1 <;> rcases sq_eq_neg_one_C hσa with h2 | h2 <;>
      rw [h2] <;> subst h1 hη <;> simp [hI, hI.symm]
  · have l : ¬ (I = σ a ∧ 0 = σ b) := fun h => hP (key I ⟨h.1.symm, h.2.symm⟩ (Or.inl rfl))
    have r : ¬ (-I = σ a ∧ 0 = σ b) := fun h => hP (key (-I) ⟨h.1.symm, h.2.symm⟩ (Or.inr rfl))
    have l' : ¬ (I = ξ ∧ 0 = η) := fun h => hP ⟨by rw [← h.1, I_sq], h.2.symm⟩
    have r' : ¬ (-I = ξ ∧ 0 = η) := fun h => hP ⟨by rw [← h.1]; simp [I_sq], h.2.symm⟩
    have e1 : σ ⟨ξ, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ a := rfl
    have e2 : σ ⟨η, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ = σ b := rfl
    rw [e1, e2]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Option.some.injEq, Prod.mk.injEq]
    simp [l, r, l', r']

end SanityRat

section SanityFrob

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p]

/-- **E-D4** on an affine point. -/
lemma frobPt_some (ξ η : K) : frobPt p (some (ξ, η)) = some (ξ ^ p, η ^ p) := by
  simp [frobPt, frobenius_def]

/-- **E-D4** fixes `∞`. -/
lemma frobPt_none : frobPt (K := K) p none = none := rfl

end SanityFrob


/-- **E-S1 (C1a–C1c), Riemann's inequality over `k`, generic.** `K` algebraically closed, `n`
invertible in `K`, `F` over `k` separable over `K` of degree `d` with `gcd(n, d) = 1` (so `d ≥ 1`,
and `g = (n − 1)(d − 1)/2`); `D` defined over `k`, supported on the curve, with its affine poles cleared by
`q₀`. Then `ℓ_k(D) ≥ deg D − g + 1`: that many `k`-independent elements of `q₀·L(D)`. -/
theorem riemann_core {K k : Type*} [Field K] [IsAlgClosed K] [Field k] [PerfectField k] [Algebra k K]
    (n : ℕ) (hn : 2 ≤ n) (hnK : (n : K) ≠ 0) (F : k[X]) (hF : (F.map (algebraMap k K)).Separable)
    (hgcd : Nat.gcd n F.natDegree = 1)
    (D : PtK K →₀ ℤ) (hD : RatK k D) (hDc : ∀ P, D P ≠ 0 → onCurveK n (F.map (algebraMap k K)) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, onCurveK n (F.map (algebraMap k K)) (some (ξ, η)) →
      ((D (some (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordK n (F.map (algebraMap k K)) (cstK n (q₀.map (algebraMap k K))) (some (ξ, η))) :
    ∃ (r : ℕ) (v : Fin r → (Fin n → k[X])), LinearIndependent k v ∧
      (∀ j, v j ∈ LKq (K := K) k n F q₀ D) ∧
      degK D - (((n - 1) * (F.natDegree - 1) / 2 : ℕ) : ℤ) + 1 ≤ (r : ℤ) := by
  sorry

/-- **E-S2 (C1d), reduced representatives exist over `ℚ`.** On a superelliptic curve with
`gcd(n, deg f) = 1`, every divisor is linearly equivalent to `E + rA` with `E` maximally reduced along
`A` (Hess Def. 8.1; ADR 0029's D-S8 is the uniqueness). -/
theorem exists_reduced (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Place C) (D : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C),
      IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by
  sorry

/-- **E-S3 (C3a), `ordK` is invariant under field embeddings.** -/
theorem ordK_map {K L : Type*} [Field K] [Field L] (σ : K →+* L) (n : ℕ) (hnK : (n : K) ≠ 0)
    (F : K[X]) (b : Fin n → K[X]) (P : PtK K) :
    ordK n (F.map σ) (fun i => (b i).map σ) (P.map (Prod.map σ σ)) = ordK n F b P := by
  sorry

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **E-S4 (C3b), `red(D)` is Frobenius-stable.** For `D` on a checked support whose finite witnesses
are `p`-integral (`μ`, `α`, `ys₀` `p`-integral; every `p` past a bound, C5's obligation), at a good
prime. `μ` is monic by `checkSupp` (review L-4: `rev_hint_monic_of_checkSupp`, in the tests). -/
theorem redDiv_frob (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) (P : PtK 𝓀[𝕂]) :
    redDiv (p := p) C f D (frobPt p P) = redDiv (p := p) C f D P := by
  sorry

/-- **E-S5 (C3), `red(D)` is torsion on `C̄`.** Under E-S4's hypotheses, for `D` of degree `0` (the
degree over the witnessed fibres, D-S3c's right side; amendment C's `degW`): some `N ≥ 1` has
`N·red(D) ∼ 0` on `C̄`. -/
theorem redDiv_torsion (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (hint : ∀ fw ∈ s.fins, ∀ w ∈ fw.places,
      polyInt p w.μ = true ∧ polyInt p w.α = true ∧
        polyInt p (lget w.ys 0) = true)
    (hdeg : degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum = 0)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    ∃ N : ℕ, 1 ≤ N ∧
      LinEqK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (N • redDiv (p := p) C f D) 0 := by
  sorry

end Reduction

end Risch.G5
```

## Appendix B: the tests (`~/scratch/adr38e/Tests.lean`, verbatim; v2, with the review's `RevE.lean` appended)

```lean

/-! # ADR 0038 amendment E tests (v2): statement-level controls, proved.

`lkq_q0`: with `q₀ = 0` (E-S1's `hq₀` dropped) every element of `LKq` has order `⊤` at every point of
the curve, so the space is `{0}` while E-S1 would ask for `deg D − g + 1` independent elements.
`lkq_offcurve`: a point off the curve changes `degK D` but not `LKq` (E-S1's `hDc`). -/

namespace Risch.G5

open Polynomial

section ControlsE

variable {K k : Type*} [Field K] [Field k] [Algebra k K]

lemma lkq_q0 (n : ℕ) (hn : 0 < n) (F : k[X]) (D : PtK K →₀ ℤ) (b : Fin n → k[X])
    (hb : b ∈ LKq (K := K) k n F 0 D) (P : PtK K) (hP : onCurveK n (F.map (algebraMap k K)) P) :
    ordK n (F.map (algebraMap k K)) (fun i => (b i).map (algebraMap k K)) P = ⊤ := by
  have := hb P hP
  have e : cstK n ((0 : k[X]).map (algebraMap k K)) = 0 := by
    funext i; simp [cstK]
  rw [e, ordK_zero' n hn, WithTop.top_add] at this
  exact top_le_iff.1 this

lemma lkq_offcurve (n : ℕ) (F q₀ : k[X]) (D : PtK K →₀ ℤ) (P₀ : PtK K)
    (hP₀ : ¬ onCurveK n (F.map (algebraMap k K)) P₀) (c : ℤ) :
    LKq (K := K) k n F q₀ (D + Finsupp.single P₀ c) = LKq (K := K) k n F q₀ D := by
  ext b
  refine forall_congr' fun P => forall_congr' fun hP => ?_
  have : P ≠ P₀ := fun h => hP₀ (h ▸ hP)
  simp [this.symm]

end ControlsE

end Risch.G5


/-! # Review of ADR 0038 amendment E: guards (`~/scratch/review-adr38E/a/RevE.lean`, appended for v2).

Copied verbatim apart from this header, the three finding labels (`L-?` in the reviewer's file), and
`rev_linEqK_offcurve`, which became the control of L-1's option (a): it now states that the off-curve
divisor is **not** linearly equivalent to `0`. -/

namespace Risch.G5

open Polynomial

section RevE

open IntermediateField

/-- `minpoly ℚ √2 = X² − 2`. -/
lemma rev_minpoly_sqrt2 : minpoly ℚ (√2 : ℝ) = X ^ 2 - C 2 := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    apply irrational_sqrt_two
    refine ⟨|b|, ?_⟩
    have h2 : ((|b| : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast; rw [sq_abs]; exact_mod_cast hb
    rw [← h2, Real.sqrt_sq (by positivity)]
  · simp
  · exact monic_X_pow_sub_C _ two_ne_zero

/-- **`RatK` reads embeddings, not automorphisms (review L-3).** Over `ℝ ⊇ ℚ` (no nontrivial
automorphisms, `Real.RingHom.unique`), `{(√2, 0)}` is not defined over `ℚ`: the `ℚ`-embedding
`√2 ↦ −√2` of `ℚ(√2)` moves it. With automorphisms in place of embeddings this is false. -/
lemma rev_not_ratK_sqrt2 : ¬ RatK ℚ (Finsupp.single (some ((√2 : ℝ), (0 : ℝ))) (1 : ℤ)) := by
  intro h
  have hint : IsIntegral ℚ (√2 : ℝ) :=
    ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ two_ne_zero, by simp⟩
  have hroot : (-√2 : ℝ) ∈ (minpoly ℚ (√2 : ℝ)).aroots ℝ := by
    rw [rev_minpoly_sqrt2, mem_aroots]
    exact ⟨X_pow_sub_C_ne_zero two_pos _, by simp⟩
  let ψ : ℚ⟮(√2 : ℝ)⟯ →ₐ[ℚ] ℝ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨-√2, hroot⟩
  have hS : adjoin ℚ ({√2, 0} : Set ℝ) = ℚ⟮(√2 : ℝ)⟯ := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro x (rfl | rfl)
      · exact mem_adjoin_simple_self ℚ _
      · exact zero_mem _
    · rw [adjoin_simple_le_iff]; exact subset_adjoin ℚ _ (by simp)
  let σ : adjoin ℚ ({√2, 0} : Set ℝ) →ₐ[ℚ] ℝ := ψ.comp (equivOfEq hS).toAlgHom
  have h1 := h (√2) 0 σ
  have e1 : σ ⟨√2, subset_adjoin ℚ _ (by simp)⟩ = -√2 := by
    have : (equivOfEq hS) ⟨√2, subset_adjoin ℚ _ (by simp)⟩ = AdjoinSimple.gen ℚ (√2 : ℝ) := rfl
    change ψ ((equivOfEq hS) ⟨√2, _⟩) = -√2
    rw [this]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have e2 : σ ⟨0, subset_adjoin ℚ _ (by simp)⟩ = 0 := by
    have : (⟨0, subset_adjoin ℚ _ (by simp)⟩ : adjoin ℚ ({√2, 0} : Set ℝ)) = 0 := rfl
    rw [this, map_zero]
  rw [e1, e2] at h1
  have hne : (-√2 : ℝ) ≠ √2 := by
    have := Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2); intro h; linarith
  simp [hne] at h1

open Complex in
/-- `x² + 1` on `y² = x + 1` over `ℂ` at an affine point over `ξ = i`: order `1`. -/
lemma rev_ordK_x2p1_I (η : ℂ) (hη : η ≠ 0) :
    ordK 2 (X + 1 : ℂ[X]) (cstK 2 (X ^ 2 + 1)) (some (I, η)) = 1 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin 2, shiftK (cstK 2 (X ^ 2 + 1 : ℂ[X]) k) I * brK 2 (X + 1) I η ^ (k : ℕ)) =
      ((taylor I (X ^ 2 + 1 : ℂ[X]) : ℂ[X]) : PowerSeries ℂ) := by
    simp [Fin.sum_univ_two, cstK, shiftK, taylor_apply]
  rw [hsum]
  have : ((taylor I (X ^ 2 + 1 : ℂ[X]) : ℂ[X]) : PowerSeries ℂ).order = 1 := by
    have h := (PowerSeries.order_eq_nat (φ := ((taylor I (X ^ 2 + 1 : ℂ[X]) : ℂ[X]) : PowerSeries ℂ))
      (n := 1)).2 ⟨?_, fun i hi => ?_⟩
    · exact_mod_cast h
    · rw [Polynomial.coeff_coe, taylor_coeff_one]
      simp
    · obtain rfl : i = 0 := by omega
      rw [Polynomial.coeff_coe, taylor_coeff_zero]
      simp
  rw [this]; rfl

open Complex in
/-- **`LKq` reads the points that are not `k`-rational (review L-2).** Over `ℚ ⊆ ℂ` on `y² = x + 1`:
`1/(x² + 1) ∉ L(0)`. Its poles lie over `x = ±i`, which are not `ℚ`-rational; every LKq sanity lemma
of the draft has `k = K`, where every point is rational. -/
lemma rev_lkq_nonrational : cstK 2 1 ∉ LKq (K := ℂ) ℚ 2 (X + 1) (X ^ 2 + 1) 0 := by
  intro h
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (I + 1) two_pos
  have hη0 : η ≠ 0 := by
    rintro rfl
    have := congrArg Complex.im hη
    simp at this
  have hc := h (some (I, η)) (by simp [onCurveK, hη])
  have e1 : ((X + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) = X + 1 := by simp
  have e2 : cstK 2 ((X ^ 2 + 1 : ℚ[X]).map (algebraMap ℚ ℂ)) = cstK 2 (X ^ 2 + 1) := by simp
  have e3 : (fun i => (cstK 2 (1 : ℚ[X]) i).map (algebraMap ℚ ℂ)) = cstK 2 (1 : ℂ[X]) := by
    funext i; simp [cstK]; split_ifs <;> simp
  rw [e1, e2, e3, rev_ordK_x2p1_I η hη0, ordK_cstK_one 2 (by norm_num)] at hc
  simp at hc
  exact absurd (WithTop.coe_le_coe.1 hc) (by norm_num)

/-- **`PrinK`/`LinEqK` read only divisors on the curve (review L-1, option (a); the control of
`PrinK`'s support conjunct).** On `y² = x + 1`, the off-curve point `(0, 0)` with multiplicity `1`
is not linearly equivalent to `0`. Without the conjunct it was (`cstK 2 1`, `1`): a "principal"
divisor of degree `1`. -/
lemma rev_linEqK_offcurve {K : Type*} [Field K] :
    ¬ LinEqK 2 (X + 1 : K[X]) (Finsupp.single (some ((0 : K), (0 : K))) 1) 0 := by
  rintro ⟨b, q, -, hs, -⟩
  have := hs (some (0, 0)) (by simp)
  simp [onCurveK] at this

end RevE

open Risch.GC in
/-- `hint`'s first conjunct (`μ` monic) follows from `checkSupp` (`checkIrrQ`/`checkIrrZ` check
`leadingCoeff = 1`). -/
lemma rev_hint_monic_of_checkSupp (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) :
    ∀ fw ∈ s.fins, ∀ w ∈ fw.places, w.μ.coeff w.μ.natDegree = 1 := by
  intro fw hfw w hw
  simp only [checkSupp, Bool.and_eq_true, List.all_eq_true] at hs
  have hf : checkFibre C B fw = true := hs.1.1.1.2 fw hfw
  simp only [checkFibre, Bool.and_eq_true, List.all_eq_true] at hf
  have hp : checkPlace C B fw.π w = true := (hf.1.1.1 w hw).1
  simp only [checkPlace, Bool.and_eq_true] at hp
  have hz : checkIrrQZ w.μ w.μIrr w.μZ = true := hp.1.1.1.1.1.1.1.2
  rw [← CompPoly.CPolynomial.leadingCoeff_eq_coeff_natDegree]
  unfold checkIrrQZ at hz
  rcases Bool.or_eq_true_iff.1 hz with h | h
  · simp only [checkIrrQ, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1
  · rcases hμ : w.μZ with _ | z
    · simp [hμ] at h
    · simp only [hμ, Risch.NumField.checkIrrZ, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1

end Risch.G5
```
