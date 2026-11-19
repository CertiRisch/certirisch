# ADR 0038 amendment D: G5c's second milestone (C2, specialization of principal divisors)

**Status:** **signed off by the lead (2026-11-18)**, as draft v2 with the re-review's lows folded in
(v2c). Draft v1 (`809eae29`) was reviewed (`notes/reviews/2026-11-18-adr38D.md`): **D-D1, D-D2 and D-S1
signed off as drafted.** Draft v2 (`0b5d05a8`) was re-reviewed (`notes/reviews/2026-11-18-adr38Dv2.md`):
**D-D3, D-S2 (`ordK_bridge`, `overPl_unique`, `ordK_transc`), D-S3 (all five) and `redPoly := redP ∘
toKK` signed off.** v2b (`3ee9a2ea`) added `ordK`'s `gcd` docstring and two controls; v2c adds the
re-review's guards (`RevD2.lean`), Y1–Y3 to the spec, C2g's two extra lemmas (L-1, L-2) and C2bc's
derivation (L-4); no statement or definition changed. The build of milestone 2 follows (C2-T1–T6, the
approved order). **Milestone 2 built** (2026-11-19, branch `g5c-m2`; §Milestone 2 built): every
statement proved; the statement-check additions await the lead's sign-off before the gate merge.

**Branch:** `adr38-amendD` (`~/scratch/wt-adr38d`). **Scratch:** `~/scratch/adr38d/` (`Draft.lean`,
`Tests.lean`, `mutants.json`, logs). **Inputs:** the spike `~/scratch/g5c-scope/SPIKE-C2.md`, the
probe `PROBE-C2.md` and the re-projection `REPROJECT-M2.md` (2026-11-18).
**Draft environment:** the draft imports `Risch.G5.PrinComplete` (milestone 1, on `main` since
`b3ac0c1`), `Risch.JacK.RedPoly` and (v2c, for the re-review's `rev_redFn_two`: `CharP` of
`𝓀[𝕂]`) `Risch.JacK.Residue`; it is compiled in `~/scratch/wt-g5c` (`00d52ef8`, no `Risch/`
difference from `main`'s milestone 1). The branch has `main` merged in (`4607ac8f`).

## The lead's decisions (2026-11-18), verbatim

On the spike:

> Agreed: the one-sided route, the build order C2a, then branch points
> and infinity (via norms), then C2b, C2c and assembly, and your six
> stop triggers. Draft amendment D to ADR 0038 for milestone 2 (C2):
> the new definitions for sign-off (the reduced curve over F̄_p with
> its points, orders and divisors; reduction of divisors; ā; C2's
> statement), the reuse of K6's Unram layer and G5a's divisibility path,
> estimates with your calibration. Full checklist with
> --strict-listings; stop for my review brief.

On draft v1's open questions (2026-11-18):

> Answers: (1) keep D-S2 in milestone 2; (2) ordK refuses at ∞ when the
> gcd isn't 1 (an honest definition rather than a silent single-place
> assumption; Option or a subtype, the reviewer may weigh in on the
> form); (3) keep D-S1's call-site hypotheses (good reduction, gcd);
> record the weaker form (p ∤ n, p-integrality) as an unverified
> conjecture, not a statement. Record these; the review is starting.

On the review (2026-11-18):

> ADR 0038 amendment D review: copy ~/scratch/review-adr38D/REPORT.md
> verbatim into notes/reviews/ with the provenance check. D-D1, D-D2
> and D-S1 are signed off as drafted. Then v2:
> - H-1: restate D-S2 in the reversed direction (option b): for each
>   place v, its 𝕂-points, at each of which ordK = ord_v, with every
>   point of nonzero ordK over exactly one place; add the lemma that
>   ordK = 0 at transcendental points; a failure-site row.
> - M-1: add D-D3 redDiv (on divisors of C or wdivFun data) and ā (the
>   class of z̄′/q̄′), and state D-S3: red additive; the point count over
>   a place (deg μ_v); deg red = deg; red(A) = Ā for p-integral A; the
>   divisor form red(div a) = div(ā). Restore C2-T6 to the spike's list.
>   Estimate +300–700 raw.
> - M-2: correct the control row and Open question 3 (D-S1 keeps
>   goodRed5; the exact weaker hypothesis would be yⁿ − f̄ irreducible
>   over k(x)); the reviewer's counterexample as a permanent control.
> - M-3: reclassify C2b as a port, merged into C2c at r = 1; list
>   exists_branch_gen's yⁿ generalization.
> - L-1: RevD.lean's guards (branch and redPoly by value) and a sanity
>   lemma on C̄ itself; X1–X4 in the spec. L-2: redPoly := redP ∘ toKK.
>   L-3: the three failure-site rows, with A's p-integrality as the
>   consumer's (C5's) obligation.
> Re-run the checklist (--strict-listings); push; stop for a targeted
> re-review.

On draft v2 (2026-11-18):

> Your reading is right: D-D1 stays as signed, and gcd = 1 stays a
> hypothesis of D-S1, D-S2 and D-S3c/e. Add a docstring on ordK that its
> ∞ value is the single place's order only when gcd(n, deg f) = 1, and a
> control lemma on y² = x⁴ + 1 showing it is not the order at either
> place at ∞ when gcd ≠ 1. The targeted re-review is starting.

On the re-review (2026-11-18), the sign-off:

> ADR 0038 amendment D re-review: copy ~/scratch/review-adr38Dv2/
> REPORT.md verbatim into notes/reviews/ with the provenance check.
> Signed off: D-D3, D-S2 (ordK_bridge, overPl_unique, ordK_transc),
> D-S3 (all five), and redPoly := redP ∘ toKK. Fold in the lows:
> - L-5: commit the ordK docstring and the two gcd ≠ 1 controls; mark
>   the control row machine-checked; re-run the failure-site check.
> - L-3, L-1: the guards rev_redFn_two, rev_overPl_vanish and
>   rev_ordK_inf_gcd2 (RevD2.lean); list Y3 beside D8.
> - L-1, L-2: add to C2g's scope the explicit point description (for a
>   checked witness w with PlaceIs C w v: OverPl ↔ ∃ θ, μ(θ) = 0 ∧ P =
>   (α(θ), Y₀(θ))) and finiteness of OverPl at every place.
> - L-4: show C2bc's derivation (the reviewer's: 1,100–2,500; totals
>   3,600–8,000 raw / 4,100–9,100 planning; C2-T5 at 12,000).
> - The nit: correct the three test docstrings' finding labels.
> Record amendment D as signed off by the lead, merge it (docs-only,
> under the lock), and build milestone 2 under C2-T1–T6 in the approved
> order, merging through gate_merge.sh at milestones.

Earlier (on the re-projection): "Use your calibration (0.65× for reuse/composition rows, 0.9× for new
infrastructure, ×2 planning for assembly). Include the stop triggers you propose."

## Summary

- **What C4 consumes** (the spike, §1): a linear equivalence on the reduced curve `C̄`. If
  `m·D = X + (a)` over `ℚ`, then `m·D̄ = X̄ + (ā)` on `C̄`, with `red` additive and degree-preserving and
  `red(A) = Ā`. So `X̄ ∼ m·D̄ ∼ 0`, and with C4's `ℓ(dĀ) = 1` this gives `Ē = dĀ`.
- **One recipe for orders, used twice (D-D1, signed off).** On `yⁿ = F` over any field `K`, an element
  `Σ bₖ(x) yᵏ` gets an order at each point:
  - at an affine point with `η ≠ 0`: the `t`-order of `Σ bₖ(ξ + t) Yᵏ` on the branch `Y`;
  - at a branch point `(ξ, 0)`: the order at `ξ` of the **norm** (one totally ramified place above it);
  - at `∞`: `−deg` of the norm (one place, since `gcd(n, deg F) = 1`, a hypothesis of every statement).

  The recipe is used over `k = 𝓀[ℚ̄_p]` (algebraically closed) for `C̄`, and over `𝕂 = ℚ̄_p` for `C`'s
  points (D-D2, signed off; v2 changes `redPoly`'s body to K6's `redP ∘ toKK`, review L-2).
- **D-S1 (C2, signed off):** at a good prime, the order of `b̄` at a point `P̄` of `C̄` is the sum of
  `b`'s orders at the points of `C` over `ℚ̄_p` that reduce to `P̄`.
- **D-D3 (v2, review M-1): the reduction of divisors and `ā`.**
  - `OverPl C f v P`: the `𝕂`-points over a place `v` (finite: the on-curve points where every element
    of `v ∩ R` vanishes; infinite: `∞`). A transcendental point lies over no place.
  - `redDiv C f D`: `Σ_v D(v)·Σ_{P over v} [redPt P]`, a finitely supported function on `C̄`'s points
    (`ptsRed`), with `degK` its degree.
  - `ā = redFn b q`: for `a·q = Σ bₖ yᵏ`, the reduced `p`-primitive numerator coordinates and
    denominator (`pCont`, `primB`). Its divisor is `ordK(num) − ordK(den)`; D-S3e holds for every
    presentation, so the divisor is well defined.
- **D-S2 (v2, restated from the place's side; review H-1):** at a `𝕂`-point over `v`, `ordK = ord_v`
  (`ordK_bridge`); a point where some nonzero element has nonzero order lies over exactly one place
  (`overPl_unique`); at a transcendental point every order is `0` (`ordK_transc`).
- **D-S3 (v2, review M-1): what C4 consumes.** `red` additive (`redDiv_add`, proved); `deg μ` points
  over a witnessed finite place (`overPl_card`); `deg red = deg` on `wdivFun` data (`redDiv_deg`;
  `degK_redDiv` proved: `deg red D = Σ D(v)·#points over v`); `red(A) = Ā` for `p`-integral `x_A`
  (`redDiv_single`); the divisor form `red(div a) = div(ā)` (`red_principal`).
- **The proof route (the spike, §2; the review confirmed it, brief item 1):**
  - D-S1 by a **one-sided bound** `ord_{P̄}(b̄) ≥ Σ_{P ↦ P̄} ord_P(b)` at every point of `C̄`, plus
    equal total degrees (both sides sum to `0`; over `k` because the reduced ring is a domain, which
    `goodRed5` gives: review M-2).
  - The bound at non-branch points is G5a's divisibility direction, ported to K6's unramified `𝒪_r`
    for every residue degree `r` (`r = 1` included: review M-3). At branch points and `∞` the identity
    is exact through norms.
  - D-S3e from D-S1 (for the numerator and the denominator) and D-S2 (points to places).
- **Evidence:**
  - The definitions are not computable (`ℚ̄_p`), so the evidence is proved lemmas: **23 in the draft**
    (v1's twelve; the `gcd ≠ 1` controls `ordK_x_inf_x4`, `ordK_ysubx2_inf_x4`; v2's `redPoly_map_int`, `ordK_red_e31_branch` on `C̄`, `redFn_p`, `degK_ptsRed`,
    `degK_redDiv`, `overPl_card_inf`, `not_overPl_off`, `degK_single`; and D-S3a `redDiv_add`) and
    **the review's eight guards** in the tests (the branch by value on both sheets, `redPoly` on `2`,
    the M-2 counterexample, the H-1 non-root lemma), and (v2c) **the re-review's three**
    (`rev_overPl_vanish` for D8, `rev_redFn_two` for Y1/Y2, `rev_ordK_inf_gcd2`).
  - The shared harness's proofs-on mode (v2c): **26 mutants, 25 caught, 1 listed survivor (Y3), exit 0**,
    with `--strict-listings` (v2: 23 mutants, 22 caught, D8 listed).
- **Estimate (milestone 2, calibrated): 3,600–8,000 raw, 4,100–9,100 planning** (v1: 3,200–7,200 and
  3,700–8,300; v2 adds C2g for D-D3/D-S3 and re-rates C2b as a port; v2c: C2bc's derivation, re-review
  L-4).

## Definitions for sign-off (`~/scratch/adr38d/Draft.lean`, Appendix A)

| # | names | content | status |
|---|---|---|---|
| D-D1 | `PtK`, `onCurveK` | points of `yⁿ = F` over a field: `some (ξ, η)` affine, `none` the point at infinity; the curve equation | signed off (2026-11-18) |
| D-D1 | `shiftK`, `brK` | `F(ξ + t)`; the branch `Y` (`Yⁿ = F(ξ + t)`, `Y(0) = η`; chosen, unique when `η ≠ 0` and `n ≠ 0` in `K`) | signed off |
| D-D1 | `mulMatK`, `nrmK` | multiplication by `Σ bₖ yᵏ` on `1, y, …, y^{n−1}` (`yⁿ = F`), and its determinant, the norm | signed off |
| D-D1 | `ofENat`, `ordK` | the order of `Σ bₖ yᵏ` at a point: the branch order (`η ≠ 0`), the norm's order at `ξ` (`η = 0`), `−deg` of the norm at `∞`; `⊤` for `0` | signed off |
| D-D2 | `toKK`, `redPoly` | `ℚ[x] → ℚ̄_p[x]`; reduction of a `p`-integral polynomial to `k[x]`: **v2 body `Risch.JacK.redP (toKK P)`** (K6's `redP`, `rd` coefficientwise, `0` off `𝒪[𝕂]`; review L-2) | signed off; the body change signed off (2026-11-18, re-review) |
| D-D2 | `redPt` | reduction of a point over `ℚ̄_p`: integral `x` gives `(x̄, ȳ)`, otherwise `∞` | signed off |
| D-D3 | `OverPl` | the `𝕂`-points over a place: finite `v`: on-curve affine points at which every `Σ bₖ yᵏ ∈ R` with `val_v < 1` vanishes; infinite `v`: `∞` | **signed off (2026-11-18, re-review)** |
| D-D3 | `ptsRed`, `redDiv`, `degK` | the reduction of one place (`Σ_{P over v} [redPt P]`, `0` if infinitely many points, which D-S3b excludes); of a divisor (`Σ D(v)·ptsRed v`); the degree of a divisor on points | **signed off (2026-11-18, re-review)** |
| D-D3 | `pCont`, `primB`, `redFn` | the `p`-adic content of `b` (least `v_p` of a nonzero coefficient; `0` for `b = 0`); `p^{−content}·b`; `ā = (redPoly ∘ primB b, redPoly (primB q))` | **signed off (2026-11-18, re-review)** |

**Meaning of "the reduced curve over `F̄_p`":** `C̄` is `yⁿ = f̄` over `k`, with `f̄ = redPoly f`. Its
points are `PtK k` with `onCurveK n f̄`, its orders are `ordK n f̄`, and its divisors are finitely
supported `PtK k →₀ ℤ` (`redDiv`'s target, `degK`). This is D-D1 instantiated plus D-D3.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | status |
|---|---|---|---|
| D-S1 | `specialization` | `goodRed5 p n f gw`, `gcd(n, deg f) = 1`, `b` with `p`-integral coefficients and some `p`-unit coefficient, `P̄` on `C̄`: `ordK n f̄ b̄ P̄ = ∑ᶠ_{P on C over ℚ̄_p, redPt P = P̄} ordK n f b P` | signed off (2026-11-18) |
| D-S2 | `ordK_bridge` | Bézout pair, `gcd = 1`, `OverPl C f v P`, `InR C z b`, `z ≠ 0`: `ordK n f b P = −log val_v(z)` | **signed off (2026-11-18, re-review)** |
| D-S2 | `overPl_unique` | Bézout, `gcd = 1`, `P` on `C`, `b ≠ 0`, `ordK n f b P ≠ 0`: `∃! v, OverPl C f v P` | **signed off (2026-11-18, re-review)** |
| D-S2 | `ordK_transc` | `P = (ξ, η)` on `C`, `ξ` transcendental over `ℚ`, `b ≠ 0`: `ordK n f b P = 0` | **signed off (2026-11-18, re-review)** |
| D-S3a | `redDiv_add` | `redDiv (D + E) = redDiv D + redDiv E` | **signed off (2026-11-18, re-review); proved** |
| D-S3b | `overPl_card` | Bézout, `checkSupp`, `w` a listed finite witness, `PlaceIs C w v`: the points over `v` are finite and `deg w.μ` in number | **signed off (2026-11-18, re-review)** |
| D-S3c | `redDiv_deg` | Bézout, `gcd = 1`, `checkSupp`, `checkMults`, `D = wdivFun C s m`: `degK (redDiv D) = degE s m + Σ_{listed at ∞} mult·deg μ` | **signed off (2026-11-18, re-review)** |
| D-S3d | `redDiv_single` | Bézout, `OverPl C f A (x_A, y_A)` with `x_A, y_A ∈ ℚ`, `x_A` `p`-integral: `redDiv [A] = [(x̄_A, ȳ_A)]` | **signed off (2026-11-18, re-review)** |
| D-S3e | `red_principal` | `goodRed5`, `gcd = 1`, `PrincipalRel C D E a` (`D = E + (a)`), `a·q = Σ bₖ yᵏ`, `q ≠ 0`, `P̄` on `C̄`: `ordK(z̄′)(P̄) = ordK(q̄′)(P̄) + (redDiv D − redDiv E)(P̄)` with `(z̄′, q̄′) = redFn b q` | **signed off (2026-11-18, re-review)** |

**Proved lemmas (the definitions' evidence).**
- v1 (D-D1/D-D2): `ordK_x_sub`, `ordK_one_aff`, `nrmK_y3`, `nrmK_x3`, `ordK_x_inf3`, `ordK_y_inf3`,
  `ordK_y_branch3`, `onCurveK_e31`, `brK_spec`, `redPt_int`, `redPt_big`, `redPoly_X` (re-proved from
  `redPoly_map_int` for L-2's body).
- v2: `redPoly_map_int` (`redPoly` of an integer polynomial is its cast: every coefficient, review
  L-1); `ordK_red_e31_branch` (**on `C̄`**: on the reduction of `y² = x³ + 1`, `x + 1` has order `2` at
  `(−1, 0)` in every characteristic); `redFn_p` (`ā` for `a = p/x` is `(1, x)`: `pCont`'s value,
  `primB`'s sign, the denominator's input); `degK_ptsRed`, `degK_redDiv` (the degree of a reduction is
  the weighted point count); `overPl_card_inf` (one point over an infinite place); `not_overPl_off`;
  `degK_single`; `redDiv_add` (D-S3a).
- v2b (the lead, after v2): `ordK`'s docstring says its `∞` value is the single place's order only
  when `gcd(n, deg F) = 1` (a docstring only; D-D1's text is otherwise unchanged); controls on
  `y² = x⁴ + 1` (`gcd = 2`, two unramified places at `∞`): `ordK_x_inf_x4` (`x`: `ordK = −2`, the
  order at each place is `−1`) and `ordK_ysubx2_inf_x4` (`y − x²`: `ordK = 0`, the places' orders are
  `2` and `−2`). The places' orders are argued; the `ordK` values are proved.
- Tests (the review's `RevD.lean`, permanent; Appendix B): `rev_sq_unique`, `rev_brK_two`,
  `rev_ordK_y_sub_sheet` and `rev_ordK_y_sub_other` (`y − 1` on `y² = x²`: order `1` at `(1, 1)`, `0` at
  `(1, −1)`), `rev_ordK_reducible` and `rev_nrmK_reducible` (M-2's control), `rev_ordK_poly_nonroot`
  (H-1), `rev_redPoly_two`.
- Tests (v2c: the re-review's `RevD2.lean`, permanent; Appendix B): `rev_overPl_vanish` (a point over a
  finite place is a zero of every element of its prime: catches D8 by value), `rev_redFn_two`
  (`a = (p·x + p²)/(p·x)`: `ā = (x, x)`, the content is the least valuation and the denominator is made
  primitive: catches Y1 and Y2 by value), `rev_ordK_inf_gcd2` (the norm of `y − x²` on `y² = x⁴ + 1`
  is `−1`, so `ordK` at `∞` is `0`). The three test docstrings inherited from `RevD.lean` now cite the
  right v1 labels (the re-review's nit: L-1, M-2, L-1).

**Proof sketches** (*our reading*).
- **D-S1** (signed off; unchanged).
  - **(i) One-sided bound at every non-branch affine point of `C̄`.** Lift `ξ̄` to a centre `c` over an
    unramified `𝒪_r` (`r ≥ 1`; `r = 1` is `ℤ_p`) by K6's `UnramLift`, generalized to `yⁿ`, and take the
    branch `Y` over `𝒪_r` (`η̄ ≠ 0`, `n` a unit) by `UnramDisc.exists_branch_gen`, generalized from `Y²`
    to `Yⁿ` (Hensel with `n·ηⁿ⁻¹` a unit). `Σ bₖ(c + t) Yᵏ` has integral coefficients; its zeros in the
    disc divide it over `𝒪_r` (G5a's divisibility path, ported to K6's `IntSub` API). A point
    `(c + t₀, Y(t₀))` of the disc is re-centred by G5a's `evQ` device (Weierstrass division and
    evaluation modulo `(s − β)ᵏ`): `ordK` there is the vanishing order at `t₀`. So the reduction's order
    is at least the number of zeros on the branch.
  - **(ii) Branch points `(ξ̄, 0)`, exactly**, through `N(b̄) = red(N(b))` (the determinant commutes
    with reduction; `rd_add`, `rd_mul` on integral entries) and the roots of `N(b)` in the disc.
  - **(iii) `∞`, exactly**: `−deg N(b̄)` against the roots of `N(b)` outside the closed disc
    (`newton_poly`).
  - **(iv) Degree.** Both sides of D-S1 summed over all `P̄` are `0`: over `𝕂` for any nonzero `b`
    (transcendental points contribute `0`, `ordK_transc`), over `k` because `b̄ ≠ 0` and the reduced
    ring is a domain (`goodRed5`: `lc f` a unit and `gcd = 1`, review M-2). So (i) is an equality.
- **D-S2.**
  - `ordK_bridge`: for a finite `v` and `P` over `v`, evaluation at `P` is a ring map `R → 𝕂` (`R =
    OC C` under Bézout, P3a's `inR_of_regular`) whose kernel is `v ∩ R` (`OverPl`, and `v` maximal).
    At `η ≠ 0` the place is unramified over `π` and the order is the branch order (P3b's argument over
    `𝕂`); at `η = 0` one place lies over `π`, totally ramified, and the order is the norm's (P3d). For
    the infinite place, one place at `∞` (`gcd = 1`) and `−deg N`.
  - `overPl_unique`: a point with some nonzero order is algebraic (`ordK_transc`'s contrapositive at
    affine points), so its evaluation kernel on `R` is a nonzero prime, hence maximal (dimension 1), a
    unique finite place; `∞` has one infinite place (`gcd = 1`).
  - `ordK_transc`: `η ≠ 0` (`f(ξ) ≠ 0`); the constant term of the branch sum is `Σ bₖ(ξ)ηᵏ`, and the
    product over the `n` sheets of these is `N(b)(ξ) ≠ 0` (`N(b) ≠ 0` in `ℚ[x]` since `yⁿ − f` is
    irreducible, and `ξ` is transcendental).
- **D-S3.**
  - `redDiv_add`: `Finsupp.sum_add_index'` (proved).
  - `overPl_card`: the points over `v` are the `ℚ`-embeddings `κ(v) → 𝕂`, and `κ(v) ≅ ℚ[θ]/(μ)` by the
    witness (ADR 0029's `PlaceIs`: `μ`'s roots ↔ the place's points), so there are `deg μ` of them.
  - `redDiv_deg`: `degK_redDiv` (proved) with `overPl_card` at the listed finite places, `overPl_card_inf`
    and `deg μ = 1` at the one infinite place (`gcd = 1`), and `wdivFun`'s zero at unlisted places.
  - `redDiv_single`: `A` lies over a `ℚ`-point, so `κ(A) = ℚ` and `(x_A, y_A)` is its only point;
    `redPt_int` (`x_A` `p`-integral).
  - `red_principal`: D-S1 for `primB b` and for `primB q` (both `p`-integral and primitive), D-S2 to
    turn each sum over points into a sum over places, and `PrincipalRel` (`ord_v a = D(v) − E(v)`).

## Reuse

| from | what | used for |
|---|---|---|
| ADR 0027 K6 | `Unram.lean` (436: `𝒪_r = ℤ_p[θ]`, max norm, Weierstrass preparation `Gen.exists_factorization`), `UnramEv` (212: `evAtS`, `roots_dist_part_gen`), `UnramOrd`'s `order_map_rdS`: generic over any `IntSub S` | C2bc, as is |
| ADR 0027 K6 | `UnramDisc` (75): **`exists_branch_gen` is `Y² = F` (`2η` a unit)**; generalized to `Yⁿ` (Hensel with `n·ηⁿ⁻¹` a unit; review M-3) | C2bc, generalized |
| ADR 0027 K6 | `UnramLift` (190: lifting points of `C̄` to unramified centres; `Y²` with `hp2`) | C2bc, generalized to `yⁿ` |
| ADR 0027 K6 | `NewtonPoly` (`rd`, `newton_poly`), `RedPoly` (`redP`, `rd_eval`; D-D2's `redPoly` body), `ResAlgClosed` (`k` algebraically closed), F1's norm route for Weierstrass points | D-D2, C2d/e |
| ADR 0038 G5a | the divisibility path: `Branch`, `Sheets`, `SheetInt`, `PSInt`, `DistProd`, `DivSheet`'s factorization half, `EvQ` (the re-centring step), about 1,100 lines over `ℤ_p`/`ℚ_[p]` | C2bc: **ported** to `S`, at every `r` including `r = 1` (review M-3: `div_on_sheet0` needs a rational centre, a witnessed `ℚ`-place and `inDisc`, which D-S1's bound does not have) |
| ADR 0038 G5a | P3a (`inR_of_regular`), P3b (`order_on_branch`), P3d (`norm_of_wdiv`), `Unram.e_eq_one` | D-S2, as arguments over `𝕂` |
| ADR 0029 | `PlaceIs`, `checkSupp`, `wdivFun`, `degE` (G5) | D-S3b, D-S3c |
| not needed | K6's `UnramOrd`'s counts and `UnramPair` (exact counts for `A + B·y`) | the one-sided route makes counts unnecessary away from branch points and `∞` |

## Statement-level controls

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| D-S1 | `goodRed5` | **needed (v2, review M-2; the v1 row was wrong).** `y² = p·x³ + 1` (`f` squarefree, `gcd(2, 3) = 1`, `p`-integral, `lc f = p` not a unit) reduces to `y² = 1`, which is reducible; the primitive `b = y − 1` has `ordK = ⊤` at `(ξ̄, 1)` on `C̄` (**machine-checked, `rev_ordK_reducible`; its norm is `0`, `rev_nrmK_reducible`**), while the right side is finite (only `(0, 1)` contributes, order `3`). Without `gcd`, squarefreeness is needed (`y² = x² + p`: `y − x` reduces to a zero divisor). With `lc f` a unit and `gcd = 1`, squarefreeness is not needed. The exact weaker hypothesis would be `yⁿ − f̄` irreducible over `k(x)` (the reduced ring a domain), plus `p ∤ n` and integrality; not stated (the lead, 2026-11-18) |
| D-S1 | `gcd(n, deg f) = 1` | with `lc f` a unit, it is what makes `f̄` no `q`-th power (`q | n`) without squarefreeness; also needed by D-S2 (one place at `∞`). Kept (signed off) |
| D-S1 | `b` primitive | `b = p·b'`: `b̄ = 0` and the left side is `⊤`; the right side is finite. Argued |
| D-S1 | `b` `p`-integral | `b = b'/p`: `redPoly` reads `rd` of non-integral coefficients as `0`, unrelated to `b`'s orders. Argued |
| D-S2 (`ordK_bridge`, `overPl_unique`) | `gcd(n, deg f) = 1` | `y² = x⁴ + 1` has two places at `∞`, both with the one point `∞`; `ordK` at `∞` (`−deg N`) is their sum, not one place's order, and `∞` lies over two places. **`ordK` values machine-checked** (`ordK_x_inf_x4`: `−2` against `−1` at each place; `ordK_ysubx2_inf_x4`: `0` against `2` and `−2`; independently `rev_ordK_inf_gcd2`); the places' orders argued (checked on paper by the re-review, L-5) |
| D-S2 | Bézout (`f` squarefree) | the singular point of `y² = x²(x + 1)` has two places above it, and one `ordK` cannot be both. Argued |
| D-S2 (v1's direction) | — | **false** at a transcendental point (review H-1): `ordK = 0` for every element (`rev_ordK_poly_nonroot` for polynomials), but every place has a nonzero element of positive order. v2's direction quantifies over the points over a place, and `ordK_transc` records the transcendental case |
| `ordK_transc` | `ξ` transcendental | at an algebraic `ξ`, `x − ξ`'s minimal polynomial has positive order (`ordK_x_sub` for rational `ξ`). Argued |
| `ordK_transc` | `b ≠ 0` | `b = 0` has order `⊤`. Argued |
| D-S3b | `PlaceIs C w v` for a listed `w` | without it, `w.μ` is unrelated to `v`. Argued |
| D-S3c | `D = wdivFun C s m` | without it, `degE s m` is unrelated to `D`. Argued |
| D-S3d | `x_A` `p`-integral | a non-integral `x_A` reduces to `∞` (`redPt_big`), not `(x̄_A, ȳ_A)`. **Choosing `p` so that `x_A` is `p`-integral and `ȳ_A ≠ 0` is C5's obligation** (review L-3; `div_on_sheet0`'s `pUnit yA`), not this statement's |
| D-S3e | `goodRed5`, `gcd` | inherited from D-S1 (above) |
| D-S3e | `q ≠ 0` | `q = 0` gives `z = 0`, `b = 0`, `ā`'s numerator `0` (`⊤`). Argued |
| sanity lemmas | `η ≠ 0`, simple root, `F ≠ 0` | each lemma's hypothesis is necessary for its value (e.g. `ordK_y_branch3` at a double root gives `2`); argued |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

No checker or certificate is added. D-S1–D-S3 are mathematical statements used inside C5-S1's proof;
their inputs (`f`, `b`, `q`, `a`, `D`, `E`, the support and multiplicities, the point, the place) are
universally quantified. `s`, `m` in D-S3b/c are the certificate's witnessed support, used only through
`checkSupp`/`checkMults` and `wdivFun`, as in G3/G5. Nothing is supplied by a producer.

### 2. Degenerate settings

| setting | result | where |
|---|---|---|
| `b = 0` | `ordK = ⊤`; D-S1 excludes it (primitive); `ordK_transc` and `overPl_unique` assume `b ≠ 0`; `pCont = 0` (`untopD 0`), `primB b = 0` | argued |
| constant `b` | order `0` everywhere | `ordK_one_aff` (affine); at `∞` `N = cⁿ`, `−deg = 0` |
| `n = 1` | `yⁿ = F` is the line; `mulMatK` is `1 × 1`, the norm is `b₀` | out of scope (`superF` needs `n ≥ 2`) |
| `F` constant | genus 0; `gcd(n, 0) = n ≠ 1` | out of scope |
| characteristic `p` | the recipe needs `n ≠ 0` in `K` for the branch's uniqueness | `p ∤ n` from `p ≡ 1 (mod n)` |
| reducible reduction (`lc f` not a unit) | D-S1 fails without `goodRed5` | `rev_ordK_reducible`, `rev_nrmK_reducible` (machine-checked) |
| non-integral points | reduce to `∞` | `redPt_big` |
| transcendental points | over no place, every order `0` | `ordK_transc` (statement), `rev_ordK_poly_nonroot` |
| `D = 0` | `redDiv 0 = 0` (an empty `Finsupp.sum`); `degK_redDiv` gives `0` | `degK_redDiv` |
| `D(v) = −E(v)` (cancellation) | `redDiv` is additive, so `red(D + E)` drops `v` | `redDiv_add` |
| infinitely many points over a place | `ptsRed = 0`; excluded by D-S3b's finiteness | `ptsRed`'s `else` branch, `overPl_card` |
| a point off the curve | over no place | `not_overPl_off` |
| `q = 1`, `a = z` | `ā`'s denominator is `1`, order `0` | `redFn_p`'s pattern (`hr1`) |

### 3. Honest-input controls

No reject exits (no checker). The sanity lemmas give honest values for honest inputs, including on
`C̄` itself (`ordK_red_e31_branch`) and for `ā` (`redFn_p`).

### 4. No unstated signatures

D-S1–D-S3 and the sanity lemmas are stated. Internal pieces (C2a–C2g) are fixed at build; none
introduces a definition beyond D-D1–D-D3 (C2-T6).

### 5. Path coverage

C5-S1's non-torsion path: T20′ (prime, with `x_A` `p`-integral and `ȳ_A ≠ 0`: C5's obligation), C3
(`m`), C1 (`X`), **D-S3e (`red(m·D) = red X + div(ā)`), D-S3c (`deg red X = deg X`), D-S3d
(`red A = Ā`), D-S3a (additivity)**, C4 (`Ē = dĀ`), C4-S1 with `rep` (the certificate). D-S3e rests on
D-S1 and D-S2. No end-to-end test exists (C5 is not built).

### 6. Stand-ins

None: no tests use hand-supplied stage outputs.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the reduction of a principal divisor not the divisor of the reduction | `specialization`, `red_principal` |
| the recipe's order not the place's order (C4/C5 read places) | `ordK_bridge` |
| a point of `C` over `ℚ̄_p` lies over no place (v2, review H-1) | `ordK_transc`, `overPl_unique` |
| the reduction of a divisor does not preserve degree (v2, review M-1/L-3) | `overPl_card`, `redDiv_deg`, `degK_redDiv` |
| `A ↦ Ā` fails for a non-integral `A` (v2, review L-3; `x_A` `p`-integral is C5's obligation) | `redDiv_single`, `redPt_big` |
| the reduction of divisors not additive | `redDiv_add` |
| the order recipe wrong at an ordinary point | `ordK_x_sub`, `ordK_one_aff` |
| the order recipe wrong at a branch point | `ordK_y_branch3`, `nrmK_y3`, `ordK_red_e31_branch` |
| the order recipe wrong at `∞` | `ordK_x_inf3`, `ordK_y_inf3`, `nrmK_x3` |
| `ordK` at `∞` read as one place's order when `gcd ≠ 1` | `ordK_x_inf_x4`, `ordK_ysubx2_inf_x4` |
| the reduction of points or polynomials wrong | `redPt_int`, `redPt_big`, `redPoly_X`, `redPoly_map_int` |
| `ā` scaled or chosen wrongly | `redFn_p` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr38d/mutants.json` (copied to `notes/decisions/0038D-mutants.json`). The definitions
are not computable, so there are no `#guard` mutants; **26 `prop_mutants`** (proofs on: a proved lemma
must break). P1–P11 are v1's (P9 rewritten for L-2's `redPoly` body); X1–X4 are the review's (X4
rewritten for L-2: `toKK (2 * P)`); D1–D8 are v2's, on D-D3; Y1–Y3 are the re-review's (v2c, copied from
its `spec_D2_ext_rev.json`). Command (in `~/scratch/wt-g5c`, nice 19, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr38d/mutants.json --root ~/scratch/wt-g5c --strict-listings`.
Printed table and exit code (v2c), verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 mulMatK F on the other side: 0 #guard failures, 6 other errors -> caught (proofs on)
P2 ordK at infinity without the sign: 0 #guard failures, 3 other errors -> caught (proofs on)
P3 ordK branch point read at 0: 0 #guard failures, 2 other errors -> caught (proofs on)
P4 ordK the branch test inverted: 0 #guard failures, 8 other errors -> caught (proofs on)
P5 shiftK at −ξ: 0 #guard failures, 6 other errors -> caught (proofs on)
P6 ofENat shifted: 0 #guard failures, 7 other errors -> caught (proofs on)
P7 redPt strict: 0 #guard failures, 2 other errors -> caught (proofs on)
P8 redPt big points kept: 0 #guard failures, 1 other errors -> caught (proofs on)
P9 redPoly degree shifted: 0 #guard failures, 1 other errors -> caught (proofs on)
P10 onCurveK without the power: 0 #guard failures, 1 other errors -> caught (proofs on)
P11 brK without Y(0) = η: 0 #guard failures, 1 other errors -> caught (proofs on)
X1 ordK branch on the other sheet (−η): 0 #guard failures, 6 other errors -> caught (proofs on)
X2 ordK branch centred at 0: 0 #guard failures, 6 other errors -> caught (proofs on)
X3 ordK branch powers dropped: 0 #guard failures, 6 other errors -> caught (proofs on)
X4 redPoly doubles coefficients: 0 #guard failures, 1 other errors -> caught (proofs on)
D1 pCont valuation negated: 0 #guard failures, 3 other errors -> caught (proofs on)
D2 primB scale sign: 0 #guard failures, 3 other errors -> caught (proofs on)
D3 redFn denominator ignores q: 0 #guard failures, 2 other errors -> caught (proofs on)
D4 ptsRed weight 2: 0 #guard failures, 1 other errors -> caught (proofs on)
D5 redDiv drops the multiplicity: 0 #guard failures, 2 other errors -> caught (proofs on)
D6 degK counts points: 0 #guard failures, 4 other errors -> caught (proofs on)
D7 OverPl no point at infinity: 0 #guard failures, 1 other errors -> caught (proofs on)
D8 OverPl without the vanishing condition: 0 #guard failures, 1 other errors -> caught (proofs on)
Y1 pCont reads only the trailing coefficient: 0 #guard failures, 4 other errors -> caught (proofs on)
Y2 redFn denominator not made primitive: 0 #guard failures, 1 other errors -> caught (proofs on)
Y3 OverPl vanishing on integral elements (<= 1): 0 #guard failures, 0 other errors -> survives (listed: Same gap as D8 (caught since the re-review's rev_overPl_vanish), the other direction: Y3 (`< 1` to `≤ 1`) empties every finite place's set, and no proved lemma shows that some affine point lies over some finite place; that needs C's place theory over 𝕂 (C2a). Pinned only by the sorry'd ordK_bridge and overPl_card (the count would be 0, not deg μ). Closed in the build by C2g's explicit point description (for a checked witness w with PlaceIs C w v: OverPl ↔ ∃ θ, μ(θ) = 0 ∧ P = (α(θ), Y₀(θ))).)
proofs-on summary: 25 caught, 1 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

This reproduces the re-review's extended run (25 caught, Y3 listed, 0 unexplained, 0 stale, exit 0).

- **Catches are by value, not proof text** (review L-1, checklist item 12). X1–X3 break the review's
  `rev_ordK_y_sub_sheet`/`_other` (specific orders on both sheets); P9 and X4 break `redPoly_map_int`;
  D1–D3 break `redFn_p` (a specific `ā`); D4 breaks `degK_ptsRed`; D5 breaks `redDiv_add` and
  `degK_redDiv`; D6 breaks `degK_single`; D7 breaks `overPl_card_inf`; (v2c) D8 breaks
  `rev_overPl_vanish`; Y1 and Y2 break `rev_redFn_two` (Y1: the numerator would be `1`; Y2: the
  denominator would be `0`). Each of these mutated statements is false.
- **Y1 is not caught through brittleness alone.** The re-review showed that `redFn_p`'s proof can be
  adjusted to Y1 with its statement unchanged (`MutY1_reproved.lean`); `rev_redFn_two`'s statement is
  false under Y1.
- **`rev_overPl_vanish` keeps the reviewer's proof** `first | exact hP.2 z b hz hv | exact hP.2 z b hz
  hv.le`. Its second alternative is unused on the draft (a linter warning) and is there so that the
  proof survives Y3: without it Y3 is "caught" by a type mismatch, which is brittleness (we checked:
  with the one-alternative proof the run reports Y3 caught and the listing stale, exit 1).
- **Y3 (listed survivor), beside D8.** Y3 changes `OverPl`'s test `val_v(z) < 1` to `≤ 1`, which empties
  every finite place's set (`1 ∈ R` would have to vanish). It is D8's gap from the other side: no proved
  lemma shows that some affine point lies over some finite place, which needs `C`'s place theory over
  `𝕂` (C2a). It is pinned only by the `sorry`'d `ordK_bridge` and `overPl_card` (the count would be `0`,
  not `deg μ`). **D8** (v2's listed survivor, the same gap from the first side: every on-curve point
  over every finite place) is now caught by value (`rev_overPl_vanish`), and its listing is replaced by
  Y3's. Both are closed in the build by C2g's explicit point description (§Estimate, C2g).

### 9. Corpus reach

None claimed.

### 10. Non-vacuity

- D-S1's hypotheses hold on ADR 0038's test curves: `C_g5f` at `p = 7` (`goodRed5` guarded in
  `Test/Adr38Tests.lean`), `gcd(3, 4) = 1`, `b = 1`.
- `OverPl` is inhabited (`overPl_card_inf`: `∞` over an infinite place); D-S3b–e's hypotheses hold on
  any checked support (G5's tests) at such a prime.
- `ā` is computed on an instance (`redFn_p`); `C̄`'s order on an instance (`ordK_red_e31_branch`).

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

The mutants change one clause each (a sign, an index, an evaluation point, a strict/non-strict
comparison, a weight, a dropped multiplicity), and each caught one breaks a lemma whose statement is
a specific value or identity (§8). The M-2 control (`rev_ordK_reducible`) is a real input showing
D-S1 false without `goodRed5`.

### 13. `ImplSound` and `ImplDecides`

No implementation changes. C2 serves C5-S1's proof (completeness for the enumeration producer), not
an implementation.

### 14. Statement check in CI

At milestone 2's merge, `Test/Adr38Statements.lean` adds D-S1, D-S2 (three) and D-S3b–e, with
negative controls in `scripts/test_adr38_statements.py`. That is trust base: proposed for sign-off
with the build.

## Estimate (milestone 2)

Calibration from milestone 1 (amendment C, "Milestone 1 built"; the re-projection):
- 0.65× the raw midpoint for reuse and composition rows;
- 0.9× for new infrastructure and ports;
- ×2 planning only for assembly.

| piece | content | kind | raw | planning |
|---|---|---|---|---|
| C2a | D-D1/D-D2 in `Risch/`, the sanity lemmas, the recipe's basic facts (branch uniqueness, multiplicativity, the norm per `x`-value) | new | 700–1,500 | 700–1,500 |
| C2-br | D-S2: `ordK_bridge` (P3a/P3b/P3d, `e_eq_one` over `𝕂`), `overPl_unique`, `ordK_transc` | reuse + new | 600–1,200 | 600–1,200 |
| C2d/e | branch points and `∞` through norms (exact) | reuse (K6 F1, `NewtonPoly`) | 400–1,000 | 400–1,000 |
| C2bc | one-sided bound at every non-branch affine point, unramified centres over `𝒪_r` for every `r` (`r = 1` included); G5a's divisibility path and `evQ` ported to `S`; `exists_branch_gen` and `UnramLift` for `yⁿ` | port + new (v2: C2b merged in, review M-3) | 1,100–2,500 | 1,100–2,500 |
| C2g | D-D3/D-S3: `OverPl`, `redDiv`, `ā`; the point count (`PlaceIs`, `μ`'s roots ↔ the place's points), `deg red = deg`, `red(A) = Ā`, `red(div a) = div(ā)` from D-S1/D-S2; (v2c) **the explicit point description** and **finiteness of `OverPl` at every place** (below) | new (v2, review M-1; v2c, re-review L-1/L-2) | 300–700 | 300–700 |
| C2f | D-S1's assembly (bound everywhere plus degree 0) | composition | 500–1,100 | 1,000–2,200 |
| **total** | | | **3,600–8,000** | **4,100–9,100** |

**C2bc's derivation (v2c, re-review L-4; the reviewer's).** v2's 1,000–2,300 was below v1's C2b + C2c
(1,100–2,500) although its scope grew; no derivation was given. v2c uses:
- 800–1,800 for the unramified divisibility path (v1's C2c, which already included `UnramLift` for
  `yⁿ`; `r = 1` is its special case, so C2b's own cost is dropped);
- plus 100–200 for Hensel in the `yⁿ` form (`exists_branch_gen`, with `n·ηⁿ⁻¹` a unit);
- plus 200–500 for the `evQ` re-centring port;
- so **1,100–2,500**. The totals become 3,600–8,000 raw and 4,100–9,100 planning; C2-T5 moves to
  12,000 (1.5 × 8,000). C2-T1 (C2bc over 4,000) is unaffected.

**C2g's two added lemmas (v2c, re-review L-1 and L-2).** No statement changes; both are lemmas, not
definitions, so C2-T6 does not apply.
- **The explicit point description (L-1).** For a checked witness `w` with `PlaceIs C w v`:
  `OverPl (.inl v) P ↔ ∃ θ, μ(θ) = 0 ∧ P = (α(θ), Y₀(θ))`, with `Y₀ = lget w.ys 0`. It gives `overPl_card`
  (`OC C / v ≅ Kμ` by `ker_resW` and `resW_surjective`; the points are the `deg μ` embeddings, distinct
  because the residues of `x` and `y` generate `Kμ`), it closes D8 and Y3 by proved lemmas, and C4 needs
  it to pass from `Ē = dĀ` to `discAll` (`inDisc` reads `α(θ)` and `Y₀(θ)`).
- **Finiteness of `OverPl` at every place (L-2).** `red_principal`'s proof regroups points by places,
  which needs `ptsRed v` on its finite branch at every `v` in the support of `div z` and `div q`, not
  only at witnessed places. Under Bézout the points over a finite `v` lie in
  `{ξ : π(ξ) = 0} × {η : ηⁿ = f(ξ)}` for any nonzero `π ∈ v ∩ ℚ[x]`; an infinite place has the one point
  `∞`.

v1 had 3,200–7,200 raw and 3,700–8,300 planning, with C2b (300–700, reuse) and C2c (800–1,800)
separate. G5c after milestone 2 (from the re-projection): C1, C3, C4, C5 at 4,900–10,300 planning.

## Stop triggers (milestone 2)

ADR 0038's T1–T10 and amendment C's C-T1–C-T5 apply. In addition (the spike's six, signed off):
- **C2-T1:** C2bc exceeds 4,000 lines.
- **C2-T2:** a need for Mathlib's unramified-extension theory beyond K6's `Unram`.
- **C2-T3:** the norm argument at branch points or `∞` needs more than the one-place (ramification)
  count.
- **C2-T4:** the one-sided route fails at some kind of point, so the exact count (`UnramOrd`) is needed.
- **C2-T5:** C2 exceeds 1.5× its upper estimate (raw 12,000 since v2c; v2: 11,700), cumulative.
- **C2-T6 (restored to the spike's list, review M-1):** a new definition beyond the spike's §4 list
  (`C̄`'s points, orders and divisors; the reduction of divisors; `ā`), that is, beyond D-D1–D-D3.

## Milestone 2 built (2026-11-19, branch `g5c-m2`)

**Every signed-off statement is proved in `Risch/`, verbatim** (text comparison with Appendix A for
each; `scripts/check_axioms.sh`: only `propext`, `Classical.choice`, `Quot.sound`):
D-S1 `specialization` (`RedSpec.lean`); D-S2 `ordK_bridge`, `overPl_unique`, `ordK_transc`
(`RedDS2.lean`); D-S3a `redDiv_add` (`RedBasic.lean`), D-S3b `overPl_card` (`RedCard.lean`), D-S3c
`redDiv_deg` (`RedDeg.lean`), D-S3d `redDiv_single` (`RedOverPl.lean`), D-S3e `red_principal`
(`RedPrincipal.lean`). The definitions D-D1–D-D3 are in `RedDefs.lean`, verbatim. The re-review's
C2g additions are proved: the explicit point description `overPl_iff_root` (L-1) and the finiteness
of `OverPl` at every place, `overPl_finite` (L-2), with `overPl_atMostOne`.

**How the route went** (the spike's plan, with three changes):
- **Branch points and `∞` (C2d/e)** needed no ramification count: D-S1 there is a root count of the
  norm under reduction (K6's `newton_poly`) plus the fibre identity `ordK_fibre` (the orders over a
  fibre add up to the norm's order, a Vandermonde product). C2-T3 did not come up.
- **Non-branch points (C2bc)**: the one-sided bound is applied on every sheet, and the fibre identity
  makes each bound an equality, so no global degree argument is needed (`spec_disc`). The re-centring
  step is G5a's `evQ` made generic over any complete `IntSub S` (`evS`), with `ordK_ge_of_dvd` the
  local bound; `exists_centre_n` is K6's `exists_centre` for `yⁿ` (review M-3).
- **D-S2 (C2-br)**: rather than porting P3b to `𝕂`, `ordK` is shown additive on `OC C`
  (`ordK_mul`: the norm is multiplicative), positive exactly on the evaluation kernel, which is `v`;
  a general comparison on Dedekind domains (`eq_mul_ordV`) then gives `ordK = e·ord_v`, and `e = 1`
  from `π(x)` or `f(x) = yⁿ`. At `∞`, `deg N(b)` is the largest weight (a Laurent sheet product,
  `natDegree_nrmK_eq`), every infinite place has `log v(x) = n` (values are multiples of
  `log v(x)/n` and the valuation is normalized), and so there is exactly one infinite place
  (`infPlace_unique`), with no use of the fundamental identity.

**Sizes** (lines in `Risch/G5/Red*.lean`, 26 files, **4,745** in total), against §Estimate's raw
figures:

| piece | files | lines | raw estimate |
|---|---|---|---|
| C2a (definitions, basic facts: norms, fibres, good reduction) | `RedDefs`, `RedBasic`, `RedNorm`, `RedNormNe`, `RedInt`, `RedFibre`, `RedGood` | 1,034 | 700–1,500 |
| C2d/e (branch points, `∞`) | `RedSpecBI` | 172 | 400–1,000 |
| C2bc (non-branch points over `𝒪_r`) | `RedEvS`, `RedRecentre`, `RedCentre`, `RedSheets`, `RedDisc` | 872 | 1,100–2,500 |
| C2f (D-S1's assembly) | `RedSpec` | 161 | 500–1,100 |
| C2-br (D-S2) | `RedMul`, `RedCoords`, `RedCompare`, `RedBridge`, `RedInfDeg`, `RedInfVal`, `RedDS2` | 1,441 | 600–1,200 |
| C2g (D-D3/D-S3, L-1, L-2) | `RedOverPl`, `RedPrim`, `RedPrincipal`, `RedCard`, `RedDeg` | 1,065 | 300–700 |
| **C2** | | **4,745** | **3,600–8,000** |

C2-br is 20% over its upper figure and C2g 52% over: the bridge at `∞` (the Laurent degree
computation and the normalization argument) and D-S3c's bookkeeping over witnessed supports were not
in the estimate. The total is within the range. **Stop triggers:** none fired (C2-T1: C2bc 872 of
4,000; C2-T2: only K6's `Unram` layer; C2-T3: not needed; C2-T4: the one-sided route held at every
point; C2-T5: 4,745 of 12,000; C2-T6: no definition beyond D-D1–D-D3; the helper definitions
`mulMatG`, `evK`, `evIdeal`, `evS`, `ordInt`, `invRH`, … are proof devices that no signed statement
mentions).

**Tests:** `Test/Adr38DTests.lean` (389 lines: the draft's sanity lemmas and the reviews' guards from
Appendix B), 3.45 s, 4,139,136 kB. **Statement check (checklist item 14; trust base, proposed for
sign-off, not merged before it):** `Test/Adr38Statements.lean` restates the nine statements verbatim
(2.6 s, 4.2 GB); `scripts/test_adr38_statements.py` gains 11 negative controls (2 positive, 31
negative, passed in 1 min 26 s). `notes/lemma-map.md`: row RISCH-0038-3. `preflight.sh`: passed;
`check_lemma_map.py` (full): passed.

**Two corrections to report.**
- The v2c edit of §8 (`425fc800`, merged as part of `9a47560f`) dropped checklist items 9–14 by
  replacing the text up to §Estimate; they are restored verbatim from `3ee9a2ea` (`826c5836`).
- One intermediate build commit, `7c5992b3`, was committed with a build error (a chained command did
  not stop on the failed build); `36f3007a` fixes it, and later commits go through a script that
  commits only after a green `lake build`.

**Merged (2026-11-19):** `gate_merge.sh g5c-m2` passed; merge `9b352e48`, CI record `9d5702a7` ("passed", 42 min 43 s), with the statement-check additions signed off by the lead ("Signed off: the statement-check additions in e5fff364 (nine statements; eleven negative controls).").

## Re-projection after milestone 2 (2026-11-19)

Working: `~/scratch/g5c-scope/REPROJECT-M3.md` (scratch).

### The lead's decision (2026-11-19), verbatim

> Agreed: milestone 3 = C1 + C3 (ending at red(D) torsion on C̄),
> starting with amendment E (L-space on the ordK side, linear
> equivalence on C̄, the Frobenius action on points, ordK's invariance
> under automorphisms, red(D)'s Frobenius stability; one generic
> Riemann core serving ℚ via D-S2 and F_q via Frobenius orbits);
> milestone 4 = C4 + C5 with amendment F. Your stop triggers, as
> proposed. Give "checked witnesses for every place of E" (C5's
> totality) its own row and estimate now, at the 2× bridge rate, and
> say whether it should be its own milestone. Record the re-projection
> and the new calibration rule (0.45× reuse/ports/composition, 0.85×
> new infrastructure, 2× bridges, no ×2 for assembly) in ADR 0038.
> After the gate: draft amendment E with the full checklist
> (--strict-listings) and stop for my review brief.

### Calibration rule (from milestones 1–2)

Each ratio below is the actual line count divided by the midpoint of the raw estimate.

| piece | kind as estimated | raw | actual | ratio |
|---|---|---|---|---|
| C0-S1/S2 (M1) | reuse | 250–650 | 329 | 0.73 |
| C0-S3 (M1) | new | 600–1,500 | 712 | 0.68 |
| C4-S1 (M1) | composition | 800–1,600 | ≈ 680 | 0.57 |
| C4-S2 (M1) | composition | 100–200 | ≈ 65 | 0.43 |
| D + re-proofs (M1) | mechanical | 250–600 | 146 | 0.34 |
| C2a (M2) | new | 700–1,500 | 1,034 | 0.94 |
| C2d/e (M2) | reuse | 400–1,000 | 172 | 0.25 |
| C2bc (M2) | port + new | 1,100–2,500 | 872 | 0.48 |
| C2f (M2) | composition (×2 planning) | 500–1,100 | 161 | 0.20 |
| C2-br (M2) | reuse + new | 600–1,200 | 1,441 | **1.60** |
| C2g (M2) | new | 300–700 | 1,065 | **2.13** |
| M1 + M2 | | 5,800–13,150 | 7,155 | 0.76 |

- **The two overruns were bridges.** C2-br and C2g each connect two representations: places as
  `HeightOneSpectrum` against points with `ordK`, and divisors against witnessed supports. The kind
  assigned in the estimate did not predict either overrun.
- **The rule** multiplies the raw estimate's bounds:
  - **0.45×** for reuse, ports and composition inside one representation;
  - **0.85×** for new infrastructure inside one representation;
  - **2×** for bridges between representations, and for bookkeeping over witnessed supports;
  - **no ×2 planning factor for assembly**: the compositions ran at 0.20–0.57.
- **Backtest.** The rule was fitted on these same rows, so this is a consistency check rather than
  an independent test. It predicts 5,220 lines for M2 (actual 4,745) and about 1,900 for M1 without
  tests (actual about 1,930).

### What the built code changes

1. **Two divisor settings.**
   - Over `ℚ`, divisors are on `Place C`. On `C̄`, milestone 2 built them on points over `𝓀[𝕂]`,
     with orders given by `ordK`.
   - Instead of two Riemann proofs, there is one generic core on the `ordK` side: any algebraically
     closed `K` with `(n : K) ≠ 0`, and coefficients in a subfield `k`.
   - Over `ℚ`, the core reaches `Place C` through D-S2, with one point per place and coefficient
     degree `deg μ` (the L-1 description). Over `F_q`, it uses one point per Frobenius orbit.
2. **Rationality over `F_p`.**
   - Two new facts are needed: `ordK` is invariant under field automorphisms, and `red(D)` is stable
     under Frobenius.
   - Uniqueness of reduced representatives on `C̄` is not needed: `D′_k = D′_l` gives `(k − l)D̄ ∼ 0`
     directly.
3. **Step 5 needs no residue theorem.** `res_step` is a character sum on sheets, so it ports to
   `𝓀[𝕂]`.
4. **Checked witnesses for the places of `E` (W, below).**
   - `ext` is a list of `FibreW`. Each one lists **every** place over its `π`, with:
     - `IrrCert`/`ZCert` irreducibility certificates for `π` and every `μ`;
     - Hensel data;
     - a uniformizer and a residue generator in the basis `B`;
     - a separating element for each pair of places;
     - `Σ e·f = n`.
   - So the witnesses also cover places outside `A`'s disc, on the other sheets over the same `π`.
     These places are all unramified: `f(x_E) ≡ y_Aⁿ ≢ 0`, so `π ∤ f`.
   - Nothing in `Risch/` proves that such witnesses exist:
     - C0-S3 extends witnesses but does not create them;
     - `fibre_complete` is soundness: a checked fibre lists every place;
     - ADR 0033's `checkIrrZ` has no completeness theorem. Zassenhaus's completeness is listed there
       as unverified, and its soundness proof does not use it.
     - `IrrCert` (Rabin's test mod one prime) is incomplete. `x⁴ + 1` is reducible mod every prime.
       Totality therefore needs `ZCert`'s completeness.

### The row for W (checked witnesses for every place of `E`; C5's totality), at the 2× bridge rate

| sub-piece | content | raw |
|---|---|---|
| W1 | `ZCert` complete for an irreducible `g ∈ ℚ[z]`: a good prime exists, Rabin certificates exist for the irreducible factors mod `p` (Rabin's test complete), Hensel lifts of the factorization exist to every precision, and the exhaustion's remainders are nonzero | 1,100–2,600 |
| W2 | a checked `PlaceW` for each place over `π` (unramified, non-branch): primitive element and `μ`, `α`, `ys` by Hensel (ADR 0029's `Hensel.lean`), `unif` (`π(x)`, since `e = 1`), `resgen` in the basis `B`, enough precision (C0-S3) | 800–1,600 |
| W3 | a checked `FibreW`: every place over `π` listed, `Σ e·f = n` (Mathlib's fundamental identity), separating elements (CRT in `OC C`) | 400–900 |
| W4 | `E`'s places in `A`'s disc pass `inDisc`: `z = x_P` presentations, `p`-integral (Hensel uniqueness in `ℤ_p[z]/(μ)`), `nilP` from `Ē = dĀ` | 300–700 |
| W5 | assembly into `ext`, `extD`, `rep` | 200–400 |
| **W** | | **2,800–6,200 raw; ×2 = 5,600–12,400** |

W1 is new infrastructure inside one representation (polynomials), not a bridge. At 0.85× for W1,
2× for W2–W4 and 0.45× for W5, W comes to 4,025–8,790. The figure carried forward is the 2× one,
as the lead asked.

### Re-projection of the remaining stages

| stage | pieces | calibrated |
|---|---|---|
| C1 | C1a weights at `∞` (reuse) 135–315; C1b Taylor functionals and the coefficient-field count (new) 255–595; C1c the generic inequality, `deg div = 0` (composition) 135–315; C1d over `ℚ` via D-S2, `red_A(mD)` exists (bridge) 800–1,800 | 1,325–3,025 |
| C3 | C3a `ordK` invariant under automorphisms (new) 170–340; C3b `red(D)` Frobenius-stable (bridge) 600–1,200; C3c Riemann over `F_q` and the pigeonhole (composition) 135–270 | 905–1,810 |
| C4 | C4a `ℓ(dĀ) = 1` by `res_step`'s character sum (port) 135–315; C4b reduced `taylorM` = the `𝓀[𝕂]` branch's Taylor coefficients (bridge) 600–1,400; C4c `X̄ ∼ 0` ⇒ `Ē = dĀ` (composition) 135–270 | 870–1,985 |
| W | above (replaces C4d, 800–1,800, in REPROJECT-M3) | 5,600–12,400 |
| C5 | C5a the assembly (composition) 360–720; C5b a surjective decoder (new) 170–425 | 530–1,145 |
| tests, statement checks | | 400–800 |
| **remaining** | | **9,630–21,165** |

Without W, the remaining stages come to 4,030–8,765. REPROJECT-M2 had C1 + C3 + C4 + C5 at
3,600–7,700 raw and 4,900–10,300 planning, and it had no W.

### W as its own milestone (recommendation: yes)

- **Size.** W is larger than C4 and C5 together.
- **Independence.**
  - W touches none of C1–C4's mathematics: it is completeness of ADR 0029's place-witness language
    and of ADR 0033's irreducibility certificates (`Risch/GC/Places`, `Risch/NumField`).
  - C5 uses only W's statement, so W can be built before, after or alongside milestones 3–4.
- **Other consumers.** Its two halves have consumers outside G5c:
  - W2–W3 give the `ImplDecides`-style completeness of the general-curve witnesses;
  - W1 discharges ADR 0033's unverified Zassenhaus citation.
- **Proposed order.**
  - Milestone 3 = C1 + C3 (amendment E).
  - Milestone 4 = C4 + C5 (amendment F), with C5-S1 conditional on W's statement until W is built.
  - Milestone W (amendment G), whose ADR and ordering are the lead's call.
  - C5-S1 is proved unconditionally only once W is in.
- **Stop triggers for W, proposed:**
  - W1 over 3,000 lines;
  - W2 needing ramified or branch places;
  - W needing Mathlib's factorization or Hensel theory beyond `Polynomial` and ADR 0029's `Hensel`.

### Stop triggers for milestone 3 (as proposed; agreed by the lead)

- **E-T1:** any bridge row (C1d, C3b) over 2,000 lines.
- **E-T2:** Frobenius stability needs an automorphism of `𝕂` that lifts Frobenius.
- **E-T3:** the generic core cannot serve both `ℚ` and `F_q`.
- **E-T4:** C4's witnesses are needed outside `A`'s disc. This is now known to apply: W covers those
  places, as unramified ones, and E-T4 stands for ramified or branch places, which is W's second
  trigger.
- **E-T5:** a milestone exceeds 1.5× its upper figure.

### The lead's answers on amendment E v1 and on W (2026-11-19), verbatim

> Answers: (1) keep the p-integral witness hypothesis on E-S4/E-S5,
> recording "C5 chooses p past the bound" as C5's obligation; (2) E-S2
> for any place A; (3) E-S1's "r linearly independent elements" is
> acceptable if C3's counting needs only that (the review will check).
> Also: W as its own milestone, agreed; record ZCert completeness
> (Zassenhaus) as W's prerequisite, to be scoped before W is planned.
> The review is starting.

What this records:

- **W is its own milestone** (amendment G). C5-S1 stays conditional on W's statement until W is
  built.
- **W's prerequisite: `ZCert` completeness (Zassenhaus).** For an irreducible `g ∈ ℚ[z]`, a
  certificate that `checkIrrZ` (ADR 0033) accepts exists. This is row W1. It is unproved; ADR 0033
  lists Zassenhaus's completeness as unverified. It is **scoped before W is planned**: a scoping
  note on W1 alone (its sources, read from the PDFs; the Mathlib and `Risch/NumField` pieces it
  needs; an estimate against W's first trigger, W1 over 3,000 lines) comes before amendment G.
- **C5's obligation (from answer 1):** E-S4 and E-S5 keep the hypothesis that the witnesses of
  `D`'s support are `p`-integral. C5 discharges it by choosing `p` past the bound those witnesses
  give. Amendment F states this as part of C5-S1's proof plan.
- **Amendment E v1** (`d36464d3`, branch `adr38-amendE`) is unchanged while its review runs. Answers
  (1)–(3) go into its v2 together with the review's findings; (3) depends on the review's check that
  C3's counting needs only `r` linearly independent elements of the `L`-space.

## Open questions for the lead

None new in v2. Draft v1's three, as resolved:

1. **D-S2 in this milestone: kept** (the lead), restated in v2 (H-1).
2. **`ordK` at `∞` when `gcd ≠ 1`.** The lead's first answer was that `ordK` should refuse there; the
   lead then signed off D-D1 as drafted (after the review, which recommended keeping `gcd` as a
   hypothesis). So `ordK` is unchanged, and `gcd(n, deg f) = 1` is a hypothesis of D-S1, of every D-S2
   statement and of D-S3c/e. *This reading of the two decisions is ours; v2 follows the later one.*
3. **D-S1's generality: `goodRed5` kept** (the lead). The weaker form recorded after v1 as conjecture
   D-C1 (only `p ∤ n` and `p`-integrality) is **false** (review M-2; `rev_ordK_reducible`) and is
   withdrawn. The exact weaker hypothesis would be `yⁿ − f̄` irreducible over `k(x)`; it is not stated.

## Commands run (2026-11-18, v2c: after the re-review)

All in `~/scratch/wt-g5c` (`00d52ef8`), nice 19, no lock, except the merge.

| command | result |
|---|---|
| `python3 ~/scratch/adr38d/prov2/prov38D2.py <reviewer transcript>`; `md5sum`; `diff` of the note's copy with REPORT.md | replayed == file: True; final message contains the file: True; md5 `81299425…` both; diff empty (the re-review note) |
| `git merge origin/main` in `~/scratch/wt-adr38d`; `scripts/ci_local/docs_only.sh origin/main HEAD` | `692141db`, then `808ad36b` (`main` moved: ADR 0041 A4a's gate merge); `docs-only` |
| `lake env lean ~/scratch/adr38d/All.lean` (Draft + Tests with `RevD2.lean`) | compiles; the same 8 `sorry` warnings and the two linter warnings on `rev_overPl_vanish`'s unused alternative (kept, §8); 3.9 s, 4,173,364 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38d/mutants.json --root ~/scratch/wt-g5c --strict-listings` | 26 mutants: 25 caught, 1 listed survivor (Y3), 0 unexplained, 0 stale; exit 0 (§8); 1 min 50 s |
| `python3 scripts/check_failure_sites.py notes/decisions/0038-amendment-D-specialization.md --section "7. Failure-site" --draft ~/scratch/adr38d/Draft.lean --root ~/scratch/wt-g5c` | `failure-site check passed (12 rows, draft …/Draft.lean)`, exit 0 (every row `ok`) |

## Commands run (2026-11-18, v2)

All in `~/scratch/wt-g5c` (`00d52ef8`), nice 19, no lock, except the merge.

| command | result |
|---|---|
| `python3 ~/scratch/adr38d/prov/prov38D.py <reviewer transcript>`; `md5sum`; `diff` of the note's copy with REPORT.md | replayed == file: True; final message contains the file: True; md5 `307e841f…` both; diff empty (the review note) |
| `git merge origin/main` in `~/scratch/wt-adr38d`; `scripts/ci_local/docs_only.sh origin/main HEAD` | `4607ac8f`; `docs-only` |
| `lake env lean ~/scratch/adr38d/chk3.lean` | `WithTop.untopD`, `padicValRat`, `Finset.sigma`, `Set.ncard`, `Set.Finite.toFinset`, `Finsupp.sum_add_index'`, `Transcendental`, `Risch.JacK.coeff_redP`, `Risch.JacK.redP`, `Risch.JacK.resK`, `Finsupp.sum_single_index`, `Polynomial.coeff_map`, `map_intCast`, `Risch.GC.PrincipalRel` exist; also used and compiled: `Finsupp.sum_finsetSum_index`, `Finsupp.sum_smul_index`, `Finsupp.mul_sum`, `Set.ncard_eq_toFinset_card`, `Set.Infinite.ncard`, `Set.ncard_singleton`, `padicValRat.self`, `padicValRat.one`, `Polynomial.support_C`, `Polynomial.support_X`, `PowerSeries.order_X_pow`, `IsDedekindDomain.HeightOneSpectrum` |
| `lake env lean ~/scratch/adr38d/Draft.lean` | compiles; 8 `sorry` warnings (D-S1; D-S2's three; D-S3b–e), no other message |
| `lake env lean ~/scratch/adr38d/All.lean` (Draft + Tests) | compiles; the same 8 `sorry` warnings only; 3.0 s, 4,157,360 kB; v2b (docstring, two controls): 3.1 s, 4,159,744 kB |
| `python3 scripts/mutate_common.py ~/scratch/adr38d/mutants.json --root ~/scratch/wt-g5c --strict-listings` | 22 caught, 1 listed survivor (D8), 0 unexplained, 0 stale; exit 0 (§8); 1 min 15 s. Re-run on v2b: the same verdicts for every mutant (only error counts differ), exit 0; §8 shows v2b's output |
| `python3 scripts/check_failure_sites.py notes/decisions/0038-amendment-D-specialization.md --section "7. Failure-site" --draft ~/scratch/adr38d/Draft.lean --root ~/scratch/wt-g5c` | `failure-site check passed (11 rows, draft …/Draft.lean)`, exit 0 (every row `ok`); v2b: 12 rows, exit 0 |

v1's commands (2026-11-18): the draft compiled with 2 `sorry`s; 11 of 11 mutants caught, exit 0; the
failure-site check passed on 6 rows; the hand computation on `y² = x³ + 1` at `p = 3` (D-S1's identity
at `(−1, 0)`: `2 = 2`, `3 = 3`).

## Appendix A: the Lean draft (`~/scratch/adr38d/Draft.lean`, verbatim; v2c)

```lean
import Risch.G5.PrinComplete
import Risch.JacK.RedPoly
import Risch.JacK.Residue

/-!
# ADR 0038 amendment D (draft v2): G5c milestone 2, specialization (C2)

One recipe for orders on `yⁿ = F` over a field `K` (D-D1), used twice: over `k = 𝓀[ℚ̄_p]` for the
reduced curve `C̄`, and over `𝕂 = ℚ̄_p` for `C`'s points (D-D2). An element is `Σ bₖ(x) yᵏ`.
* at an affine point `(ξ, η)` with `η ≠ 0`: the `t`-order of `Σ bₖ(ξ + t) Yᵏ`, `Y` the branch
  (`Yⁿ = F(ξ + t)`, `Y(0) = η`);
* at a branch point `(ξ, 0)`: the order at `ξ` of the norm `N(Σ bₖ yᵏ) = det` of multiplication
  (one place above `ξ`, totally ramified, when `F` is squarefree and `n ≠ 0` in `K`);
* at `∞`: `−deg N` (one place, when `gcd(n, deg F) = 1`).
C2 (D-S1): at a good prime, the order of the reduction at a point of `C̄` is the sum of the orders at
the points of `C` over `ℚ̄_p` that reduce to it. D-S2 ties the recipe to `C`'s places, from the
place's side (v2, review H-1): the `𝕂`-points over a place `v` (D-D3 `OverPl`) carry `v`'s order, and a
point of nonzero order lies over exactly one place; at a transcendental point every order is `0`.
D-D3/D-S3 (v2, review M-1): the reduction of divisors `redDiv`, `ā` as the pair of reduced primitive
numerator and denominator, and what C4 consumes (additivity, the point count over a place, degree,
`red(A) = Ā`, and the divisor form `red(div a) = div(ā)`).
-/

namespace Risch.G5

open Polynomial Valued Risch.GC

section Generic

variable {K : Type*} [Field K]

/-- **D-D1.** A point of `yⁿ = F` over `K`: `some (ξ, η)` affine, `none` the point at infinity. -/
abbrev PtK (K : Type*) := Option (K × K)

/-- **D-D1.** The curve equation (`∞` is on the curve). -/
def onCurveK (n : ℕ) (F : K[X]) : PtK K → Prop
  | some (ξ, η) => η ^ n = F.eval ξ
  | none => True

/-- **D-D1.** `F(ξ + t)` as a power series. -/
noncomputable def shiftK (F : K[X]) (ξ : K) : PowerSeries K :=
  ((F.comp (X + C ξ) : K[X]) : PowerSeries K)

open Classical in
/-- **D-D1.** The branch at `(ξ, η)`: some `Y` with `Yⁿ = F(ξ + t)` and `Y(0) = η` (unique when
`η ≠ 0` and `n ≠ 0` in `K`). -/
noncomputable def brK (n : ℕ) (F : K[X]) (ξ η : K) : PowerSeries K :=
  if h : ∃ Y : PowerSeries K, Y ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η then h.choose else 0

/-- **D-D1.** Multiplication by `Σ bₖ yᵏ` on the basis `1, y, …, y^{n−1}` (`yⁿ = F`): the entry
`(i, j)` is the coefficient of `yⁱ` in `yʲ·Σ bₖ yᵏ`. -/
noncomputable def mulMatK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : Matrix (Fin n) (Fin n) K[X] :=
  fun i j => if h : j.1 ≤ i.1 then b ⟨i.1 - j.1, by omega⟩ else F * b ⟨i.1 + n - j.1, by omega⟩

/-- **D-D1.** The norm `K(x)[y]/(yⁿ − F) → K(x)` of `Σ bₖ yᵏ`. -/
noncomputable def nrmK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : K[X] := (mulMatK n F b).det

/-- `ℕ∞ → WithTop ℤ`. -/
def ofENat (o : ℕ∞) : WithTop ℤ := WithTop.map (fun k : ℕ => (k : ℤ)) o

open Classical in
/-- **D-D1.** The order of `Σ bₖ yᵏ` at a point (`⊤` for the zero element).
At `∞` the value `−deg N` is the order at the single place at infinity **only when
`gcd(n, deg F) = 1`** (one totally ramified place). Otherwise it is the sum of the orders at the
several places at infinity, and no one place's order (`ordK_x_inf_x4`, `ordK_ysubx2_inf_x4` on
`y² = x⁴ + 1`); every statement using `ordK` at `∞` assumes `gcd = 1`. -/
noncomputable def ordK (n : ℕ) (F : K[X]) (b : Fin n → K[X]) : PtK K → WithTop ℤ
  | some (ξ, η) =>
    if η ≠ 0 then ofENat (∑ k : Fin n, shiftK (b k) ξ * brK n F ξ η ^ (k : ℕ)).order
    else ofENat (shiftK (nrmK n F b) ξ).order
  | none => if nrmK n F b = 0 then ⊤ else ((-((nrmK n F b).natDegree : ℤ) : ℤ) : WithTop ℤ)

end Generic

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D-D2.** `ℚ[x] → 𝕂[x]`. -/
noncomputable def toKK (P : Polynomial ℚ) : 𝕂[X] := P.map (algebraMap ℚ 𝕂)

/-- **D-D2.** The reduction of a polynomial with `p`-integral coefficients: K6's `redP` (`rd`
coefficientwise, `0` off `𝒪[𝕂]`) after `toKK` (v2, review L-2). -/
noncomputable def redPoly (P : Polynomial ℚ) : (𝓀[𝕂])[X] := Risch.JacK.redP (toKK P)

/-- **D-D2.** The reduction of a point of `C` over `𝕂`: an integral `x` gives `(x̄, ȳ)`, otherwise `∞`. -/
noncomputable def redPt : PtK 𝕂 → PtK 𝓀[𝕂]
  | some (ξ, η) => if ‖ξ‖ ≤ 1 then some (Risch.JacK.rd ξ, Risch.JacK.rd η) else none
  | none => none

end Padic

/-! ## D-D3 (v2, review M-1): the points over a place, the reduction of divisors, `ā` -/

section Reduction

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D-D3.** The `𝕂`-points of `C` over a place `v`. For a finite `v`: the affine points on
`yⁿ = f` at which every element of `R` in `v`'s prime (`Σ bₖ yᵏ` with valuation `< 1`) vanishes.
For an infinite `v`: the point `∞` (one place at infinity when `gcd(n, deg f) = 1`, which every
statement using it assumes). A point transcendental over `ℚ` lies over no place (review H-1). -/
def OverPl (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) : Place C → PtK 𝕂 → Prop
  | .inl v, some (ξ, η) =>
      onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)) ∧
      ∀ (z : FF C) (b : Fin C.n → Polynomial ℚ), InR C z b → Place.val C (.inl v) z < 1 →
        (∑ k : Fin C.n, (toKK (p := p) (b k)).eval ξ * η ^ (k : ℕ)) = 0
  | .inl _, none => False
  | .inr _, some _ => False
  | .inr _, none => True

open Classical in
/-- **D-D3.** The reduction of one place: its `𝕂`-points, each sent to its reduction (`0` if the
set were infinite; D-S3's count excludes that). -/
noncomputable def ptsRed (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C) :
    PtK 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPl (p := p) C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single (redPt P) 1 else 0

/-- **D-D3.** The reduction of a divisor of `C` to a divisor (finitely supported) on `C̄`'s points. -/
noncomputable def redDiv (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) :
    PtK 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRed (p := p) C f v

/-- **D-D3.** The degree of a divisor on the points of a curve over `K`. -/
def degK {K : Type*} (D : PtK K →₀ ℤ) : ℤ := D.sum fun _ m => m

/-- **D-D3.** The `p`-adic content of `Σ bₖ yᵏ`: the least `v_p` of a nonzero coefficient (`0` for
`b = 0`). -/
noncomputable def pCont (p : ℕ) {n : ℕ} (b : Fin n → Polynomial ℚ) : ℤ :=
  ((Finset.univ.sigma fun k => (b k).support).inf fun ki =>
    ((padicValRat p ((b ki.1).coeff ki.2) : ℤ) : WithTop ℤ)).untopD 0

/-- **D-D3.** `b` scaled to be `p`-primitive: `p^{−content}·b`. -/
noncomputable def primB (p : ℕ) {n : ℕ} (b : Fin n → Polynomial ℚ) : Fin n → Polynomial ℚ :=
  fun k => Polynomial.C ((p : ℚ) ^ (-pCont p b)) * b k

/-- **D-D3.** `ā` for `a = z/q` (`z = Σ bₖ yᵏ`, `q ∈ ℚ[x]`): the pair (reduced primitive numerator's
coordinates, reduced primitive denominator). Its divisor on `C̄` is `ordK` of the first minus `ordK` of
the second; D-S3e holds for every presentation, so it is well defined as a divisor. -/
noncomputable def redFn {n : ℕ} (b : Fin n → Polynomial ℚ) (q : Polynomial ℚ) :
    (Fin n → (𝓀[𝕂])[X]) × (𝓀[𝕂])[X] :=
  (fun k => redPoly (p := p) (primB p b k), redPoly (p := p) (primB p (fun _ : Fin 1 => q) 0))

end Reduction

/-! ## Statements -/

section Statements

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D-S1 (C2, specialization).** At a good prime (`goodRed5`, `gcd(n, deg f) = 1`), for a
`p`-integral, primitive `Σ bₖ yᵏ`, the order of its reduction at a point `Pb` of `C̄` is the sum of
its orders at the points of `C` over `ℚ̄_p` reducing to `Pb`. -/
theorem specialization (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ k i, pInt p ((b k).coeff i) = true)
    (hb0 : ∃ k i, pUnit p ((b k).coeff i) = true)
    (Pb : PtK 𝓀[𝕂]) (hPb : onCurveK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => redPoly (p := p) (b k)) Pb =
      ∑ᶠ (P : PtK 𝕂) (_ : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P ∧ redPt P = Pb),
        ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P := by
  sorry

/-- **D-S2 (the bridge; v2, review H-1, option (b)).** At a `𝕂`-point over a place `v`, the recipe's
order of every nonzero `z = Σ bₖ yᵏ` is `v`'s order. -/
theorem ordK_bridge (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (v : Place C) (P : PtK 𝕂) (hP : OverPl (p := p) C f v P)
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hz0 : z ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
      ((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ) := by
  sorry

/-- **D-S2 (v2, review H-1).** A point of `C` over `𝕂` at which some nonzero `Σ bₖ yᵏ` has nonzero
order lies over exactly one place. -/
theorem overPl_unique (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (P : PtK 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P)
    (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0)
    (h0 : ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P ≠ 0) :
    ∃! v : Place C, OverPl (p := p) C f v P := by
  sorry

/-- **D-S2 (v2, review H-1).** At an affine point of `C` whose `x` is transcendental over `ℚ`, every
nonzero `Σ bₖ yᵏ` has order `0` (its norm does not vanish there). -/
theorem ordK_transc (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (ξ η : 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η)))
    (hξ : Transcendental ℚ ξ) (b : Fin C.n → Polynomial ℚ) (hb : ∃ k, b k ≠ 0) :
    ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k))
      (some (ξ, η)) = 0 := by
  sorry

/-! ### D-S3 (v2, review M-1): what C4 consumes -/

/-- **D-S3a (proved).** `red` is additive. -/
theorem redDiv_add (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D E : Divisor C) :
    redDiv (p := p) C f (D + E) = redDiv (p := p) C f D + redDiv (p := p) C f E := by
  unfold redDiv
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- **D-S3b.** The point count over a witnessed finite place is `deg μ` (the embeddings of its
residue field `ℚ[θ]/(μ)` into `𝕂`); in particular the set is finite. -/
theorem overPl_card (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (fw : FibreW) (hfw : fw ∈ s.fins) (w : PlaceW)
    (hw : w ∈ fw.places) (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (hv : PlaceIs C w v.asIdeal) :
    {P | OverPl (p := p) C f (.inl v) P}.Finite ∧
      {P | OverPl (p := p) C f (.inl v) P}.ncard = w.μ.natDegree := by
  sorry

/-- **D-S3c.** `deg red = deg` on witnessed divisors: the degree of the reduction is `Σ mult·deg μ`
over the listed places (`degE` at the finite ones; at infinity each listed place counts `deg μ`, which
is `1` when `gcd(n, deg f) = 1`). -/
theorem redDiv_deg (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true)
    (D : Divisor C) (hD : ∀ v, D v = wdivFun C s m v) :
    degK (redDiv (p := p) C f D) =
      degE s m + ((s.inf.places.zip m.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := by
  sorry

/-- **D-S3d.** `red(A) = Ā` for a place `A` over a `ℚ`-point with `p`-integral `x` (`A` is then
rational: one point over it). A non-integral `x_A` reduces to `∞` (`redPt_big`): choosing `p` with
`x_A` `p`-integral is the consumer's (C5's) obligation (review L-3). -/
theorem redDiv_single (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (A : Place C) (xA yA : ℚ)
    (hA : OverPl (p := p) C f A (some (algebraMap ℚ 𝕂 xA, algebraMap ℚ 𝕂 yA)))
    (hx : pInt p xA = true) :
    redDiv (p := p) C f (Finsupp.single A 1) =
      Finsupp.single (some (Risch.JacK.rd (algebraMap ℚ 𝕂 xA), Risch.JacK.rd (algebraMap ℚ 𝕂 yA))) 1 := by
  sorry

/-- **D-S3e (C2's divisor form, `red(div a) = div(ā)`).** At a good prime, if `D = E + (a)` on `C`
(`PrincipalRel`) and `a·q = Σ bₖ yᵏ` (`q ≠ 0`), then at every point of `C̄`:
`ord(z̄′) = ord(q̄′) + (red D − red E)`, with `(z̄′, q̄′) = ā` (`redFn`). -/
theorem red_principal (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (D E : Divisor C) (a : FF C) (hDE : PrincipalRel C D E a)
    (b : Fin C.n → Polynomial ℚ) (q : Polynomial ℚ) (hq : q ≠ 0)
    (hz : InR C (a * algebraMap (RatFunc ℚ) (FF C) (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) b)
    (Pb : PtK 𝓀[𝕂]) (hPb : onCurveK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) Pb) :
    ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f)) (redFn (p := p) b q).1 Pb =
      ordK C.n (redPoly (p := p) (CompPoly.CPolynomial.toPoly f))
          (fun k => if (k : ℕ) = 0 then (redFn (p := p) b q).2 else 0) Pb +
        ((redDiv (p := p) C f D Pb - redDiv (p := p) C f E Pb : ℤ) : WithTop ℤ) := by
  sorry

end Statements

/-! ## Sanity lemmas (proved; the evidence for the definitions, proofs-on mutants) -/

section Sanity

variable {K : Type*} [Field K]

/-- `x − ξ` at an affine point `(ξ, η)`, `η ≠ 0`: order `1` (any `n ≥ 1`). -/
lemma ordK_x_sub (n : ℕ) (hn : 0 < n) (F : K[X]) (ξ η : K) (hη : η ≠ 0) :
    ordK n F (fun k => if (k : ℕ) = 0 then X - C ξ else 0) (some (ξ, η)) = 1 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin n, shiftK ((fun k : Fin n => if (k : ℕ) = 0 then X - C ξ else 0) k) ξ *
      brK n F ξ η ^ (k : ℕ)) = PowerSeries.X := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [shiftK]
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this, shiftK]
    · simp
  rw [hsum, PowerSeries.order_X]
  rfl

/-- The constant `1` at an affine non-branch point: order `0`. -/
lemma ordK_one_aff (n : ℕ) (hn : 0 < n) (F : K[X]) (ξ η : K) (hη : η ≠ 0) :
    ordK n F (fun k => if (k : ℕ) = 0 then 1 else 0) (some (ξ, η)) = 0 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin n, shiftK ((fun k : Fin n => if (k : ℕ) = 0 then (1 : K[X]) else 0) k) ξ *
      brK n F ξ η ^ (k : ℕ)) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [shiftK]
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this, shiftK]
    · simp
  rw [hsum, PowerSeries.order_one]
  rfl

/-- The norm of `y` on `y³ = F` is `F`. -/
lemma nrmK_y3 (F : K[X]) : nrmK 3 F (fun k => if (k : ℕ) = 1 then 1 else 0) = F := by
  simp [nrmK, Matrix.det_fin_three, mulMatK]

/-- The norm of `x` on `y³ = F` is `x³`. -/
lemma nrmK_x3 (F : K[X]) : nrmK 3 F (fun k => if (k : ℕ) = 0 then X else 0) = X ^ 3 := by
  simp [nrmK, Matrix.det_fin_three, mulMatK]
  ring

/-- `x` at `∞` on `y³ = F`: order `−3`. -/
lemma ordK_x_inf3 (F : K[X]) : ordK 3 F (fun k => if (k : ℕ) = 0 then X else 0) none = ((-3 : ℤ) : WithTop ℤ) := by
  simp only [ordK, nrmK_x3, pow_ne_zero 3 X_ne_zero, ite_false, natDegree_X_pow]
  rfl

/-- `y` at `∞` on `y³ = F` (`F ≠ 0`): order `−deg F`. -/
lemma ordK_y_inf3 (F : K[X]) (hF : F ≠ 0) :
    ordK 3 F (fun k => if (k : ℕ) = 1 then 1 else 0) none = ((-(F.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  simp only [ordK, nrmK_y3, hF, ite_false]

/-- `y` at a branch point `(ξ, 0)`, `ξ` a simple root of `F`, on `y³ = F`: order `1`. -/
lemma ordK_y_branch3 (F : K[X]) (ξ : K) (hroot : F.IsRoot ξ) (hsimple : ¬ F.derivative.IsRoot ξ) :
    ordK 3 F (fun k => if (k : ℕ) = 1 then 1 else 0) (some (ξ, 0)) = 1 := by
  simp only [ordK, ne_eq, not_true_eq_false, ite_false, nrmK_y3]
  have h1 : (shiftK F ξ).order = 1 := by
    rw [shiftK, ← taylor_apply]
    refine PowerSeries.order_eq_nat.2 ⟨?_, fun i hi => ?_⟩
    · rw [Polynomial.coeff_coe, taylor_coeff_one]; exact hsimple
    · obtain rfl : i = 0 := by omega
      rw [Polynomial.coeff_coe, taylor_coeff_zero]; exact hroot
  rw [h1]; rfl

/-- **Control (`gcd ≠ 1`, the lead 2026-11-18).** On `y² = x⁴ + 1` (`gcd(2, 4) = 2`) there are two
places at infinity, each unramified over `x = ∞`, where `x` has order `−1`. `ordK` at `∞` gives `−2`
(their sum), the order at neither. -/
lemma ordK_x_inf_x4 :
    ordK 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then X else 0) none = ((-2 : ℤ) : WithTop ℤ) := by
  have hN : nrmK 2 (X ^ 4 + 1 : ℚ[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then (X : ℚ[X]) else 0) = X ^ 2 := by
    rw [nrmK, Matrix.det_fin_two]; simp only [mulMatK]; norm_num; ring
  simp only [ordK, hN, pow_ne_zero 2 X_ne_zero, ite_false, natDegree_X_pow]
  rfl

/-- **Control (`gcd ≠ 1`).** `y − x²` on `y² = x⁴ + 1`: its norm is `x⁴ − (x⁴ + 1) = −1`, so `ordK` at
`∞` is `0`, while its orders at the two places at infinity are `2` (where `y ∼ x²`:
`y − x² = 1/(y + x²)`) and `−2` (where `y ∼ −x²`). -/
lemma ordK_ysubx2_inf_x4 :
    ordK 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) none = 0 := by
  have hN : nrmK 2 (X ^ 4 + 1 : ℚ[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then -X ^ 2 else 1) = -1 := by
    rw [nrmK, Matrix.det_fin_two]; simp only [mulMatK]; norm_num; ring
  simp only [ordK, hN, neg_eq_zero, one_ne_zero, ite_false, natDegree_neg, natDegree_one]
  rfl

/-- The curve equation, on an instance: `(2, 3)` is on `y² = x³ + 1`. -/
lemma onCurveK_e31 : onCurveK 2 ((X ^ 3 + 1 : ℚ[X])) (some ((2 : ℚ), (3 : ℚ))) := by
  simp [onCurveK]; norm_num

/-- The branch, when one exists: `Yⁿ = F(ξ + t)` and `Y(0) = η`. -/
lemma brK_spec (n : ℕ) (F : K[X]) (ξ η : K)
    (h : ∃ Y : PowerSeries K, Y ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η) :
    brK n F ξ η ^ n = shiftK F ξ ∧ PowerSeries.constantCoeff (brK n F ξ η) = η := by
  rw [brK, dite_eq_left_of_eq_true (eq_true h)]; exact h.choose_spec

end Sanity

section SanityPadic

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- An integral point reduces to an affine point. -/
lemma redPt_int (ξ η : 𝕂) (h : ‖ξ‖ ≤ 1) :
    redPt (some (ξ, η)) = some (Risch.JacK.rd ξ, Risch.JacK.rd η) := by
  simp [redPt, h]

/-- A point with `‖x‖ > 1` reduces to `∞`. -/
lemma redPt_big (ξ η : 𝕂) (h : 1 < ‖ξ‖) : redPt (some (ξ, η)) = none := by
  simp [redPt, not_le.2 h]

/-- `redPoly` on integer polynomials is the coefficientwise cast (v2, review L-1: pins `rd`'s
argument on every coefficient, not only `0` and `1`). -/
lemma redPoly_map_int (P : Polynomial ℤ) :
    redPoly (p := p) (P.map (Int.castRingHom ℚ)) = P.map (Int.castRingHom 𝓀[𝕂]) := by
  ext k
  rw [redPoly, Risch.JacK.coeff_redP, toKK, coeff_map, coeff_map, coeff_map, eq_intCast, eq_intCast,
    map_intCast, show ((P.coeff k : ℤ) : 𝕂) = (((P.coeff k : ℤ) : 𝒪[𝕂]) : 𝕂) by push_cast; rfl,
    Risch.JacK.rd_coe, map_intCast]

/-- `x` reduces to `x`. -/
lemma redPoly_X : redPoly (p := p) (X : Polynomial ℚ) = X := by
  simpa using redPoly_map_int (p := p) (X : Polynomial ℤ)

/-- **On `C̄` itself (v2, review L-1).** The reduction of `y² = x³ + 1`, at its branch point
`(−1, 0)`: `x + 1` has order `2` (its norm is `(x + 1)²`), in every residue characteristic. -/
lemma ordK_red_e31_branch :
    ordK 2 (redPoly (p := p) (X ^ 3 + 1)) (fun k => if (k : ℕ) = 0 then redPoly (p := p) (X + 1) else 0)
      (some (-1, 0)) = 2 := by
  have h1 : redPoly (p := p) (X + 1 : Polynomial ℚ) = X + 1 := by
    have h := redPoly_map_int (p := p) (X + 1 : Polynomial ℤ)
    rwa [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_one] at h
  have hF : redPoly (p := p) (X ^ 3 + 1 : Polynomial ℚ) = X ^ 3 + 1 := by
    have h := redPoly_map_int (p := p) (X ^ 3 + 1 : Polynomial ℤ)
    rwa [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] at h
  rw [hF, h1]
  simp only [ordK, ne_eq, not_true_eq_false, ite_false]
  have hN : nrmK 2 (X ^ 3 + 1 : (𝓀[𝕂])[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then (X + 1 : (𝓀[𝕂])[X]) else 0) =
      (X + 1) ^ 2 := by
    rw [nrmK, Matrix.det_fin_two]
    simp only [mulMatK]
    norm_num
    ring
  rw [hN]
  have : (shiftK ((X + 1 : (𝓀[𝕂])[X]) ^ 2) (-1)).order = 2 := by
    rw [shiftK]
    have : (((X + 1 : (𝓀[𝕂])[X]) ^ 2).comp (X + C (-1))) = X ^ 2 := by simp
    rw [this, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.order_X_pow]
    rfl
  rw [this]; rfl

/-- **`ā` on an instance (v2).** `a = p/x` (`b = p`, `q = x`, `n = 1`): the numerator's content is
`1`, so `ā = (1, x)` (pins `pCont`'s value, `primB`'s sign, and which input is the denominator). -/
lemma redFn_p : redFn (p := p) (fun _ : Fin 1 => Polynomial.C (p : ℚ)) X = (fun _ => 1, X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : pCont p (fun _ : Fin 1 => Polynomial.C (p : ℚ)) = 1 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 => (Polynomial.C (p : ℚ)).support) = {⟨0, 0⟩} := by
      rw [Polynomial.support_C hp0]; rfl
    rw [pCont, hs, Finset.inf_singleton]
    simp only [Polynomial.coeff_C_zero, padicValRat.self (Fact.out : p.Prime).one_lt]
    rfl
  have hcX : pCont p (fun _ : Fin 1 => (X : Polynomial ℚ)) = 0 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 => (X : Polynomial ℚ).support) = {⟨0, 1⟩} := by
      rw [Polynomial.support_X]; rfl
    rw [pCont, hs, Finset.inf_singleton, Polynomial.coeff_X_one, padicValRat.one]
    rfl
  have hr1 : redPoly (p := p) (1 : Polynomial ℚ) = 1 := by
    have h := redPoly_map_int (p := p) 1
    rwa [Polynomial.map_one, Polynomial.map_one] at h
  ext k
  · simp only [redFn, primB, hc]
    rw [← Polynomial.C_mul, zpow_neg_one, inv_mul_cancel₀ hp0, Polynomial.C_1, hr1]
  · simp only [redFn, primB, hcX, neg_zero, zpow_zero, Polynomial.C_1, one_mul, redPoly_X]

/-- `ptsRed`'s degree is the point count (`0` for an infinite set, which D-S3b excludes). -/
lemma degK_ptsRed (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C) :
    degK (ptsRed (p := p) C f v) = ({P | OverPl (p := p) C f v P}.ncard : ℤ) := by
  unfold ptsRed
  split_ifs with h
  · rw [degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    rw [Set.ncard_eq_toFinset_card _ h]; simp
  · rw [Set.Infinite.ncard h]; rfl

/-- **(proved)** The degree of `red D` is `Σ D(v)·#(points over v)`; with D-S3b's count this is
`deg D`. -/
lemma degK_redDiv (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (D : Divisor C) :
    degK (redDiv (p := p) C f D) = D.sum fun v m => m * ({P | OverPl (p := p) C f v P}.ncard : ℤ) := by
  rw [redDiv, Finsupp.sum, degK, ← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => rfl), ← Finsupp.mul_sum, ← degK, degK_ptsRed]

/-- Exactly one point (`∞`) lies over an infinite place. -/
lemma overPl_card_inf (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (w : InfPlace C) :
    {P | OverPl (p := p) C f (.inr w) P}.ncard = 1 := by
  have : {P | OverPl (p := p) C f (.inr w) P} = {none} := by
    ext P; cases P <;> simp [OverPl]
  rw [this, Set.ncard_singleton]

/-- A point off the curve lies over no place. -/
lemma not_overPl_off (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (v : Place C) (ξ η : 𝕂)
    (h : ¬ onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (some (ξ, η))) :
    ¬ OverPl (p := p) C f v (some (ξ, η)) := by
  cases v <;> simp [OverPl, h]

end SanityPadic

/-- The degree of a single point. -/
lemma degK_single {K : Type*} (a : PtK K) (m : ℤ) : degK (Finsupp.single a m) = m :=
  Finsupp.sum_single_index rfl


end Risch.G5
```

Draft v1 (reviewed, `809eae29`) is kept at `~/scratch/adr38d/v1/Draft.lean`; v2 at `v2-0b5d05a8-Draft.lean`, v2b at
`v2b-3ee9a2ea-Draft.lean`. v2c differs from v2b only by the `Risch.JacK.Residue` import.

## Appendix B: the tests (`~/scratch/adr38d/Tests.lean`, verbatim; v2c, with the re-review's `RevD2.lean` appended)

The definitions are not computable, so there is no `#guard` file. The evidence is the proved lemmas in
the draft (Appendix A) and these, which the proofs-on mutants must break. The harness appends this
file to the draft.

```lean
/-! # ADR 0038 amendment D tests (v2). The definitions are not computable (`ℚ̄_p`, its residue
field); the evidence is proved lemmas (proofs-on mutants): the draft's sanity lemmas and these.

From the review (`notes/reviews/2026-11-18-adr38D.md`, its `RevD.lean`, kept as permanent tests;
L-1, M-2, H-1): the branch exercised on both sheets, `redPoly` by value on a coefficient other than
`0`, `1`, the reducible-reduction control (M-2: `y² = p·x³ + 1` reduces to `y² = 1`, where the
primitive `y − 1` has order `⊤`: D-S1 needs `goodRed5`), and a nonzero polynomial with order `0` at a
non-root (H-1: why a transcendental point lies over no place). Only `rev_redPoly_two`'s proof changed
(L-2's `redPoly`). -/

namespace Risch.G5

open Polynomial

section RevBranch

variable {K : Type*} [Field K]

/-- Square roots in `K⟦t⟧` with a nonzero constant term are unique given that term (`2 ≠ 0`). -/
lemma rev_sq_unique (h2 : (2 : K) ≠ 0) {Y G : PowerSeries K} (hY : Y ^ 2 = G ^ 2)
    (h0 : PowerSeries.constantCoeff Y = PowerSeries.constantCoeff G)
    (hG : PowerSeries.constantCoeff G ≠ 0) : Y = G := by
  have : (Y - G) * (Y + G) = 0 := by rw [mul_comm, ← sq_sub_sq, hY, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hc := congrArg PowerSeries.constantCoeff h
    rw [map_add, h0, map_zero, ← two_mul] at hc
    exact hG ((mul_eq_zero.1 hc).resolve_left h2)

/-- `brK 2 F ξ η` is the square root `G` when one exists. -/
lemma rev_brK_two (h2 : (2 : K) ≠ 0) (F : K[X]) (ξ η : K) (hη : η ≠ 0) (G : PowerSeries K)
    (hG : G ^ 2 = shiftK F ξ) (hG0 : PowerSeries.constantCoeff G = η) : brK 2 F ξ η = G := by
  have h : ∃ Y : PowerSeries K, Y ^ 2 = shiftK F ξ ∧ PowerSeries.constantCoeff Y = η := ⟨G, hG, hG0⟩
  obtain ⟨h1, h2'⟩ := brK_spec 2 F ξ η h
  exact rev_sq_unique h2 (h1.trans hG.symm) (h2'.trans hG0.symm) (hG0 ▸ hη)

/-- **The branch is exercised (review L-1).** `y − 1` on `y² = x²` at `(1, 1)`: order `1`
(`Y = 1 + t`). The draft's sanity lemmas read only `brK ^ 0`. -/
lemma rev_ordK_y_sub_sheet (h2 : (2 : K) ≠ 0) :
    ordK 2 (X ^ 2 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) (some (1, 1)) = 1 := by
  have hB : brK 2 (X ^ 2 : K[X]) 1 1 = 1 + PowerSeries.X := by
    refine rev_brK_two h2 _ _ _ one_ne_zero _ ?_ (by simp)
    simp [shiftK, add_comm]
  simp only [ordK, ne_eq, one_ne_zero, not_false_eq_true, ite_true, hB]
  have hs : (∑ k : Fin 2, shiftK ((fun k : Fin 2 => if (k : ℕ) = 0 then (-1 : K[X]) else 1) k) 1 *
      (1 + PowerSeries.X) ^ (k : ℕ)) = PowerSeries.X := by
    simp [Fin.sum_univ_two, shiftK]
  rw [hs, PowerSeries.order_X]; rfl

/-- The other sheet: `y − 1` at `(1, −1)`: order `0`. -/
lemma rev_ordK_y_sub_other (h2 : (2 : K) ≠ 0) :
    ordK 2 (X ^ 2 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) (some (1, -1)) = 0 := by
  have hB : brK 2 (X ^ 2 : K[X]) 1 (-1) = -(1 + PowerSeries.X) := by
    refine rev_brK_two h2 _ _ _ (neg_ne_zero.2 one_ne_zero) _ ?_ (by simp)
    rw [neg_sq]; simp [shiftK, add_comm]
  simp only [ordK, ne_eq, neg_eq_zero, one_ne_zero, not_false_eq_true, ite_true, hB]
  have hs : (∑ k : Fin 2, shiftK ((fun k : Fin 2 => if (k : ℕ) = 0 then (-1 : K[X]) else 1) k) 1 *
      (-(1 + PowerSeries.X)) ^ (k : ℕ)) = -(2 : PowerSeries K) - PowerSeries.X := by
    simp [Fin.sum_univ_two, shiftK]; ring
  rw [hs]
  have : (-(2 : PowerSeries K) - PowerSeries.X).order = 0 := by
    by_contra hne
    have := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne
    simp at this
    exact h2 this
  rw [this]; rfl

/-- **Open question 3's weaker D-S1 is false (review M-2).** On `y² = 1` (the reduction of
`y² = p·x³ + 1`, whose leading coefficient is not a unit), the primitive `b = y − 1` has order `⊤`
at `(ξ, 1)`: its reduction is a zero divisor. -/
lemma rev_ordK_reducible (h2 : (2 : K) ≠ 0) (ξ : K) :
    ordK 2 (1 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) (some (ξ, 1)) = ⊤ := by
  have hB : brK 2 (1 : K[X]) ξ 1 = 1 := by
    refine rev_brK_two h2 _ _ _ one_ne_zero _ ?_ (by simp)
    simp [shiftK]
  simp only [ordK, ne_eq, one_ne_zero, not_false_eq_true, ite_true, hB]
  have hs : (∑ k : Fin 2, shiftK ((fun k : Fin 2 => if (k : ℕ) = 0 then (-1 : K[X]) else 1) k) ξ *
      (1 : PowerSeries K) ^ (k : ℕ)) = 0 := by
    simp [Fin.sum_univ_two, shiftK]
  rw [hs, PowerSeries.order_zero]; rfl

/-- Its norm is `0` too (`1 − F` with `F = 1`), so the recipe at a branch point would also give `⊤`. -/
lemma rev_nrmK_reducible : nrmK 2 (1 : K[X]) (fun k => if (k : ℕ) = 0 then -1 else 1) = 0 := by
  simp [nrmK, Matrix.det_fin_two, mulMatK]


/-- **D-S2's failure at a transcendental point (review H-1).** At an affine point `(ξ, η)`, `η ≠ 0`,
a polynomial `π(x)` with `π(ξ) ≠ 0` has order `0`. For `ξ ∈ ℚ̄_p` transcendental over `ℚ`, this holds
for every nonzero `π ∈ ℚ[x]`, but every finite place contains some nonzero `π(x)`. -/
lemma rev_ordK_poly_nonroot (n : ℕ) (hn : 0 < n) (F : K[X]) (ξ η : K) (hη : η ≠ 0) (π : K[X])
    (hπ : π.eval ξ ≠ 0) :
    ordK n F (fun k => if (k : ℕ) = 0 then π else 0) (some (ξ, η)) = 0 := by
  simp only [ordK, ne_eq, hη, not_false_eq_true, ite_true]
  have hsum : (∑ k : Fin n, shiftK ((fun k : Fin n => if (k : ℕ) = 0 then π else 0) k) ξ *
      brK n F ξ η ^ (k : ℕ)) = shiftK π ξ := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this, shiftK]
    · simp
  rw [hsum]
  have : (shiftK π ξ).order = 0 := by
    by_contra hne
    have h0 := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.1 hne
    rw [shiftK, ← taylor_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, taylor_coeff_zero] at h0
    exact hπ h0
  rw [this]; rfl

end RevBranch

section RevPadic

open Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- `redPoly` on a coefficient other than `0`, `1` (review L-1: `redPoly_X` alone does not pin
`rd`'s argument). -/
lemma rev_redPoly_two : redPoly (p := p) (Polynomial.C (2 : ℚ)) = Polynomial.C (2 : 𝓀[𝕂]) := by
  have h := redPoly_map_int (p := p) (Polynomial.C 2)
  rwa [Polynomial.map_C, Polynomial.map_C, eq_intCast, eq_intCast, Int.cast_ofNat, Int.cast_ofNat] at h

end RevPadic

end Risch.G5


/-! # Re-review guards (amendment D v2 re-review, `notes/reviews/2026-11-18-adr38Dv2.md`, its
`RevD2.lean`, kept as permanent tests; L-1, L-3, L-5): D8 by value (`rev_overPl_vanish`), `ā` on a
two-coefficient instance (Y1, Y2: `rev_redFn_two`), and the `gcd ≠ 1` norm at `∞`. Copied
unchanged; `rev_overPl_vanish`'s second `first` alternative is unused on the draft (a linter
warning) and is kept on purpose: it keeps the proof valid under Y3, so Y3 is not caught by brittleness. -/

namespace Risch.G5

open Polynomial Risch.GC Valued

section RevD2

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **D8 guard.** A point over a finite place is a zero of every element of the place's prime in `R`.
False when `OverPl` drops its vanishing condition (every on-curve point over every finite place). -/
lemma rev_overPl_vanish (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ξ η : 𝕂)
    (hP : OverPl (p := p) C f (.inl v) (some (ξ, η)))
    (z : FF C) (b : Fin C.n → Polynomial ℚ) (hz : InR C z b) (hv : Place.val C (.inl v) z < 1) :
    (∑ k : Fin C.n, (toKK (p := p) (b k)).eval ξ * η ^ (k : ℕ)) = 0 :=
  by first | exact hP.2 z b hz hv | exact hP.2 z b hz hv.le

/-- **`ā` on a two-coefficient instance.** `a = (p·x + p²)/(p·x)`: the numerator's content is the
*least* valuation (`1`, not `2`) and the denominator is made primitive too, so `ā = (x, x)`
(`p` reduces to `0`). -/
lemma rev_redFn_two :
    redFn (p := p) (fun _ : Fin 1 => Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2))
      (Polynomial.C (p : ℚ) * X) = (fun _ => X, X) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpk : ((p : ℕ) : 𝓀[𝕂]) = 0 := CharP.cast_eq_zero _ p
  have hv1 : padicValRat p (p : ℚ) = 1 := padicValRat.self (Fact.out : p.Prime).one_lt
  have hv2 : padicValRat p ((p : ℚ) ^ 2) = 2 := by
    rw [padicValRat.pow (q := (p : ℚ)), hv1]; norm_num
  have hsupp : (Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2)).support = {0, 1} := by
    ext i
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Finset.mem_insert, Finset.mem_singleton]
    rcases i with _ | _ | i <;> simp [hp0]
  have hc : pCont p (fun _ : Fin 1 => Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2)) = 1 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 =>
        (Polynomial.C (p : ℚ) * X + Polynomial.C ((p : ℚ) ^ 2)).support) = {⟨0, 0⟩, ⟨0, 1⟩} := by
      rw [hsupp]; decide
    rw [pCont, hs, Finset.inf_insert, Finset.inf_singleton]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    norm_num [hv1, hv2]
  have hsuppq : (Polynomial.C (p : ℚ) * X).support = {1} := by
    rw [Polynomial.support_C_mul_X hp0]
  have hcq : pCont p (fun _ : Fin 1 => Polynomial.C (p : ℚ) * X) = 1 := by
    have hs : (Finset.univ.sigma fun _ : Fin 1 => (Polynomial.C (p : ℚ) * X).support) = {⟨0, 1⟩} := by
      rw [hsuppq]; rfl
    rw [pCont, hs, Finset.inf_singleton, Polynomial.coeff_C_mul_X, ite_eq_left_iff.2 (fun h => absurd rfl h), hv1]
    rfl
  have hX : redPoly (p := p) ((X : Polynomial ℚ) + Polynomial.C (p : ℚ)) = X := by
    have h := redPoly_map_int (p := p) (X + ((p : ℕ) : ℤ[X]))
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_natCast, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_natCast, CharP.cast_eq_zero (𝓀[𝕂])[X] p, add_zero] at h
    rw [← h, ← map_natCast Polynomial.C p]
  ext k
  · simp only [redFn, primB, hc]
    rw [← hX]; congr 1
    rw [mul_add, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, zpow_neg_one,
      inv_mul_cancel₀ hp0, Polynomial.C_1, one_mul]
    congr 1
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
  · simp only [redFn, primB, hcq]
    rw [← mul_assoc, ← Polynomial.C_mul, zpow_neg_one, inv_mul_cancel₀ hp0,
      Polynomial.C_1, one_mul, redPoly_X]

end RevD2

section RevGcd

/-- **`gcd ≠ 1` control (the lead's decision).** On `y² = x⁴ + 1` the norm of `y − x²` is `−1`, so
`ordK` at `∞` is `0`; the orders at the two places at infinity are `2` and `−2` (argued). -/
lemma rev_ordK_inf_gcd2 :
    ordK 2 (X ^ 4 + 1 : ℚ[X]) (fun k => if (k : ℕ) = 0 then -X ^ 2 else 1) none = 0 := by
  have hN : nrmK 2 (X ^ 4 + 1 : ℚ[X]) (fun k : Fin 2 => if (k : ℕ) = 0 then -X ^ 2 else 1) = -1 := by
    rw [nrmK, Matrix.det_fin_two]; simp only [mulMatK]; norm_num; ring
  simp only [ordK, hN, neg_eq_zero, one_ne_zero, ite_false, natDegree_neg, natDegree_one]
  rfl

end RevGcd

end Risch.G5
```
