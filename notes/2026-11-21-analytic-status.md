# The analytic model (ADRs 0037, 0040–0042, 0046, 0048): status, 2026-11-21 (paused)

Paused by the lead (2026-11-21) after A5b-b. A6a is being drafted in another session; this session
takes A6's later stages once A6a is signed off. This note records what each answer kind now means
as a statement about functions, and what is deferred to A6 and to A4-NG. The ADRs hold the
decisions, reviews and build records.

## What is on `main` (standard axioms, no `sorry`)

| stage | ADR | what it gives | merged |
|---|---|---|---|
| A1, A2 | 0037 | the germ field `M z₀` (`′ = d/dz`, constants exactly `ℂ` or `ℝ`); `IsElementaryGerm`; `risch`'s `notElementary` (T7) and ADR 0026's `integral` (A2-H) as statements about functions | A2 `083781b0`; A1 `765ee499` (CI record `e14b13f7`) |
| A3 | 0040 | the exponential's domain at real points (`cS r`); `integrateExpr`'s and `routeTrig3`'s `notElementary` | `14f4a914` |
| A4 (A4a) | 0041 | `ExpDomain` (any `z₀`, any domain on which `exp` is injective); `kbridge` (an `ExprK` read with chosen log branches); the four negative-radicand trig entries | `567714fa` |
| A5a | 0042 | `integrateExpr`'s `integral` answers, pointwise | `03954016` |
| A7 | 0046 | the algebraic routes' `integral` answers (G0, Hyp, HypB, HypK), pointwise | `9cee2256` |
| A5b | 0048 | `routeTrig3`'s `integral` answers, pulled back along `t = tan(qz/2)`; the lifts to `routeExpr4`/`routeExpr5` | `c4deeb3d` (CI record `06bfbc93`) |

## What each answer kind now means

Throughout, "at `z₀`" means for any `z₀ ∈ ℂ`, and "branches `(L, D)`" means a choice `L` of local
logarithms for the integrand's `log` nodes **for which an exp domain `D` exists** (`kbridge`'s four
hypotheses: `KHyps`, or `KHypsK` for `ExprK` integrands). Under those hypotheses, `e` is defined
in `D`'s structure, and its value is the germ of `cvalL L e`.

### `notElementary`

- **`risch` (A1, T7).** For every differential ring hom from the tower's field into `M z₀`, no
  elementary germ has derivative the integrand's image. Non-vacuity: at every `z₀`, no elementary
  germ is an antiderivative of `exp(−z²)` (NV1).
- **`integrateExpr` (A3-T1, A3-H).** In every exp/log structure on `M z₀` where `e` is defined, no
  elementary germ is an antiderivative of `e`'s value. At real points where ADR 0026's real
  readings of `e`'s conditions hold, `realValAt · e` is analytic at `r`, and none of its germs has
  an elementary antiderivative (NV-E: the Gaussian, in the kernel).
- **`routeTrig3` (A3-T2, A3-D).** The same in every structure where `e` is defined. At real points
  where the `log` arguments are positive, this is the principal reading `cval e`, sharply
  (`neg_not_mem_Pc`). NV-T: `(1 + cos²x)^{−1/2}`.
  - The four negative-radicand entries (192, 197, 206, 211) are covered in the per-expression
    domain `negDom` (A4-N, `negRad_not_elementary`).
- **The algebraic routes' own `notElementary`** (G0, Hyp, HypB, HypK and the others through
  `routeExpr3`) have no analytic statement yet. They are out of A7's scope (ADR 0046's Scope).

### `integral`

Every `integral` meaning below has the same two halves:
- **existence:** a realization of the run's answer in a differential field embedded in `M z₀`
  exists, with source value the integrand's germ;
- **for all:** through **every** such realization and **every** choice of local logarithms for the
  antiderivative's own `log` terms (and root sums), the certificate's antiderivative, read as a
  germ, has derivative the integrand's germ.

The branch layer is silent exactly where an argument of the antiderivative's `log` terms has a
zero or a pole (`branch_exists_iff`); the integrand layer is silent where `(L, D)` fails.

- **ADR 0026's `integrateC` (A2-H).** On the certified real interval: `HasDerivAt` of the
  antiderivative's real reading, with derivative the integrand's (`integrateC_hasDerivAt`).
- **`integrateExpr` (A5a).** The certificate's `v + Σ cᵢ·log uᵢ + Σ α·log S(α)` (`antiGerm`),
  read through any map of the run's tower representing `e` (`IsRep`) with the chosen branches
  (`LogBranches`, `RootBranches`), is an antiderivative germ of `cvalL L (toK e)`. `Expr` inputs
  reach `kbridge` through `toK`. Path tests run through the run itself (`decide +kernel`).
- **G0 (A7, through `routeExpr` and `routeExpr3`'s `.base (.base …)`).** The v1 certificate on the
  curve's field, read through the embedding `ι ∘ R.ρ` (A5a's branch layer, unchanged). Path test:
  a recorded stand-in (G0's literal input exceeds the kernel budget).
- **Hyp, HypB, HypK (A7; normalized through `routeExpr3`, and unnormalized through its `.base`).**
  The complete certificate (ADR 0011 amendment A's `fullCert`): `∫A + (h + b)·Y` for Hyp; for HypB
  and HypK, `∫A + w·Y + Σ c·(λ⁺ − λ⁻)` over the contributing log terms (D-NZ: `c, a, b ≠ 0`), with a
  **pair** of branches `λ±` of the conjugate arguments `a ± b·y` (over `ℚ(√d)` for HypK, both
  embeddings). Path tests: the families' entry points kernel-checked on the literal stored inputs,
  the router's dispatch a `#guard` stand-in.
- **`routeTrig3` (A5b).** The trig route's answer lives in the scaled field `Scaled L w` at `t`
  (`w = (t′)⁻¹`). A5b reads it through a **scaled embedding** `ι (a′) = w·(ι a)′` and cancels the
  scale: A7's (or A5a's) antiderivative, read at `x ↦ t(z) + c`, has derivative `e`'s germ.
  - Covered: G0, Hyp, HypB, HypK (normalized and `.base`), and the `direct` answers on
    radical-free inputs (`sec x`, `cos x`, through A5a's structure form with a scale).
  - The existence halves name the pullback: `w = (tGerm′)⁻¹`, and `ι (R.ev x) = tGerm + c`
    (`c` a constant; exactly `tGerm` for `direct` answers).
  - The `∀` halves are the substitution law: they hold for every realization behind a scaled
    embedding, read at `s = ι (R.ev x)` with `s′ = 1/w`.
  - **The ratio form** (HypB, HypK): one branch `λ` per term with `expAn λ = u/v`, in place of the
    pair. It is met at the points `cos(qz₀/2) = 0`, where both conjugates have poles of the same
    order and the pair form is silent (`pi_control`, the HypK entry `m:458` at `z₀ = π`). Wherever
    pair branches exist, `lp − lm` is a ratio branch (`pair_to_ratio`). No second chart was needed.
  - HypK's `.base` is unreachable through `routeExpr3` (`rischHypK_none_ne_base`).
- **`routeExpr4`, `routeExpr5` (A5b-L).** Their `.base` answers are `routeExpr3`'s
  (`routeExpr4_base_eq`, `routeExpr5_base_base_eq`), so A7's G0 and Hyp-family headlines hold for
  them (`g0_germ5`, `hyp_germ5`, `hypB_germ5`, `hypK_germ5`).

### Not covered

- `integral` answers of **G0X, G0F, Sub, G0K, Sq** (later A7 parts; amendment A's pattern covers
  G0X's and Super's certificates). **Tor, Jac, JacK** have `fullCert`, but no `routeExpr3` route
  reaches them.
- **`routeTrig`** (ADR 0022's `routeExpr2` version). `routeTrig3` supersedes it on the corpus, and
  the same proofs apply through `trueReads`.
- Sub, G0K and Sq answers through the trig route.

## Deferred to A6

- **Whole intervals and real forms.** On a real interval where the conditions hold throughout, the
  pointwise antiderivatives glue only up to the branches' jumps. The real forms that remove the
  jumps (`log|u|`, `arctan` for conjugate pairs of root-sum terms) need a certificate of their own.
- **Crossing the excluded points.** The branch layer's silent points (zeros and poles of the
  antiderivative's `log` arguments) and the integrand layer's. A5a-style single logs (G0's `φ uᵢ`,
  `∫A`'s) with nonzero order at `t = ∞` stay silent at `cos(qz₀/2) = 0`.
- **Discreteness of the excluded sets,** and that non-excluded points exist for a given answer
  (argued at A5a, A7 and A5b; proved at A6). The excluded set is per `(L, D)`.
- **Branch independence** (ADR 0042's D5): every pointwise statement holds for every branch choice;
  relating `φ_r uᵢ` across `r` is A6's gluing.
- **`x` read at `t` exactly in the trig existence halves** (`c = 0`; ADR 0048's Build log). It
  cannot be derived from the source value: `e = sec² z` gives `e_t = 1` for every translate.
  Exactness needs an `ev x = X` clause in the signed-off bridges (`hyp_bridge`, `hyp_bridge_norm`,
  `hypK_bridge_norm`, `g0_bridge`, and the route meanings' existence halves), **approved in
  principle for A6d** (lead, 2026-11-21).

## Deferred to A4-NG

- **The integrand layer's per-answer non-vacuity in general:** that some `(z₀, L, D)` meeting
  `kbridge`'s hypotheses exists for each answered entry. It is proved for instances (`negDom` for
  the negative-radicand entries; `cSDom` at real points; `negq_nonvacuous` at `2i`) and argued at
  real points where ADR 0026's conditions hold.
- **The general negative-radicand domain lemma** (ADR 0041 Part III): for `toTrig`-accepted `e`
  with radicand `A` real and negative at `r` and not identically `−1`, `S = {iqX, ℓ/d}`
  (`ℓ = log(−A) + iπ`) generates a domain in which `e` is defined. The excluded case `A ≡ −1` (the
  κ rule) needs no answer: `routeTrig3`'s verdict is `none` there for every producer (ADR 0041,
  `#guard`ed).

## Next

- A6a: being drafted in another session.
- This session: A6's later stages, once A6a is signed off. That includes A6d with the bridges'
  `ev x = X` clause.
