# ADR 0038 amendment D: G5c's second milestone (C2, specialization of principal divisors)

**Status:** draft v1 (2026-11-18), under review; the lead's answers to its open questions are
recorded (§Open questions), and the one definition change they imply (`ordK` at `∞`) waits for v2. Nothing is built. The new definitions
(D-D1, D-D2) and statements (D-S1, D-S2) need sign-off before any build (ADR 0038 T1).

**Branch:** `adr38-amendD` (`~/scratch/wt-adr38d`). **Scratch:** `~/scratch/adr38d/` (`Draft.lean`,
`Tests.lean`, `mutants.json`, logs). **Inputs:** the spike `~/scratch/g5c-scope/SPIKE-C2.md`, the
probe `PROBE-C2.md` and the re-projection `REPROJECT-M2.md` (2026-11-18).
**Draft environment:** the draft imports `Risch.G5.PrinComplete` (milestone 1, branch `g5c-m1`, at
its merge gate when this was written) and `Risch.JacK.NewtonPoly`; it is compiled in
`~/scratch/wt-g5c`.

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

Earlier (on the re-projection): "Use your calibration (0.65× for reuse/composition rows, 0.9× for new
infrastructure, ×2 planning for assembly). Include the stop triggers you propose."

## Summary

- **What C4 consumes** (the spike, §1): a linear equivalence on the reduced curve `C̄`. If
  `m·D = X + (a)` over `ℚ`, then `m·D̄ = X̄ + (ā)` on `C̄`. So `X̄ ∼ m·D̄ ∼ 0`, and with C4's
  `ℓ(dĀ) = 1` this gives `Ē = dĀ`. This amendment states that specialization **pointwise, as an
  order identity**.
- **One recipe for orders, used twice (D-D1).** On `yⁿ = F` over any field `K`, an element
  `Σ bₖ(x) yᵏ` gets an order at each point:
  - at an affine point with `η ≠ 0`: the `t`-order of `Σ bₖ(ξ + t) Yᵏ` on the branch `Y`;
  - at a branch point `(ξ, 0)`: the order at `ξ` of the **norm** (one totally ramified place above it);
  - at `∞`: `−deg` of the norm (one place, since `gcd(n, deg F) = 1`).

  The recipe is used over `k = 𝓀[ℚ̄_p]` (algebraically closed) for `C̄`, and over `𝕂 = ℚ̄_p` for `C`'s
  points (D-D2). The norms make branch points and `∞` need no local analysis (the K6 route).
- **"The reduced curve over `F̄_p` with its points, orders and divisors"** is `PtK k` with `onCurveK`
  and `ordK` over `k`. **"Reduction of divisors"** is `redPt` (points) with the finite sum in D-S1.
  **"`ā`"** is `redPoly` applied to the coordinates of a `p`-integral, primitive element.
  - No `Divisor C̄` type is introduced. A divisor on `C̄` is read through `ordK` at points, and the
    reduction of a divisor of `C` is the sum over the `ℚ̄_p`-points reducing to a point.
  - Fractions `a = z/q` are handled downstream, by subtracting the identity for `q` (a polynomial in
    `x`) from the one for `z`.
- **D-S1 (C2):** at a good prime, the order of `b̄` at a point `P̄` of `C̄` is the sum of `b`'s orders
  at the points of `C` over `ℚ̄_p` that reduce to `P̄`.
- **D-S2 (the bridge, new against the spike):** the recipe's order at a point of `C` over `ℚ̄_p` is the
  order at a place of `C`. C4/C5 read divisors through `wdivFun` on places, so this is needed. The
  spike's estimate missed it (500–1,100 raw, mostly reuse).
- **The proof route (the spike, §2):**
  - D-S1 by a **one-sided bound** `ord_{P̄}(b̄) ≥ Σ_{P ↦ P̄} ord_P(b)` at every point of `C̄`, plus
    equal total degrees (both sides sum to `0`).
  - The bound at ordinary points is G5a's divisibility direction (`div_on_sheet0`). At points of
    degree `> 1` over `F_p` it is the same on K6's unramified `𝒪_r`. At branch points and `∞` the
    identity is exact through norms.
- **Evidence:**
  - The definitions are not computable (`ℚ̄_p`), so the evidence is **eleven sanity lemmas proved in
    the draft**: `ordK` of `x − ξ`, of `1`, of `x` and `y` at `∞`, of `y` at a branch point; the norm of
    `x` and `y`; `redPt` of an integral and a non-integral point; `redPoly X`; the branch's spec; a
    point on a curve.
  - The shared harness's proofs-on mode catches **11 of 11 mutants**, exit 0, with
    `--strict-listings`.
- **Estimate (milestone 2, calibrated): 3,200–7,200 raw, 3,700–8,300 planning.** The spike's
  3,200–7,200 planning, plus the bridge D-S2.

## Definitions for sign-off (`~/scratch/adr38d/Draft.lean`, Appendix A)

| # | names | content | why sign-off |
|---|---|---|---|
| D-D1 | `PtK`, `onCurveK` | points of `yⁿ = F` over a field: `some (ξ, η)` affine, `none` the point at infinity; the curve equation | the statements quantify over them |
| D-D1 | `shiftK`, `brK` | `F(ξ + t)`; the branch `Y` (`Yⁿ = F(ξ + t)`, `Y(0) = η`; chosen, unique when `η ≠ 0` and `n ≠ 0` in `K`) | the order recipe |
| D-D1 | `mulMatK`, `nrmK` | multiplication by `Σ bₖ yᵏ` on `1, y, …, y^{n−1}` (`yⁿ = F`), and its determinant, the norm | the order recipe at branch points and `∞` |
| D-D1 | `ofENat`, `ordK` | the order of `Σ bₖ yᵏ` at a point: the branch order (`η ≠ 0`), the norm's order at `ξ` (`η = 0`), `−deg` of the norm at `∞`; `⊤` for `0` | D-S1, D-S2 |
| D-D2 | `toKK`, `redPoly` | `ℚ[x] → ℚ̄_p[x]`; reduction of a `p`-integral polynomial to `k[x]` (`k = 𝓀[ℚ̄_p]`; K6's `rd` coefficientwise) | D-S1 (`f̄`, `b̄`) |
| D-D2 | `redPt` | reduction of a point over `ℚ̄_p`: integral `x` gives `(x̄, ȳ)`, otherwise `∞` | D-S1 |

**Meaning of "the reduced curve over `F̄_p`":** `C̄` is `yⁿ = f̄` over `k`, with `f̄ = redPoly f`. Its
points are `PtK k` with `onCurveK n f̄`, and its orders are `ordK n f̄` (on `p`-integral elements of the
coordinate ring, reduced coefficientwise). This is D-D1 instantiated, so no separate definitions.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | piece |
|---|---|---|---|
| D-S1 | `specialization` | `goodRed5 p n f gw`, `gcd(n, deg f) = 1`, `b` with `p`-integral coefficients and some `p`-unit coefficient, `P̄` on `C̄`: `ordK n f̄ b̄ P̄ = ∑ᶠ_{P on C over ℚ̄_p, redPt P = P̄} ordK n f b P` | C2 |
| D-S2 | `ordK_bridge` | `f` squarefree (Bézout pair), `gcd(n, deg f) = 1`, `P` on `C` over `ℚ̄_p`: there is a place `v` of `C` with `ordK n f b P = −log val_v(z)` for every nonzero `z = Σ bₖ yᵏ` (`InR C z b`) | C2 (the bridge) |

**Sanity lemmas (proved in the draft; the definitions' evidence):** `ordK_x_sub` (`x − ξ` at an
affine non-branch point: `1`), `ordK_one_aff` (`1`: `0`), `nrmK_y3`, `nrmK_x3` (norms of `y`, `x` on
`y³ = F`: `F`, `x³`), `ordK_x_inf3` (`x` at `∞`: `−3`), `ordK_y_inf3` (`y` at `∞`: `−deg F`),
`ordK_y_branch3` (`y` at a simple root of `F`: `1`), `onCurveK_e31` (`(2, 3)` on `y² = x³ + 1`),
`brK_spec`, `redPt_int`, `redPt_big`, `redPoly_X`.

**Proof sketches** (*our reading*).
- **D-S1.**
  - **(i) One-sided bound at every point of `C̄`.**
    - At an affine non-branch `P̄ = (ξ̄, η̄)`: lift `ξ̄` to a centre `c` over an unramified `𝒪_r` (K6's
      `UnramLift`, generalized to `yⁿ`), and take the branch `Y` over `𝒪_r` (`η̄ ≠ 0`, `n` a unit; the
      roots of unity are in `ℤ_p` since `p ≡ 1 (mod n)`).
    - Then `Σ bₖ(c + t) Yᵏ` has integral coefficients, and its zeros in the disc divide it over `𝒪_r`
      (G5a's `div_on_sheet0` path, ported to K6's `IntSub` API).
    - So the reduction's order is at least the number of zeros on that branch, which is
      `Σ_{P ↦ P̄} ord_P(b)` through D-S2's per-point orders.
    - For `r = 1` (`F_p`-rational `ξ̄`) this is G5a's path over `ℤ_p` directly (C2b).
  - **(ii) Branch points `(ξ̄, 0)`, exactly.**
    - `ordK` is the order at `ξ̄` of `N(b̄) = red(N(b))`, since the determinant commutes with reduction.
    - That order is the number of roots of `N(b)` in the disc around `ξ̄` (Weierstrass preparation; K6's
      `UnramOrd`/`NewtonPoly` style), with `N(b)` primitive because `N(b̄) ≠ 0`.
    - Per `x`-value `r`, `Σ_{P over r} ordK P b = ord_r N(b)`: the sheets at a non-branch `r`, and the
      definition at a branch `r`.
  - **(iii) `∞`, exactly.** `−deg N(b̄)` against the roots of `N(b)` outside the closed disc (Newton
    polygon, K6's `NewtonPoly`), plus `C`'s own `∞`.
  - **(iv) Degree.** Both sides of D-S1 summed over all `P̄` are `0`: a nonzero element of the
    coordinate ring has degree-0 divisor, over `k` and over `𝕂`. So the inequalities in (i) are
    equalities.
- **D-S2.**
  - For an affine `P = (ξ, η)`, `v` is the kernel of evaluation `OC C → 𝕂` at `P`. `OC C` is
    `ℚ[x][y]/(yⁿ − f)` (P3a, `inR_of_regular`).
  - At `η ≠ 0` the place is unramified (`Unram.lean`'s `e_eq_one`), and the order is the branch order
    (P3b's argument over `𝕂` instead of `ℚ_p`).
  - At `η = 0` and at `∞`: one place over `π` (`ξ`'s minimal polynomial) or over `∞`, with `f = 1`, so
    the order is `ord_π N(z)` (P3d's norm).

## Reuse

| from | what | used for |
|---|---|---|
| ADR 0027 K6 | `Unram.lean` (436: `𝒪_r = ℤ_p[θ]`, max norm, Weierstrass preparation), `UnramEv` (212), `UnramDisc` (75): generic over any integral complete local `S ⊂ ℚ̄_p` | C2c, as is |
| ADR 0027 K6 | `UnramLift` (190: lifting points of `C̄` to unramified centres; `n = 2`) | C2c, generalized to `yⁿ` |
| ADR 0027 K6 | `NewtonPoly` (`rd`, Newton polygon), `ResAlgClosed` (`k` algebraically closed), F1's norm route for Weierstrass points | D-D2, C2d/e |
| ADR 0038 G5a | the divisibility path: `Branch`, `Sheets`, `SheetInt`, `PSInt`, `DistProd`, `DivSheet`'s factorization half (about 1,100 lines over `ℤ_p`) | C2b as is; C2c ported to `S` |
| ADR 0038 G5a | P3a (`inR_of_regular`), P3b (`order_on_branch`), P3d (`norm_of_wdiv`), `Unram.e_eq_one` | D-S2 |
| not needed | K6's `UnramOrd`/`UnramPair` (exact counts for `A + B·y`) | the one-sided route makes counts unnecessary away from branch points and `∞` |

## Statement-level controls

All argued: the definitions are not computable, so no `#guard` instance exists.

| statement | hypothesis | control (the statement without it is false) |
|---|---|---|
| D-S1 | `goodRed5` | **only part of it is used by D-S1.** `p ∤ n` (from `p ≡ 1 (mod n)`) makes the branch over `k` exist and be unique. `p`-integral `f` makes `f̄` meaningful (`rd` reads non-integral coefficients as `0`). **`f̄` squarefree and `lc f` a unit are not needed by D-S1 as an order identity.** The norm recipe sums the places above an `x`-value on both sides. Hand check: `y² = x³ + 1` at `p = 3` (`f̄ = (x + 1)³`): `x + 1` gives `2` on both sides, and `y` gives `3` on both sides. They are needed downstream: C4's `ℓ(dĀ) = 1` and the genus on a smooth `C̄`. Kept as the call-site hypothesis (checklist item 2: more general than its use) |
| D-S1 | `gcd(n, deg f) = 1` | likewise not needed by D-S1 as an identity (`−deg N` sums the places at `∞` on both sides); needed by D-S2 (one place at `∞`) and downstream. Kept as the call-site hypothesis |
| D-S2 | `gcd(n, deg f) = 1` | `y² = x⁴ + 1` has two places at `∞`; `ordK` at `∞` (`−deg N`) is their sum, not one place's order (`z = y − x²` vanishes at one of them only). Argued |
| D-S1 | `b` primitive | `b = p·b'`: `b̄ = 0` and the left side is `⊤`; the right side is finite. Argued |
| D-S1 | `b` `p`-integral | `b = b'/p`: `redPoly` reads `rd` of non-integral coefficients as `0`, unrelated to `b`'s orders. Argued |
| D-S2 | Bézout (`f` squarefree) | for `f` with a repeated root, the singular point has two places above it (`y² = x²(x + 1)`), and one `ordK` cannot be both. Argued |
| sanity lemmas | `η ≠ 0`, simple root, `F ≠ 0` | each lemma's hypothesis is necessary for its value (e.g. `ordK_y_branch3` at a double root gives `2`); argued |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

No checker or certificate is added. D-S1 and D-S2 are mathematical statements used inside C5-S1's
proof; their inputs (`f`, `b`, the point) are universally quantified. Nothing is supplied by a
producer.

### 2. Degenerate settings

| setting | result | where |
|---|---|---|
| `b = 0` | `ordK = ⊤`; D-S1 excludes it (primitive) | argued |
| constant `b` | order `0` everywhere | `ordK_one_aff` (affine); at `∞` `N = cⁿ`, `−deg = 0` |
| `n = 1` | `yⁿ = F` is the line; `mulMatK` is `1 × 1`, the norm is `b₀` | out of scope (`superF` needs `n ≥ 2`) |
| `F` constant | genus 0; `gcd(n, 0) = n ≠ 1` | out of scope |
| characteristic `p` | the recipe needs `n ≠ 0` in `K` for the branch's uniqueness | `p ∤ n` from `p ≡ 1 (mod n)` |
| non-integral points | reduce to `∞` | `redPt_big` |

### 3. Honest-input controls

No reject exits (no checker). The sanity lemmas give honest values for honest inputs.

### 4. No unstated signatures

D-S1, D-S2 and the sanity lemmas are stated. Internal pieces (C2a–C2f) are fixed at build; none
involves a new signed-off definition (C2-T6).

### 5. Path coverage

C5-S1's non-torsion path: T20′ (prime), C3 (`m`), C1 (`X`), **D-S2 + D-S1 (`X̄ ∼ m·D̄`)**, C4
(`Ē = dĀ`), C4-S1 with `rep` (the certificate). C2 is used once, in that chain. No end-to-end test
exists (C5 is not built).

### 6. Stand-ins

None: no tests use hand-supplied stage outputs.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the reduction of a principal divisor not the divisor of the reduction | `specialization` |
| the recipe's order not the place's order (C4/C5 read places) | `ordK_bridge` |
| the order recipe wrong at an ordinary point | `ordK_x_sub`, `ordK_one_aff` |
| the order recipe wrong at a branch point | `ordK_y_branch3`, `nrmK_y3` |
| the order recipe wrong at `∞` | `ordK_x_inf3`, `ordK_y_inf3`, `nrmK_x3` |
| the reduction of points or polynomials wrong | `redPt_int`, `redPt_big`, `redPoly_X` |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr38d/mutants.json` (copied to `notes/decisions/0038D-mutants.json`). The definitions
are not computable, so there are no `#guard` mutants; **11 `prop_mutants`** (proofs on: the sanity
lemmas must break). Command (in `~/scratch/wt-g5c`, nice 19, no lock):
`python3 scripts/mutate_common.py ~/scratch/adr38d/mutants.json --root ~/scratch/wt-g5c --strict-listings`.
Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
P1 mulMatK F on the other side: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 ordK at infinity without the sign: 0 #guard failures, 2 other errors -> caught (proofs on)
P3 ordK branch point read at 0: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 ordK the branch test inverted: 0 #guard failures, 3 other errors -> caught (proofs on)
P5 shiftK at −ξ: 0 #guard failures, 2 other errors -> caught (proofs on)
P6 ofENat shifted: 0 #guard failures, 3 other errors -> caught (proofs on)
P7 redPt strict: 0 #guard failures, 2 other errors -> caught (proofs on)
P8 redPt big points kept: 0 #guard failures, 1 other errors -> caught (proofs on)
P9 redPoly degree shifted: 0 #guard failures, 1 other errors -> caught (proofs on)
P10 onCurveK without the power: 0 #guard failures, 1 other errors -> caught (proofs on)
P11 brK without Y(0) = η: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 11 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

### 9. Corpus reach

None claimed.

### 10. Non-vacuity

- D-S1's hypotheses hold on ADR 0038's test curves: `C_g5f` at `p = 7` (`goodRed5` guarded in
  `Test/Adr38Tests.lean`), `gcd(3, 4) = 1`, `b = 1`.
- D-S2's on any curve point, e.g. `onCurveK_e31`.

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

The mutants change one clause each (a sign, an index, an evaluation point, a strict/non-strict
comparison), and each breaks a sanity lemma whose statement is a specific value.

### 13. `ImplSound` and `ImplDecides`

No implementation changes. C2 serves C5-S1's proof (completeness for the enumeration producer), not
an implementation.

### 14. Statement check in CI

At milestone 2's merge, `Test/Adr38Statements.lean` adds D-S1 and D-S2, with negative controls in
`scripts/test_adr38_statements.py`. That is trust base: proposed for sign-off with the build.

## Estimate (milestone 2)

Calibration from milestone 1 (amendment C, "Milestone 1 built"; the re-projection):
- 0.65× the raw midpoint for reuse and composition rows;
- 0.9× for new infrastructure;
- ×2 planning only for assembly.

| piece | content | kind | raw | planning |
|---|---|---|---|---|
| C2a | D-D1/D-D2 in `Risch/`, the sanity lemmas, the recipe's basic facts (branch uniqueness, multiplicativity, the norm per `x`-value) | new | 700–1,500 | 700–1,500 |
| C2-br | D-S2, the bridge (P3a/P3b/P3d, `e_eq_one` over `𝕂`) | reuse | 500–1,100 | 500–1,100 |
| C2d/e | branch points and `∞` through norms (exact) | reuse (K6 F1, `NewtonPoly`) | 400–1,000 | 400–1,000 |
| C2b | one-sided bound at `F_p`-rational non-branch points | reuse (G5a over `ℤ_p`) | 300–700 | 300–700 |
| C2c | one-sided bound at unramified centres (`𝒪_r`) | port + new | 800–1,800 | 800–1,800 |
| C2f | D-S1's assembly (bound everywhere plus degree 0) | composition | 500–1,100 | 1,000–2,200 |
| **total** | | | **3,200–7,200** | **3,700–8,300** |

G5c after milestone 2 (from the re-projection): C1, C3, C4, C5 at 4,900–10,300 planning.

## Stop triggers (milestone 2)

ADR 0038's T1–T10 and amendment C's C-T1–C-T5 apply. In addition (the spike's six, signed off):
- **C2-T1:** C2c exceeds 4,000 lines.
- **C2-T2:** a need for Mathlib's unramified-extension theory beyond K6's `Unram`.
- **C2-T3:** the norm argument at branch points or `∞` needs more than the one-place (ramification)
  count.
- **C2-T4:** the one-sided route fails at some kind of point, so the exact count (`UnramOrd`) is needed.
- **C2-T5:** C2 exceeds 1.5× its upper estimate, cumulative.
- **C2-T6:** a new definition beyond D-D1/D-D2.

## Open questions for the lead

**Answered by the lead (2026-11-18; verbatim in §The lead's decisions).** Resolutions:

1. **Kept:** D-S2 is in milestone 2, with its +500–1,100 in the estimate.
2. **`ordK` refuses at `∞` when `gcd(n, deg F) ≠ 1`.** This changes D-D1's `ordK` (the `none` case):
   it is a definition change, so it is made in draft v2, after the review, whose findings may settle
   the form (an `Option`-valued `ordK`, or `ordK` on a subtype of `(n, F)` with `gcd = 1`). Draft v1
   (Appendix A, the version under review) is unchanged. D-S1/D-S2 keep their `gcd` hypothesis either
   way.
3. **Kept:** D-S1 keeps the call-site hypotheses (`goodRed5`, `gcd`). The weaker form is recorded below
   as an **unverified conjecture, not a statement**: nothing is built on it and it is not in the
   statement check.
   - *Conjecture D-C1 (unverified).* D-S1's identity holds with only `p ∤ n` and `F` `p`-integral in
     place of `goodRed5` and `gcd(n, deg F) = 1`. Evidence: the hand check at `p = 3` on
     `y² = x³ + 1` (§Statement-level controls); no proof and no machine check.

The questions as posed in draft v1:

1. **D-S2 in this milestone.** The bridge was not in the spike's estimate (+500–1,100). It is needed
   by C4/C5, and it is cheapest next to C2's other pieces. Keep it here?
2. **The recipe at `∞`** assumes one place (`gcd(n, deg F) = 1`), which `ordK`'s definition does not
   check. Alternatively `ordK` could return `⊤`/`none` when `gcd ≠ 1`. As drafted, D-S1/D-S2 carry the
   `gcd` hypothesis instead.
3. **D-S1's generality.** As an order identity, D-S1 appears to need only `p ∤ n` and `p`-integrality,
   not `f̄` squarefree, `lc f` a unit or `gcd = 1`: the norm recipe sums the places above an
   `x`-value on both sides (hand check at `p = 3` on `y² = x³ + 1`, §Statement-level controls). The
   draft keeps `goodRed5` and `gcd` (the call site's). Keep them, or state D-S1 with the weaker
   hypotheses (a stronger, not yet checked statement)?

## Commands run (2026-11-18)

All in `~/scratch/wt-g5c` (branch `g5c-m1`, milestone 1 built; it has `Risch.G5.PrinComplete`), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38d/chk.lean`, `chk2.lean` | `Matrix.det_fin_three`, `Matrix.det_fin_two`, `PowerSeries.order_X`, `PowerSeries.order_mul`, `finsum`, `PadicAlgCl`, `Polynomial.rootMultiplicity`, `Polynomial.taylor_coeff_zero`, `Polynomial.taylor_coeff_one`, `Polynomial.taylor_apply`, `Polynomial.sum_X_index`, `Risch.JacK.rd_coe` exist (`Polynomial.coe_comp`, `Polynomial.coeff_coe` do not, and are not used as names) |
| `lake env lean ~/scratch/adr38d/Draft.lean` | compiles; 2 `sorry` warnings (D-S1, D-S2), no other message; every sanity lemma proved; 2.5 s, 4.1 GB |
| `python3 scripts/mutate_common.py ~/scratch/adr38d/mutants.json --root ~/scratch/wt-g5c --strict-listings` | 11 caught (proofs on), 0 survivors, 0 stale; exit 0 (§8) |
| `python3 scripts/check_failure_sites.py notes/decisions/0038-amendment-D-specialization.md --section "7. Failure-site" --draft ~/scratch/adr38d/Draft.lean --root ~/scratch/wt-g5c` | `failure-site check passed (6 rows, …)`, exit 0 |
| `git show origin/main:Risch/JacK/…` (`Unram*`, `NewtonPoly`, `MumOrd`, `MumDiv`, `ResAlgClosed`), `~/scratch/adr27/BUILD-PLAN.md` | the K6 layer's scope (§Reuse); K6's norm route at Weierstrass points ("`ord_W = ord_a N`") |
| hand computation, `y² = x³ + 1` at `p = 3` | D-S1's identity holds at the non-reduced point `(−1, 0)` for `x + 1` (`2 = 2`) and `y` (`3 = 3`): the basis of Open question 3 |


## Appendix A: the Lean draft (`~/scratch/adr38d/Draft.lean`, verbatim; draft v1)

```lean
import Risch.G5.PrinComplete
import Risch.JacK.NewtonPoly

/-!
# ADR 0038 amendment D (draft v1): G5c milestone 2, specialization (C2)

One recipe for orders on `yⁿ = F` over a field `K` (D-D1), used twice: over `k = 𝓀[ℚ̄_p]` for the
reduced curve `C̄`, and over `𝕂 = ℚ̄_p` for `C`'s points (D-D2). An element is `Σ bₖ(x) yᵏ`.
* at an affine point `(ξ, η)` with `η ≠ 0`: the `t`-order of `Σ bₖ(ξ + t) Yᵏ`, `Y` the branch
  (`Yⁿ = F(ξ + t)`, `Y(0) = η`);
* at a branch point `(ξ, 0)`: the order at `ξ` of the norm `N(Σ bₖ yᵏ) = det` of multiplication
  (one place above `ξ`, totally ramified, when `F` is squarefree and `n ≠ 0` in `K`);
* at `∞`: `−deg N` (one place, when `gcd(n, deg F) = 1`).
C2 (D-S1): at a good prime, the order of the reduction at a point of `C̄` is the sum of the orders at
the points of `C` over `ℚ̄_p` that reduce to it. D-S2 ties the recipe to `C`'s places.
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
/-- **D-D1.** The order of `Σ bₖ yᵏ` at a point (`⊤` for the zero element). -/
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

/-- **D-D2.** The reduction of a polynomial with `p`-integral coefficients (`rd` coefficientwise;
`rd` is `0` off `𝒪[𝕂]`). -/
noncomputable def redPoly (P : Polynomial ℚ) : (𝓀[𝕂])[X] :=
  P.sum fun i a => C (Risch.JacK.rd (algebraMap ℚ 𝕂 a)) * X ^ i

/-- **D-D2.** The reduction of a point of `C` over `𝕂`: an integral `x` gives `(x̄, ȳ)`, otherwise `∞`. -/
noncomputable def redPt : PtK 𝕂 → PtK 𝓀[𝕂]
  | some (ξ, η) => if ‖ξ‖ ≤ 1 then some (Risch.JacK.rd ξ, Risch.JacK.rd η) else none
  | none => none

end Padic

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

/-- **D-S2 (the bridge).** Each point of `C` over `ℚ̄_p` lies on a place of `C`, and the recipe's
order there is that place's order, for every nonzero `z = Σ bₖ yᵏ`. -/
theorem ordK_bridge (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hgw : gw.s * f + gw.t * CompPoly.CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1)
    (P : PtK 𝕂) (hP : onCurveK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) P) :
    ∃ v : Risch.GC.Place C, ∀ (z : Risch.GC.FF C) (b : Fin C.n → Polynomial ℚ), InR C z b → z ≠ 0 →
      ordK C.n (toKK (p := p) (CompPoly.CPolynomial.toPoly f)) (fun k => toKK (p := p) (b k)) P =
        ((-(WithZero.log (Risch.GC.Place.val C v z)) : ℤ) : WithTop ℤ) := by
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

/-- `x` reduces to `x`. -/
lemma redPoly_X : redPoly (p := p) (X : Polynomial ℚ) = X := by
  have h0 : Risch.JacK.rd (0 : 𝕂) = 0 := by
    have := Risch.JacK.rd_coe (p := p) 0; simpa using this
  have h1 : Risch.JacK.rd (1 : 𝕂) = 1 := by
    have := Risch.JacK.rd_coe (p := p) 1; simpa using this
  rw [redPoly, Polynomial.sum_X_index (by simp [h0])]
  simp [h1]

end SanityPadic

end Risch.G5
```

## Appendix B: the tests

The definitions are not computable (`ℚ̄_p`, `𝓀[ℚ̄_p]`), so there is no `#guard` file. The evidence is
the sanity lemmas inside the draft (Appendix A, §Sanity), which the proofs-on mutants must break.
`~/scratch/adr38d/Tests.lean` is a placeholder comment for the harness.
