# Known debt 45: where C2's place producer spends its time, and proposed fixes (scoping, 2026-12-15)

Read-only scoping of known-debt 45 (ADR 0065 C2: the place producer `fibreC2`, which runs M4's `fibreP` on the
θ-model and transports the result; §12, progress 5 measured 19–77 s per singular fibre over `x`). No file under
`Risch/` was changed. Every number below is interpreted (`#eval` under `lake env lean -DautoImplicit=false`), run as
a light job (`scripts/heavy_run.sh --light scripts/capped.sh 16384 -- …`, at most two at once).

**The build used.** The runs read `~/scratch/wt-adr65amC`'s build: `main` `4d7bfab8` plus ADR 0065 amendment C (C1's
chain fix), so C1's bases cost under a second instead of minutes. The C2 and M4 code is identical to `main`'s, and
nothing in that worktree was rebuilt while the runs read it (rule 21). The host was shared with other work, and from
about 18:10 UTC with amendment C's gate; ratios were always measured inside one process.

Scratch files: `~/scratch/debt45/` (harness `Prof.lean`, which copies `fibreC2`'s body with a timer per stage and
calls the library for each stage; drivers `run1`–`run7.lean`; output `live.log`).

## 1. Summary

- **Fibres over linear factors** (the "19–77 s" of §12): **85–95 % of the time is M4's place producer `placeQP`**, at
  the precision `N = NC + 1` that `fibreC2` passes. The transport (`placeTr`) takes 0.1–0.9 s per place. The checker
  (`checkFibreK`), unchanged here, takes 0.3–8 s, and falls with `N` too.
- **Two independent causes, each with a fix that leaves the checker and the certificate format unchanged:**
  - **The precision is `n` times what the transport needs, where it needs only the fibre's largest `e`.**
    `fibreC2` takes `NC = n·(deg normFyE + deg denExcept) + 3`. The transport lemma (`checkFibreK_fibreTr`, hypothesis
    `hNC`) asks only `e·(deg normFyE + deg denExcept) + 3 ≤ NC` for each place. With the fibre's `e_max`, every fibre
    tested still passes the real `checkFibreK`, and the time falls **10× (tacnode), 22× (triple point), 5×
    (two-level, `e = 2`)** (§3).
  - **`liftYs` recomputes `F(x(t), Y)` from scratch for every new coefficient, in all `Z`-degrees, and re-expands
    every `lowᵢ(x(t))` each time.** A Horner evaluation of the `Z⁰` part with the `lowᵢ(x(t))` computed once gives
    **identical coefficients, 11–18× faster** (§3).
- **Fibres over factors of degree ≥ 2** (M4's number-field path) have a third cost. On the nodal quartic, the
  discriminant factors as degree 10 × degree 1. On the degree-10 fibre:
  - the residue data of a degree-2 factor (`resNF`) takes **108 s**, about 100 s of it in `alphaIn` (a gcd over the
    degree-20 field `ℚ(θ)`, whose outputs have 1,371-bit coefficients);
  - then `placeP` modulo the degree-20 `μ` at `N = 56` did not finish in over 20 minutes (§2.3).

  This is the cost known-debt 45 recorded on the PARI prototype (everything written in one `K[z]/(μ)` of degree
  `f·deg π`), now located in the Lean producer.

## 2. Profiles

### 2.1 One fibre over `x` (linear `π`), stage by stage

Library precision (`NC + 1`). Times in ms:

| curve, fibre over `x` | places `(deg g, e)` | `NC` | θ search, `normFyE`, θ-curve, factoring | `placeQP` (each place) | `placeTr` (each) | `checkFibreK` | total |
|---|---|---|---|---|---|---|---|
| tacnode `y⁴ + y² − x⁴` | (1,1), (1,1), (2,1) | 59 | 191 | 8,535 / 8,272 / 9,171 | ~390 | 1,716 | 29,304 |
| triple point `y⁴ + y³ − x³ + x⁴` | (1,1), (1,1), (2,1) | 63 | — | 17,901 / 19,208 / 24,398 | 600–818 | 5,077 | 70,461 |
| two-level `(y² − x³)² − x⁷` | (1,2), (1,2) | 123 | — | 84,278 / 72,148 | ~890 | 7,929 | 167,140 |

The triple-point and two-level runs shared the host with amendment C's gate, so they are slower than §12's 35 s
and 77 s; the ratios in §3 come from the same process. The θ-curve's coefficients are small (deg ≤ 12, ≤ 7 bits);
the expansions' coefficients grow with the precision (tacnode: 70 bits at 60 terms; two-level: 346 bits at 124).

**How `placeQP` scales with `N`** (tacnode, one place): 0.36 s at `N = 15`, 2.1 s at 30, 8.7 s at 60, so about
`N^2.2–2.5`. The algorithm alone is `O(n³·N³)` ring operations (below), partly offset at small `N` by small
coefficients.

**Why.** `ysP` lifts one coefficient at a time (`liftYs`): `Y_L = −[t^{L+e−1}] F(x, Y mod t^L)·dinv`. Each step calls
`coefF`, which builds `PlaceWK.G C (preW …) (j + 1)`:
- `G` is `F(x(t), Σ ysᵢ tⁱ + t^N·Z)` as a truncated series that is also a polynomial in `Z`, with every `Yⁱ` formed
  by repeated `zmul` (bivariate);
- it re-evaluates every `lowᵢ(x(t))` (`sevalQ`);
- and `coefF` then keeps only `zget … 0`, the `Z⁰` part.

So each new coefficient costs `O(n³·j²)` operations modulo `μ`, where a Horner evaluation of the `Z⁰` part with
cached `lowᵢ(x(t))` costs `O(n·j²)`.

### 2.2 A whole support (`supportC2`), per fibre

Tacnode `y⁴ + y² − x⁴` (discriminant factors of degree 2, 2, 1), times in ms:

| stage | time | places `(e, deg μ, #ys)` |
|---|---|---|
| C1 `finite` on `C`, on `C.atInf` (amendment C build) | 297, 207 | |
| fibre over a degree-2 factor (number-field path) | 14,961 + `checkFibreK` 1,337 | (2, 4, 59) |
| fibre over the other degree-2 factor | 16,082 + 1,219 | (2, 4, 59) |
| fibre over `x` | 34,943 + 1,923 | (1,1,59), (1,1,59), (1,2,59) |
| fibre at infinity | 7,500 + 725 | (1,1,35), (1,1,35), (1,2,35) |

Total about 78 s (§12: 63 s on a quieter host). Every fibre carries `n·(…)`-sized precision, including the
ramified fibres over the degree-2 factors (`e = 2`, so `e_max` would roughly halve `N` there).

### 2.3 The number-field path: the nodal quartic's degree-10 fibre

`y⁴ + x³y + 2x⁴ + 3y² − 3x² + x³` (§10.9a): the discriminant factors as degree 10 × degree 1. Over the degree-10 `π`
(`NC = 55`), times in ms:

| stage | time | result |
|---|---|---|
| θ search, `normFyE`, θ-curve | 5, 87, 75 | |
| factor `F(α, Y)` over `ℚ(α)` (degree 10) | 8,595 | factors (2, e 1), (1, e 2) |
| `resNF` of the degree-2 factor | 108,094 | `μ` of degree 20 |
| — `findShift` | 295 | `s = 0` |
| — `normQ` (the degree-20 `μ`) | 106 | 118-bit coefficients |
| — `zcertOf μ` (irreducibility certificate) | 7,221 | |
| — `checkIrrZ μ` | 84 | true |
| — the rest: `resAB` (`alphaIn`, a gcd over `ℚ(θ)`, degree 20) | ≈ 100,000 | `α = A(θ)`, `y(0) = B(θ)` with 1,371-bit coefficients |
| `placeP` modulo the degree-20 `μ` at `N = 56` | **not finished** (stopped at the run's limit; > 20 min) | |

The library's whole `supportC2` on this curve did not finish its degree-10 fibre within 33 minutes either (stopped).
Before amendment C, its C1 bases alone took more than 20 minutes.

## 3. Measured fixes

**G1: precision from the fibre's largest `e`.** `NC = e_max·(deg normFyE + deg denExcept) + 3`, where `e_max` is the
largest multiplicity among the θ-fibre's factors (`factorQ`'s second components). The places come out exactly as M4
produces them, only shorter. The real `checkFibreK` accepts every fibre (§1's build):

| fibre over `x` | `NC` now → G1 | total now → G1 | speed-up |
|---|---|---|---|
| tacnode (`e_max = 1`) | 59 → 17 | 29.3 s → 2.8 s | 10× |
| triple point (`e_max = 1`) | 63 → 18 | 70.5 s → 3.2 s | 22× |
| two-level (`e_max = 2`) | 123 → 63 | 167 s → 33.7 s | 5× |

`checkFibreK` falls with it: 1.7 s → 0.29 s on the tacnode, and 7.9 s → 3.8 s on the two-level curve.

**G2: Horner `coefF` with cached `lowᵢ(x(t))`** (`H.lean`). `coefFH` evaluates `F(x, Y) = (…(Y + a_{n−1}(x))·Y + …)
+ a₀(x)` with `smul'`/`sadd` truncated at `j + 1`, then reduces by `μ`. The `aᵢ(x(t))` are computed once, at the
largest precision, and read as prefixes. `liftYsH` and `ysPH` are `liftYs` and `ysP` with it. Compared with the
library's `ysP` on the same inputs:

| place | library `ysP` | `ysPH` | equal |
|---|---|---|---|
| tacnode, `e = 1`, `N = 60` (two places) | 11,201 / 9,708 ms | 607 / 630 ms | true, true |
| two-level, `e = 2`, `N = 64` (two places) | 11,527 / 9,522 ms | 1,001 / 633 ms | true, true |

G1 and G2 act on different factors (how many coefficients, and the cost of each), so they combine. On the tacnode's
fibre over `x` the combination should bring 29 s to well under a second for `placeQP` (a projection; not measured
together).

## 4. Proposed fixes, with sizes

None changes the checker, the certificate format (`PlaceWK`, D-C2-3) or a signed statement. Lines are new or changed
Lean lines, proofs included, estimated from the code they touch. Files: `Risch/GC/C2/` (the general-curves session's)
and M4's `Risch/AlgC/M4/P6/` (ADR 0062). This note only proposes.

| fix | kind | what changes | measured effect | est. size |
|---|---|---|---|---|
| **G1** precision from `e_max` | producer (C2) | `fibreC2`: `NC` from the θ-fibre's largest `e`, not `n`. `checkFibre_fibreC2`: `hNC` from `w.e ≤ e_max`, a lemma that each of `fibreP`'s places has the `e` of its factor (both paths: `placeQP`/`placeNFP` take `e := ge.2`). The factoring is done twice, cheap except on the number-field path (8.6 s on degree 10); a variant of `fibreP` that returns its factors avoids that | 5–22× per fibre; the checker 2–6× faster | 80–180 (+60–120 for factoring once) |
| **G1′** per-place precision | producer (C2 and M4) | `N` per place from its own `e` (`fibreTr` and `fibreP` taking `N` as a function of `e`; M4's `fibreP_ys` generalized) | on fibres mixing `e = 1` and `e ≥ 2` places only | 150–300 |
| **G2** Horner `coefF`, cached `aᵢ(x(t))` | `@[csimp]` on M4's `ysP` (or `liftYs`), **guarded by `μ` monic** | `ysPH` as in §3. The equality holds when `μ` is monic: then `nred` is the canonical remainder, and both sides are remainders of congruent polynomials. For non-monic `μ`, CompPoly's `%` scales by `lc(μ)⁻¹`, so unconditional equality is not available: `ysP' := if μ monic then ysPH else ysP`, proved equal to `ysP` | 11–18× on each place's coefficients, identical output | 200–400 |
| **G2′** incremental lift | producer (M4) | keep `F(x, Y mod tᴸ)`'s partial products across steps (each new coefficient changes only higher terms): `O(n·N²)` in total instead of `O(n·N³)`. Proved equal like G2 | not measured | 300–600 |
| **G3** residue data on the number-field path | producer (M4's `resNF`/`resAB`) | compute `α ∈ ℚ(θ)` from the first subresultant of `π(X)` and `g(θ − sX, X)` over `ℚ[z]` (`α = −S₁,₀/S₁,₁ mod μ`) instead of a gcd over the degree-20 field `ℚ(θ)`. The witness (`α`, `y(0)` as polynomials in `θ`) is unchanged and still checked by `checkPlaceK` | `alphaIn` ≈ 100 s of the 108 s `resNF` | 200–400 |
| **G4** coefficient size of the residue generator | producer, research | a `polredbest`-style choice of `θ` (smaller `μ`): needs lattice reduction, which the library lacks | `μ`'s coefficients enter every operation of `placeP` modulo `μ` | 1,000+ (not recommended now) |
| **G5** CompPoly division | `@[csimp]` | known-debt 44's F4 (`nred` is CompPoly's `%`; 43× on division). It matters most for the degree-20 `μ` | not measured here | (as F4: 150–300) |

**Recommendation.** G1 first (80–180 lines, C2 only, proof change small). Then G2 (200–400, in M4's file; the
monic guard is the main cost). Together they should bring the fibres over linear factors (§12's 19–77 s) to about a
second each (a projection). The number-field path needs G3, then G2 and G1 there. Whether G1 + G2 + G3 make the
nodal quartic's degree-10 fibre practical was not measured: `placeP` modulo a degree-20 `μ` at G1's `N = 32` is the
open measurement.

## 5. Open measurements

- G1 + G2 together, end to end through `supportC2` (projected above).
- The number-field fibre with G1's precision (`N = 2·14 + 4 = 32` on the nodal quartic's degree-10 fibre) and G2.
- G3's subresultant route: a prototype.
- The fibre at infinity (`N = 35` on the tacnode) under G1.
