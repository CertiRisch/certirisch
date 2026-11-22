# Non-torsion over ℚ(x) by specialization: spike report (ARCHITECTURE.md decision 3)

> **Scratch only** (2026-11-15). Python prototypes in `~/scratch/arch/spec/`, with no change to the
> library. Copied to branch `spike/integrator-architecture` under
> `notes/research/integrator-architecture/spec/`. *Our reading* marks this spike's interpretation;
> *unverified* marks a citation not checked against a source.

## 1. Bottom line

1. **The certificate works on every family tried, and its checker rejects every forgery tried.**
   - The certificate is `(x₀, p, m)`. The checker recomputes all problem data from the curve and
     the point (rule 9c) and uses exact arithmetic only.
   - Results:
     - two generically non-torsion families are certified (FA, FB);
     - the generically 3-torsion family (FT) gets no certificate: 780 `(x₀, p, m)` rejected, and
       its `yes` witness `n = 3` checks over ℚ(x);
     - 20 forgeries and perturbations are rejected, including a bad-fibre forgery that passes the
       valuation test (§4).
   - `run_all.py`, exit 0, `ALL OK`.
2. **Specialization does fail, as expected, but only at finitely many rational `x₀`, and they can
   be computed.**
   - FA (`y² = t³ − t + x²`, `Q = (1, x)`): `Q₀` is torsion only at `x₀ = 0` (order 2).
   - FB (`y² = t³ + (x−1)t + x²`, `Q = (0, x)`): only at `x₀ = −1, 0, 1` (orders 4, 2, 3).
   - Both lists are exact: `torsion_fibres.py` finds them as the rational roots of the
     denominators of `t(nQ)` for `n ≤ 12`, and they match the producer's survey of all 23 `x₀`
     of height ≤ 4.
3. **The first non-elementary case with an `x`-dependent residue divisor is N1.**
   - `θ = eˣ`, curve `y² = θ³ − θ + x²`.
   - Integrand: **`∫ x·eˣ / (2(eˣ − 1)·√(e^{3x} − eˣ + x²)) dx`**.
   - Its residue analogues τ are the constants `±½`, at the places `(θ, y) = (1, ±x)`, which
     depend on `x`. The divisor class is `2Q`, `Q = (1, x)`, certified non-torsion at `x₀ = −2`,
     `p = 3`, `m = 7`.
   - So it is **not elementary by Bronstein 1990, Props 2.13/2.24**, *as argued here, not proved*
     (§5).
   - Its **elementary twin N2**, on `y² = (θ−1)³ + x²`, has the same residues at a 3-torsion `Q`.
     It integrates to `(1/6)·log((y − x)/(y + x))`, checked at two points to 160 digits, with a
     negative control.
4. **New finding: genus 1 with a point over ℚ(x) becomes a decision procedure** (*our reading*;
   its termination proof needs Mazur).
   - Dovetail the two semi-decisions:
     - a specialization certificate for non-torsion;
     - a torsion witness `n` with `nQ = O` checked over ℚ(x).
   - **Soundness needs only lemma S** (specialization is a homomorphism at good fibres). S is
     the one new lemma S5 must prove; it is not proved here.
   - **Termination:** if `Q` is non-torsion, then for each `n` only finitely many `x₀` have
     `nQ₀ = O` (a nonzero rational function vanishes there). Over ℚ every torsion order is ≤ 12
     (Mazur 1977; *unverified*, not in `sources/`). So all but finitely many `x₀` give a
     non-torsion `Q₀`, and ADR 0020's `(p, m)` then always exists (any odd `p` of good reduction,
     with `m` the order mod `p`).
   - A Lean **totality** statement would need Mazur, or an alternative. Soundness does not.
   - **Genus ≥ 2 has no uniform torsion bound in dimension ≥ 2** (an open conjecture, as far as
     we know; *unverified*). There the residual `unknown` stays, like ADR 0023's bounded search,
     unless Silverman's specialization theorem (*unverified*) is used for termination.

## 2. The certificate

- **Problem data,** computed by the run (rule 9c): `E_x : y² = t³ + a(x)t + b(x)`, `a, b ∈ ℚ[x]`,
  and a point `Q = (t_Q, y_Q) ∈ ℚ(x)²` (from the residue divisor).
- **Witness:** `(x₀ = num/den, p, m)`.
- **Checks** (`speccert.check`):
  1. `Q ∈ E` over ℚ(x) (exact, `cancel`);
  2. `p` an odd prime, `m ≥ 1`, `den ≠ 0`;
  3. **good fibre:** `4a³ + 27b² ≠ 0` at `x₀`;
  4. **`Q` specializes:** the denominators of `Q`'s canonical (cancelled) form are nonzero at
     `x₀`;
  5. `E₀` is `p`-integral;
  6. `R = m·Q₀ ≠ O` with `v_p(t(R)) < 0`.
- **Conclusion chain:**
  - (6) with ADR 0020's `kernel_torsion_free` (proved in Lean; `E₁(ℚ_p)` torsion-free for odd
    `p`) gives `Q₀` non-torsion;
  - **lemma S** (specialization `E(ℚ(x)‾) → E₀(ℚ‾)` is a homomorphism at good fibres where `Q`
    specializes; *our reading*, to be proved) gives `Q` non-torsion.
- **What S needs, in Lean terms** (*our reading*):
  - the place `x = x₀` of `ℚ(x)`;
  - the Gauss extension to `K = ℚ(x)(t, y)`, whose residue field is the function field of `E₀`
    (irreducible because the fibre is good);
  - "the reduction of a principal divisor is principal": scale `g` by a power of `x − x₀`, then
    reduce.

  For genus 1 with points (not general divisors), the chord-and-tangent formulas specialize
  directly. That is a cheaper route: `nQ = O` over ℚ(x) implies `nQ₀ = O` because the addition
  formulas commute with evaluation where no denominator vanishes. That last condition needs care
  along the way: an intermediate multiple can hit a vanishing denominator at `x₀` even when `Q`
  specializes. Use the projective formulas.

## 3. The families and the failure survey (`run_all.out`, `torsion_fibres.out`)

| family | `Q` | over ℚ(x) | rational `x₀` where `Q₀` is torsion | certificate found |
|---|---|---|---|---|
| FA `y² = t³ − t + x²` | `(1, x)` | non-torsion (no `n ≤ 12`; certified) | `0` (order 2) | `(−4, 1, 3, 7)`; 22 of 23 `x₀` |
| FB `y² = t³ + (x−1)t + x²` | `(0, x)` | non-torsion | `−1` (4), `0` (2), `1` (3) | `(−4, 1, 3, 4)`; 20 of 23 |
| FT `y² = t³ + x²` | `(0, x)` | **3-torsion** (`yes` witness `n = 3`) | every good `x₀`, order exactly 3 | none (negative control) |
| FBAD `y² = t³ + (x−14)t + 16` | `(0, 4)` | non-torsion | — (bad fibre at `x₀ = 2`) | at other `x₀` |
| FA2 | `2Q` of FA | non-torsion | — (does not specialize at `x₀ = 0`) | at other `x₀` |

- **FT is consistent with injectivity on torsion in residue characteristic 0** (Bronstein Prop.
  1.17's analogue; unproved here): every admissible `x₀` gives order exactly 3, never 1.
- **The failures are of the kind Masser–Zannier study** (a generically non-torsion point that is
  torsion at special parameter values; their Thm 1.1, p.229). Over ℚ there are finitely many
  (point 4 above), and they are found exactly.

## 4. Controls (rule 9, 9b)

- **Honest inputs accepted:**
  - FA's certificate;
  - FANC, `Q` written non-canonically as `((x−1)/(x−1), x(x−1)/(x−1))`. It is accepted at
    `x₀ = 1`, where the uncancelled denominator vanishes, because the checker cancels first.
- **Rejected, each with its reason printed:**
  - **torsion fibres:** FA at `x₀ = 0` and FB at `x₀ = 1`, all 354 `(p, m)` each;
  - **generic torsion:** FT, all 780 `(x₀, p, m)`; FA's valid certificate presented for FT;
  - **degenerate data (adversarial):** FBAD at its singular fibre `x₀ = 2`, with a `(p, m)` =
    `(3, 3)` that *passes the valuation test alone*. 25 such pairs exist, so a checker without
    the good-fibre check would accept;
  - **non-specializing point:** FA2 at `x₀ = 0`;
  - **inconsistent problem data:** `Q` off the curve (FOFF);
  - **`p = 2`, `9`, `15`,** each chosen so that the valuation condition holds at 2 or 3;
  - **`m = 0`, `m < 0`, `m + 1`** (an honest perturbation: `m·Q₀` becomes `p`-integral);
  - **`x₀` with denominator 0,** a malformed tuple, a non-integer field.
- **Each forgery is a permanent test** in `run_all.py`.

## 5. N1 and N2: the `x`-dependent residue divisor (`nonelem.py`, `nonelem.out`)

- **The tower:** `k = ℚ(x)`, `θ = eˣ` (`θ′ = θ`), `K = k(θ)[y]/(y² − P)`, with
  `y′ = D(P)/(2y)`, where `D(P) = ∂ₓP + θ·∂_θP`.
- **Bronstein's residue analogue** (Def. 2.3, p.135, as quoted in `algebraic-case-bronstein-1990.md`):
  `τ_p(f)` is the value at `p` of `f·P_p/D(P_p)`.
  - Over `θ = 1`: `P_p = θ − 1` and `D(θ − 1) = θ`. So `τ = x/(2y)` at `y = ±x`, i.e. `±½`.
  - These are **constants**, so Prop. 2.9's necessary condition (p.138) passes and the decision
    falls to torsion.
  - The places themselves depend on `x`.
- **Other places** (*our reading*; the script checks only the denominator's θ-degree):
  - the branch points `y = 0` give `τ = 0` (a simple pole in `y` against a double zero of `P_p`);
  - at the special place `θ = 0`, N1's integrand vanishes;
  - at `θ = ∞`, it is `O(θ^{−3/2})`.
- **N1's divisor** is `½[(Q) − (−Q)]`, with class `2Q`, which is non-torsion by the certificate.
  Bronstein Prop. 2.13 (p.142: "If one of them is of infinite order then f has no elementary
  integral"), in its exp-case form Prop. 2.24 (pp.154–155), then says N1 is not elementary.
- **Caveats** (why this is "argued", not "proved"):
  - (i) the exp case's special-place τ's (Def. 2.21, p.153) are taken as zero because the
    integrand has no pole and vanishes at `θ = 0`. That is our reading of Def. 2.21, not checked
    against the page;
  - (ii) Prop. 2.24's extra assumption on `η = x` (p.153, "η not a linear combination of
    logarithms") is not checked;
  - (iii) lemma S;
  - (iv) Bronstein's standing normalizations (integral basis normal at ∞; `k` algebraically closed
    in `K`) were not verified for this curve.

  The proof is S5's first task, and N1 is its first `notElementary` test.
- **N2** (`y² = (θ−1)³ + x²`, `Q = (1, x)` 3-torsion):
  - **Integrand:** `x·θ/(2y(θ−1)) − 1/(3y)`, equal to `D[(1/6)·log((y − x)/(y + x))]`;
    `div((y−x)/(y+x)) = 3(Q) − 3(−Q)`.
  - **Residuals at two points:** `1.7e−164` and `5.4e−166`.
  - **Negative control:** without the `−1/(3y)` term the identity fails. The bare residue term
    `x·θ/(2y(θ−1))` on N2's curve is therefore *not* the derivative of the log alone. Its
    remainder `1/(3y)` is a separate (residue-free) problem.

## 6. What S5 inherits

- **The certificate type `(x₀, p, m)` and its six checks.** Reduction mod `p` reuses ADR 0020's
  `checkPrime` and `kernel_torsion_free` unchanged.
- **One new lemma, S.** Prefer the projective addition formulas for genus 1. Points over a finite
  extension `ℚ(x)(α)` need a place above `x₀` and a number-field `Q₀` (ADR 0033), which ADR 0020
  already handles over `ℚ(√d)`.
- **The decision procedure of point 4,** with a totality statement relative to Mazur or none.
- **Tests:** FA, FB, FT, FBAD, FA2, FANC, FOFF, the sweeps, N1 (`notElementary`), N2 (`integral`),
  and M1–M7 (ARCHITECTURE.md §4.4).
- **Not prototyped:**
  - genus 2–3 (the same scheme, with ADR 0027's `kcheck` on the specialized curve);
  - divisors that are not differences of points;
  - an `x`-dependent `Q` with irrational coordinates.

## 7. Commands and outputs

All run with `~/venvs/risch/bin/python -I` from `~/scratch/arch/spec/`:
- `run_all.py`: exit 0, `ALL OK`, 11 s; output in `run_all.out`;
- `torsion_fibres.py`: exit 0, 45 s; output in `torsion_fibres.out`;
- `nonelem.py`: exit 0, `ALL OK`; output in `nonelem.out`.
