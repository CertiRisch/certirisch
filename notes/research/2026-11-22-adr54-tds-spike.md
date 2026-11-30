# TD-S feasibility spike (ADR 0054 stage M1-TD)

- **Date:** 2026-11-22.
- **Mode:** scratch only (`~/scratch/spike-tds/`). No library work and no repo change, as the lead
  directed: "run the TD-S feasibility spike (routes (a)–(c), 1.5 days, exact Lean dependencies)
  before any library work; report and stop".
- **Time used:** one working session, well inside the 1.5-day box.

## The statement

TD-S is ADR 0054's M1-S12, `torsion_iff_red`:
- **Setting:** `C : yⁿ = T` in `superM1`; `D` a degree-0 divisor over `ℚ`; `p` an odd good prime
  (`goodRed5`); `N ≥ 1` with `N·D̄ ∼ 0` on `C̄`.
- **Claim:** `N·D` is principal ⟺ `D` is torsion.
- **`⇒` is trivial.** `⇐` amounts to this: the torsion of `Pic⁰(C)(ℚ)` meets the kernel of
  reduction at `p` only in `0`. Put `X = N·D`. Then `X` is torsion and `X̄ ∼ 0`, and the claim is
  `X ∼ 0`.

## What G5 already proves, and exactly where it uses the base point

G5's F-S2 proves `⇐` when there is a rational non-Weierstrass point `A = (x_A, y_A)` with
`x_A ∈ ℤ_(p)`, `y_A ∈ ℤ_(p)ˣ` and the `leftInvP` rank conditions. The chain:
1. **Hess reduction along `A`:** `exists_reduced` (`G5/RiemReduced:255`) gives
   `X = E − d·A + (h)` with `E ≥ 0` reduced along `A` and `d ≤ g`. **Its statement takes any
   `A : Place C`; rationality is not used here.**
2. **"`A` has one point":** `CompMath:46–55` uses `exists_ratPlace` (`G5/CompPlace:27`), with
   `xA yA : ℚ`.
3. **`red E = d·Ā`:** `eq_dA_of_linEq` (`G5/RiemDAp:33`, F-S1). `Ā` is non-Weierstrass on `C̄`
   (by `leftInvP` mod `p`), so `L(dĀ)` is the constants for `d ≤ g`.
4. **Single-disc Theorem K′:** `kprime5` (`G5/Kprime5:145`), with `lemmaS5` and `disc_kernel5`
   (`G5/DiscKernel:30`). A torsion `E − d·A` with `E` in `A`'s residue disc has `E = d·A`. This
   is tiny Abel, one equation per holomorphic differential, with the `leftInvP` rank.

The base point's coordinates enter as `xA yA : ℚ` in **41 files of `Risch/G5`, 7,226 lines**. The
`p`-adic side is over `ℚ_[p]` in **39 files, 6,272 lines**.

## Route (a): a non-Weierstrass base point over a number field, then descent

### The paper proof

The new ingredient is step (a1): the base point is chosen by a fixed rule from the input, and it
always exists.

**(a1) The point.** Let `x₀ ∈ ℤ` be the first integer (fixed order `0, 1, −1, 2, …`) with
`T(x₀) ≠ 0` and `Ŵ(x₀) ≠ 0`.
- `Ŵ(x₀) = detQ (taylorM n T x₀ 1 g)` is G5's Taylor determinant with `y_A` set to `1`.
- **The determinant does not depend on `y_A` beyond a unit factor.** Row `(i, j)` of
  `taylorRow` is `y_A^{−j}` times a row independent of `y_A` (`G5/Defs`, `taylorRow`). So
  `det = (Π y_A^{−j})·Ŵ(x₀)`, and "`A` is non-Weierstrass" is decided over `ℚ` even when `y_A`
  is irrational.
- **Machine-checked** (`Scale.lean`) on `y³ = x⁴ + 1` (rows `j = 1, 2, 2`):
  - `detQ` at `y_A = 1, 5, 1/7` is `200/2601`, `8/325125`, `3361400/2601`, i.e. exactly
    `(200/2601)·y_A^{−5}`;
  - `Ŵ(0) = 0` (a Weierstrass fibre), and `Ŵ(1) = 5/9 ≠ 0`.

Put `a = T(x₀)`, `K = ℚ(α)` with `α` a root of an irreducible factor of `Yⁿ − a`, and
`A = (x₀, α) ∈ C(K)`.
- **On `y³ = x⁴ + 1`:** `x₀ = 1`, `a = 2` and `K = ℚ(∛2)`. The fixed rational rule `basePt`
  finds no point here.

**(a2) The prime.** The run takes the least odd prime `p` with:
- `goodRed5`;
- `p ∤ a · num(Ŵ(x₀)) · den(Ŵ(x₀))`;
- `a` an `n`-th power residue mod `p`, with `p ≡ 1 (mod n)` as `goodRed5` already requires.

Then Hensel gives `α ↦ y_A ∈ ℤ_pˣ`, which is a degree-1 prime `𝔭` of `K` over `p`. The residue
curve is the same `C̄/𝔽_p` as in G5. **The existence of such `p`** (infinitely many) is
Chebotarev for the Kummer field `ℚ(ζ_n, a^{1/n})`. That case has an elementary proof: Schur's
argument on the minimal polynomial of a primitive element, plus Dedekind–Kummer for the primes
not dividing the index.

**(a3) Over `K`:**
1. Hess reduction along the `K`-rational place `A` gives `X = E − d·A + (h)`.
2. As in G5, steps 3–4: `red E = d·Ā` (F-S1; `Ā` is non-Weierstrass because `𝔭 ∤ Ŵ(x₀)`), then
   K′ gives `E = d·A`.
3. Reducedness then forces `d = 0`: if `d ≥ 1`, `1 ∈ L(E − A)`. So `X ∼ 0` over `K`.

**(a4) Descent to `ℚ`.**
- `X` has degree 0, so it is principal iff `L(X) ≠ 0`.
- `L_K(X) = L_ℚ(X) ⊗_ℚ K`: the kernel of a `ℚ`-linear system keeps its dimension under field
  extension.
- So `X ∼ 0` over `ℚ`.
- An alternative is Hilbert 90 on the Galois closure. Mathlib has it:
  `groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units`,
  `Mathlib/RepresentationTheory/Homological/GroupCohomology/Hilbert90.lean:84`. It needs a
  Galois `K`, which `ℚ(∛2)` is not. The dimension argument is simpler.

**Why not a place of degree `m > 1` over `ℚ`, which avoids base change.** `exists_reduced` accepts
any place. But the place `v` over `x₀` containing `A` has `m` geometric points, which reduce to
`m` distinct points `(x̄₀, ζᵏ ȳ₀)` on different sheets of the same `x`-disc. K′ is single-disc.
A multi-sheet K′ (tiny Abel with `ζ`-twisted rows and points spread over sheets) is research: I
see no reason its rank condition holds. Base change keeps G5's single disc.

### Exact Lean dependencies

| step | needs | exists | missing (estimate) |
|---|---|---|---|
| a1 | a fixed-rule `x₀` with `Ŵ(x₀) ≠ 0`; existence: `Ŵ ≢ 0` (finitely many Weierstrass fibres, char 0) | `nonWeier5`, `detQ`, `taylorM` (`G5/Defs:100–131`); the row scaling (machine-checked here, not proved) | the scaling lemma; `Ŵ ≢ 0` (Wronskian of the `g` holomorphic differentials; Mathlib's `Polynomial.wronskian` is for pairs only): 500–1,500 raw |
| a2 | infinitely many `p ≡ 1 (n)` with `a ∈ (𝔽_p^×)ⁿ` | `Nat.exists_prime_gt_modEq_one` (template; `PrimesCongruentOne.lean:28`); `KummerDedekind.lean` (`normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map`) | Schur's theorem (not in Mathlib) and completely split primes for `ℚ(ζ_n, a^{1/n})`: 1,000–3,000 raw. Alternative: an unramified extension `ℚ_q`, `q = pⁿ` (every `a ∈ 𝔽_p^×` is an `n`-th power in `𝔽_{pⁿ}` when `p ≡ 1 (n)`; the proof is one line). That moves the cost into a3' below |
| a3 | `Divisor`, `PrincipalRel`, `LSpace`, `exists_reduced`, `liftDiv`/`ptsK`/`degK`, `redDiv`, `eq_dA_of_linEq` over a number field `K` with an embedding `K → 𝕂 = PadicAlgCl p` | all over `ℚ` (`GC/Div`, `G5/Riem*`, `G5/Red*`; 49 files mention `PadicAlgCl`) | **the `K`-generic divisor stack**: ADR 0052's K0, the scoping report's T5, **6,000–15,000** |
| a3' | K′ with `y_A ∈ ℤ_p` (`x_A = x₀ ∈ ℤ` stays rational) | `kprime5`, `lemmaS5`, `disc_kernel5`, sheets (41 files, 7,226 lines take `xA yA : ℚ`) | retyping `yA : ℚ` to `ℤ_p` (or to `ℚ_q`'s integers if a2's alternative is taken: then also the `ℚ_[p]`-specific power-series lemmas, 39 files, 6,272 lines): 1,500–4,000 raw (`ℤ_p`) / 3,000–8,000 (`ℚ_q`) |
| a4 | `L_K(X) = L_ℚ(X) ⊗ K` (or Hilbert 90 on a Galois closure) | `LSpace` (`GC/Div/Defs:51`), `L_basis` (`G3b:921`), `basisL`; Mathlib Hilbert 90 (Galois case) | the base-change lemma: 500–1,500 raw |
| glue | TD-S from a1–a4 | — | 800–2,000 raw |

**Route (a) total, calibrated:**

| item | calibrated |
|---|---|
| a3 (`K`-generic stack, T5) | 6,000–15,000 |
| a3' (retype to `ℤ_p`, factor 0.85) | 1,300–3,400 |
| a1, a2, a4 (new proofs, factor 2×) | 4,000–12,000 |
| glue (factor 0.85) | 700–1,700 |
| **total** | **≈ 12,000–32,100** |

ADR 0054's route (a) row (6,000–15,000) counted only T5, so it is an undercount. **Shared cost:**
a3 is the same stack as G5-over-`K` and F2's consumers (ADR 0052 K0). Built there, route (a) adds
about 6,000–17,000.

## Route (b): torsion-freeness of the kernel of reduction (the formal group)

**The paper proof.**
1. `X̄ ∼ 0` puts `[X]` in `J¹(ℚ_p) = ker(J(ℚ_p) → J(𝔽_p))`.
2. `J¹(ℚ_p) ≅ F̂(pℤ_p)` for the formal group `F̂` of the Jacobian's Néron model.
3. For `e = 1 < p − 1`, the formal logarithm is an isomorphism `F̂(pℤ_p) ≅ (pℤ_p)^g`, so `F̂(pℤ_p)`
   is torsion-free (Silverman AEC IV.6.1, VII.3.1, for `g = 1`). Coleman's Lemma 3.2 (p. 131)
   cites this as "a well-known result on the logarithm of a formal group".

**Lean dependencies.**
- Jacobians, abelian varieties, Néron models: **none in Mathlib**.
- Formal groups: `Mathlib/RingTheory/FormalGroup/Basic.lean` (345 lines) has one-dimensional
  formal group laws only. It has no logarithm, no `g`-dimensional laws, and no torsion lemma.
- A curve-level substitute would build `F̂` from local coordinates of `C^{(g)}` at `g·A`. That
  needs a base point anyway, and then route (a)'s disc argument is the cheaper form of the same
  idea.

**Verdict: infeasible as a milestone.** It means formalizing Jacobians, their formal groups and
the logarithm; my order-of-magnitude guess is far beyond 30,000 lines, at research level.

## Route (c): Trager's method (p. 67)

**The paper proof** (as Trager gives it, citing Risch and Dwork–Baldassarri):
1. Under good reduction, prime-to-`p` torsion injects into `J(𝔽_p)`.
2. With two good primes `p ≠ q`, the orders of `D̄` mod `p` and mod `q` determine the order of a
   torsion `D`: its `p`-part is seen mod `q`, and vice versa.

**Lean dependencies.**
- **Step 1** is a theorem of the same depth as route (b): the étaleness of `J[m]` over `ℤ_p`, or
  the specialization of unramified prime-to-`p` covers (the Kummer cover `C(f^{1/ℓ})` for
  `ℓ·Y = (f)`). Neither is in Mathlib.
- The two-prime bookkeeping (CRT on orders) is cheap: 300–800.

**Verdict: infeasible for the same reason as (b).** Its only advantage is that it needs no base
point.

## Two further observations

- **`A = ∞`.** `∞` is rational on the whole scope (one place, since `gcd(n, deg T) = 1`).
  - It is non-Weierstrass only in genus 1. The gaps at `∞` are the complement of the semigroup
    `⟨n, d⟩`, which equals `{1, …, g}` iff `min(n, d) ≥ g + 1`; that holds only for
    `(n, d) ∈ {(2, 3), (3, 2)}`.
  - G5's K′ is for an unramified affine `A`, and `∞` is totally ramified. So this gives no route
    beyond genus 1, and in genus 1 it would need a ramified-disc K′.
- **The fallback (d), `basePt`, already reaches most of the corpus.** I evaluated `superM1` and
  `basePt` in Lean (`Reach.lean`) on every distinct curve `(n, T)` in
  `corpus/gc_route_results.json`:

  | | curves | entries |
  |---|---|---|
  | distinct curves in the file | 194 | 913 |
  | in `superM1` | 21 | — |
  | in `superM1`, with a `basePt` | 10 | — |
  | in scope, **rational residues** (where TD-S matters) | — | **14** |
  | of those, on curves with a `basePt` (`y² = x³ ± 1`) | — | **12** |
  | in scope, residue-free (`S₁⁰`: no TD-S) | — | 84 |
  | in scope, irrational residues (outside `S₁`) | — | 63 |

  - **The 2 rational-residue entries without a `basePt`** are on `y² = x³ − 1` and
    `y² = −x³ − 1`. These are Mordell curves whose only affine rational points are the branch
    points `(±1, 0)`. No rational non-branch point exists, so no rational rule can reach them.
    Route (a) does (`x₀ = 2`, `K = ℚ(√7)`, for example).

## Recommendation

1. **For milestone 1, use the fallback (d) for TD-S:** `S1b`, with D5's prime conditions at
   `basePt`, and G5's argument as is.
   - Cost: 2,000–6,000, as in ADR 0054.
   - It reaches 12 of the 14 in-scope rational-residue corpus entries.
   - `S₁⁰` (84 entries) needs no TD-S at all.
2. **Route (a) is feasible, as a later milestone after ADR 0052's `K`-generic stack (K0).** Its
   exact dependencies are in the table above: about 6,000–17,000 beyond K0, or about
   12,000–32,100 standalone. It would remove the base-point restriction (the remaining 2 entries,
   and every in-scope curve).
3. **Routes (b) and (c) are not feasible on the pinned Mathlib** (no Jacobians, no
   higher-dimensional formal groups or logarithm, no étale or Néron theory). I recommend not
   pursuing them.

**For the lead's decision:**
- **(i)** Confirm `S1b` as milestone 1's scope (the fallback). Stop trigger 1 fires as written:
  "no route within its timebox, or only route (a)". So ADR 0054 needs this decision before M1f.
  Nothing before M1f (stage M1⁰ and the rest) depends on it.
- **(ii)** Whether route (a) is scheduled after K0, and whether a2 uses Chebotarev for Kummer
  fields or the unramified extension `ℚ_q`.

## Files (`~/scratch/spike-tds/`)

- `Scale.lean`: the `y_A`-scaling check of the Taylor determinant, and `Ŵ(x₀)` on two curves.
- `Reach.lean`, `reach.out`, `curves.json`: the corpus evaluation (194 curves).
- Sources consulted: Trager pp. 66–68; Coleman p. 131; ADR 0038's F-S2 chain (`CompMath`,
  `Kprime5`, `RiemDAp`, `RiemReduced`, `CompPlace`).
- Lean-name checks on the pinned Mathlib: `Hilbert90.lean:84`, `PrimesCongruentOne.lean:28`,
  `KummerDedekind.lean:134`, `FormalGroup/Basic.lean`, `Polynomial/Wronskian.lean` (pairs only).
  No Mathlib file mentions Jacobians or abelian varieties (grep).

## Commands run

| command | result |
|---|---|
| capped `lake env lean ~/scratch/spike-tds/Scale.lean` | `(200/2601, 8/325125, 3361400/2601)`; `Ŵ(0..5)` on `y³ = x⁴ + 1` `= [0, 5/9, …]`; on `y² = x⁵ + 1` `[1, 1, 1, 1]` |
| capped `lake env lean ~/scratch/spike-tds/Reach.lean` | 21 in scope, 10 with `basePt` (indices listed in `reach.out`) |
| `grep` in `.lake/packages/mathlib` for Hilbert 90, formal groups, Jacobians, Schur/Chebotarev, Hasse–Weil | as above (Hilbert 90 and Dedekind–Kummer present; the rest absent) |
| `grep`/`wc` in `Risch/G5` for `xA yA : ℚ` and `ℚ_[p]` | 41 files / 7,226 lines; 39 files / 6,272 lines |
