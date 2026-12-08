# ADR 0062: milestone 4 of the complete algebraic integrator — class P (smooth plane curves)

**Status:** P0 drafting (no Lean). Number reserved 2026-12-07 (`notes/decisions/RESERVED.md`, merged to `main` as `0b40dcec`). The paper argument for
the plane Theorem K′ (§2) is written for an independent review, with a degree-5 numerical check (§2.9). The lead
decided class, model, review and corpus on 2026-12-08 (§1.2).

## 0. Summary (status as of the latest session stop)

- **Where P0 is:** §2 is a complete draft of Theorem PK′, the single-disc Theorem K′ for smooth plane curves of
  any degree `n ≥ 3`.
  - It has 9 hypotheses and 8 lemmas, and its proof follows ADR 0038's steps.
  - Its two new steps are Lemma S′ by CRT plus a degree count, and the residue step by Euler's trace formula.
  - TA (tiny Abel) and LL (Lemma L, with T6) are reused unchanged.
  - It is unreviewed. Its numerical support:
    - `spike-g5general` at `n = 4`;
    - the degree-5 check of 2026-12-08 (§2.9): 618 rows on 62 quintics, in both charts, `p ≤ 13`, with 0 FAILS;
      and 544 of 544 `v(Λ) = μ` where H9 holds;
    - controls N1, N2, N4′ and N5 as predicted.
- **Next:**
  - an independent review of §2 (a top-level session, rule 10);
  - P0's other reviews, per the scoping report: Trager pp. 43–48, and the Mathlib audit of the lemmas in §2.11;
  - the corpus generator.
- **Decided (the lead, 2026-12-08):** the scoping report's four decisions (§1.2). The degree-5 check ran first (§2.9).
- **Open, to be decided after the review:** §2.11's x-chart restriction. It is presented to the reviewer as an open
  question.
- **Stopped here** for the lead's review brief: the review runs as a top-level session.
- **The overnight session of 2026-12-07/08, outside this ADR** (recorded here because the lead asked for the summary in
  the ADR). Every gate in the chain passed, and nothing was re-run:

  | branch | merge | record commit on `main` |
  |---|---|---|
  | `adr60-timing-guard` | `fcd41bce` | `b19b6293` |
  | `run-tests-memcap-raise` (with the `Adr60S5Tests` A/B split) | `698474c` | `d0cfacf9` |
  | `preflight-docs-only` | `21f9c675` | `0722287b` |
  | `heavy-batch-pause` (with the shared-lock check, `flock -n -s`) | `3dcac98d` | `28568694` |

  ADR 0060 §11bf's note on the timing guard's first gate merged as documentation only (`dc608368`). The guard's native
  build in a gate where routecheck is skipped is still unmeasured: routecheck compiled the import closure in that gate.

## 1. Context

### 1.1 What milestone 4 is

**ADR 0060 §11 committed** class P after K1:
- `F ∈ ℚ[x, y]` monic in `y`, with `deg_y F = deg F = n ≥ 3`;
- the projective closure smooth;
- the top form `F_n` squarefree (transversal at infinity).

**The scoping report** (`~/scratch/m4scope/REPORT.md`, 2026-12-07, read-only) found:
- milestone 3's infinity contract and reduction model are parameterized by `(n, F)` for `Yⁿ = F(X)`, so they carry
  to P only after re-parameterization;
- the run's routing is cyclic-specific;
- the corpus has no class P entries.

It estimated 26,500–64,000 raw lines (calibrated about 38,000–54,000) in nine stages, P0–P8. It recommended:
- (A′) full P, staged;
- smooth cubics in Hesse form as the first test slice;
- a review of `spike-g5general` §5 in P0, before any Lean, because the plane K′ is the milestone's research risk.

### 1.2 Decisions (the lead, 2026-12-08, on the scoping report §7)

1. **The class: (A′).** Full class P, staged. The R-B path refuses until P7. Smooth cubics in Hesse form come
   first.
2. **The model: (a).** Generalize milestone 3's `(n, F)` reduction model in place, to `F(x, y) = 0`. Every signed
   K1 text stays verbatim, as an instance of the general one. Any text that cannot stay verbatim goes to the lead
   individually.
3. **The review: yes.** P0 includes an independent review of the plane Theorem K′'s paper argument (§2) before any
   Lean. It runs as a top-level session, from the lead's brief.
4. **The corpus: constructed.** Ground truth from gp and numerical differentiation, with FriCAS as a partial
   oracle. Fetching FriCAS's regression inputs is approved, after a licence check.

Before the review, the lead asked for a numerical check of §2 at degree 5 (§2.9), and for §2.11's x-chart option
to be put to the reviewer as an open question, to be decided after the review.

## 2. The plane Theorem K′ (P0; *our construction, unreviewed*; written for an independent reviewer)

This section states and proves the single-disc Theorem K′ for smooth plane curves, following the route of
`spike-g5general` §5 (numerical, plane quartics, 2026-11-19) and the structure of ADR 0038's proof (steps 1–7).
It is meant to be read on its own: the reviewer needs ADR 0038's statement of tiny Abel and Lemma L (cited below
as **TA** and **LL**, both proved in Lean on `main`), and nothing else from the project.

The spike checked the consequences of this argument numerically on plane quartics only (`n = 4`; 123 positive
cases, every control as predicted; §2.9). The argument below is for every degree `n ≥ 3`. Where it departs from
the spike's sketch, it says so (§2.8).

### 2.1 Setting and notation

- `F ∈ ℚ[x, y]` with `deg F = deg_y F = n`, monic in `y`. `F_n` is its top-degree form. `C` is the affine
  curve `F = 0`; `C̃ ⊂ ℙ²` its projective closure; `R = ℚ[x, y]/(F)`; `K = Frac R`.
- Since `F` is monic in `y`, `R` is free over `ℚ[x]` with basis `1, y, …, y^{n−1}`. Every `b ∈ R` is uniquely
  `b = Σ_{k<n} b_k(x) yᵏ`. Write `coef_k(b) := b_k`.
- **Canonical degree.** `cdeg(b) := max_k (deg b_k + k)`, and `cdeg(0) := −∞`.
- `p` is an odd prime. `ℤ_(p) ⊂ ℚ` is the local ring and a bar denotes reduction mod `p`. `ℂ_p` is the
  completion of an algebraic closure of `ℚ_p`, `𝔪` its maximal ideal, and `|·|` its absolute value.
- `A = (x_A, y_A) ∈ C(ℚ)`.
- `E ≥ 0` is a divisor on `C̃`, defined over `ℚ`, of degree `d ≥ 1`, and `X := E − d·A`.
- **Differentials.** `ω_h := h(x, y)·dx/F_y` for the monomials `h = xⁱyʲ`, `i + j ≤ n − 3`. There are
  `g := (n−1)(n−2)/2` of them.

**Hypotheses.**

| # | hypothesis | checked on exact data by |
|---|---|---|
| H1 | `F` monic in `y`, `deg_y F = deg F = n ≥ 3`, `F ∈ ℤ_(p)[x, y]` | inspection |
| H2 | `F_n(1, Y)` squarefree over ℚ (equivalently `F_n` squarefree; `C̃` meets the line at infinity transversally, in `n` distinct points over ℚ̄) | a gcd over ℚ |
| H3 | `p` odd | — |
| H4 | `F̄` defines a smooth projective curve over `𝔽̄_p` (good reduction) | a Nullstellensatz certificate (P1) |
| H5 | `x_A, y_A ∈ ℤ_(p)` | inspection |
| H6 | `F(x_A, y)` squarefree in `ℚ[y]` (`x_A` is not a branch value of `x` over ℚ̄) | a gcd over ℚ |
| H7 | every point of `E` is affine and reduces to `Ā` (**check (i)**) | Lemma 8 (two coordinate norms) |
| H8 | `E ≠ d·A` | inspection |
| H9 | the `g × d` Taylor matrix `M` has rank `d` mod `p` (**check (ii)**), with `M_{h,k}` the coefficient of `s^{k−1}` in `ω_h/ds` | exact computation |

In H9, `s` is **A's parameter**:
- `s = x − x_A` if `F̄_y(Ā) ≠ 0` (**x-chart**);
- otherwise `s = y − y_A` (**y-chart**). Then `F̄_x(Ā) ≠ 0` by H4.

**Theorem PK′.** Under H1–H9, `N·X` is not principal for any `N ≥ 1`.

*Remarks.*
- "Principal" is over `ℚ`. Since `X` is defined over ℚ, principal over ℚ̄ implies principal over ℚ (Hilbert 90 for
  `ℚ̄(C)ˣ`), so the conclusion also holds over ℚ̄.
- H9 forces `d ≤ g`.
- **Consequences of H4:**
  - `C̃` is smooth over ℚ. A singular point over ℚ̄ reduces to a singular point of the reduced curve; its
    coordinates are `p`-integral after choosing the chart.
  - `C̃` is geometrically irreducible, since a smooth plane curve is: two components would meet, and every point
    of the intersection would be singular, by Bézout.
  - The same two facts hold for `C̄`.

### 2.2 Lemmas

**Lemma 1 (normality).** `R` is integrally closed. An element of `K` with no pole at any affine point of `C`
(over ℚ̄) lies in `R`.

*Proof.*
- `C` is smooth over ℚ (H4, §2.1), so its local rings are regular of dimension 1, hence DVRs.
- `R` is a noetherian domain whose localizations at maximal ideals are DVRs, so `R` is normal and equals the
  intersection of its localizations.

*Source:* standard commutative algebra. **Unverified:** the citation is still to be checked against a PDF in
`sources/`. Lean: "regular ⇒ normal" for this ring is P1's open Mathlib question; the scoping report lists it.

**Lemma 2 (degree at infinity).** Assume H1 and H2. Let `b ∈ R` be nonzero. Then `−ord_P(b) ≤ cdeg(b)` at each
of the `n` points `P` of `C̃` at infinity, with equality at one of them at least. Hence:
- `cdeg(ab) ≤ cdeg(a) + cdeg(b)`;
- `cdeg(h) = deg h` for a polynomial `h` with `deg_y h < n`.

*Proof.*
1. **The points at infinity.** Write `z` for the third coordinate. `F_n(0, 1) = 1`, so `(0:1:0) ∉ C̃`. The points
   at infinity are `P_β = (1:β:0)` with `F_n(1, β) = 0`. By H2 there are `n` distinct ones, and at each the line
   `z = 0` is transversal.
2. **Local behaviour at `P_β`.** Transversality makes `w := z/x` a uniformizer at `P_β`. There, `1/x = w` and
   `y/x` is regular, with value `β`.
3. **The leading form.** Let `M = cdeg(b)` and `G(Y) := Σ_k [x^{M−k}]b_k · Yᵏ`, the coefficients of the terms
   with `deg b_k + k = M`. `G` is a nonzero polynomial of degree `≤ n − 1`.
4. **The bound.** A monomial `xᵃyᵏ` equals `w^{−(a+k)}·(y/x)ᵏ`. So `w^M·b` is regular at `P_β`, and its value
   there is `G(β)`.
5. **Equality somewhere.** `G` has degree `≤ n − 1`, so it cannot vanish at all `n` distinct `β`. At a `β` with
   `G(β) ≠ 0`, `−ord_{P_β}(b) = M`.
6. **The corollaries.** Poles add under products. For `h` with `deg_y h < n`, `h` is already in basis form and
   `cdeg(h) = deg h`. ∎

**Lemma 3 (Euler).** If `F` is separable in `y` over `ℚ(x)`, then `Tr_{K/ℚ(x)}(yⁱ/F_y) = 0` for `0 ≤ i ≤ n − 2`,
and `Tr_{K/ℚ(x)}(y^{n−1}/F_y) = 1`. Hence `Tr(b/F_y) = coef_{n−1}(b)` for `b ∈ R`.

*Proof.*
- Let `y_1, …, y_n` be the roots of `F` in a splitting field over `ℚ(x)`.
- Partial fractions give `1/F(Y) = Σ_r 1/(F_y(y_r)(Y − y_r))`.
- Expand both sides in `1/Y`. The right side is `Σ_m Y^{−m−1} Σ_r y_rᵐ/F_y(y_r)`. The left side is
  `Y^{−n}(1 + O(1/Y))`.
- Comparing coefficients of `Y^{−m−1}` for `m ≤ n − 1` gives the claim.
- `Tr` is `ℚ(x)`-linear, which gives the second sentence.
- Separability holds here: `F` is irreducible over `ℚ(x)` (geometric irreducibility, §2.1), and the
  characteristic is 0. ∎

**Lemma 4 (trace and residues over an unramified point).** Assume H6. Let `P_1, …, P_n` be the points of `C` over
`x = x_A` (over ℚ̄). Then for `ρ ∈ K`:

`res_{x=x_A}(Tr(ρ)·dx) = Σ_i res_{P_i}(ρ·dx)`.

*Proof.*
- **Formal branches.** By H6 the roots `η_1, …, η_n` of `F(x_A, y)` are simple. Hensel's lemma (formal implicit
  functions) gives `Y_i ∈ ℚ̄⟦t⟧`, with `F(x_A + t, Y_i) = 0` and `Y_i(0) = η_i`.
- **Embeddings and the trace.** The `n` maps `ι_i: K → ℚ̄((t))`, `x ↦ x_A + t`, `y ↦ Y_i`, are the `n` embeddings
  of `K` over `ℚ(x)`. So `Tr(ρ) = Σ_i ι_i(ρ)` in `ℚ̄((t))`.
- **Residues.** `t = x − x_A` is a uniformizer at each `P_i`, since `F_y(P_i) ≠ 0`, so
  `res_{P_i}(ρ dx) = res_t(ι_i(ρ) dt)`. Summing over `i` gives the claim. ∎

**Lemma 5 (Hensel factorization).** Assume H1 and H5. Let `t` be a variable and
`F̄(x̄_A, y) = Π_j q_j(y)^{e_j}`, with the `q_j` distinct monic irreducibles over `𝔽_p` and `f_j := deg q_j`.
Then `F(x_A + t, y) = Π_j R_j` in `ℤ_p⟦t⟧[y]`, with:
- each `R_j` monic of degree `r_j := e_j f_j`;
- `R_j ≡ q_jᵉʲ mod (p, t)`.

*Proof.*
- `ℤ_p⟦t⟧` is a complete local ring with residue field `𝔽_p`.
- A monic polynomial over a complete local ring factors according to any factorization of its reduction into
  pairwise coprime monic factors (Hensel's lemma for factorizations). ∎

*Source:* standard. **Unverified** against a PDF. Lean: not in Mathlib in this form, as far as known (to be
checked in P0's Mathlib audit).

**Lemma 6 (the reduced local rings).** Assume H4.
- Let `Ā_j := 𝔽_p⟦t⟧[y]/(R̄_j)`, with `R̄_j` the reduction of `R_j` mod `p`.
- `Ā_j` is the completion of `C̄`'s local ring at the closed point `Q̄_j = (x̄_A, root of q_j)`. It is a complete
  DVR, in which `v(t) = e_j` and the residue degree is `f_j`.
- The natural map `R̄ → Ā_j` (with `x ↦ x̄_A + t`) is injective.
- `𝔽_p⟦t⟧[y]/(F̄(x̄_A + t, y)) ≅ Π_j Ā_j` (CRT).
- For `a ∈ Ā_j` nonzero, `v_t(N_j(a)) = f_j·v(a)`, where `N_j` is the norm of the free `𝔽_p⟦t⟧`-module `Ā_j`.

*Proof.*
- **Completion.** `R̄` is finite over `𝔽_p[x]`. Its `(x − x̄_A)`-adic completion is
  `𝔽_p⟦t⟧[y]/(F̄(x̄_A + t, y))`, which is the product of the completions at the maximal ideals over
  `x − x̄_A`. The `R̄_j` are pairwise comaximal, because their reductions mod `t` are pairwise coprime; this gives
  the CRT.
- **DVR.** `C̄` is smooth at `Q̄_j` (H4), so the local ring is a DVR, and so is its completion.
- **Injectivity.** `R̄` is a domain (`C̄` irreducible, §2.1), and a noetherian local domain injects into its
  completion (Krull).
- **The norm.** The valuation formula is the standard `v_K(N_{L/K} a) = f·v_L(a)` for a finite extension of
  complete discretely valued fields, applied to `Frac Ā_j` over `𝔽_p((t))`. ∎

**Lemma 7 (Weierstrass).** Let `a ∈ ℤ_p⟦t⟧` be nonzero, with exactly `Z` zeros (with multiplicity) in `𝔪`. Then:
- `a = p^b·D·u`, with `D` a distinguished polynomial of degree `Z` and `u ∈ ℤ_p⟦t⟧ˣ`;
- `ā = 0` iff `b ≥ 1`;
- if `b = 0`, then `ā = tᶻ·(unit of 𝔽_p⟦t⟧)`.

*Source:* Weierstrass preparation. **Unverified** against a PDF. Lean: the library's tiny-Abel layer works with
Weierstrass degrees (`wdeg`, ADR 0038). Whether it has the preparation theorem itself is to be checked in P0.

**Lemma 8 (check (i) by two coordinate norms).** Assume H5. Let `E ≥ 0` be defined over ℚ with affine support.
Let:
- `u_x(T) := Π_{P∈E}(T − x(P))`;
- `u_y(T) := Π_{P∈E}(T − y(P))`.

Both lie in `ℚ[T]`, products taken with multiplicity over ℚ̄-points. Suppose both lie in `ℤ_(p)[T]`, with
`ū_x = (T − x̄_A)^d` and `ū_y = (T − ȳ_A)^d`. Then every point of `E` reduces to `Ā`.

*Proof.*
- Each `x(P)` and `y(P)` is a root of a monic polynomial over `ℤ_(p)`, so it is integral at `p`, and `P`
  reduces to an affine point.
- Its reduced coordinates are roots of `ū_x` and `ū_y`, so they are `x̄_A` and `ȳ_A`. ∎

*Remarks.*
- **One coordinate is not enough.** Spike control N7: a divisor in a fibre-mate's disc satisfies the `x`-condition
  alone. ADR 0038's "on `A`'s sheet" is this second condition.
- **Computing `u_y`.** The checker computes `u_y` as a norm, `Res_x`, which needs `F` monic in `x`. The spike used
  `Y = y + κx` with `F_n(1, −κ)` a unit, and the statement with `Y` in place of `y` is the same.
- **The other direction.** If every point of `E` reduces to `Ā`, then `ū_x = (T − x̄_A)^d` and
  `ū_y = (T − ȳ_A)^d`. So the check is also complete.

### 2.3 The proof: steps 1–2 (`ψ` and its Weierstrass degrees)

Suppose `N·X = div φ` with `φ ∈ Kˣ`.

**Step 1 (`ψ ∈ R`, and its degree).**
- `φ` has poles only at `A`, of order `Nd`. Its zeros are `N·E`, all affine by H7.
- **Define** `ψ := (x − x_A)^{Nd}·φ`. `ψ` has no affine poles, so `ψ ∈ R` by Lemma 1.
- **Its degree.** By H2, `x − x_A` has a simple pole at each point at infinity (Lemma 2), and `φ` is regular
  there. So `−ord_P(ψ) ≤ Nd` at every point at infinity, and `cdeg(ψ) ≤ Nd` by Lemma 2. So:

  `deg coef_k(ψ) ≤ Nd − k`  for every `k`.   (1)
- **Scaling.** Multiply `φ` (and so `ψ`) by a power of `p` so that all `coef_k(ψ) ∈ ℤ_(p)[x]` and not all
  vanish mod `p`. This does not change `div φ`. Then `ψ̄ ≠ 0` in `R̄`.

**Step 2 (norms per closed point of the reduced fibre).** Let:
- `t := x − x_A`;
- `R_j`, `q_j`, `e_j`, `f_j`, `r_j` as in Lemma 5;
- `j = 0` the index with `Q̄_0 = Ā`, so that `q_0 = y − ȳ_A`, `f_0 = 1`, `r_0 = e_0`.

**Tubes.** For `t₀ ∈ 𝔪`, the points of `C(ℂ_p)` over `x = x_A + t₀` are integral (H1: `F` monic in `y` over
`ℤ_(p)`). The ones reducing to `Q̄_j` are the roots of `R_j(t₀, ·)`, counted with multiplicity. Write `T_j` for
the set of points over `𝔪` reducing to `Q̄_j`. `T_0` is `A`'s residue disc.

**Norms.** Let `N_j(a) := Res_y(R_j, a) ∈ ℤ_p⟦t⟧` for `a ∈ ℤ_(p)[x, y]`. This is the norm of the free
`ℤ_p⟦t⟧`-module `ℤ_p⟦t⟧[y]/(R_j)`.
- **Specialization:** `N_j(a)(t₀) = Π_{P ∈ T_j, x(P) = x_A + t₀} a(P)`.
- **Extension to `K`:** `N_j` extends multiplicatively to `K`, with values meromorphic on `𝔪`.
- **Zeros and poles:** the zeros minus the poles of `N_j(a)` on `𝔪`, with multiplicity, is
  `Σ_{P ∈ T_j} ord_P(a)`. This is the formula `v_t(N a) = Σ_P f_P·ord_P(a)` at each `t₀`, with `f_P = 1`
  because `ℂ_p` is algebraically closed.

**Counting.**
- `N_j(t) = t^{r_j}` (`R_j` is monic of degree `r_j`, and `t` lies in the base).
- `N_j(ψ) = t^{Nd·r_j}·N_j(φ)`.
- In `T_0`: `φ` has its zeros `N·E` (all of `E` lies in `T_0` by H7) and its pole `Nd·A`, so
  `Σ_{P∈T_0} ord_P(φ) = Nd − Nd = 0`.
- In `T_j` for `j ≠ 0`: `φ` has no zeros or poles, by H7.

So in every case `N_j(ψ)`, a power series in `ℤ_p⟦t⟧` (since `ψ ∈ ℤ_(p)[x, y]`), has exactly `Nd·r_j` zeros in
`𝔪`.

**Reduction.**
- `N_j(ψ)` mod `p` is `N̄_j(ψ̄)`, the norm of `ψ̄`'s image in `Ā_j`. Norms commute with base change.
- That image is nonzero (`ψ̄ ≠ 0` and Lemma 6's injectivity), so `N̄_j(ψ̄) ≠ 0` (`Ā_j` is a domain).
- By Lemma 7 with `b = 0`: `v_t(N̄_j(ψ̄)) = Nd·r_j`.
- By Lemma 6: `v_{Q̄_j}(ψ̄) = Nd·r_j/f_j = Nd·e_j = v_{Q̄_j}(t^{Nd})`.   (2)

*Where check (i) enters.* Only at `j = 0`. If part of `E` lay outside `T_0`, then `T_0`'s count would be
`Nd·r_0 − N·(that part's degree)`, and (2) would fail at `Ā`. Points of `E` in other tubes only raise those
tubes' counts. This is ADR 0038's "E on sheet 0".

### 2.4 Step 3 (Lemma S′ by CRT) and step 4 (the degree count)

**Step 3.**
- By (2), `ψ̄`'s image in each `Ā_j` is divisible by `t^{Nd}`: in a DVR, `v(a) ≥ v(b)` implies `b ∣ a`.
- By Lemma 6's CRT, `ψ̄ = t^{Nd}·σ` in `𝔽_p⟦t⟧[y]/(F̄(x̄_A + t, y))`.
- That ring is free over `𝔽_p⟦t⟧` on `1, …, y^{n−1}`. Comparing coordinates:

  `t^{Nd} ∣ coef_k(ψ̄)(x̄_A + t)` in `𝔽_p⟦t⟧`, for every `k`.   (3)

**Step 4.**
- `coef_k(ψ̄)` is a polynomial of degree `≤ Nd − k`, by (1): reduction does not raise degrees.
- By (3) it is divisible by `(x − x̄_A)^{Nd}`.
- So `coef_k(ψ̄) = 0` for `k ≥ 1`, and `coef_0(ψ̄) = c̄·(x − x̄_A)^{Nd}` with `c̄ ≠ 0`, since `ψ̄ ≠ 0`.
- Let `c ∈ ℤ_(p)` be the coefficient of `x^{Nd}` in `coef_0(ψ)`. Then `c` is a `p`-unit, and every coefficient
  of `ψ/c − (x − x_A)^{Nd}` lies in `p·ℤ_(p)[x]`:

  `ψ/c ≡ (x − x_A)^{Nd}  (mod p)`, coefficientwise in the basis.   (4)

*Compared with ADR 0038.* Steps 3–4 replace its Vandermonde step (needs `p ∤ n` and the `n`-th roots of unity in
`ℤ_p`) and its unit argument. Here no unit argument is needed: the degree bound (1) closes the step directly. The
superelliptic step 4's "a unit of `R̄` is constant" is false for general plane curves (spike control U), and this
route never uses it.

### 2.5 Step 5 (the form tiny Abel needs, in A's disc)

- **The branch at `A`.** In A's parameter `s`, A's branch is integral:
  - in the x-chart, `x = x_A + s` and `y = Y(s) ∈ ℤ_p⟦s⟧`, by Hensel, since `F_y(Ā)` is a unit;
  - in the y-chart, `y = y_A + s` and `x = X(s) ∈ ℤ_p⟦s⟧`.
- **The tube is the disc.** `T_0 = {|s| < 1}`.
- **Expanding (4).** Expand on the branch and write `x − x_A = s·V(s)`, with `V = 1` in the x-chart. Then

  `ψ/c = s^{Nd}V^{Nd} + p·B(s)`, with `B ∈ ℤ_p⟦s⟧`.   (5)
- **`V̄ ≠ 0`.** `x̄` is not constant on `C̄`.
- **Dividing by `V^{Nd}`.** In the y-chart, `V` may vanish in the disc, at the points of `T_0` other than `A` with
  `x = x_A`, and at `A` if `ord_A(x − x_A) ≥ 2`. H6 rules the second out over ℚ, but `ord` over `ℚ_p` is the same,
  so the case does not arise. At every zero `P` of `V` in the disc, `ord_P(ψ) ≥ Nd·ord_P(V)`:
  - for `P ≠ A`, `ord_P(ψ) = N·E(P) + Nd·ord_P(x − x_A)`.

  `V̄ ≠ 0`, so `V` is a unit times a distinguished polynomial `V_0` (Lemma 7, `b = 0`). Division by `V_0^{Nd}` in
  `ℤ_p⟦s⟧` leaves a polynomial remainder of degree `< deg V_0^{Nd}` that vanishes at all of `V_0^{Nd}`'s roots,
  so the remainder is 0. Hence `ψ' := ψ/(c·V^{Nd}) ∈ ℤ_p⟦s⟧`.
- **`ψ'` mod `p`.** From (5), `ψ'·V^{Nd} ≡ s^{Nd}·V^{Nd} (mod p)`. Since `𝔽_p⟦s⟧` is a domain and `V̄ ≠ 0`:

  `ψ' ≡ s^{Nd}  (mod p)`.   (6)
- **`ψ'` as a unit times `W^N`.** `φ/c = ψ'/s^{Nd}`. On the disc, `ψ'`'s zeros are exactly `N·E`: `φ`'s zeros
  there, the factor `s^{Nd}` cancelling the pole at `A`, and the `V^{Nd}` the zeros of `x − x_A` added in step 1.
  So by Lemma 7, `ψ' = u·W^N` with `u ∈ ℤ_p⟦s⟧ˣ` and `W := Π_{P∈E}(s − s(P))`. `W` has coefficients in `ℤ_p`
  (`E` is Galois-stable), and `W ≡ s^d` by H7.
- **The conclusion.** With (6):

  **`φ/c = u·W^N/s^{Nd}`, with `u·W^N = s^{Nd} + p·B'`, `B' ∈ ℤ_p⟦s⟧`.**

  This is ADR 0038 step 4's conclusion verbatim: TA's `Disc.Hyp.spec` with `Z = W^N`, `D = s^{Nd}`.

### 2.6 Step 6 (the residue step, through Euler's formula)

**What TA asks.** For each listed `ω_h` and each `k ≥ 1`:

`res_A(η) = 0`, where `η := ω_h·(φ/c − 1)ᵏ`.

**Rewriting `η`.** Let `Ψ_k := (ψ/c − (x − x_A)^{Nd})ᵏ ∈ R`. Then

`η = h·Ψ_k / (F_y·(x − x_A)^{kNd}) · dx`.

**Poles over `x_A`.** By H6, `F_y ≠ 0` at every point over `x_A`, so `ω_h` is regular there. `(φ/c − 1)ᵏ` has its
only pole at `A`. So `η` has no pole at the other points over `x_A`.

**Lemma 4** (with `ρ := h·Ψ_k/(F_y·(x − x_A)^{kNd})`, and `x − x_A` a uniformizer at `A` by H6) gives:

`res_A(η) = res_{x=x_A}(Tr(ρ)·dx)`.

**Lemma 3** gives `Tr(ρ) = β(x)/(x − x_A)^{kNd}`, with `β := coef_{n−1}(h·Ψ_k)`.

**The degree of `β`.** By Lemma 2:
- `cdeg(ψ/c − (x − x_A)^{Nd}) ≤ Nd`, since both terms have pole order `≤ Nd` at infinity;
- `cdeg(Ψ_k) ≤ kNd`;
- `cdeg(h) = deg h ≤ n − 3`.

So `cdeg(h·Ψ_k) ≤ kNd + n − 3`. Hence `deg β + (n − 1) ≤ kNd + n − 3`, that is

`deg β ≤ kNd − 2`.

**The residue.** The residue of `β/(x − x_A)^{kNd}·dx` at `x_A` is the coefficient of `(x − x_A)^{kNd−1}` in
`β`, which is 0. So `res_A(η) = 0`.

**Change of uniformizer (y-chart only).** TA reads the residue in `s`. In the y-chart `s ≠ x − x_A`, and the
residue's independence of the uniformizer is used. It is standard in characteristic 0, and is an additional Lean
piece. In the x-chart nothing is needed.

*Compared with ADR 0038.* There, summing over the sheets killed `yᵐ`, `n ∤ m`. Here Euler's formula reads off
`coef_{n−1}`, which plays the same role. Neither uses a residue theorem on `C̃`. `ω_h` is used only at the points
over `x_A` (regular there by H6) and through `deg h ≤ n − 3`. Its global holomorphy is not used in step 6.

### 2.7 Step 7 (tiny Abel and Lemma L, reused) and the end of the proof

**Integrality of the differentials.** `ω_h` is integral on A's disc in `s`:
- in the x-chart, `1/F_y(x_A + s, Y(s)) ∈ ℤ_p⟦s⟧ˣ`;
- in the y-chart, `ω_h = −h·dy/F_x`, and `1/F_x(X(s), y_A + s) ∈ ℤ_p⟦s⟧ˣ`.

**Tiny Abel.** TA, with steps 5 and 6, gives `Λ_h(X) = 0` for every `h`. Here `Λ_h` is the sum of `∫ω_h` over the
zeros, minus the poles, inside the disc. It is linear in `N`, so `N·Λ_h(X) = 0` and `Λ_h(X) = 0`.

**Lemma L and T6.** LL gives `Λ ≡ M·δ (mod p^{μ+1})`, with:
- `δ` the elementary symmetric functions of `W`'s roots;
- `μ ≥ 1` by H7.

With rank `d` mod `p` (H9), T6's `kernel_core` gives `δ = 0`. So `W = s^d` and `E = d·A`, against H8. ∎

**What is reused unchanged.** TA and LL take as input only:
- the disc;
- an integral parameter;
- integral differentials;
- the hypothesis `Disc.Hyp.spec` (step 5);
- the residue condition (step 6).

None of them refers to the curve's equation. This matches the spike's observation that steps 6–7 carry over
unchanged (§5 there; 123 of 123 congruences held).

### 2.8 Where this departs from the spike's sketch (`spike-g5general` §5)

1. **Any degree `n ≥ 3`.** The spike was written for `n = 4`. The argument uses only H1–H9, and `ω_h` ranges
   over `deg h ≤ n − 3`.
2. **Step 2 is one count for every tube, including `T_0`.** The spike treated `T_0` through `W^N` and check (i),
   and the other tubes through `Res_y(R_j, ·)`. Here all tubes use the same zero count, and check (i) enters as
   "`Σ_{T_0} ord(φ) = 0`".
3. **The y-chart is handled explicitly** (step 5's division by `V^{Nd}`, and the change of uniformizer in step 6).
   The spike stated the y-chart case without these two points (24 of its 123 passing cases were in the y-chart).
4. **Step 6 does not need the `ω_h` to be holomorphic at infinity.** The degree bound comes from `deg h ≤ n − 3`
   directly. So the soundness proof needs neither the genus formula nor that the `ω_h` span the holomorphic
   differentials. Those matter for **completeness** (the rank check can pass at all), not here.
5. **H6 is stated as a hypothesis.** The spike noted it ("or a different projection"); 127 of its 133 curves
   met it. Without it, Lemma 4 needs the general compatibility of residues with traces at a ramified fibre
   (Tate's residues, or Puiseux), which is a larger Lean piece.

### 2.9 Evidence and degenerate settings

**Numerical evidence (from the spike; all at `n = 4`).**

| What the spike checked | Step it bears on | Result |
|---|---|---|
| `v(Λ) = μ` and `v(Λ − M·δ) ≥ μ + 1` | steps 5–7, end to end | 123 of 123 |
| `Λ = 0` on principal divisors (N1) | steps 1–6 | 8 of 8 |
| the exact residue step N4′ | step 6 | zero for `deg h ≤ 1`, nonzero for `deg h = 2, 3` |
| the fibre-mate forgery (N7, N7b) | Lemma 8: two coordinates needed | as predicted |
| control U | step 4 must not use "units are constant" | as predicted |

**Numerical evidence at `n = 5` (genus 6; the lead's request of 2026-12-08, before the review).** Harness:
`~/scratch/adr62/n5/` (scratch, PARI/GP): `pqn.gp` is the spike's `pq.gp` generalized to degree `n`, `batteryn.gp`
the spike's battery with `p`-adic series, `n5.gp`, `n5y.gp` and `n5neg.gp` the batches and controls; run 2026-12-08
through `scripts/heavy_run.sh` (the x-chart batches and controls) and `heavy_run.sh --light` (the y-chart batches).

*Construction.* Random quintics `y⁵ + Σ c_ij x^i y^j` (coefficients in `[−2, 2]`), with two coefficients solved so
that the curve passes through `A = (0, 1)` and through a second rational point `P` in `A`'s residue disc. Then
`k(P − A)` lies in the kernel of reduction for every `k`, with no need for `#J(F_p)`. For `k = 1..10`,
`X_k = red_A(k(P − A)) = E_k − d_k·A`, so `d` runs through `1..g = 6` (`d = 6` for `k ≥ 6`). Ten seeds per prime,
`p ∈ {3, 5, 7, 11, 13}`, working precision 20.
- **x-chart batch:** `P = (p, 1 + p·b)`. This construction **cannot produce a y-chart case**. `P − A ≡ p·(1, b)`
  gives `F̄_x(Ā) + b·F̄_y(Ā) = 0`, so `F̄_y(Ā) = 0` would force `F̄_x(Ā) = 0`, i.e. `Ā` singular (H4 fails). All 30 of
  its curves are in the x-chart.
- **y-chart batch:** `P = (p²·a, 1 + p)`, `a = ±1`, with `c00, c01` solved. That gives `F̄_y(Ā) = 0` and a vertical
  tangent; H4 then needs `F̄_x(Ā) ≠ 0`. All 32 of its curves are in the y-chart, each with the x-fibre ramified at `Ā`.

*Predictions checked on every row*, each made independently of `Λ`:
- check (i), `D̄ = d·Ā` (Weierstrass degree `= k`);
- the Taylor rank equals `d` iff `ℓ(dĀ) = 1` (Riemann–Roch; `ℓ` computed from function spaces mod `p`);
- Lemma L's congruence `v(Λ − M·δ) ≥ μ + 1`;
- `v(Λ) = μ` whenever the rank is `d` (H9);
- both coordinate norms accept;
- linearity `Λ(X_k) = k·Λ(X_1)` to precision `≥ 14`.

| batch | curves run | hypothesis skips | rows `(curve, k)` | H9 holds: `v(Λ) = μ` | H9 fails (`ℓ(dĀ) ≥ 2`; the theorem is silent) | `(curve, k)` skipped on a PARI error | FAILS |
|---|---|---|---|---|---|---|---|
| x-chart | 30 of 50 | H4 18, H2 2 | 298 | 273 of 273 | 25 (5 curves) | 2 (1 curve) | 0 |
| y-chart | 32 of 50 | H4 14, H2 2 | 320 | 271 of 271 | 49 | 0 | 0 |

- **The H9-fails rows are where `Ā` is a Weierstrass point mod `p`.** They break down as follows:
  - flex order 3: `ℓ(6Ā) = 2`, the doubled tangent line;
  - a total flex (flex order 5): `ℓ(4Ā) = 2` already, so H9 fails from `d = 4`;
  - flex order 2 with `ℓ(6Ā) = 2`: presumably a conic meeting `C̄` at `Ā` with multiplicity `≥ 6` (my reading;
    the harness reports only `ℓ` and the ranks).

  On every such row the Taylor rank was `d − 1`, as Riemann–Roch predicts. Lemma L's congruence, the norms and
  linearity still held there. These checks are unconditional; the theorem itself claims nothing on these rows.
- **The PARI skips.** Run 1 had PARI's stack capped at 4 GB. Run 2 raised it to 8 GB (the lead: a larger stack, not
  skips). Even so, one `factorpadic` call overflowed 8 GB: p = 7, curve 5, `k = 9` (`d = 6`). Its remaining `k` (9 and 10) were skipped. That curve is one of the five H9-failing ones (flex
  order 3), so the skipped pairs would have exercised only the unconditional checks.
- **Corrections from run 1 (2026-12-08, stopped and re-run):**
  - **A wrong check in my harness.** The harness asserted "single disc ⇒ `ℓ(dĀ) = 1`". Only the converse holds:
    `ℓ(dĀ) = 1` ⇒ single disc, because `dĀ` is then the only effective divisor in its class. With `ℓ ≥ 2`,
    `D̄ = dĀ` is still possible. That wrong check produced 5 "FAILS" at `p = 3`. Run 2 counts such rows as
    "H9 fails" instead of failing them.
  - **Lost batches.** PARI's stack overflow aborted a whole batch while gp still exited 0.
  - Harness fixes found while building it: `wpoly` dropped multiplicities; the number of series terms is now scaled
    with `d`; the `p`-adic mode is used for the series.

*Controls* (`n5neg.gp`, `NEG FAILS = 0`):
- **N1** (principal `X = div(1 + p·h)`, `h ∈ L(7A)`, `k = 7 > g`), at `p = 3, 5, 7, 11`: `v(Λ) ≥ 19` (zero to
  precision 20), and the rank is 6 of 7, so H9 rejects.
- **N2** (`A` a flex over ℚ, so `ℓ(6Ā) = 2`), at `p = 5, 7, 11, 13`: rank 5 of 6. Only the rank check (check (ii))
  rejects.
- **N4′**, the exact residue step over ℚ, at `p = 5, 7`: `res_A(h·dx/F_y)·h_7^j = 0` for every `deg h ≤ n − 3 = 2`,
  and nonzero for all three cubics. This is step 6's degree bound.
- **N5** (`Q = (1, 1)` outside `A`'s disc, `k ≤ 3`): the x-norm rejects. The Y-norm accepts: `y(Q) = y(A)`, a
  y-fibre-mate, as with N7 at `n = 4`. So two norms are needed (Lemma 8). The honest in-disc control on the same
  curve is accepted.

**Not checked numerically:**
- `n ≥ 6`;
- `A` at infinity, or of degree `> 1` (outside H5 anyway);
- `p = 2` (outside H3);
- multi-disc reductions (none occurred in either batch at `n = 5`);
- how often the y-chart arises at `n = 5` for curves not built for one chart or the other: each batch's chart was
  forced by its construction.

**Degenerate settings (pre-sign-off checklist item 2, for the paper argument).**

| Setting | What happens |
|---|---|
| `n = 3` (`g = 1`, only `h = 1`) | H9 forces `d = 1`: `E = P` with `P ≠ A`, `P̄ = Ā`. The theorem says `P − A` is non-torsion, i.e. the kernel of reduction of an elliptic curve over `ℚ_p` (`p` odd, unramified) is torsion-free. That is the classical fact, a **sanity check** on the statement. The `1 × 1` matrix `[1/F_y(Ā)]` (or `[−1/F_x(Ā)]`) always has rank 1, so H9 is automatic. |
| `d > g` | H9 impossible: the theorem is vacuous, not false |
| `E = d·A` | excluded by H8. It is principal-compatible (`N·X = 0`), so H8 is needed. |
| `Ā` a flex or hyperflex | H9 fails at `d = g` (spike N2, N3): vacuous |
| a point of `E` over `x_A`, other than `A` | allowed: step 2's count is unchanged; step 5's `V`-division covers it in the y-chart |
| `E` with points of degree `> 1` | allowed: `W` is the product over the ℚ̄-points; H7 reads all of them |
| `F_y(A) = 0` over ℚ (vertical tangent at `A`) | excluded by H6 |
| `F̄_y(Ā) = 0` but `F_y(A) ≠ 0` | the y-chart: steps 5 and 6 as above |
| `ψ̄` has a factor `p` everywhere | removed by step 1's scaling |
| `c` | a `p`-unit by step 4 (`c̄ ≠ 0`) |
| `F_n` not squarefree mod `p` (tangent to the line at infinity mod `p`) | not needed. Step 1's degree bound is over ℚ (H2) and only survives reduction. **H4 alone does not imply `F̄_n` squarefree, and the proof does not need it.** The scoping report listed it among the good-reduction conditions; for soundness it can go (§2.10 question 4). |

### 2.10 Questions for the reviewer

1. **Step 2's specialization and counting.** In particular, the formula "zeros minus poles of `N_j(a)` equals
   `Σ_{T_j} ord_P(a)`" at ramified points of `x` inside a tube (`e_P > 1` over ℂ_p). Is it stated and used
   correctly?
2. **Lemma 6.** Is `Ā_j` the completion at `Q̄_j` when `e_j > 1`, and is `v_t(N_j a) = f_j v(a)` right there?
3. **Step 5's division by `V^{Nd}` in the y-chart.** Is the order inequality at the zeros of `V` complete?
4. **Is H4 (projective smoothness of `F̄`) more than the proof uses?** Used:
   - irreducibility of `C̄` (`R̄` a domain);
   - smoothness at the points of `x̄_A`'s fibre (Lemma 6);
   - smoothness at `Ā` (A's parameter);
   - smoothness of `C` over ℚ (Lemma 1, via H4).

   Smoothness at infinity mod `p` appears unused, beyond the irreducibility it gives.
5. **Step 6 without global holomorphy of `ω_h`.** Is the argument complete as stated?
6. **TA and LL's interfaces.** The reviewer should confirm against ADR 0038 step 4 that step 5's conclusion is
   exactly their hypothesis, with `D = s^{Nd}`.

### 2.11 New Lean pieces this argument needs (for the estimate; no Lean in P0)

- **Lemma 1:** normality of `ℚ[x, y]/(F)` for smooth affine `F` (P1's open Mathlib question).
- **Lemma 2:** the degree at infinity.
- **Lemma 3:** Euler's trace formula.
- **Lemma 4:** formal branches over an unramified point, and the trace as a sum of conjugates.
- **Lemma 5:** Hensel factorization over `ℤ_p⟦t⟧`.
- **Lemma 6:** completion of `R̄` at `x − x̄_A`, the CRT, and the norm–valuation formula in a complete DVR.
- **Lemma 7:** Weierstrass preparation over `ℤ_p` (check the library).
- **Lemma 8:** two coordinate norms (small).
- **y-chart only:** residue invariance under change of uniformizer, and step 5's division.

**Open question for the reviewer: restricting the checker to the x-chart** (the lead, 2026-12-08: to be decided
after the review).

The option is to accept a certificate only when `F̄_y(Ā) ≠ 0`, so that A's parameter is always `s = x − x_A`.

*What it removes.* The two y-chart-only Lean pieces:
1. **Step 5's division by `V^{Nd}`** (§2.5). In the y-chart, `x − x_A = s·V(s)`, and `V` can vanish in the disc,
   at the other points of `T_0` with `x = x_A`. The argument divides `ψ` by `V^{Nd}` in `ℤ_p⟦s⟧`. That needs:
   - the order inequality at each zero of `V`;
   - Weierstrass preparation of `V` (Lemma 7 with `b = 0`);
   - the remainder argument for `V_0^{Nd}`.

   In the x-chart `V = 1`, and the step is the identity.
2. **Residue invariance under a change of uniformizer** (§2.6). TA reads the residue in `s`, but Lemma 4 computes
   it in `x − x_A`. In the y-chart these differ, so step 6 needs `res` to be independent of the uniformizer. In the
   x-chart they are the same parameter.

With these goes the y-chart's form of `ω_h`'s integrality in §2.7 (`ω_h = −h·dy/F_x`, with `1/F_x` a unit on the
branch). That is a one-line identity, not a separate piece.

*What it costs in generality.* Nothing in which curves or classes the integrator can certify, as far as we can
see. It does restrict which `(A, p)` pairs a certificate may use:
- **Which primes are lost.** By H6, `F_y(A) ≠ 0` over ℚ. So `F̄_y(Ā) = 0` only for the finitely many `p` that
  divide the numerator of `F_y(A)`.
  - For those `p`, the producer must choose another prime, or another base point.
  - Or it applies a linear change `x ↦ x + λy`. This needs `F_n(λ, 1)` to be a `p`-unit, after which dividing by
    it restores H1, and `λ·F̄_x(Ā) + F̄_y(Ā) ≠ 0`, which holds for every `λ ≢ 0` because `F̄_x(Ā) ≠ 0` (H4). H6
    must also hold again in the new coordinates.
  - For `p > n`, some `λ ∈ {1, …, p − 1}` always works. For `p ≤ n`, every `λ` may fail.
  - The change of coordinates is itself a (small) checked step: principality transported along the linear
    isomorphism of the coordinate rings.
- **How often.** In the spike (`n = 4`), 24 of the 123 passing cases were in the y-chart. Heuristically,
  `F̄_y(Ā) = 0` happens with probability about `1/p` for a random curve, and the spike's primes were small
  (`p ≤ 11`). The degree-5 check (§2.9) cannot give a natural count, because each of its batches forces its
  chart by construction. It does exercise the y-chart's two pieces (§2.5's `V`-division and §2.6's change of
  uniformizer) end to end: 320 y-chart rows, with 0 FAILS.
- **When it matters.** It matters only if the producer has to use a particular `p`, for example the only small
  good prime at which `P̄ − Ā` has small order. Then it would need the change of coordinates, or fall back to
  `unknown`.

*Questions for the reviewer:*
- Is the y-chart argument (§2.5's division by `V^{Nd}`, §2.6's change of uniformizer) complete as written?
- Is anything else in §2.3–§2.7 chart-dependent that this list misses?
- Is the change of coordinates `x ↦ x + λy` a sound substitute for the y-chart, given H1, H2 and H6 in the new
  coordinates?
