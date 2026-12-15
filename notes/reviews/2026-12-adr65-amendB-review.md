# Review: ADR 0065 amendment B (§18.10–§18.11), a replacement proof of §10.4 steps 2–4

Reviewer: independent top-level session, 2026-12-15, brief §18.12.
Commit reviewed: `adr65-c5b1` at `9b76c1d8`, read in a detached worktree (`~/scratch/review-adr65-amendB/wt`), which was
removed after the review. No repository file was changed.

**Verdict: adopt B with changes.** B.0–B.4 prove (3C) from T1's hypotheses. I found no gap in steps 2–4 and no
counterexample. There is an independent reason why no counterexample can exist (§3). The changes needed are about what
B leaves out downstream. B says steps 5–7 are "unchanged", but step 5 (and, in Lean, step 6) took a per-point zero
identity from Lemma C6′ or the M4 point identity, and B removes that. B's own machinery supplies a replacement in a few
lines (M1). The C5b split and estimate should also say where B.1 and B.3 live, since I3 needs them as well (M2).

## 0. What I read and ran

- I read ADR 0065 §10.1–§10.4 (with §10.2's HC9/U1 paragraph and Lemmas C4, C5, C6, C6′, C8, C9), §18.3–§18.4 and
  §18.10–§18.12.
- I read the definitions on this commit: `Risch/GC/C5b/Defs.lean` (`checkPtA`, `IsPlaceA`, `fibMul`, `checkTube`,
  `thetaA`, `checkSep`, `taylorC`), `Risch/GC/C5/Defs.lean` (`goodRedC`, `redMC`), and T1's hypotheses in
  `Risch/GC/C5b/Steps.lean`.
- I read the draft's I2 and I3 statements (`~/scratch/adr65/c5b/draft-v1-frozen/Draft.lean`, `ck_step234` and
  `ck_step56`).
- I checked that the M4 names B cites exist, and read their statements: `hensel_zpt` (`HenselZpT.lean`),
  `charpolyAt_root` and `checkI_root` (`B2.lean`), `d_eq` (`Step234b.lean`), `orderAt_mul` and `weierstrass_count'`
  (`Weierstrass.lean`), `eq_zero_of_dvd_comp` and `eq_C_mul_of_dvd_comp` (`TubeAlg.lean`). I also read the headers of
  M4's `Step56a`–`Step56i`, and ADR 0062's step 5 (its review M2 text).
- I re-read §18.11's search scripts (`~/scratch/adr65/c5b/hc4/search.gp`, `run.out`).
- I ran a new search with `d = 2`, on genus 2 and genus 3, with a positive control (§3.2). PARI ran under
  `nice -n 19`, with no lock. Everything is in `~/scratch/review-adr65-amendB/d2/`.

## 1. Step-by-step check of B.0–B.4

**B.0.**
- `𝒜_R = Rⁿ` with table `c(x_A + t)` is a commutative ring. `c_{ijk} ∈ ℤ_(p)[x]`, because `goodRedC`'s `redMC`
  returns `none` unless every entry of `mc.m` is `p`-integral. `x_A ∈ ℤ_(p)` by `hxA`.
- `ψ̂ ∈ 𝒜_R` by I1. The reductions `𝒜_R/(p, t) = F̄` (`fibMul`'s table) and `𝒜_L/(t) = F` are as stated.
- Correct.

**B1.1.**
- `checkTube` gives `w̄ᵢε̄ = āᵢε̄`, so `uε̄ = Ā(u)ε̄`, and `ε̄F̄ = 𝔽_p·ε̄`.
- `λ̄₀` is tied to `θ`. On this commit `thetaA` is computed: `Σ θᵢ(x_A)aᵢ`, not supplied. So `λ̄₀ = Ā(θ̄)`, and `θ̄` acts
  on `ε̄F̄` as `λ̄₀`.
- I checked this because, with a free `λ̄₀`, `checkSep` alone would not tie it. If `θ̄ − λ̄₀` is invertible on all of
  `F̄`, then `η̄ := (θ̄ − λ̄₀)⁻¹(1 − ε̄)` passes the check.
- The `(1 − ε̄)` block and the product of the characteristic polynomials are right. `Ḡ(λ̄₀) = ±det(θ̄ − λ̄₀ | (1 − ε̄)F̄)`
  is nonzero.
- Correct.

**B1.2.**
- `hensel_zpt` takes a monic `P ∈ ℤ_p⟦t⟧[X]` and pairwise coprime monic factors of its reduction mod `(p, t)`. That is
  exactly `χ_θ` with the factors `T − λ̄₀` and `Ḡ`.
- Correct.

**B1.3.**
- Cayley–Hamilton for multiplication by `θ̂` on the free module `𝒜_R`, applied to `1`, gives `χ_θ(θ̂) = 0`.
- The computation `G(θ̂)² = G(λ)G(θ̂)` is right.
- Correct.

**B1.4.**
- `Ḡ(θ̄) = Ḡ(λ̄₀)ε̄`. On the `(1 − ε̄)` block this is Cayley–Hamilton for that block.
- `ε₀𝒜_R` is a direct summand. Its fibre is `ε̄F̄ = 𝔽_pε̄`, and Nakayama gives `ε₀𝒜_R = Rε₀`.
- `R` is a domain and `ε₀ ≠ 0`, so `ι₀` is well defined and a ring homomorphism.
- Correct.

**B1.5.**
- `χ_A` on `ℤ_pⁿ` (table `c(x_A)`) is a ring homomorphism by `checkPtA`, with `a` `p`-integral (`ha`).
- `Ā(ε̄) = 1` follows from `ε̄ = ε̄² = Ā(ε̄)ε̄` and `ε̄ ≠ 0`. `ℤ_p` has only the idempotents 0 and 1.
- Correct.

**B2.1.**
- A nilpotent `z` has `zu` nilpotent, so `Tr(zu) = 0` (in any characteristic).
- So `zᵀ·T(x_A) = 0`, where `T(x_A)` is `trM` evaluated: traces commute with base change. `det T(x_A) = D(x_A) ≠ 0`
  (`hD`).
- Correct.

**B2.2.**
- `F` is a reduced finite `ℚ_p`-algebra, so the intersection of its maximal ideals is 0.
- A maximal `𝔐` contracts to a prime of the finite `ℚ`-algebra `O/(x − x_A)`, hence to a maximal ideal `P` of `O`
  containing `x − x_A`.
- For `P = 𝔪_A`: `O/𝔪_A = ℚ` and `ℚ_p` is flat over `ℚ`, so `𝔐 = 𝔪_A F = ker(χ_A ⊗ ℚ_p)`.
- `𝔪_A = ker χ_A` follows from `IsPlaceA`. `g − χ_A(g) = Σ (gᵢ(x) − gᵢ(x_A))wᵢ + Σ gᵢ(x_A)(wᵢ − aᵢ)`, so
  `ker χ_A ⊆ vA`, and both ideals are maximal.
- Correct.

**B2.3.**
- At `P ≠ A` over `x_A`: `ord_P ψ = Nd·e_P + N·E(P) ≥ Nd`. In a Dedekind domain this gives `ψ ∈ P^{Nd}`.
- Distinct maximal ideals are pairwise coprime, so `⋂ P^{Nd} = ∏ P^{Nd} = (∏ P)^{Nd} = (⋂ P)^{Nd}`.
- If `A` were the only place over `x_A`, then `J = O`, and B2.2–B2.4 hold trivially. It is not: `dim O/(x − x_A) = n ≥ 2`.
- Correct.

**B2.4.**
- `(1 − ε₀)^{Nd} = 1 − ε₀` distributes one factor `(1 − ε₀)` to each of the `Nd` factors `ĝ`.
- The descent `Rⁿ ∩ t^{Nd}Lⁿ = t^{Nd}Rⁿ` is coefficientwise.
- Correct.
- This is the heart of B, and it is a real simplification. At `t = 0`, in characteristic 0, the étale fibre already
  separates `A` from the other places. Divisibility by `t` once per factor of `J` then gives `t^{Nd}`, with no norms
  and no normality of `Ō`.

**B3.1.**
- `χ(x)` and `χ(θ)` are roots of the monic `p`-integral `normCoord`s. `checkI_root` gives the disc bounds, centred at
  `x_A` and `thetaA = θ(A)`.
- Correct (plumbing note: L2).

**B3.2.**
- `wᵢ` is integral over `ℤ_(p)[x]`, because `O_(p)` is a ring (HC2's table, `w₀ = 1`) and finite over `ℤ_(p)[x]`.
  `χ(x)` is integral, so `χ(wᵢ) ∈ 𝒪_{ℂ_p}`.
- Evaluation of `ℤ_p⟦t⟧` at `|t₀| < 1` is a ring homomorphism. Multiplicativity uses `c_{ijk}(x_A + t₀) = χ(c_{ijk}(x))`.
- Correct. This answers brief item (i)'s example: HC2 gives the integrality of `χ(wᵢ)` at every point of `E`, with no
  hypothesis beyond the `p`-integral table.

**B3.3.**
- `η'` has constant coordinates. `(θ̂ − θ(A))η' ≡ 1 − ε₀` mod `(p, t)`, by `checkSep`'s vector, which is `θ̂(0) mod p`
  minus `thetaA`, together with B1.4.
- `χ̂` maps `(p, t)𝒜_R` into `𝔪_{ℂ_p}`, and `𝒪_{ℂ_p}` is a domain.
- Correct.

**B3.4.**
- `O = ℚ·O_(p)`. Correct.
- A consequence worth recording: inside A's tube, `x` separates the geometric points of `E`, and `t₀ = 0` forces
  `χ = χ_A`.

**B3.5.**
- `ord_v ψ ≥ N·E(v)`, for `v = A` as well (`ord_A(x − x_A) ≥ 1`).
- Clear the `p`-power denominators factor by factor. `ι₀(ĥ)(t₀) = χ(h) = 0` for `h ∈ v ∩ O_(p)`.
- Correct (Lean note: L2, the sum rule for `orderAt`).

**B3.6.**
- There are `[O/v : ℚ]` embeddings `O/v → ℂ_p` (characteristic 0, `ℂ_p` algebraically closed).
- `d_eq` states `d = Σ_v E(v)·finrank(O/v)`, from `hix`.
- Correct.

**B3.7.**
- `weierstrass_count'` counts every zero of `f` in the open disc. B3.6 counts a subset of them, so the inequality
  goes the right way.
- Correct.

**B.4.**
- `ψ̂ = ψ̂ε₀ + ψ̂(1 − ε₀)`, so (3C) follows, and step 4 is as in §10.4.
- Correct.

**HC usage table (B.5).** I agree with it, and in particular that HC4 proper is never read. B uses the following, and
nothing more:
- from `hgood`, only that `redMC` exists, hence the `p`-integral table;
- from `checkSep`, the `p`-integrality of `θ`'s coordinates and the fibre identity;
- `thetaA` computed from `(θ, x_A, a)`;
- `ha`, `hxA`, `hD`, `hvA`, `hix`, `hiθ` and `hEaff`.

B uses no hypothesis that T1 lacks, and none beyond what it gives.

## 2. Findings

### M1 (Medium): step 5 is not "unchanged"; B must supply the per-point zero identity that C6′ supplied

- **Where.** §18.10 B.4 says "Steps 5–7 are unchanged". §10.4 step 5 says "the rest is PK′'s step 5 verbatim:
  `ψ′ = u·W^N`".
- **What PK′'s step 5 needs.** It needs an upper bound at every `t₀` of the open disc:
  `ord_{t₀} ψ′ ≤ N·ord_{t₀} W`. This is the hypothesis of M4's `dvd_of_orderAt_le` (`Step56c.lean`). M4 gets it from
  the point identity (`Step56b.lean`, `order_normCoord_ge`, through `b1_main` under `SmoothCp`). ADR 0062's step 5
  (review M2) uses "`ord_P(ψ) = …` with equality at every `P`".
- **What §10 had.** In class C that identity was Lemma C6′ (zeros of tube-0 functions are places in the tube). B
  removes C6′ from T1's proof and gives only the lower bound B3.5 at the points of `E`.
- **Not fatal: B's own pieces close it.**
  - By (4C), `ψ′ = ι₀(ψ̂)/c ≡ s^{Nd}` mod `p`. So by `weierstrass_count'`, the zeros of `ψ′` in the disc number
    exactly `Nd` with multiplicity.
  - By B3.4 and B3.6, `W(s) = u_x(x_A + s)` has root `t₀ = χ(x) − x_A` of multiplicity exactly `E(v)` for each `(v, χ)`,
    and no other roots.
  - By B3.5, `ord_{t₀}ψ′ ≥ N·ord_{t₀}W` at each of those roots.
  - The two totals are both `Nd`, so equality holds at every `t₀`, and `ψ′` has no other zeros in the disc. That is
    `dvd_of_orderAt_le`'s hypothesis.
- **I3's last conclusion also needs a source.** `W = sᵈ → E = d·A` follows from B3.3: if every `t₀` is 0, then
  `χ = χ_A`, so `v = vA`, and the degree forces `E = d·A`.
- **Step 6's other branches (related).** The residue argument needs `ι_P(ψ/c) ∈ s^{Nd}·Ω⟦s⟧` at each branch `P ≠ A`
  over `x_A`. M4 took this from the point identity (`Step56h` header: "at the other sheets ψ vanishes to order ≥ Nd
  (point identity)"). Lean's Lemma C4, `trace_eq_sum_branches`, is stated over `n` distinct embeddings, not over
  places.
  - B2.3's `ψ ∈ J^{Nd}` gives this directly. A non-A branch at `s = 0` is a character of `O/(x − x_A)` other than
    `χ_A`, so its kernel contracts to a maximal ideal `≠ 𝔪_A` containing `x − x_A`, and it kills `J`.
  - `wᵢ*` is regular there (HC6). So step 6 needs no identification of branches with places either.
- **Fix.** Add a paragraph B.4a stating these three uses (step 5's equality, step 6's other branches, and `W = sᵈ ⇒
  E = d·A`), each with its source in B. Then say "steps 5–7 go through with these replacements" instead of
  "unchanged".
- **Cost.** About 150–300 lines, not in B's estimate.

### M2 (Medium): B.1 and B.3 are needed by I3 too; the split and estimate should say so

- **I3 does not receive B's objects.** The signed-off draft's I3 (`ck_step56`) receives only (4C). It must rebuild
  `ε₀`/`ι₀` (B.1) for step 5's branch and for Lemma C9, and the count of B3.1–B3.6 for M1.
- **B's estimate counts them once.** It counts B.1 and B.3 under steps 2–4 (C5b-2) only.
- **Fix.**
  - State B.1 (`ε₀`, `ι₀`, B1.5) and B3.1–B3.4 as standalone lemmas from T1's hypotheses. They need no `φ`.
  - State B3.5 for any `ψ` with `ord_v ψ ≥ N·E(v)`.
  - Use them in both I2 and I3, and say in §18.4 which part builds them.
  - Re-state the C5b-2 and C5b-3 estimates and stop rules on that basis. C5b-3's 3,900 was set when step 5 relied on
    C5b-2's C6′.
- This is planning, not mathematics, but the stop rules depend on it.

### L1 (Low): build the algebra as a tensor product rather than `Rⁿ` with a table

- B.0 defines `𝒜_L = Lⁿ` with the table `c(x_A + t)`, and says it is commutative and associative "because the table's
  identities hold in `ℚ[x]`".
- In Lean that is a set of associativity and commutativity identities to prove for a hand-built multiplication.
  Defining `𝒜_R := O_(p) ⊗_{ℤ_(p)[x]} ℤ_p⟦t⟧` with the basis `wᵢ` (Lemma C5's `Ô`) gets the ring structure free.
- The table then appears only as the coordinate formula, which `fibMul` and `checkTube` need.
- This matters for the B.0 estimate (600–1,200).

### L2 (Low): plumbing B3 cites that needs adapting

- **`charpolyAt_root`.** Its hypothesis is a plane point `OverPlC σ C v ξ η`. From `χ`, take `(ξ, η) = (χ(x), χ(y))`
  and prove `OverPlC`; it holds because `χ` kills `v ∩ ℚ[x][y]`. Alternatively, prove directly that `χ(c)` is a root of
  `charpolyAt v c`.
- **The count of `χ`'s.** "`f_v` of them" needs Mathlib's count of algebra homomorphisms of a separable extension into
  an algebraically closed field. `d_eq` is stated with `finrank`.
- **`orderAt` on sums.** B3.5's "at least the minimum on sums" has no M4 lemma: there are only `orderAt_mul`,
  `orderAt_unit` and `orderAt_coe`. A small lemma is needed (`recentre` is additive, and `PowerSeries` order of a sum is
  at least the minimum).
- **`ord_{t₀}(p^a f) = ord_{t₀} f`.** This needs its own small lemma. `orderAt_unit` does not apply, since `p^a` is not
  a unit of `ℤ_p⟦t⟧`. Use `recentre(p^a f) = p^a·recentre f`, with `p^a ≠ 0`.
- None of these is a gap.

### L3 (Low): the strength of §18.11's evidence

- The search fixes C1's basis `{1, y}`, so HC4 fails only through `p ∣ disc f`. It covers `d = 1` and hyperelliptic
  models only, as §18.11 says.
- The section's "why it can hold" covers elliptic curves. §3 below gives the general reason, which I recommend recording
  in the ADR beside the search, since it is the actual explanation of the red flag.

## 3. Item (ii): HC4's absence is not a gap

### 3.1 Why no counterexample exists

Independently of B's proof, the statement without HC4 follows from standard arithmetic geometry. This is for `k = ℚ`,
`p` odd and unramified, which is T1's setting.

1. **`Ā` is a smooth point.** `O_(p)` is free over `ℤ_(p)[x]` (HC2), so `Spec O_(p) → 𝔸¹_{ℤ_(p)}` is finite and flat.
   HC10 says the fibre over `x̄_A` has a factor `𝔽_p` at `Ā`, of length one. So the map is unramified at `Ā`, hence
   étale there, and `Spec O_(p)` is smooth over `ℤ_(p)` at `Ā`.
2. **A regular model.** Take a proper flat model `𝒳` containing `Spec O_(p)`, and resolve it to a regular model
   (Lipman) without changing the smooth locus.
3. **The class of `E − dA` lies in the kernel of reduction.**
   - The closures of `A` and of `E` meet the special fibre only at `Ā`: `E`'s geometric points lie in A's disc (HC7).
     `A` gives a section through a component of multiplicity one.
   - So `𝒪(Ē − d·Ā)` restricts trivially to every component of the special fibre.
   - By Raynaud, `Pic⁰` of the regular model maps onto the identity component of the Néron model. So the class lies in
     the kernel of reduction `J¹(ℚ_p)` of the Néron model.
4. **No torsion.** `J¹(ℚ_p)` is the formal group's group of points, which is torsion-free for `e = 1 < p − 1`
   (`p ≥ 3`). So `N·(E − dA) ~ 0` forces `E ~ dA`.
5. **Conclusion.** HC9 (rank `d` mod `p`, hence over `ℚ`) gives `ℓ(dA) = 1`, so `E = dA`, against HC8.

Nothing here needs good reduction elsewhere on the special fibre. This is the general form of §18.11's elliptic-curve
remark, and of the known fact that Chabauty–Coleman's local arguments need only that the residue disc be smooth (as in
Katz–Zureick-Brown; cited from memory, **unverified**). So for any `d` and any curve, hyperelliptic or not, there is no
counterexample with HC4 false and every other hypothesis true. B's proof is the explicit, local, Lean-friendly form of
this argument.

### 3.2 Search with `d = 2`

- **Curves.** `y² = f(x)`, `f` monic squarefree, at odd `p ≤ 13` dividing `disc f`, so HC4 fails for the basis
  `{1, y}`.
- **Divisors.** `E = (u, v)` in Mumford form, effective of degree 2, with `u ≡ (x − x_A)²` and `v(x_A) ≡ y_A` mod `p`,
  so both points are in A's disc. `y_A` is a `p`-unit, so HC6, HC10 and the separator `θ = y` hold. `E ≠ 2A`.
- **HC9 for `d = 2`.** On genus 2, `ω₀ = dx/2y` and `ω₁ = x dx/2y`, and the 2×2 Taylor determinant is `c₀²` with
  `c₀ = 1/(2y_A)`, a `p`-unit. On genus 3 the matrix has three rows and contains that minor.
- **Test.** `E − 2A` for order ≤ 40.
- **Control.** `y_A ≡ 0` mod `p`.

**Results** (`d2/d2.out` and `d2/ctlsum.out`; PARI 2.17.2):

| run | curves | divisors `E` | `E − 2A ~ 0` (`E = 2A`, which HC8 excludes; see note) | `E − 2A` torsion of order 2–40 |
|---|---|---|---|---|
| genus 2, main (`y_A` a `p`-unit) | 2,079 | 846 | 594 | **0** |
| genus 3, main | 1,575 | 198 | 114 | **0** |
| genus 2, control (`y_A ≡ 0` mod `p`) | 2,079 | 428 | 6 | **84** (orders 2, 4, 6; 2 of them with `y_A ≠ 0`, where HC6 holds and only HC10 fails) |
| genus 3, control | 1,575 | 176 | — | **≥ 4** (order 2; see below) |

- **The genus-3 control.** It finished in the first fixed run, with 52 hits; the first four it printed all have order
  2. The re-run that splits the hits by order timed out at 1,500 s on a busy host before printing that row.
- **Order 1 means `E = 2A`.** `A` is not a Weierstrass point (`y_A ≠ 0`), so `ℓ(2A) = 1`, and an effective `E` of
  degree 2 with `E ~ 2A` is `2A`. In Mumford form that is `u = (x − x_A)²` with `v` the tangent at `A`. The script's
  HC8 filter caught only a constant `v`, so these rows are `E = 2A`, not counterexamples.
- **A bug in my own first run, caught by the positive control.** It is recorded because it would have silently
  produced "0 torsion".
  - The first `d2.gp` passed the hit list to a helper by value: PARI copies lists, so `listput` in the callee was lost.
    That run reported 0 hits in both main and control.
  - A hand-built control exposed it: `ctl2.gp`, with `f = x(x² − 9)(x² − 1)`, `p = 3`, `A = (0, 0)`,
    `E = (3, 0) + (−3, 0)`, where `E − 2A` is 2-torsion. Through the helper it found nothing.
  - After passing the list by reference (`~hits`), the control finds three order-2 hits through the same code path
    (`d2/ctl2.out`), and the search above was re-run. The invalid output is kept as `d2/d2.out.buggy-byvalue`.
  - §18.11's `search.gp` does not have this bug: it calls `listput` on a local list.
- **Reading.** No counterexample with `d = 2`, in genus 2 or 3, while the control finds torsion as soon as A's disc is
  not smooth. This is consistent with §3.1. It is still evidence only, and hyperelliptic only. I did not search
  non-hyperelliptic curves; the argument of §3.1 covers them.

## 4. Item (iii): steps 5–7 with `ι₀`/`ε₀` from B.1

They go through, with M1's additions.

- **Lemma C9.** It needs only a rank-one idempotent and its projection: `Tr = Tr|_{ε₀} + Tr|_{1−ε₀}`, and the rank-one
  summand's trace is the projection. B1.4 supplies both. Uniqueness of idempotent lifts (`(p, t)𝒜_R` is in the Jacobson
  radical) also shows that `ε₀` is Lemma C5's idempotent, although nothing needs that.
- **HC9's identification `σ(ι_A) = ι₀` (§10.2, U1).** It uses `ι₀(wᵢ)(0) = aᵢ` (B1.5) and uniqueness of idempotent
  lifts mod `t` in `𝒜_L`.
  - `ε₀(0)` is a rank-one idempotent of the reduced `F` with `χ_A(ε₀(0)) = 1`, so it is A's primitive idempotent.
  - The U1 argument therefore applies verbatim.
- **Step 5.** It goes through with M1's count argument; without it, it does not.
- **Step 6.** It is over `ℚ`, by Lemmas C3 and C4 and the degree bound. Its other-branch regularity comes from B2.3's
  `J^{Nd}` (M1).
- **Step 7.** It is unchanged. `μ ≥ 1` comes from the disc bound for `x` (B3.1), and `disc_kernel5` is used as is.
- **HC3** (`p ≠ 2`) is used only in step 7, as B.5 says.

## 5. Summary

| id | grade | finding | fix |
|---|---|---|---|
| M1 | Medium | B says "steps 5–7 unchanged". Step 5's `ψ′ = u·Wᴺ` needs `ord_{t₀}ψ′ ≤ N·ord_{t₀}W` at every `t₀`, which came from C6′ (M4: the point identity under `SmoothCp`). Step 6's other branches and `W = sᵈ ⇒ E = dA` also need a source | a B.4a paragraph: equality from B3.5 + B3.4 + the Weierstrass degree `Nd` of `ψ′` (from (4C)); step 6 from B2.3's `J^{Nd}`; `W = sᵈ ⇒ E = dA` from B3.3. About 150–300 lines |
| M2 | Medium | I3 (`ck_step56`) receives only (4C), but needs B.1 and B3.1–B3.5 too; B's estimate counts them once, in C5b-2 | standalone lemmas from T1's hypotheses, shared by I2 and I3; re-state the C5b-2 and C5b-3 estimates and stop rules |
| L1 | Low | B.0's hand-built algebra `Rⁿ` needs associativity and commutativity proofs | `O_(p) ⊗ ℤ_p⟦t⟧` (C5's `Ô`) |
| L2 | Low | plumbing: `OverPlC` from `χ`; counting `χ`'s; `orderAt` of a sum; `orderAt(p^a f)` | small lemmas |
| L3 | Low | §18.11's evidence covers `d = 1` and hyperelliptic models only; its "why" covers elliptic curves only | record §3.1's Néron-model argument (and §3.2's `d = 2` run) |

**Verdict: adopt B with changes (M1, M2).** The mathematics of B.0–B.4 is correct, and HC4's absence is genuine, not a
gap. T1's signed text is unchanged either way.

---

## Resolution (main session, 2026-12-15; added below the report, which is above unchanged)

**Provenance.** The report above is `~/scratch/review-adr65-amendB/REPORT.md`, verbatim.
- The review session's transcript is `~/.claude/projects/-home-claude-risch/f5258315-….jsonl`. It shows one `Write`
  of REPORT.md (17,977 characters) and two later in-place edits by Python `str.replace` scripts run through `Bash`:
  - one inserts §3.2's results table;
  - the other rewords L2's last bullet and the header line.
- Replaying the `Write` and then both scripts in order, on a scratch copy, reproduces REPORT.md exactly (20,163
  characters, equal; `~/scratch/adr65/c5b/prov/`).

**Resolutions.** The lead (2026-12-15) accepted the verdict, "adopt B with changes", and listed the fixes:
- **M1:** done. ADR 0065 §18.10 B.4a supplies the three facts:
  - step 5's order equality, from B3.4–B3.5, the Weierstrass count of `ψ′` and (4C);
  - step 6's other branches, from B2.3's `J^{Nd}`;
  - `W = sᵈ ⇒ E = d·A`, from B3.3.
  
  B.4's "unchanged" is corrected.
- **M2:** done. §18.14 states B-A, B-J, B-P and B-Z as standalone lemmas from T1's hypotheses, built in C5b-2 and used
  by I2 and I3. The estimates and stop rules are restated: C5b-2 3,050–5,150, stop rule 6,700; C5b-3 1,700–3,500,
  stop rule 4,550.
- **L1** (the lead left it to the build session): the table algebra is kept. It was already built and tested before
  the review returned (§18.13). The reasons are in §18.14.
- **L2:** taken as the plumbing list for B-P and B-Z (§18.14).
- **L3:** done. §3.1's Néron-model argument is recorded in §18.11, with its literature citations marked unverified,
  and §3.2's `d = 2` run is cited there.
