# ADR 0062: milestone 4 of the complete algebraic integrator — class P (smooth plane curves)

**Status (2026-12-13): milestone 4 is built.** `completeOn_M4 : CompleteOn2 S4 integrateM4` (T2, §2.17) was merged on
2026-12-12 (`dc808c58`), and is pinned verbatim in `Test/ReleaseStatements.lean` since 2026-12-13. §0's summary and
the status below are historical.

**Earlier status (P0, 2026-12-08):** P0; the Lean work has started (Lemma 6′ in the repo on `adr62-m4`, S7 and S8 proved; the top-level statements drafted for sign-off, §2.17). Number reserved 2026-12-07 (`notes/decisions/RESERVED.md`, merged to `main` as `0b40dcec`). The paper argument for
the plane Theorem K′ (§2) was reviewed on 2026-12-08 (`093288a1`) and revised per the lead's decisions (§1.2 items
5–6; resolutions in §2.14), re-checked (`05176feb`), and revised again for the re-check's N1–N6 with a direct test
of Lemma 6′. Awaiting the lead.

## 0. Summary (status as of the latest session stop)

- **Where P0 is:** §2 states and proves Theorem PK′, the single-disc Theorem K′ for smooth plane curves of any
  degree `n ≥ 3`, over a field with a degree-one prime (§2.1a).
  - **Reviewed** (2026-12-08, `093288a1`): "correct in substance"; three gaps, two errors, two unclear points and
    seven minor points.
  - **Revised** per the lead's decisions: x-chart only (H10, §1.2 item 5), with the y-chart and the coordinate
    change as a documented, unbuilt fallback (§2.13); Lemma 6′ for G1; the K-form for G2; §2.12 for G3; E1, E2 and
    every minor point. Resolutions are in §2.14.
  - **Numerical support** (§2.9):
    - `spike-g5general` at `n = 4`;
    - the degree-5 check (618 rows, 0 FAILS), which cannot distinguish a correct proof from a flawed one;
    - **principal controls** checking steps 1, 2, 4, 5 and 6 directly: 24 controls, 74 tube rows, 105 Lemma 6
      pairs, 648 step-6 rows, and step 4's forgeries, with 0 FAILS.
- **Re-checked** (2026-12-08, `05176feb`): every original finding resolved. The re-check's N1–N6 are now addressed
  (N4 and N3 were blocking), and its direct test of Lemma 6′ is run: 158 of 158 rows, with negative controls
  (§2.9). See §2.14.
- **Next:** the lead's decision on sign-off (the re-check: "With N4 and N3 fixed, I have no objection to §2 going
  forward to sign-off"). Then P0's other reviews (Trager pp. 43–48; the Mathlib audit of
  §2.11's lemmas, now including Lemma 6′) and the corpus generator.
- **Lean (2026-12-08):**
  - **Lemma 6′'s statements** were signed off provisionally, as internal statements, and moved into the repo on
    `adr62-m4` (`Risch/AlgC/M4/`). **S7 and S8 are proved.**
  - **Milestone 4's top-level statements** (Theorem PK′ over `K`, the scope `S4`, the bridges B1–B4) are drafted in
    §2.17, with checks in §2.18. **Stopped for their sign-off.**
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

5. **The chart: x-chart only** (the lead, 2026-12-08, after the review of §2). Milestone 4 accepts a certificate
   only when `F̄_y(Ā) ≠ 0` (H10), so A's parameter is always `s = x − x_A`. The y-chart argument and the
   coordinate change `x = x′ + λy` (`p ≥ n + 2`) are kept in §2.13 as a documented fallback, **not implemented**.
   They are to be built only if a measured corpus reach shows primes forced into the y-chart.
6. **The review's other findings** (the lead, 2026-12-08). Close G1 (Lemma 6′, in §2.11's Lean list), G2 (PK′ over a
   field with a degree-one prime) and G3 (§2.12). Fix E1 and E2 (`p ≥ n + 2` throughout). Address every minor
   point, reusing `res_change` where it applies. Run the review's principal-divisor controls and record them in
   §2.9, noting that the positive rows cannot distinguish a correct proof from a flawed one. Resolutions: §2.14.

## 2. The plane Theorem K′ (P0; *our construction*; reviewed 2026-12-08, revised per the review: §2.14)

This section states and proves the single-disc Theorem K′ for smooth plane curves, following the route of
`spike-g5general` §5 (numerical, plane quartics, 2026-11-19) and the structure of ADR 0038's proof (steps 1–7).
It is meant to be read on its own: the reviewer needs ADR 0038's statement of tiny Abel and Lemma L (cited below
as **TA** and **LL**, both proved in Lean on `main`), and nothing else from the project.

The spike checked the consequences of this argument numerically on plane quartics only (`n = 4`; 123 positive
cases, every control as predicted; §2.9). The argument below is for every degree `n ≥ 3`. Where it departs from
the spike's sketch, it says so (§2.8).

### 2.1 Setting and notation

- **The base field (G2 of the review).** `k` is a field algebraic over ℚ (milestone 3's `Algebra.IsAlgebraic ℚ K`
  in `torsion_iff_red_bK3`; `k = ℚ` is the main case), with a **degree-one prime**: an embedding `σ : k → ℚ_p`
  (milestone 3's `DegOnePrime` realized by `σ₀ : K →+* ℚ_[p]`, as in `kprime5_ofR3`). "`p`-integral" means
  `|σ(a)| ≤ 1`, and a bar is reduction through `σ` into `𝔽_p`. For `k = ℚ`, `σ` is the inclusion.
  §2.1a lists what changes from `ℚ` to `k`; the text below writes `ℚ` and `ℤ_(p)` for `k` and its
  `p`-integral elements.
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

**Hypotheses.** The columns "needed for the statement to hold?" and "on failure" are the review's U1 assessment,
adopted.

| # | hypothesis | checked on exact data by | used where | needed for the statement to hold? | on failure |
|---|---|---|---|---|---|
| H1 | `F` monic in `y`, `deg_y F = deg F = n ≥ 3`, `F ∈ ℤ_(p)[x, y]` | inspection | setting; Lemma 2 (`(0:1:0) ∉ C̃`); Lemma 5 (monic) | setting | refuse |
| H2 | `F_n(1, Y)` squarefree over ℚ (equivalently `F_n` squarefree; `C̃` meets the line at infinity transversally, in `n` distinct points over ℚ̄) | a gcd over ℚ (or a Bézout witness, ADR 0003 §6) | Lemma 2, so (1) and step 6's bound | no (the proof's); it is part of class P's definition | refuse (outside class P) |
| H3 | `p` odd | — | TA and LL (`hp2`) | yes in general: the kernel of reduction can have torsion at `p = 2` | refuse |
| H4 | `F̄` defines a smooth projective curve over `𝔽̄_p` (good reduction), **including at infinity** | a Nullstellensatz certificate (P1), which must cover the points at infinity | `C̄` irreducible (Lemma 6); smoothness on `x̄_A`'s fibre and at `Ā`; `C` smooth over ℚ (Lemma 1); completeness (§2.12 (a)) | the classical argument needs good reduction | refuse; another prime |
| H5 | `x_A, y_A ∈ ℤ_(p)` | inspection | setting | setting | refuse; another prime |
| H6 | `F(x_A, y)` squarefree in `ℚ[y]` (`x_A` is not a branch value of `x` over ℚ̄) | a gcd over ℚ (or a Bézout witness) | Lemma 4 only | **no**: a convenience of the proof (§2.8 item 5) | refuse; another base point |
| H7 | every point of `E` is affine and reduces to `Ā` (**check (i)**) | Lemma 8 (two coordinate norms, from `E`'s witness) | step 2 at `j = 0`; `μ ≥ 1` | yes (N5 and N7: the second coordinate is needed) | refuse |
| H8 | `E ≠ d·A` | Lemma 8's norms: `E = d·A` iff `u_x = (T − x_A)^d` and `u_y = (T − y_A)^d` in `ℚ[T]` | the contradiction | yes (`E = d·A` gives `X = 0`) | refuse (the class is 0) |
| H9 | the `g × d` Taylor matrix `M` has rank `d` mod `p` (**check (ii)**), with `M_{h,k}` the coefficient of `s^{k−1}` in `ω_h/ds`, `s = x − x_A` | exact computation (Taylor coefficients in `ℤ_(p)`, rank mod `p`) | T6 (`kernel_core`'s `hrank`) | equivalent to `ℓ(dĀ) = 1` (§2.12 (a)); with `ℓ(dĀ) ≥ 2` the theorem is silent | refuse; another prime or base point (the completeness boundary) |
| H10 | `F̄_y(Ā) ≠ 0` (**the x-chart**; the lead, 2026-12-08, §1.2 item 5) | a unit test on `F_y(A)` | A's parameter is `s = x − x_A` (§2.5, §2.7) | no: §2.13's y-chart argument would replace it | refuse; another prime or base point. Given H6, `F_y(A) ≠ 0`, so only the finitely many `p` dividing its numerator are lost |

**A's parameter.** Under H10, `s = x − x_A`, and A's branch is `y = Y(s) ∈ ℤ_p⟦s⟧` (Hensel, since `F_y(Ā)` is a
unit). The y-chart (`F̄_y(Ā) = 0`, `s = y − y_A`) is not part of milestone 4. Its argument, corrected per the
review, is kept as a documented fallback in §2.13, and is not built.

**Theorem PK′.** Under H1–H10, `N·X` is not principal for any `N ≥ 1`.

**Theorem PK′ over `k`.** The same statement (under H1–H10), with `ℚ` replaced by `k` and `ℤ_(p)` by the `σ`-integral elements of
`k`. See §2.1a.

*Remarks.*
- "Principal" is over `ℚ` (over `k`). Since `X` is defined over `k`, principal over `k̄` implies principal over `k`
  (Hilbert 90 for `k̄(C)ˣ`, `k̄/k`), so the conclusion also holds over `k̄`.
- H9 forces `d ≤ g`.
- **Consequences of H4:**
  - `C̃` is smooth over ℚ. A singular point over ℚ̄ reduces to a singular point of the reduced curve; its
    coordinates are `p`-integral after choosing the chart.
  - `C̃` is geometrically irreducible, since a smooth plane curve is: two components would meet, and every point
    of the intersection would be singular, by Bézout.
  - The same two facts hold for `C̄`.
- **H4's projective part is used** (review M6, answering §2.10 question 4). Soundness uses smoothness at infinity
  mod `p` only to get the irreducibility of `C̄`, and affine smoothness alone does not give it: for `n = 3` and
  `p ≥ 5`, `F_n = (y − x)³ + p·x³` is squarefree over ℚ (H2) and reduces to `(y − x)³`, and `F` can reduce to
  `(y − x)(y − x − 1)(y − x − 2)`. That is three parallel lines, smooth affinely, meeting only at infinity, and
  reducible. Completeness needs all of H4 (§2.12 (a)). So H4 stays as stated, and P1's Nullstellensatz
  certificate must cover the points at infinity. The degenerate-settings row "`F̄_n` not squarefree … not needed"
  (§2.9) stands for soundness; H4 still gives a smooth projective `C̄`.

#### 2.1a From ℚ to an algebraic field `k` with a degree-one prime (G2)

**Which statement has which scope** (the lead, 2026-12-08, on the re-check's N3):
- **PK′'s soundness** (Theorem PK′ over `k`, §2.1) holds for **any field `k` algebraic over ℚ with one degree-one
  prime `σ`**. It needs only that one `σ`.
- **§2.12 (c), the termination of the prime search,** is stated for **number fields only**. A field merely algebraic
  over ℚ may have no degree-one prime at all (`ℚ̄`, or `ℚ(√ℓ : ℓ prime)`, since `√p ∉ ℚ_p` for every `p`), and then
  cofiniteness gives nothing.
- §2.12 (a), (b) and (d) are statements about one `(A, p)` and have PK′'s scope.

The proof transfers essentially verbatim:
- `ℤ_(p)` becomes `𝒪_σ := {a ∈ k : |σ(a)| ≤ 1} = σ⁻¹(ℤ_p)`. **It is a discrete valuation ring with residue field
  `𝔽_p`, and `p` is a uniformizer** (re-check N1): its value group lies in `ℤ` (the restriction of `v_p`) and
  contains `v(p) = 1`, and `σ` induces `𝒪_σ/(p) ↪ ℤ_p/(p) = 𝔽_p`, onto because `ℤ ⊂ 𝒪_σ`. Step 1's scaling (by a
  power of `p`) and step 4's `c` (a unit of `𝒪_σ`) depend on this. The completions are `ℤ_p` because the prime has
  degree one (`σ` lands in `ℚ_p`). All power series of steps 2–7 have coefficients in `ℤ_p`, through `σ`.
- **Reducing the `k̄`-points of `E`** needs an extension `σ̄ : k̄ → ℂ_p` of `σ` (re-check N1). The checks do not
  depend on the choice: H7 is read off `u_x, u_y ∈ k[T]` (Lemma 8), which involve only `σ`, and different `σ̄`
  permute the points of `E` (it is defined over `k`).
- H1, H2, H5 and H6 are read over `k`: H2's and H6's gcds (or Bézout witnesses) are over `k`.
- Lemma 1 (normality) and Lemma 3 (Euler) hold over `k` and `k(x)` as over ℚ (characteristic 0, `F` irreducible
  over `k̄(x)` by §2.1's geometric irreducibility).
- Lemma 4's branches are over `k̄⟦t⟧`.
- Lemma 8's norms `u_x`, `u_y` lie in `k[T]`, and their `p`-integrality is through `σ`.
- The Hilbert 90 remark is for `k̄/k`.
- TA, LL and T6 take only `ℤ_p` data, so they are unchanged, as in milestone 3's `kprime5_ofR3`.

The K-form is what a plane analogue of `torsion_iff_red_bK3` consumes. Milestone 3 reaches it at `k = ℚ` and at
`k = ℚ[x]/F` (`tora_K`, via `torsion_iff_red_a3`).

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
  `x − x̄_A`. The `R̄_j` are pairwise comaximal: their reductions mod `t` are pairwise coprime, and each quotient
  is finite over `𝔽_p⟦t⟧`, so Nakayama lifts coprimality mod `t` to comaximality. This gives the CRT.
- **Each `Ā_j` is the completion at `Q̄_j`.** `Ā_j` is local: its reduction mod `t` is `𝔽_p[y]/(q_j^{e_j})`, whose
  only maximal ideal is `(q_j)`. So the CRT factor `Ā_j` is the completion at the one maximal ideal over `Q̄_j`.
- **DVR.** `C̄` is smooth at `Q̄_j` (H4), so the local ring is a DVR, and so is its completion.
- **Injectivity.** `R̄` is a domain (`C̄` irreducible, §2.1), and a noetherian local domain injects into its
  completion (Krull).
- **The norm.** `Ā_j` is a complete DVR, free of rank `r_j = e_j·f_j` over `𝔽_p⟦t⟧`, with residue degree `f_j`, so
  `v(t) = e_j` by `e·f = r_j`. The module rank equals the field degree, so `N_j` is the field norm of
  `Frac Ā_j` over `𝔽_p((t))`, and `v_t(N_j a) = f_j·v(a)` is the standard formula for a finite extension of
  complete discretely valued fields. This holds also when `e_j > 1` (review M5, answering §2.10 question 2). ∎

*Checked numerically (§2.9, "principal controls"):* `wdeg N_j(a) = f_j·v_{Q̄_j}(a)` on 105 (function, tube)
pairs and 74 tube rows, with fibre types `(e_j, f_j)` = (1,1), (1,2), (1,3), (1,4) and (2,1). `v_{Q̄_j}` was
computed independently, by a local expansion at `Q̄_j` over `𝔽_{p^{f_j}}`.

**Lemma 6′ (the tube norm at a moving centre; the characteristic-0 twin of Lemma 6; review G1).** Assume H1, H4 and
H5. Let `R_j` be as in Lemma 5, and let `N_j(a) := Res_y(R_j, a) ∈ ℤ_p⟦t⟧` for `a ∈ ℤ_(p)[x, y]`. Then for every
`t₀ ∈ 𝔪` and every `a ∈ ℤ_(p)[x, y]` not divisible by `F`:

`ord_{t₀} N_j(a) = Σ_{P ∈ T_j, x(P) = x_A + t₀} ord_P(a)`,

where `T_j` is the set of points of `C(ℂ_p)` over `𝔪` reducing to `Q̄_j` (step 2), and `ord_{t₀}` is the order of
vanishing of the power series `N_j(a)` at `t₀`. In particular, the number of zeros of `N_j(a)` in `𝔪`, with
multiplicity, is `Σ_{P ∈ T_j} ord_P(a)`.

*Proof.*
1. **Re-centring.** A series in `ℤ_p⟦t⟧` converges on `𝔪`. For `t₀ ∈ 𝔪`, substituting `t = t₀ + u` gives a series
   in `𝒪_{ℂ_p}⟦u⟧` (each coefficient is a convergent sum, since `|t₀| < 1`). Re-centring is a ring homomorphism
   `ℤ_p⟦t⟧ → ℂ_p⟦u⟧`, and the order at `t₀` of a series is the `u`-adic order of its re-centred series.
2. **The factorization stays coprime.** Re-centring `F(x_A + t, y) = Π_j R_j` gives a factorization over `ℂ_p⟦u⟧`.
   For `j ≠ k`, the roots of `R_j(t₀, ·)` and `R_k(t₀, ·)` are disjoint: they reduce to roots of the different
   `q_j`, `q_k`. So the re-centred `R_j` are pairwise coprime at `u = 0`, hence pairwise comaximal in `ℂ_p⟦u⟧[y]`
   (Nakayama, as in Lemma 6).
3. **The local rings over `t₀`.** `C` is smooth over `ℂ_p` (§2.1, from H4). So `ℂ_p⟦u⟧[y]/(R_j(t₀ + u, y))` is the
   completion of `C`'s coordinate ring along the fibre's points in `T_j`, and by CRT plus Hensel in characteristic 0
   it is `Π_{P ∈ T_j, x(P) = x_A + t₀} Ô_{C,P}`. Each `Ô_{C,P}` is a complete DVR, free over `ℂ_p⟦u⟧` of rank `e_P`,
   with residue degree `f_P = 1` (`ℂ_p` is algebraically closed).
4. **The norm–valuation formula.** The re-centred `N_j(a)` is the norm of the free `ℂ_p⟦u⟧`-module
   `ℂ_p⟦u⟧[y]/(R_j)` (resultants commute with base change). By item 3 it is the product of the norms from the
   `Ô_{C,P}`, and in each `v_u(N_P(a)) = f_P·ord_P(a) = ord_P(a)` (as in Lemma 6's last bullet). ∎

*Extension to `K`.* For `c ∈ R` with `c ≠ 0`, `N_j(c) ≠ 0` (the precise line, re-check N2):
- if `Res_y(R_j, c) = 0`, then `R_j` and `c` share a root `η` in an algebraic closure `Ω` of `Frac ℤ_p⟦t⟧`;
- `x ↦ x_A + t` embeds `k(x)` in `Ω`, since `t` is transcendental over `σ(k) ⊂ ℚ_p`;
- `η` is a root of `F(x_A + t, y)`, and `F` is irreducible over `k(x)`, so `y ↦ η` extends this to an embedding of
  `K = Frac R` in `Ω`;
- under it `c ↦ c(x_A + t, η) = 0`, so `c = 0`.

So `N_j` extends multiplicatively to `K`, with values meromorphic on `𝔪`, and the formula holds for `a ∈ Kˣ` with
zeros minus poles.

*Lean:* this is the largest new piece of the proof (review G1): an analytic re-centring, plus a CRT and norm lemma
over `ℂ_p⟦u⟧`. It is ADR 0038's P3-type bridge, which was that ADR's least certain row. Listed in §2.11.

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
- **Computing `u_y`.** The checker computes `u_y` as a norm, `Res_x`, which needs `F` monic in `x` over `ℤ_(p)`.
  The spike used `Y = y + κx`. **`F_n(1, −κ)` must be a `p`-unit** (review U2), so that the shifted `F` is monic in
  `x` over `ℤ_(p)` after dividing by it; being nonzero in ℚ is not enough for Lemma 8's integrality step. The
  statement with `Y` in place of `y` is the same.
- **The witness of `E`, and where `u_x`, `u_y` come from (rule 9c; review U2).** Deferred to P2's certificate
  language, with this constraint: the checker **computes** `u_x` and `u_y` from `E`'s witness and `F` (as norms or
  resultants), and never takes them as input. For comparison, milestone 3's certificate carries `E` as `c.E`,
  checked by `checkMults` and `discAllK` in `kprime5_ofR3`.
- **H8 by the same norms.** `E = d·A` iff `u_x = (T − x_A)^d` and `u_y = (T − y_A)^d` in `ℚ[T]` (exactly, not mod
  `p`): both directions by the same root argument. H8 is decided by that test.
- **The other direction.** If every point of `E` reduces to `Ā`, then `ū_x = (T − x̄_A)^d` and
  `ū_y = (T − ȳ_A)^d`. So the check is also complete.

### 2.3 The proof: steps 1–2 (`ψ` and its Weierstrass degrees)

Suppose `N·X = div φ` with `φ ∈ Kˣ`.

**Step 1 (`ψ ∈ R`, and its degree).**
- `div φ = N·E − Nd·A`. If `E(A) = m > 0` (allowed: `m < d` by H8), then `φ`'s pole at `A` has order `N(d − m)` and
  its zeros are `N·(E − m·A)` (review M1). Nothing below changes: `ψ` is still regular at `A`, step 2 uses only
  `deg(N·E) − Nd = 0`, and step 5's `ψ′` has order `N·m` at `A`, as `W^N` does. All of `E` is affine by H7.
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
- **Extension to `K`:** `N_j` extends multiplicatively to `K`, with values meromorphic on `𝔪` (Lemma 6′,
  "Extension to `K`": `N_j(c) ≠ 0` for `c ≠ 0`, since `F` is irreducible over `ℚ(x)`).
- **Zeros and poles (Lemma 6′):** the zeros minus the poles of `N_j(a)` on `𝔪`, with multiplicity, is
  `Σ_{P ∈ T_j} ord_P(a)`. At each `t₀`, `ord_{t₀} N_j(a) = Σ_{P ∈ T_j, x(P) = x_A + t₀} ord_P(a)`. There is no
  factor `e_P`: the norm–valuation formula carries `f_P = 1`, not `e_P`. At a point with `e_P > 1`, `y(P)` is a
  root of `R_j(t₀, ·)` of multiplicity `e_P`, which is consistent with "Specialization".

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

### 2.5 Step 5 (the form tiny Abel needs, in A's disc; x-chart)

Under H10, A's parameter is `s = x − x_A = t`. (§2.13 has the y-chart form, a documented fallback.)
- **The branch at `A`.** `x = x_A + s` and `y = Y(s) ∈ ℤ_p⟦s⟧`, by Hensel, since `F_y(Ā)` is a unit (H10).
- **The tube is the disc.** `r_0 = e_0 = 1` (H10: `Ā` is a simple root of `F̄(x̄_A, y)`), so `R_0 = y − Y(t)`,
  `T_0 = {|s| < 1}` is A's disc, and `N_0(a) = a(x_A + s, Y(s))`.
- **Expanding (4).** On the branch, (4) reads

  `ψ′ := ψ/c = s^{Nd} + p·B(s)`, with `B ∈ ℤ_p⟦s⟧`.   (5)

  So `ψ′ ∈ ℤ_p⟦s⟧` and

  `ψ′ ≡ s^{Nd}  (mod p)`.   (6)
- **`ψ′` as a unit times `W^N`.** `φ/c = ψ′/s^{Nd}`. On the disc, `ψ′`'s divisor is `N·E` (with M1's reading when
  `A ∈ supp E`: the factor `s^{Nd}` cancels `φ`'s pole at `A`). So by Lemma 7, `ψ′ = u·W^N` with `u ∈ ℤ_p⟦s⟧ˣ` and
  `W := Π_{P∈E}(s − s(P))`.
- **`W`'s coefficients.** `W(s) = u_x(x_A + s)` (Lemma 8's norm, shifted). So `W ∈ ℤ_(p)[s]`: it is computed from
  `E`'s witness, and `W ≡ s^d` by H7 (review, brief item 3).
- **The conclusion.** With (6):

  **`φ/c = u·W^N/s^{Nd}`, with `u·W^N = s^{Nd} + p·B'`, `B' ∈ ℤ_p⟦s⟧`.**

  This is ADR 0038 step 4's conclusion verbatim: TA's `Disc.Hyp.spec` with `Z = W^N`, `D = s^{Nd}` (the review
  checked it against `TinyAbel.lean`).

### 2.6 Step 6 (the residue step, through Euler's formula)

**What TA asks.** For each listed `ω_h` and each `k ≥ 1`:

`res_A(η) = 0`, where `η := ω_h·(φ/c − 1)ᵏ`.

**Rewriting `η`.** Let `Ψ_k := (ψ/c − (x − x_A)^{Nd})ᵏ ∈ R`. Then

`η = h·Ψ_k / (F_y·(x − x_A)^{kNd}) · dx`.

**Poles over `x_A`.** `ω_h = h·dx/F_y = −h·dy/F_x` is regular at every affine point of the smooth curve `C`, with or
without H6 (review M4). `(φ/c − 1)ᵏ` has its only pole at `A`. So `η` has no pole at the other points over `x_A`.
H6's only role in step 6 is Lemma 4, the trace–residue compatibility at an unramified fibre.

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

**The uniformizer.** TA reads the residue in `s`, and Lemma 4 computes it in `x − x_A`. Under H10 they are the same
parameter, so nothing is needed. (In the y-chart they differ; §2.13 uses the library's `res_change`.)

*Compared with ADR 0038.* There, summing over the sheets killed `yᵐ`, `n ∤ m`. Here Euler's formula reads off
`coef_{n−1}`, which plays the same role. Neither uses a residue theorem on `C̃`. `ω_h` is used only at the points
over `x_A` (regular at every affine point; review M4) and through `deg h ≤ n − 3`. Its global holomorphy is not used
in step 6 (the review confirms: §2.10 question 5).

### 2.7 Step 7 (tiny Abel and Lemma L, reused) and the end of the proof

**Integrality of the differentials.** `ω_h` is integral on A's disc in `s`: `1/F_y(x_A + s, Y(s)) ∈ ℤ_p⟦s⟧ˣ` by
H10. (§2.13 has the y-chart form.)

**Tiny Abel.** TA, with steps 5 and 6, gives `Λ_h(X) = 0` for every `h`. Here `Λ_h` is the sum of `∫ω_h` over the
zeros, minus the poles, inside the disc. It is linear in `N`, so `N·Λ_h(X) = 0` and `Λ_h(X) = 0`.

**Lemma L and T6.** LL gives `Λ ≡ M·δ (mod p^{μ+1})`, with:
- `δ` the elementary symmetric functions of `W`'s roots;
- `μ ≥ 1` by H7.

With rank `d` mod `p` (H9), T6's `kernel_core` gives `δ = 0`. So `W = s^d` and `E = d·A`, against H8. ∎

**What is reused unchanged.** TA and LL take as input only:
- the disc;
- an integral parameter (`s = x − x_A`);
- integral differentials;
- the hypothesis `Disc.Hyp.spec` (step 5);
- the residue condition (step 6).

None of them refers to the curve's equation. This matches the spike's observation that steps 6–7 carry over
unchanged (§5 there; 123 of 123 congruences held).

### 2.8 Where this departs from the spike's sketch (`spike-g5general` §5)

1. **Any degree `n ≥ 3`.** The spike was written for `n = 4`. The argument uses only H1–H10, and `ω_h` ranges
   over `deg h ≤ n − 3`.
2. **Step 2 is one count for every tube, including `T_0`.** The spike treated `T_0` through `W^N` and check (i),
   and the other tubes through `Res_y(R_j, ·)`. Here all tubes use the same zero count, and check (i) enters as
   "`Σ_{T_0} ord(φ) = 0`".
3. **The y-chart.** The spike stated the y-chart case without step 5's division by `V^{Nd}` or step 6's change of
   uniformizer (24 of its 123 passing cases were in the y-chart). This draft first handled them in the main
   proof. After the review, milestone 4 is restricted to the x-chart (H10; §1.2 item 5), and the y-chart argument,
   corrected per the review, is kept in §2.13 as a documented fallback that is not built.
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
  **What these rows test (corrected per review E1).** They do **not** exercise the y-chart's proof steps (§2.13's
  `V`-division and change of uniformizer). Those steps live inside the proof by contradiction and operate on a `φ`
  with `N·X = div φ`, and no such `φ` exists on these rows (`P − A` is non-torsion). The rows test Lemma L's
  congruence and `v(Λ) = μ` computed in `s = y − y_A`, the y-chart integrality of `ω_h = −h·dy/F_x`, and the
  y-chart Taylor matrix. After §1.2 item 5 they are evidence for the fallback's checker computations only.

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

**What the positive rows can and cannot show (the lead, 2026-12-08, on the review).** Theorem PK′ is classically
true (the review's sanity anchor: the kernel of reduction is torsion-free for `p` odd and `e = 1`). So the 273 + 271
rows with `v(Λ) = μ` can fail only through a harness bug or a mis-stated hypothesis. **They cannot distinguish a
correct proof from a flawed one.** What they test is the library's LL and T6, the integrality of the `ω_h` on the
disc, check (i)'s and the Taylor matrix's computations, and Riemann–Roch's "rank `d` iff `ℓ(dĀ) = 1`" (§2.12 (a)).
They also show that the hypotheses are not vacuous: H9 holds on many genuine rows. Steps 1–6 live under the
contradiction hypothesis, so they can be checked directly only on principal divisors. That is what the principal
controls below do.

**Which primes.** The bound `p ≥ n + 2` of §2.13's coordinate change (review E2) is not used by any row. For the record,
no §2.9 row at `n = 5` used `p = n + 1`, since 6 is not prime. The spike (`n = 4`) had rows at `p = 5 = n + 1`, none
of which used a coordinate change.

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

**Principal controls: steps 1, 2, 4, 5 and 6 checked directly** (review, "suggested additions" 1–3; `n5ctl.gp`,
run 2026-12-08 with `scripts/heavy_run.sh --light`; x-chart, as milestone 4). For `p ∈ {3, 5, 7, 11, 13}` there are
two kinds of curve with `A = (0, 1)`:
- a **plain** curve, `F(0, y) = (y − 1)·(random quartic)`;
- a **ramified** curve, `F(0, y) = (y − 1)·((y − 2)² + p·u)·(y² + a·y + b)`, with `y² + a·y + b` irreducible mod `p`.
  It satisfies H6 over ℚ, and mod `p` it has a ramified tube `(e, f) = (2, 1)` at `ȳ = 2` and a tube with `f = 2`.

Principal `φ = 1 + p·h` with `h ∈ L(mA)` (through `g = x^m·h ∈ R`, the line through `A` being `x = 0`), at `m = 7`
and `m = 11` (both `> g`). The flex curve CFLEX5 was used at `m = 6 = g` (`ℓ(6A) = 2` over ℚ), for `p ≥ 5`. `ψ := x^m·φ`.

| check | step | result |
|---|---|---|
| `ℓ(mA)` in the space of degree `≤ m` equals Riemann–Roch's `m − g + 1 + (g − rank M_m)`, with `K`'s sections the `ω_h` | 1 (Lemma 2) and §2.12 (a) | 24 of 24 |
| (1): `cdeg(ψ) ≤ m` | 1 | 24 of 24 |
| `wdeg N_j(ψ) = m·r_j` per tube, `N_j` through the Hensel factors `R̄_j` and resultants | 2 | 74 of 74 tube rows |
| Lemma 6's core: `wdeg N_j(a) = f_j·v_{Q̄_j}(a)`, `v` by an independent local expansion at `Q̄_j` over `𝔽_{p^{f_j}}`; `a = g` and 7 assorted `a ∈ R` | 2 (Lemmas 6, 6′) | 74 + 105 of 74 + 105 (48 of the 105 with `v > 0`) |
| (4): `c` a unit, `ψ/c ≡ x^m` coefficientwise | 4 | 24 of 24 |
| (5)–(6): `ψ′ ∈ ℤ_p⟦s⟧`, `ψ′ ≡ s^m` | 5 | 24 of 24 |
| holomorphic `h` (`deg ≤ 2`), `k = 1..3`: `deg β ≤ km − 2` and the branch residue is 0 | 6 | 432 of 432 |
| cubic `h` (`x³, x²y, y³`), `k = 1..3`: the branch residue equals Euler's `[x^{km−1}]β` (Lemmas 3 + 4 on nonzero values) | 6 | 216 of 216 equal; 206 of them nonzero |
| step 4's forgeries: `x^m(1 + xy)` ((3) holds, (1) fails) and `x^m + x^{m−1}y` ((1) holds, (3) fails); (4) must fail on both | 4 | 10 of 10 (2 per prime) |

Fibre types over `x̄_A` in the tube rows: (1,1) 38, (1,2) 16, (1,3) 6, (1,4) 2, (2,1) 12. That covers the review's
"ramified tube `j ≠ 0`" and "`f_j > 1`" (its additions 1–2).

*What these controls can and cannot show.* For a principal `φ` whose `E` reduces to `Ā`, `φ̄` is a constant: that is
what steps 3–4 prove. So on honest inputs the mod-`p` statements of steps 2, 4 and 5 hold almost trivially
(`ψ̄ = x̄^m`). The informative checks are:
- Lemma 6's core on non-principal `a`, whose zeros spread over the tubes;
- step 6's agreement of the two residue routes on nonzero values (the cubics);
- the forgeries, which show that (1) and (3) are each needed for (4);
- Riemann–Roch's dimension count.

The analytic part of Lemma 6′ (zeros of `N_j(a)` in `𝔪` ↔ points of `T_j`) is not tested by these controls,
where both sides are the trivial `m·r_j`. It is tested directly in the next table (the re-check's suggested test).

**Lemma 6′ tested directly** (the re-check's suggested test, `05176feb`; `n5l6.gp`, run 2026-12-08 with
`scripts/heavy_run.sh --light`). The principal controls' plain and ramified curves were used at
`p ∈ {3, 5, 7, 11, 13}`, 10 curves in all.

The functions `a ∈ R` (none principal) are:
- `F_y`, whose zeros are exactly the ramification points of `x`, with `ord_P(F_y) = e_P − 1`;
- the lines `y − 2 − x`, `y − 2 + 2x`, `y − 1 − p − x`;
- on curves with an `f = 2` tube, `q(y) + p + x` and `q(y) + p + p·x`, with `q` the lifted quadratic.

For each `a` and each tube `j`, two sides are compared:
- **Newton:** the multiset of root valuations in `𝔪` of `N_j(a) = Res_y(R_j, a(t, y))`, read off its Newton
  polygon. `R_j` are the `p`-adic Hensel factors of `F(t, y)` over `ℤ_p⟦t⟧`, computed mod `(p^40, t^32)`, and
  `N_j(a)` is a division-free determinant.
- **Points:** the actual zeros of `a` on `C` with `x(P) ∈ 𝔪`, computed exactly. `Res_y(F, a)` is factored over ℚ,
  and `y` is found over each factor's field `ℚ(α)` by a gcd. At each prime `𝔭 | p` of `ℚ(α)`, there are `e_𝔭·f_𝔭`
  points of `C(ℂ_p)`. Each is assigned to tube `j` iff `q_j(y) ∈ 𝔭`, at valuation `v_𝔭(α)/e_𝔭`, with weight
  `ord_P(a)`.

Lemma 6′ says the two multisets agree.

| check | result |
|---|---|
| Newton multiset = points multiset, per `(a, tube)` | 158 of 158 rows (38 of them with zeros in `𝔪`; 50 zeros) |
| tubes with zeros: `(e, f)` = (1,1) / (1,2) / (2,1) | 14 / 20 / 16 zeros |
| zero valuations seen | 1 (43), 2 (4), 1/3 (3: points over primes with `e_𝔭 = 3`) |
| **a branch point of `x` inside a tube** (a zero of `F_y` with `x ∈ 𝔪`, `e_P = 2` over `ℂ_p`) | present on all 6 curves with a ramified tube; Newton matches the points (valuation 1 or 2) |
| NC1: the branch point counted with `e_P` instead of `ord_P(F_y)` (the "factor `e_P`" error G1 warned of) | caught, 6 of 6 |
| NC2: `N_j` from the unlifted factors `G_j(y)` (no `t`-terms) | caught on 22 `(a, tube)` rows, in every batch; not on every curve (on plain curves the counts can coincide), so it is required per batch |
| NC3: each tube's points compared with the next tube's Newton polygon (a wrong tube assignment) | caught on 76 of 76 rows where the two tubes' multisets differ |

The convention of GP's `newtonpoly` (it returns the roots' valuations) was checked independently on
`(x − 5)(x − 25)(x − 1)` at `p = 5` (`[2, 1, 0]`).

*Corrections in this run.* My first version negated `newtonpoly`'s output; the sign check above fixed it. It also
used `q(y) + c·x`, which vanishes exactly at `x = 0` where `q` does, so it was replaced by `q(y) + p + c·x`. It
required NC2 on every curve, which was wrong, and NC3 was added. The first run's outputs are kept in `l6_run1/`.

*Corrections in the principal-controls run.* The first run required every cubic residue to be nonzero. For `h = x³`, `k = 1`,
`m = 11`, both routes gave 0 on every curve (they agreed). The check now requires equality on every row, plus at
least one nonzero cubic residue per `(curve, m)` (non-vacuity). The first run's outputs are kept in `ctl_run1/`.

**Not checked numerically:**
- the y-chart's proof steps (§2.13; review E1): no principal control was run in the y-chart, since it is not built;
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
| a point of `E` over `x_A`, other than `A` | allowed: step 2's count is unchanged. In the x-chart such a point lies in another tube, so H7 excludes it. (In §2.13's y-chart it can lie in `A`'s disc, which is what the `V`-division is for.) Not exercised numerically (review). |
| `E` with points of degree `> 1` | allowed: `W` is the product over the ℚ̄-points; H7 reads all of them |
| `F_y(A) = 0` over ℚ (vertical tangent at `A`) | excluded by H6 |
| `F̄_y(Ā) = 0` but `F_y(A) ≠ 0` | excluded by H10 (milestone 4). §2.13's y-chart or coordinate change is the documented fallback |
| `ψ̄` has a factor `p` everywhere | removed by step 1's scaling |
| `c` | a `p`-unit by step 4 (`c̄ ≠ 0`) |
| `F_n` not squarefree mod `p` (tangent to the line at infinity mod `p`) | not needed. Step 1's degree bound is over ℚ (H2) and only survives reduction. **H4 alone does not imply `F̄_n` squarefree, and the proof does not need it.** The scoping report listed it among the good-reduction conditions; for soundness it can go (§2.10 question 4). |

### 2.10 Questions for the reviewer (answered by the review of 2026-12-08)

The review (`notes/reviews/2026-12-adr62-s2-review.md`, branch `adr62-review`, `093288a1`) answered each question:
1. **Step 2's specialization and counting.** The formula is right, including at ramified points. The bridge from
   `N_j` to the local norms was missing (G1); it is now Lemma 6′.
2. **Lemma 6 when `e_j > 1`.** Yes, with the Nakayama and locality lines now added (M5).
3. **Step 5's division by `V^{Nd}`.** Complete, but it must be phrased with multiplicities, and a one-step route
   exists (M2). It is moot for milestone 4 (H10), and §2.13 adopts the one-step route.
4. **Is H4 more than the proof uses?** Its projective part is used, through the irreducibility of `C̄`, and
   completeness needs all of it (M6; §2.1's remark).
5. **Step 6 without global holomorphy.** Complete as stated.
6. **TA and LL's interfaces.** Step 5's conclusion is exactly `Disc.Hyp.spec` with `Z = W^N`, `D = s^{Nd}`, `B = B′`,
   and step 6's condition is exactly `tiny_abel`'s `hres` for one disc.

### 2.11 New Lean pieces this argument needs (for the estimate; no Lean in P0)

Milestone 4 is restricted to the x-chart (H10; §1.2 item 5), so this list is for the x-chart.
- **Lemma 1:** normality of `k[x, y]/(F)` for smooth affine `F` (P1's open Mathlib question).
- **Lemma 2:** the degree at infinity.
- **Lemma 3:** Euler's trace formula.
- **Lemma 4:** formal branches over an unramified point, and the trace as a sum of conjugates.
- **Lemma 5:** Hensel factorization over `ℤ_p⟦t⟧`.
- **Lemma 6:** completion of `R̄` at `x − x̄_A`, the CRT (with Nakayama), and the norm–valuation formula in a
  complete DVR.
- **Lemma 6′ (new, review G1): the tube norm at a moving centre.** Re-centring `ℤ_p⟦t⟧` at `t₀ ∈ 𝔪`, the CRT for the
  re-centred factorization, the identification with `Π Ô_{C,P}`, and the norm–valuation formula there. The review
  estimates it as **the largest new piece of the proof**. It is ADR 0038's P3-type bridge, which was that ADR's
  least certain row.
- **Lemma 7:** Weierstrass preparation over `ℤ_p` (check the library).
- **Lemma 8:** two coordinate norms (small), with `κ`'s `p`-unit condition.
- **The K-form (§2.1a):** the setting over `k` with a degree-one prime. It is mostly bookkeeping, following
  milestone 3's `DegOnePrime`.
- **§2.12's completeness lemmas** (for milestone 4's completeness statements, not for PK′'s soundness):
  - (a) the `ω̄_h` basis of `H⁰(C̄, Ω¹)` and "rank `d` iff `ℓ(dĀ) = 1`";
  - (b) the affineness of the constructed `E`;
  - (c) the cofiniteness of the prime conditions, and infinitely many degree-one primes (every number field is
    `ℚ[x]/(P)`; the library's `degOnePrimeNF`). **How (c) uses the service** (final check, F2):
    - it calls `find B 1`, with `n = 1`, because class P has no roots-of-unity condition (milestone 3's
      superelliptic `n` does not enter), so `isDegOnePrime`'s congruence is vacuous;
    - it gets each finiteness condition of (c) from `DegOnePrimeSystem`'s `cofinite` field. For each nonzero
      `a ∈ k` (the coefficient denominators, `det M_g`, `F_y(A)`, the smoothness certificate's constants),
      `cofinite 1 a` gives `B₀` with `(find B 1).isInt a ∧ (find B 1).res a ≠ 0` for all `B ≥ B₀`.
  - (d) reduction respects linear equivalence.
- **Not needed (x-chart only):** step 5's `V`-division, the extension of `res_change` to power-series numerators,
  the `X(s)` parametrization of the disc, "`V̄ ≠ 0`", and the checker's y-chart Taylor computation (Newton in `x`,
  `ω_h/ds = −h/F_x`). These are §2.13's, for the fallback.

### 2.12 What completeness consumes (review G3)

This section is not needed for PK′'s soundness; it is the link milestone 4's completeness needs. It follows the way
milestone 3 uses Theorem K′ in `torsion_iff_red_bK3`, in outline:
1. Take `X` in the kernel of reduction.
2. Riemann–Roch gives `E ≥ 0` of degree `d ≤ g` over `k` with `X + d·A ~ E`.
3. `Ē ~ dĀ` and `ℓ(dĀ) = 1` force `Ē = dĀ`, which is check (i).
4. Check (ii) holds because `Ā` is not a Weierstrass point mod `p`.

For class P this needs four facts, (a)–(d). Each is stated here and assigned to the stage that drafts milestone
4's completeness statements (after P2's checker). The review's estimate is followed.

**Weierstrass points (definition; re-check N5).** In this ADR, `Ā` is a **Weierstrass point of `C̄`** iff
`ℓ(gĀ) ≥ 2`. That is what the rank condition detects. In characteristic `p` a smooth plane curve can be
non-classical: on the Hermitian curve of degree `q + 1 ≥ 4`, every point has `ℓ(gP) ≥ 2`, through the
`(n − 3)`-th power of the tangent line, which meets `C̄` to order `n` at every point. Then H9 at `d = g` fails at
every base point for that prime. "`A` non-Weierstrass over `k`" means in characteristic 0: `ℓ(g·A) = 1` on `C`.

**(a) The `ω̄_h` basis, and H9 ⇔ `ℓ(dĀ) = 1`.** For smooth plane `C̄` of degree `n` over `𝔽_p`, the
`ω̄_h = h·dx/F̄_y` (`deg h ≤ n − 3`) are a basis of `H⁰(C̄, Ω¹)`. This is adjunction, and it holds in characteristic
`p` for a smooth plane curve. So the Taylor matrix's rank is `d` iff the holomorphic differentials vanishing to
order `≥ d` at `Ā` form a space of dimension `g − d`. By Riemann–Roch, that is iff `ℓ(dĀ) = 1`. So **H9 holds at `d`
iff `ℓ(dĀ) = 1`, and H9 for every `d ≤ g` iff `Ā` is not a Weierstrass point of `C̄`** (`det M_g ≢ 0 mod p`, which
replaces milestone 3's `hL : ∀ d ≤ g`). **The condition actually checked is `det M_g ≢ 0 (mod p)`**, with `M_g` the
`g × g` Taylor matrix (re-check N5). This is where H4's projective smoothness is genuinely needed. Numerical
support: the degree-5 rows (rank `d` exactly where `ℓ(dĀ) = 1`; the H9-fails rows are `Ā` Weierstrass mod `p`), and
the principal controls' Riemann–Roch count, 24 of 24 (§2.9).

**(b) The constructed `E` is affine.** A point of `E` reducing to the affine point `Ā` is affine. `(0:1:0) ∉ C̃`, and
a point `(1:β:0)` at infinity has `β` integral (`F_n` is monic in `y`), so it reduces to a point at infinity. So
H7's "affine" is automatic for the `E` that step 2 of the outline constructs.

**(c) The prime search terminates (for `k` a number field; re-check N3).** Given H6 and `A` non-Weierstrass over `k`
(in characteristic 0), the conditions on a degree-one prime `σ` are cofinite. The sources of finiteness are
(following the re-check):
- H1's integrality and H5 fail only at the primes in the denominators of `F`'s coefficients and of `x_A, y_A`;
- H3 excludes only `p = 2`;
- H4 fails only at the primes where a characteristic-0 Nullstellensatz certificate of `C̃`'s smoothness (one exists,
  since `C̃` is smooth over `k`) fails to reduce;
- `det M_g` is a nonzero element of `k`, because `A` is non-Weierstrass in characteristic 0 and `x − x_A` is a
  uniformizer at `A` over `k` (H6). So `det M_g ≢ 0 (mod p)` fails only at the primes over its numerator;
- H10 fails only at the primes over the numerator of `F_y(A) ≠ 0` (H6).

**Termination also needs infinitely many degree-one primes, and every number field has them** (the lead,
2026-12-08; corrected per the final check's F1). By the primitive element theorem, every number field is
`k = ℚ(α) ≅ ℚ[x]/(P)`, with `P` monic. The library proves that such `k` has degree-one primes past every bound:
- **What it requires of `p`** (`Risch.GC.K.isDegOnePrime`, `Risch/NumField/Service.lean`):
  - `p` prime;
  - `p ≡ 1 (mod max(n, 1))`, which is vacuous for `n = 1` (see §2.11);
  - `p` divides none of the denominators of `P`'s coefficients;
  - `P` has a **simple root** mod `p` (`simpleRootMod`).

  The embedding `σ : k → ℚ_p` sends `α` to the Hensel lift of that simple root (`realizes`, K0-R10).
- **What it excludes.** `Risch.GC.K.exists_degOnePrimeNF` (`Risch/NumField/ServiceProofs.lean`, K0-P4) finds such
  primes past every bound. It does so past the denominators of `P`'s coefficients and past the discriminant of `P`,
  where every root mod `p` is simple. The root comes from `Risch.NumField.Schur.exists_prime_gt_root_mod_one`
  (K0-P2, Schur's argument; `Risch/NumField/Schur.lean`).
- `Risch.GC.K.degOnePrimeNF` (`Risch/NumField/ServiceNF.lean`) packages this as a `DegOnePrimeSystem` (`find`,
  `gt : B < (find B n).p`).

*The classical reading, only as such.* For `p ∤ [𝒪_k : ℤ[α]]` (with `α` integral), a root `m` of `P` mod `p` is the
prime `(p, α − m)` of residue degree 1, by Dedekind–Kummer. The ADR relies on the library's route above, not on this.

With both, the search terminates. Where no `k`-point satisfies H6 and is non-Weierstrass, completeness needs base
points from an extension, as ADR 0038 §Completeness already says for superelliptic curves. That is the completeness
boundary, in ADR 0038's form.

**(d) Reduction respects linear equivalence (re-check N6).** Outline step 3's "`Ē ~ dĀ`" uses that specialization of
divisors on the smooth proper model (H4) takes principal divisors to principal divisors. It is applied to `X` in
the kernel of reduction. It is standard, and it is milestone 3's route, but it is one of the facts completeness
consumes, so it is listed here.

### 2.13 Appendix: the y-chart and the coordinate change (documented fallback; **not implemented**)

The lead decided (2026-12-08, §1.2 item 5) that milestone 4 is restricted to the x-chart (H10). The y-chart argument
below is kept, corrected per the review (E1, E2, M1–M3, M7). It is to be built only if a measured corpus reach
(checklist item 9: through the Lean entry points) shows primes forced into the y-chart. Then it is added as an
amendment.

**The y-chart argument** (`F̄_y(Ā) = 0`, so `F̄_x(Ā) ≠ 0` by H4; `s = y − y_A`):
- **The branch.** `y = y_A + s`, `x = X(s) ∈ ℤ_p⟦s⟧` (Hensel in `x`), and the tube `T_0` is the disc `{|s| < 1}`.
  Write `x − x_A = s·V(s)`. `V̄ ≠ 0`, since `x̄` is not constant on `C̄`. `V(0) ≠ 0` in ℚ, because
  `ord_A(x − x_A) = 1` by H6, although `V(0) ≡ 0 (mod p)`.
- **Step 5 by one Weierstrass factorization (review M2; replaces the division by `V^{Nd}`).** On the disc,
  `ord_P(ψ) = N·E(P) + Nd·ord_P(x − x_A)` holds **with equality** at every `P`, including `A`, since
  `ψ = (x − x_A)^{Nd}·φ`. So one application of Lemma 7 to `ψ/c` gives `ψ/c = u₁·W^N·V_0^{Nd}`, with `V_0` the
  distinguished part of `V`. Then `ψ′ := ψ/(c·V^{Nd}) = u₁·(V_0/V)^{Nd}·W^N ∈ ℤ_p⟦s⟧`, and from (4) on the branch,
  `ψ′ ≡ s^{Nd} (mod p)` (`𝔽_p⟦s⟧` is a domain and `V̄ ≠ 0`). The zeros of `V` in the disc are exactly the points
  `P ≠ A` of `T_0` with `x(P) = x_A`, each simple (H6). `W(s) = u_y(y_A + s)`.
- **Step 6's change of uniformizer (review M3).** TA reads the residue in `s`, and Lemma 4 computes it in
  `x − x_A = s·V`. The library's `Risch.JacK.res_change` (`Risch/JacK/ResChange.lean`, ADR 0027) proves residue
  invariance under `t = s·U` with `U(0) ≠ 0`, over any field of characteristic 0, for a polynomial numerator. Here
  `U = V`, and H6 enters through `V(0) ≠ 0` in ℚ; the residue is taken over ℚ, so `V(0) ≡ 0 (mod p)` does not
  matter. The only new piece is the extension to a power-series numerator, by truncating at degree `m − 1`.
- **Integrality.** `ω_h = −h·dy/F_x`, and `1/F_x(X(s), y_A + s) ∈ ℤ_p⟦s⟧ˣ`.
- **The y-chart-only pieces (review M7).** The `V`-handling and the `res_change` extension above, plus:
  - the parametrization of the disc by `X(s)`;
  - the checker's y-chart Taylor computation (Newton's iteration for `X(s)`, and `ω_h/ds = −h/F_x`), which is
    checker code, so trust base with its own soundness lemma;
  - "`V̄ ≠ 0`".

  Step 2 at `j = 0` with `e_0 ≥ 2` also occurs only here, but it saves no Lean, since ramified tubes `j ≠ 0` occur
  in both charts.
- **Evidence.** None executes these steps (review E1). A y-chart principal control would be needed first:
  `φ = 1 + p·h` with `A` in the y-chart, checking `ψ′ ∈ ℤ_p⟦s⟧`, (6), and `res_s = res_{x − x_A}`.

**The coordinate change instead of the y-chart (corrected per E2).** Write `x = x′ + λ·y` (this direction: the new
top coefficient is `F_n(λ, 1)` and `F′_y = λ·F_x + F_y`). It needs:
- `λ ∈ ℤ_(p)`;
- `F̄_n(λ, 1) ≠ 0`, so that dividing by `F_n(λ, 1)` restores H1;
- `λ·F̄_x(Ā) + F̄_y(Ā) ≠ 0`, which holds for every `λ ≢ 0 (mod p)` when `F̄_y(Ā) = 0`, since `F̄_x(Ā) ≠ 0` (H4);
- H6 in the new coordinates.

`F̄_n(λ, 1)` has degree `≤ n` in `λ` and value 1 at `λ = 0`, so it has at most `n` nonzero roots. **A good
`λ mod p` is guaranteed only for `p ≥ n + 2`** (review E2). The claim "`p > n`" was false at `p = n + 1`:
`F_n = yⁿ − xⁿ` with `n = p − 1` gives `F̄_n(λ, 1) = 1 − λ^{p−1} = 0` for every `λ ∈ 𝔽_p^×`. The unit and chart
conditions depend only on `λ mod p`, while H6 fails for only finitely many `λ ∈ ℚ` (the tangent directions through
`A`). So `λ = λ₀ + p·m` works for all but finitely many `m`, and `λ` need not be restricted to `{1, …, p − 1}`.

The change preserves the other hypotheses:
- it fixes the line at infinity, so H2 is preserved;
- H4, H7 and H8 are coordinate-free;
- H9's rank is intrinsic: rank `d` iff the `ω̄` in the span vanishing to order `≥ d` at `Ā` form a space of
  dimension `g − d`, and the span of the `ω_h` is invariant under a linear change with Jacobian 1;
- principality transfers along the isomorphism of the coordinate rings, which is itself a small checked step.

**How often, and when it matters.** In the spike (`n = 4`), 24 of the 123 passing cases were in the y-chart;
heuristically `F̄_y(Ā) = 0` has probability about `1/p`. The degree-5 check gives no natural count (each batch
forced its chart). It matters only if the producer must use a particular `p`; otherwise the producer picks another
prime or base point. That choice is the producer's, and untrusted.

### 2.14 The review of 2026-12-08 and how each finding is resolved

Review: `notes/reviews/2026-12-adr62-s2-review.md` (branch `adr62-review`, `093288a1`). Its verdict: "correct in
substance … No issue requires a change of route." Decisions by the lead (2026-12-08) are marked "lead".

| finding | severity | resolution |
|---|---|---|
| G1: step 2's per-tube zero count asserted | gap | Lemma 6′ stated and proved (re-centring, coprime factorization, CRT with `Π Ô_{C,P}`, norm–valuation), with "Extension to `K`"; cited in step 2; added to §2.11 (lead) |
| G2: PK′ over ℚ, milestone 3's consumer over `K` | gap | Setting over an algebraic field `k` with a degree-one prime `σ` (§2.1), and §2.1a lists what changes, matching `kprime5_ofR3` (lead) |
| G3: H9 ↔ `ℓ(dĀ) = 1` not stated | gap (completeness) | §2.12 (a)–(c): the `ω̄_h` basis and H9 ⇔ `ℓ(dĀ) = 1` ⇔ non-Weierstrass, the affineness of `E`, cofinite prime conditions; the completeness boundary in ADR 0038's form (lead) |
| E1: y-chart rows do not exercise the y-chart pieces | error | §2.11's claim removed; §2.9's y-chart batch row says what it tests; §2.13 records that no evidence executes the y-chart steps (lead) |
| E2: "`p > n`" false at `p = n + 1` | error | `p ≥ n + 2` (§2.13), with the counterexample, the direction of the change, and `λ ∈ ℤ_(p)`. No §2.9 row at `n = 5` used `p = n + 1` (6 is not prime); the spike's `p = 5` rows at `n = 4` used no coordinate change (lead) |
| U1: hypothesis table lacks necessity and failure columns | unclear | Columns added to §2.1's table, as the review assessed |
| U2: `E`'s witness format, `κ`'s unit condition, H8 | unclear | Lemma 8's remarks: `F_n(1, −κ)` a `p`-unit; `u_x`, `u_y` computed from the witness (format deferred to P2 under that constraint); H8 decided by the exact norms |
| M1: `div φ` when `A ∈ supp E` | minor | Step 1 writes `div φ = N·E − Nd·A`, with the case `E(A) = m > 0`; step 5 says "`ψ′`'s divisor on the disc is `N·E`" |
| M2: `V`-division with multiplicities; one-step route | minor | Moot for milestone 4 (H10); §2.13 adopts the one-step Weierstrass factorization |
| M3: change of uniformizer is `res_change` | minor | §2.13 cites `Risch.JacK.res_change`, with H6 entering through `V(0) ≠ 0` in ℚ; the only new piece is the power-series numerator (lead: reuse `res_change`) |
| M4: `ω_h` regular at every affine point, not by H6 | minor | §2.6 reworded; H6's role in step 6 is Lemma 4 only |
| M5: Lemma 6 skips Nakayama and locality | minor | Both lines added; the `e_j > 1` case spelled out |
| M6: H4's projective part is used | minor | Remark in §2.1 with the review's example; P1's certificate must cover infinity; table column |
| M7: chart-dependent pieces missing from §2.11 | minor | §2.13's list (`X(s)` parametrization, the checker's y-chart Taylor computation, `V̄ ≠ 0`, `e_0 ≥ 2`); §2.11's "not needed" list |
| brief item 5: restrict to the x-chart | recommendation | Adopted (lead): H10; the y-chart and the coordinate change kept in §2.13, not implemented |
| §2.9: the evidence does not test the new steps | assessment | Principal controls run (steps 1, 2, 4, 5, 6; fibre types reported; ramified and `f > 1` tubes forced; step 4's forgeries), recorded with the note that positive rows cannot distinguish a correct proof from a flawed one (lead) |
| **Re-check (`05176feb`)** | | Every original finding resolved; the new findings below |
| N4: Theorem PK′ says "Under H1–H9", but the proof needs H10 | error | "Under H1–H10" in the theorem, in its K-form, and in §2.8 item 1 (lead) |
| N3: the prime search needs infinitely many degree-one primes | gap | §2.1a states the scopes: PK′'s soundness for any algebraic `k` with one `σ`; §2.12 (c) for number fields, every one of which is `ℚ[x]/(P)` (primitive element), so the library's Schur route (`exists_degOnePrimeNF`, K0-P4, via `exists_prime_gt_root_mod_one`; `degOnePrimeNF`) gives degree-one primes past every bound, excluding the primes dividing `P`'s coefficient denominators or its discriminant (a simple root mod `p`); the index statement is only the classical reading (final check F1). §2.11 says (c) calls `find` with `n = 1` and uses `cofinite` (F2). No Chebotarev citation (lead). (c) now names its sources of finiteness (lead) |
| N1: `𝒪_σ`'s residue field and uniformizer; the choice of `σ̄` | minor | §2.1a: `𝒪_σ` is a DVR with residue field `𝔽_p` and uniformizer `p`; the checks are independent of `σ̄` |
| N2: "Extension to `K`" informal | minor | Lemma 6′: the precise argument (a common root in `Ω`, the embedding of `K`, so `c = 0`) |
| N5: "Weierstrass" in characteristic `p` | minor | §2.12: defined as `ℓ(gĀ) ≥ 2`; the Hermitian curve example; "non-Weierstrass over `k`" is in characteristic 0; the checked condition is `det M_g ≢ 0 (mod p)` |
| N6: specialization respects linear equivalence | minor | §2.12 (d) |
| the direct test of Lemma 6′ | suggested | Run as a light job and recorded in §2.9: 158 of 158 rows, a branch point of `x` inside a tube on 6 curves, three negative controls caught (lead) |

### 2.15 Appendix A: Lemma 6′ in Lean (statements for sign-off; proofs `sorry`)

The lead (2026-12-08, with §2's sign-off): start the Lean work with the statements of §2.11's list, Lemma 6′ first,
**point by point** (the numerical test checked per tube only), as a draft with `sorry`, with the statement check and
the T8 binder scan; stop for sign-off of the statement text before proofs.

The block below is the draft, verbatim (`~/scratch/adr62/lean/src/Risch/AlgC/M4D/L6Draft.lean`, module
`Risch.AlgC.M4D.L6Draft`, compiled against the pinned Mathlib with no error; its only warnings are the eight
`sorry`s). Every Mathlib name in it was `#check`ed on the pinned version (rule 1). The checks are in §2.16.

```lean
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Order

/-!
# ADR 0062, P0: the statements of Lemma 6′ (draft for sign-off; proofs `sorry`)

Lemma 6′ (§2.2, the tube norm at a moving centre). Setting: `F ∈ ℤ_p[x][y]` monic in `y`, smooth over `ℂ_p`;
`R_j ∈ ℤ_p⟦t⟧[y]` the Hensel factors of `F(x_A + t, y)` (Lemma 5's conclusion, taken as hypotheses here);
`N_j(a) = Res_y(R_j, a(x_A + t, y))`. For `t₀ ∈ ℂ_p` with `‖t₀‖ < 1`, the points of the curve over
`x = x_A + t₀` in tube `j` are `(x_A + t₀, η)` for the roots `η` of `R_j(t₀, ·)`.

**Point by point** (the lead, 2026-12-08): the order of a function at a point `P` is read through a local
parametrization of the curve at `P` (`ParAt`: it starts at `P`, lies on the curve, has nonzero velocity), and the
statements are per point:
* S3: the re-centred `R_j` splits into one local factor per point, and each factor's norm has `u`-order `ord_P(a)`;
* S4: the multiplicity of `η` as a root of `R_j(t₀, ·)` is `e_P`, the order of `X(v) − x₀`;
* S5: `ord_{t₀} N_j(a) = Σ_P ord_P(a)` over the points of tube `j` over `t₀`;
* S7, S8: a parametrization exists at every point, and `ord_P` does not depend on which one is used.

Definitions M4-D1 to M4-D9; statements M4-L6′-S1 to S8. No definition uses `Classical.choice` beyond Mathlib's.
-/

open Polynomial

namespace Risch.AlgC.M4D

variable {p : ℕ} [Fact p.Prime]

/-- **M4-D1.** `ℤ_p → ℂ_p`. -/
noncomputable abbrev jz : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

/-- **M4-D2.** A bivariate polynomial `a(x, y) = Σ_k a_k(x)·yᵏ` over `ℤ_p`: the outer variable is `y`. -/
abbrev Biv (p : ℕ) [Fact p.Prime] := Polynomial (Polynomial ℤ_[p])

/-- **M4-D3.** `a(x_A + t, y)`, with coefficients in `ℤ_p⟦t⟧`. -/
noncomputable def shiftT (xA : ℤ_[p]) (a : Biv p) : (PowerSeries ℤ_[p])[X] :=
  a.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C xA)))

/-- **M4-D3′.** `a(x₀ + u, y)` over `ℂ_p`, with coefficients in `ℂ_p⟦u⟧`. -/
noncomputable def shiftC (x₀ : ℂ_[p]) (a : Biv p) : (PowerSeries ℂ_[p])[X] :=
  a.map (coeToPowerSeries.ringHom.comp ((compRingHom (X + C x₀)).comp (mapRingHom jz)))

/-- **M4-D4.** The tube norm `N_R(a) = Res_y(R, a(x_A + t, y))` (Mathlib's `resultant`, default degrees). -/
noncomputable def tubeNorm (R : (PowerSeries ℤ_[p])[X]) (xA : ℤ_[p]) (a : Biv p) : PowerSeries ℤ_[p] :=
  resultant R (shiftT xA a)

/-- **M4-D5.** Re-centring at `t₀`: the coefficient of `uᵏ` in `f(t₀ + u)` is `Σₙ aₙ·C(n, k)·t₀ⁿ⁻ᵏ`. -/
noncomputable def recentre (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun k => ∑' n, jz (PowerSeries.coeff n f) * (n.choose k : ℂ_[p]) * t₀ ^ (n - k)

/-- **M4-D6.** The order of `f` at `t₀`: the `u`-adic order of `f(t₀ + u)`. -/
noncomputable def orderAt (t₀ : ℂ_[p]) (f : PowerSeries ℤ_[p]) : ℕ∞ := (recentre t₀ f).order

/-- **M4-D7.** A polynomial over `ℤ_p⟦t⟧`, re-centred at `t₀` coefficientwise, and its value at `t = t₀`. -/
noncomputable def recentreP (t₀ : ℂ_[p]) (R : (PowerSeries ℤ_[p])[X]) : (PowerSeries ℂ_[p])[X] :=
  ∑ i ∈ R.support, monomial i (recentre t₀ (R.coeff i))

/-- **M4-D7′.** `R(t₀, ·) ∈ ℂ_p[y]`. -/
noncomputable def evalP (t₀ : ℂ_[p]) (R : (PowerSeries ℤ_[p])[X]) : ℂ_[p][X] :=
  ∑ i ∈ R.support, monomial i (PowerSeries.constantCoeff (recentre t₀ (R.coeff i)))

/-- **M4-D8.** `a(X(v), Y(v))` for power series `X, Y` over `ℂ_p`; and `a(x₀, η)`. -/
noncomputable def evalSer (a : Biv p) (Xs Ys : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  (a.map (eval₂RingHom (PowerSeries.C.comp jz) Xs)).eval Ys

/-- **M4-D8′.** -/
noncomputable def evalPt (a : Biv p) (x₀ η : ℂ_[p]) : ℂ_[p] :=
  (a.map (eval₂RingHom jz x₀)).eval η

/-- **M4-D9.** A local parametrization of the curve `F = 0` at `(x₀, η)`: it starts there, lies on the curve,
and has nonzero velocity. At a smooth point it is a local parameter's inverse, so `ord_P(a)` is the `v`-order of
`a(X(v), Y(v))` (S8: independent of the choice). -/
def ParAt (F : Biv p) (x₀ η : ℂ_[p]) (Xs Ys : PowerSeries ℂ_[p]) : Prop :=
  PowerSeries.constantCoeff Xs = x₀ ∧ PowerSeries.constantCoeff Ys = η ∧ evalSer F Xs Ys = 0 ∧
    (PowerSeries.coeff 1 Xs ≠ 0 ∨ PowerSeries.coeff 1 Ys ≠ 0)

/-- **M4-D10′.** `∂a/∂x`, coefficientwise in `y`. -/
noncomputable def derivX (a : Biv p) : Biv p := ∑ i ∈ a.support, monomial i (derivative (a.coeff i))

/-- **M4-D10.** The affine curve `F = 0` is smooth over `ℂ_p` (from H4, §2.1). `derivX F` is `∂F/∂x`,
`derivative F` is `∂F/∂y`. -/
def SmoothCp (F : Biv p) : Prop :=
  ∀ x₀ η : ℂ_[p], evalPt F x₀ η = 0 →
    evalPt (derivX F) x₀ η ≠ 0 ∨ evalPt (derivative F) x₀ η ≠ 0

/-- **M4-D11.** Reduction of `R ∈ ℤ_p⟦t⟧[y]` mod `(p, t)`, into `𝔽_p[y]`. -/
noncomputable def redPT (R : (PowerSeries ℤ_[p])[X]) : (ZMod p)[X] :=
  R.map (PadicInt.toZMod.comp PowerSeries.constantCoeff)

/-- **M4-L6′-S1.** On the open unit disc, re-centring is a ring homomorphism. -/
theorem recentre_ringHom (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) :
    ∃ φ : PowerSeries ℤ_[p] →+* PowerSeries ℂ_[p], ⇑φ = recentre t₀ := by
  sorry

/-- **M4-L6′-S2.** The re-centred Hensel factors stay pairwise coprime (item 2 of the proof). -/
theorem recentreP_coprime {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X])
    (hmon : ∀ i, (R i).Monic) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) {i j : ι} (hij : i ≠ j) :
    IsCoprime (recentreP t₀ (R i)) (recentreP t₀ (R j)) := by
  sorry

open Classical in
/-- **M4-L6′-S3 (point by point).** Over `t₀`, the re-centred tube factor `R_j(t₀ + u, y)` splits into one local
factor `S_η` per point `(x_A + t₀, η)` of the tube: `S_η` is monic of degree the multiplicity of `η`, reduces to
`(y − η)^mult` at `u = 0`, and its norm of `a(x_A + t₀ + u, y)` has `u`-order `ord_P(a)`. -/
theorem lemma6'_local (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (Xs Ys : ℂ_[p] → PowerSeries ℂ_[p])
    (hpar : ∀ η ∈ (evalP t₀ (R j)).roots, ParAt F (jz xA + t₀) η (Xs η) (Ys η)) (a : Biv p) :
    ∃ S : ℂ_[p] → (PowerSeries ℂ_[p])[X],
      recentreP t₀ (R j) = ∏ η ∈ (evalP t₀ (R j)).roots.toFinset, S η ∧
      ∀ η ∈ (evalP t₀ (R j)).roots.toFinset,
        (S η).Monic ∧ (S η).natDegree = (evalP t₀ (R j)).rootMultiplicity η ∧
        (S η).map PowerSeries.constantCoeff = (X - C η) ^ (evalP t₀ (R j)).rootMultiplicity η ∧
        (resultant (S η) (shiftC (jz xA + t₀) a)).order = (evalSer a (Xs η) (Ys η)).order := by
  sorry

/-- **M4-L6′-S4 (point by point).** The multiplicity of `η` as a root of `R_j(t₀, ·)` is `e_P`, the order of
`X(v) − (x_A + t₀)`. -/
theorem rootMultiplicity_eq_ram (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (η : ℂ_[p]) (hη : η ∈ (evalP t₀ (R j)).roots)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt F (jz xA + t₀) η Xs Ys) :
    ((evalP t₀ (R j)).rootMultiplicity η : ℕ∞) = (Xs - PowerSeries.C (jz xA + t₀)).order := by
  sorry

open Classical in
/-- **M4-L6′-S5 (Lemma 6′).** `ord_{t₀} N_j(a) = Σ_{P ∈ T_j, x(P) = x_A + t₀} ord_P(a)`, the sum over the distinct
points of tube `j` over `t₀`, each read through its own parametrization. -/
theorem lemma6' (F : Biv p) (hFm : F.Monic) (hF : SmoothCp F) (xA : ℤ_[p])
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (hcop : Pairwise fun i j => IsCoprime (redPT (R i)) (redPT (R j)))
    (t₀ : ℂ_[p]) (ht : ‖t₀‖ < 1) (j : ι) (Xs Ys : ℂ_[p] → PowerSeries ℂ_[p])
    (hpar : ∀ η ∈ (evalP t₀ (R j)).roots, ParAt F (jz xA + t₀) η (Xs η) (Ys η)) (a : Biv p) :
    orderAt t₀ (tubeNorm (R j) xA a) =
      ∑ η ∈ (evalP t₀ (R j)).roots.toFinset, (evalSer a (Xs η) (Ys η)).order := by
  sorry

/-- **M4-L6′-S6 (Extension to `K`).** If `F` is irreducible over `ℂ_p` and does not divide `a`, then `N_j(a) ≠ 0`. -/
theorem tubeNorm_ne_zero (F : Biv p) (hFm : F.Monic) (xA : ℤ_[p])
    (hirr : Irreducible (F.map (mapRingHom jz)))
    {ι : Type} [Fintype ι] (R : ι → (PowerSeries ℤ_[p])[X]) (hmon : ∀ i, (R i).Monic)
    (hprod : shiftT xA F = ∏ i, R i) (j : ι) (a : Biv p)
    (ha : ¬ F.map (mapRingHom jz) ∣ a.map (mapRingHom jz)) :
    tubeNorm (R j) xA a ≠ 0 := by
  sorry

/-- **M4-L6′-S7.** Every point of a smooth curve has a local parametrization. -/
theorem exists_parAt (F : Biv p) (hF : SmoothCp F) (x₀ η : ℂ_[p]) (h : evalPt F x₀ η = 0) :
    ∃ Xs Ys : PowerSeries ℂ_[p], ParAt F x₀ η Xs Ys := by
  sorry

/-- **M4-L6′-S8.** `ord_P(a)` does not depend on the parametrization. -/
theorem order_evalSer_parAt (F : Biv p) (hF : SmoothCp F) (x₀ η : ℂ_[p]) (Xs Ys Xs' Ys' : PowerSeries ℂ_[p])
    (h : ParAt F x₀ η Xs Ys) (h' : ParAt F x₀ η Xs' Ys') (a : Biv p) :
    (evalSer a Xs Ys).order = (evalSer a Xs' Ys').order := by
  sorry

end Risch.AlgC.M4D
```


### 2.16 The checks of Appendix A (2026-12-08)

All files are in `~/scratch/adr62/lean/`. Each was run as a light job (`scripts/heavy_run.sh --light`), and every
compile went through `scripts/capped.sh 16384`.

**The draft compiles.** `src/Risch/AlgC/M4D/L6Draft.lean` (= §2.15's block) is built as module
`Risch.AlgC.M4D.L6Draft` by `build_draft.sh`, against the pinned Mathlib (v4.35.0) through `wt-adr60-s6b`'s
packages. It compiles with no error; the only warnings are the eight `sorry`s. It imports only Mathlib. Every Mathlib
name used was `#check`ed first (`Names.lean`, `Names2.lean`).

**What is new, and needs sign-off as definitions** (CLAUDE.md, "Definitions need human sign-off"; none of them
exists in the library: survey of 2026-12-08):
- M4-D1 `jz`;
- M4-D2 `Biv`;
- M4-D3 `shiftT`, and M4-D3′ `shiftC`;
- M4-D4 `tubeNorm` (Mathlib's `resultant`);
- M4-D5 `recentre`;
- M4-D6 `orderAt`;
- M4-D7 `recentreP`, and M4-D7′ `evalP`;
- M4-D8 `evalSer`, and M4-D8′ `evalPt`;
- M4-D9 `ParAt`;
- M4-D10 `SmoothCp`, and M4-D10′ `derivX`;
- M4-D11 `redPT`.

Design choices for the lead:
- **Points' orders through a parametrization witness.** The library has no order at a point of a general plane curve
  over `ℂ_p`. It has `Place.val` over `K` for a `Curve K`, and branch orders for superelliptic and hyperelliptic
  curves only. The draft therefore reads `ord_P(a)` through `ParAt`: a parametrization `(X(v), Y(v))` that starts at
  `P`, lies on the curve, and has nonzero velocity. No definition uses `Classical.choice`. S7 makes the witnesses'
  hypothesis satisfiable, and S8 makes the order independent of the witness.
- **Point by point.** S3 (one local factor per point, its norm's order `= ord_P(a)`), S4 (the root multiplicity `= e_P`)
  and S5 (the sum over the distinct points over `t₀`).
- **Lemma 5's conclusion** (the Hensel factors) is taken as hypotheses (`hmon`, `hprod`, `hcop`). Lemma 5's own
  statement comes with the rest of §2.11's list.
- **S1 states re-centring as a promised ring homomorphism** (`∃ φ, ⇑φ = recentre t₀`) rather than as three lemmas.
- **`open Classical in`** for S3 and S5 (`Multiset.toFinset` on `ℂ_p`).

**The statement check** (`gen_l6.py`, `L6Statements.lean`, `test_l6_statements.py`), on the pattern of
`scripts/gen_adr60_statements.py`. The pin commands (`#same_type`, `#same_binders`, `pin_def`) are copied verbatim
from `Test/Adr60Statements.lean`.
- **What it does.** The generator extracts §2.15's block from this ADR and re-emits each declaration as
  `Adr62Statements.<name>_A62`. It pins 15 definitions by `pin_def`, and 8 theorems by `#same_type` and
  `#same_binders`, against the draft module. It passes.
- **Negative control.** 14 of 14 cases ok: 12 perturbations of the ADR's block fail (by elaboration or pin errors,
  none by a parse error), and the honest block and a whitespace-only change pass. The perturbations:
  - S5 summing over the roots with multiplicity (the "factor `e_P`" error);
  - S5 with a binder made implicit;
  - S5 on the closed disc;
  - S2 without `hcop`;
  - S3's degree off by one;
  - S4 reading `e_P` on `Y`;
  - `ParAt` without the velocity condition;
  - `recentre` with `t₀ⁿ`;
  - `shiftT` with `x_A − t`;
  - `tubeNorm`'s arguments swapped;
  - `SmoothCp`'s "or" read as "and";
  - S6 without `hirr`.

**The T8 binder scan** (`BindersL6.lean`, `test_t8.py`).
- **How it was run.** The scanner (`autoComp`, `autoRoot`, `mapHead`, `hasMapBinder`, the scan's body) is copied
  verbatim from `Test/Adr57K03Binders.lean`. Only the scope (the draft's prefix `Risch.AlgC.M4D`) and the row list
  are changed.
- **Result.** One theorem has a map binder: S1 `recentre_ringHom` (`∃ φ : PowerSeries ℤ_[p] →+* PowerSeries ℂ_[p]`).
  Its proposed class is **A∃**: a promised map whose agreement is stated (`⇑φ = recentre t₀`), as
  `inf_val_baseChange`'s promised `ιF`. The class is for the lead. With that row the scan passes.
- **Controls: 6 of 6.**
  - The honest file and a whitespace-only change pass.
  - Three cases fail, each with the scan's own message: a row removed, a bogus row added, and a planted unlisted
    map-binder theorem scanned (`scanThisFile := true`).
  - The same planted theorem outside the scope passes.
  - My first version of the controls had two cases failing for the wrong reason, a syntax error. The script now
    requires the scan's message.
- **For the lead (trust base).** T8's `inScope` covers only `Risch.G5.K`, `Risch.AlgC.M2` and `Risch.AlgC.M3`. When
  milestone 4's modules land, under `Risch.AlgC.M4` say, the real scan's scope must be extended to cover them,
  together with `check_t8_scope.py`'s regex. That is a trust-base change. Until then they would not be scanned.

**Sanity tests for the definitions** (`L6Tests.lean`, no `sorry`, compiles with no warning):
- `parAt_line`: `ParAt` holds on the line `y = x` at `(c, c)`.
- `not_parAt_line_sq`: it fails with zero velocity (`c + v²`).
- `smoothCp_line`: the line is `SmoothCp`.
- `not_smoothCp_dblLine`: the double line `y² = 0` is not.
- `coeff_recentre_zero`: re-centring at `0` returns the coefficients.
- `orderAt_zero_X_pow`: `orderAt 0 (X³) = 3`.

**Not yet done:** the statements of the rest of §2.11's list (Lemmas 1–8, the K-form, §2.12's completeness lemmas).
The lead asked for Lemma 6′ first and a stop for the statement text's sign-off. The rest follows, reusing M4-D1 to
M4-D11.

### 2.17 Appendix B: milestone 4's top-level statements (draft for sign-off; proofs `sorry`)

**The lead (2026-12-08), on Appendix A:** "Lemma 6′ statements: signed off provisionally, as internal statements
(they're checked by composing with what uses them). State in the ADR which of M4-D1..D11, if any, can appear in a
top-level statement; those need full sign-off, the rest may change during proofs. S1 as A∃: agreed. [...] Next: draft
the top-level statements (Theorem PK′'s K-form and milestone 4's completeness statement) with sorry, statement check
and T8 scan, and stop for sign-off. Show where the argument passes from ℂ_p (Lemma 6′) to what the checker computes
over ℚ_p / 𝔽_p."

**Which of M4-D1 to M4-D11 can appear in a top-level statement: none.**
- The top-level statements below are over `K` and its places: `Place.val`, `PrincipalRel` and `Divisor` of
  `Risch.GC.K`. Their hypotheses are what the checker computes over `K` and reads in `𝔽_p` through the degree-one
  prime `R`. No `ℤ_p⟦t⟧` or `ℂ_p` object appears in them.
- M4-D1 to M4-D11 (`ℤ_p⟦t⟧`, `ℂ_p`, re-centring, tube norms, `ParAt`) appear only in Lemma 6′ and in the internal
  bridges B1–B4 below. So all eleven are internal, and they may change during the proofs.
- S1's class A∃ is recorded as agreed.

**Where the Lemma 6′ work is.** The draft is in the repo on `adr62-m4` (`Risch/AlgC/M4/`, namespace
`Risch.AlgC.M4`), split into four modules:
- `L6Defs.lean`: M4-D1 to M4-D11, verbatim from §2.15;
- `Hensel.lean`: Hensel's lemma without monicity;
- `ParAt.lean`: S7 and S8, **proved** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`);
- `Recentre.lean`: S1 (re-centring is a ring homomorphism; coefficientwise, through Mathlib's norm-summable Cauchy
  product) and S2 (coprimality through the resultant), **proved**;
- `TubeNorm.lean`: S6 (the tube norm is nonzero; through Laurent series, `isCoprime_map` and Gauss), **proved**;
- `L6.lean`: S3–S5. **Lemma 6′ is fully proved (2026-12-09): S1–S8, no `sorry`, axioms `propext`, `Classical.choice`,
  `Quot.sound`.** §2.15's statement check, pinned to the repo modules, passes unchanged.
- **How S3 and S4 are proved** (`LocalFactor.lean`, `TubeFactor.lean`). The lead asked for the coprime-factor
  Hensel lifting in its own module. The local factor is instead **built from the branch**, in its own module, so
  no general factor lifting is needed.
  - **Normalize the branch.** At `P = (x₁, η)` with a parametrization `(X(v), Y(v))`, write
    `X − x₁ = λᵉ`, with `λ` of order 1 (an `e`-th root of a unit series, by Hensel). Then `μ = λ⁻¹`
    (Mathlib's `substInvOfIsUnit`) gives `X(μ(s)) = x₁ + sᵉ`.
  - **The conjugate branches.** With `ζ` a primitive `e`-th root of unity, the series `y_k(s) = Y(μ(ζᵏ s))`
    satisfy:
    - they are pairwise distinct (composition with the velocity coordinate is injective);
    - each is a root of the re-centred `R_j`, because the other tube factors are units there (S2);
    - they are permuted by `s ↦ ζ s`.
  - **The local factor.** So `Π (y − y_k)` descends to `S ∈ ℂ_p⟦u⟧[y]`, `u = sᵉ`. It is monic of degree `e`,
    reduces to `(y − η)ᵉ`, and divides `R_j(t₀ + u, ·)`.
  - **S4, `m = e`.** `e ≤ m` from `S`'s reduction. `m ≤ e` from the local count: a Taylor step in `x` gives
    `F(x₁, Y) = −τ·(F_x + cτ)`, and `η` is a simple root when `F_x(P) = 0`.
  - **The norm clause.** `Res(S, a)(sᵉ) = Π_k a(X, Y)(μ(ζᵏ s))`, so its `u`-order is `ord_v a(X, Y)`.
  - **The factorization.** The local factors are pairwise coprime, and their degrees add up to `deg R_j`.

  The milestone 4 modules total about 1,910 lines, against the lead's checkpoint of about 3,000 (trigger at 4,000).

§2.15's statement check, retargeted from the scratch module to these modules, passes unchanged.

**The statements.**
- **T1, Theorem PK′ over `K`** (`pkPrime`, §2.1 and §2.1a), stated with H1–H10 as follows:

  | # | binder | read over | how |
  |---|---|---|---|
  | H1 | `hC : ClassPShape C`, `hint : BivIntK R C.toPoly` | `K`; `𝔽_p` through `R.isInt` | shape; integrality at `R` |
  | H2 | `hsq : (topF C.n C.toPoly).Separable` | `K` | a Mathlib `Prop` (P1's witness check will imply it) |
  | H3 | `hp2 : R.p ≠ 2` | — | |
  | H4 | `hgood : SmoothProjP C.n (redBivσ σ C.toPoly)` | `𝔽̄_p` (`𝓀[ℚ̄_p]`) | a Mathlib `Prop`, affine and at infinity (P1's Nullstellensatz certificate will imply it) |
  | H5 | `hxA`, `hyA : pIntK R _ = true` | `𝔽_p` through `R` | |
  | H6 | `hsep : (fibre C xA).Separable` | `K` | a Mathlib `Prop` |
  | H7 | `hEaff`, `hix`, `hiy : CheckI R (normCoord C E _) _ d` | `K`, read in `𝔽_p` through `R.res` | Lemma 8's coordinate norms, computed from `E` (rule 9c), `≡ (T − ā)ᵈ` |
  | H8 | `hDA : E ≠ d • single (.inl vA) 1` | `K` | |
  | H9 | `hL : leftInvPK R L (taylorP C xA yA d) d = true` | `K`, read in `𝔽_p` through `R` | `taylorP` from A's branch over `K` (M4-D20, D21) |
  | H10 | `hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true` | `𝔽_p` through `R` | |

  `A`'s place `vA` is pinned by `IsPlaceAt` (M4-D24′). `R.Realizes σ` ties `R` to `σ : K →+* ℚ_p`, as in
  `kprime5_ofR3`. The conclusion is milestone 3's: `¬ ∃ a, PrincipalRel C (N • X) 0 a`.
- **T2, milestone 4's completeness statement** is milestone 3's form, `completeOn_M4 : CompleteOn2 S4 integrateM4`
  (M3-S1 is `completeOn_M3 : CompleteOn2 S3 integrateM3`). `CompleteOn2` is unchanged (signed).
  - **The scope is cumulative** (the lead, 2026-12-08, on the review's G1): `S4 inp := S3 inp ∨ (ClassP inp.C ∧
    inp.den ≠ 0)` (M4-D27′), with `S4_of_S3` (M4-S0, as M3-S0c `S3_of_S2`). The run is one run, which hands K1
    inputs to milestone 3's run.
  - **Class P is decided** by `classPB` (M4-D31), with `classPB_iff : classPB C = true ↔ ClassP C` (M4-S0b, stated;
    its proof is owed with P1). So `.outOfScope` comes from `classPB = false`. How `classPB` decides:
    - the shape is read off `C.low`;
    - H2 holds iff `gcd(F_n(1, Y), F_n′(1, Y)) = 1` over `ℚ`;
    - smoothness at infinity needs no separate test, because H2 implies it: at a root `β` of a separable
      `F_n(1, Y)`, `F_n′(1, β) ≠ 0`;
    - **affine smoothness over `ℚ̄`:**
      - `B = ℚ[x, y]/(F)` is free over `ℚ[x]` with basis `1, …, yⁿ⁻¹`, because `F` is monic in `y`;
      - the ideal `(F_x, F_y)` of `B` is the `ℚ[x]`-span of the `2n` vectors `yⁱF_x`, `yⁱF_y`, reduced mod `F`;
      - that span is all of `B` iff the monic gcd of the `n × n` minors of the `2n × n` matrix is `1` (over the PID
        `ℚ[x]`: adjugates one way, Cauchy–Binet the other);
      - and it is all of `B` iff `F`, `F_x`, `F_y` have no common zero over `ℚ̄` (Nullstellensatz).

    The proof of `classPB_iff` follows these four steps. Laplace determinants cost `C(2n, n)` minors, which is
    fine for small `n`. P1 may replace this with a Hermite normal form, as a signed change.
  - **What `total` on `S4` commits the run to** (the lead, 2026-12-08, on the review's U2):
    - `completeOn_M4` is claimed for the final run only (P8), and no interim run satisfies `total` on `S4`;
    - the run must answer on every class P input, including curves with no `ℚ`-point that satisfies H6 and is not a
      Weierstrass point, so **base points over extensions** are in scope (§2.12 (c)'s boundary, as milestone 3's
      `tora_K`);
    - it must also answer on **every residue field**, so the R-B path, which refuses until P7, is covered by P8.
  - Its §2.12 (c) is drafted as the internal `primeSearch_cofinite` (C2): number fields only, `find B 1`, cofinite
    (§2.11, F2). Its consumer bridge is **B5** `leftInv_of_det_unit`: `det M_g` a unit (with `F`, `A` integral and
    `F_y(A)` a unit) gives a left inverse mod `p` for every `d ≤ g` (the lead's item 7; review M5).

**From `ℂ_p` (Lemma 6′) to what the checker computes over `ℚ_p` and `𝔽_p`** (B1–B4 are internal statements in
`Top.lean`; the rest of §2's steps, Lemmas S′, CRT and the residue step, come with the rest of §2.11's list):

| step | from | to | statement |
|---|---|---|---|
| 0 | T1, by contradiction: `a ∈ FF C` with `(a) = N·X`, read by `Place.val` over `K` | — | T1's conclusion |
| 1 | `Place.val` at a finite place `v` over `K` | `ord_P(a)` at each `ℂ_p`-point `P` over `v`, read through a parametrization | **B1** `order_parAt_eq_val`; S7, S8 (proved) make `ord_P` well defined |
| 2 | check (i), computed over `K` from `E` and read in `𝔽_p` through `R.res` | every `ℂ_p`-point of `E` is in A's residue disc | **B2** `checkI_inDisc` (Lemma 8) |
| 3 | `ord_P(a)` at the points of tube `j` over `t₀` (`ℂ_p`) | `ord_{t₀}` of the tube norm `N_j(a) ∈ ℤ_p⟦t⟧` | Lemma 6′, **S5** (S3 point by point) |
| 4 | the zeros of `N_j(a)` in the open disc of `ℂ_p`, counted by `orderAt` | the order of `N_j(a) mod p` in `𝔽_p⟦t⟧` (the Weierstrass degree) | **B3** `weierstrass_count` (Lemma 7) |
| 5 | H9: `taylorP` over `K`, read in `𝔽_p` through `R` | the Taylor coefficients of `ω_h/ds` along A's branch over `ℂ_p` (a `ParAt` at `A`) | **B4** `taylorEntry_embC`; `Realizes.res_eq` turns `leftInvPK` into T6's `ℤ_p` rank hypothesis, as in `kprime5_ofR3` |
| 6 | the `ℤ_p` data of steps 4–5 | TA, LL, T6 (`kernel_core`) over `ℚ_p` | on `main` |

**Decisions for the lead.**
1. **The new definitions.**
   - M4-D12 to M4-D27′ are marked **(top-level)**: they appear in T1 or in `S4`, so they need full sign-off.
   - M4-D28 to M4-D30 are **(bridge)**: internal, for B1–B4 only.
2. **H2, H4 and H6 are Mathlib `Prop`s** (`Separable` over `K`; `SmoothProjP` over `𝔽̄_p`). Their certificates are
   P1's. P1 would prove that each passing certificate implies the `Prop`, and T1 would then be restated with the
   certificate checks. Alternatively, T1 keeps the `Prop`s and the run's soundness composes with P1's lemmas.
3. **Check (i) is stated on `normCoord`**, the residue-field characteristic polynomials of `x` and `y`. This is a
   function of `E`, not a witness (rule 9c). P2's checker computes `u_x` and `u_y` from `E`'s witness and proves
   that they equal `normCoord`.
4. **Decision 2 (generalize milestone 3's reduction model in place).** T1 and `S4` do not use the reduction model.
   The model is needed for the run's torsion step, the plane analogue of `torsion_iff_red_bK3`, which is P2's or
   later. It is not drafted here. Milestone 3's affine `ordK` reads the branch `y = F^{1/n}`, and a plane model reads
   `ParAt` (S7, S8), so making the K1 texts literal instances needs a bridge lemma at that stage.
5. **`hK : Algebra.IsAlgebraic ℚ K`** was in the first draft, to match §2.1a's scope. T1's proof does not need it:
   every datum maps into `ℚ_p` through `σ`. **Dropped** (the lead's answer below).
6. **T8 classes** (PROPOSED): five theorems bind `σ : K →+* ℚ_[p]`. All five are class σ:
   - `pkPrime` and `checkI_inDisc` (realized by `R`);
   - `primeSearch_cofinite` (universally quantified over the realizing `σ`);
   - `order_parAt_eq_val` and `taylorEntry_embC` (any embedding).

**The independent review of §2.17 (2026-12-08; `notes/reviews/2026-12-adr62-top-review.md`, merged from
`adr62-top-review` 4e3c2804) and the lead's decisions on it:**

| finding | resolution |
|---|---|
| E1: B2 false without H5 | `checkI_inDisc` takes `hxA`, `hyA` (lead, item 1). The statement check's negative control has the row "B2 without H5" |
| G1: `S4` does not contain `S3` | `S4 := S3 ∨ (ClassP ∧ den ≠ 0)` and `S4_of_S3` (lead, item 2); one run that hands K1 inputs to milestone 3's run |
| G2: tests, non-vacuity | the review's tests that need no computed place are in `Test/` (lead, item 6; §2.18). **Owed:** a non-vacuity instance (one concrete curve satisfying all of T1's hypotheses) before P2 starts; `IsPlaceAt`'s uniqueness (it needs Lemma 1, normality at a smooth point); `charpolyAt` monic of degree `[κ(v) : K]` in general (it needs the residue field's field structure and finiteness, P2) |
| U1: `ClassP` is a `Prop` | `classPB` and `classPB_iff` (lead, item 3), as above |
| U2: what `total` on `S4` commits to | the sentence above (lead, item 4) |
| M1: `hK` | dropped from T1 (lead, item 5) |
| M2: `hd` redundant | kept, as `kprime5_ofR3` |
| M3: `SmoothProjP` at `L`-points | docstring now says so |
| M4: `IsPlaceAt` uniqueness | owed (G2's row) |
| M5: C2's consumer | **B5** `leftInv_of_det_unit` (lead, item 7) |
| M6 | no change |
| M7: header range; `sorry` on the branch | header now says M4-D12 to M4-D31; the branch is a draft and does not merge while it has `sorry` (rule 2) |
| H2, H4, H6 as `Prop`s | kept (lead, item 5) |

Rule 10 is amended so that a review session may commit its note when the brief asks (lead, item 8; `CLAUDE.md`, a
documentation-only change to `main`).

**Signed off (the lead, 2026-12-09):** the top-level definitions M4-D12 to M4-D31; B5 as class σ. `classPB ⇔ ClassP`
stays owed with P1: `S4` is stated with `ClassP`, so a wrong `classPB` would fail the completeness proof, not the claim.
Also owed:
- a non-vacuity instance, before P2;
- `IsPlaceAt`'s uniqueness and `charpolyAt`'s degree, with Lemma 1 and P1.

`run_tests.py --only` on the three new test files: `fail=0`, at most 5.9 s and 5,015 MB each, under the 6,144 MB
parallel cap. Lemma 6′'s proofs continue with S3 and S4. The coprime-factor Hensel lifting gets its own module. The
checkpoint is at about 3,000 lines of M4 code, and the trigger is at 4,000.

**The lead's answers (2026-12-08)** on the decisions above. The T8 scope change is signed off; gate it.
- **Q2 (H2, H4, H6):** yes. They stay plain Mathlib `Prop`s, and P1's certificates are to be proved to imply them.
- **Q3 (check (i)):** agreed. P2 proves that the checker computes the same norms as `normCoord`.
- **Q4 (decision 2's reduction model):** agreed. **Open item:** the plane reduction model, and the bridge that makes
  milestone 3's K1 texts literal instances of it, are owed at the stage that drafts the run's torsion step.
- **Q5 (`hK`):** dropped from T1. The number-field condition stays in `S4`'s use and in §2.12 (c)
  (`primeSearch_cofinite`'s `[NumberField K]`). `S4` is over `ℚ`.
- **Q6:** class σ for the five theorems, agreed.
- **S1:** whichever route is shorter, with no general infrastructure.
- **Before final sign-off of M4-D12 to D27′:** tests for the top-level definitions that do not need P1 or P2 (§2.18).
  Then the top-level definitions go to an independent review.

The definitions (`Risch/AlgC/M4/TopDefs.lean`, verbatim):

```lean
import Risch.GC.K.Place
import Risch.G5.K.RedDefs
import Risch.G5.K.Defs
import Risch.AlgC.M3.Scope
import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M4.L6

/-!
# ADR 0062 §2.17: the definitions of milestone 4's top-level statements (draft for sign-off)

M4-D12 to M4-D31. The ones marked **(top-level)** appear in Theorem PK′'s K-form or in milestone 4's scope `S4`
(§2.17), so they need full sign-off. The ones marked **(bridge)** appear only in the internal bridge statements B1–B4,
which show where the argument passes from `ℂ_p` (Lemma 6′) to what the checker computes over `ℚ_p` and `𝔽_p`.
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

section Generic

variable {L : Type*} [Field L]

/-- **M4-D12 (top-level).** `F(x, y)` at a point (`F = Σᵢ Fᵢ(x)·yⁱ`, the outer variable is `y`). -/
noncomputable def evalAt (F : L[X][X]) (x y : L) : L := (F.map (evalRingHom x)).eval y

/-- **M4-D13 (top-level).** `∂F/∂x`, coefficientwise in `y` (M4-D10′ for any field). -/
noncomputable def dXL (F : L[X][X]) : L[X][X] := ∑ i ∈ F.support, monomial i (derivative (F.coeff i))

/-- **M4-D14 (top-level).** The top form at `x = 1`: `F_n(1, Y) = Σ_{i ≤ n} [xⁿ⁻ⁱyⁱ]F · Yⁱ`. -/
noncomputable def topF (n : ℕ) (F : L[X][X]) : L[X] :=
  ∑ i ∈ Finset.range (n + 1), monomial i ((F.coeff i).coeff (n - i))

/-- **M4-D14′ (top-level).** The form of degree `n − 1` at `x = 1`: `F_{n−1}(1, Y)`. -/
noncomputable def subTopF (n : ℕ) (F : L[X][X]) : L[X] :=
  ∑ i ∈ Finset.range n, monomial i ((F.coeff i).coeff (n - 1 - i))

/-- **M4-D15 (top-level).** The projective closure of `F = 0` (degree `n`, monic in `y`, so `(0:1:0)` is not on it)
is smooth at its `L`-points (every use has `L` algebraically closed and `deg F = n`; review M3): at every affine point a partial derivative is nonzero, and at every point `(1:β:0)` at infinity
(`F_n(1, β) = 0`) the chart `X = 1` has a nonzero partial (`∂_y = F_n′(1, β)`, `∂_z = F_{n−1}(1, β)`). -/
def SmoothProjP (n : ℕ) (F : L[X][X]) : Prop :=
  (∀ ξ η : L, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0) ∧
  ∀ β : L, (topF n F).IsRoot β → (derivative (topF n F)).eval β ≠ 0 ∨ (subTopF n F).eval β ≠ 0

/-- **M4-D16 (top-level).** `a(X(v), Y(v))` over any field (M4-D8 for any field). -/
noncomputable def evalSerL (a : L[X][X]) (Xs Ys : PowerSeries L) : PowerSeries L :=
  (a.map (eval₂RingHom PowerSeries.C Xs)).eval Ys

end Generic

section ClassP

variable {K : Type} [Field K]

/-- **M4-D17 (top-level; H1's shape).** `deg_y F = deg F = n ≥ 3`: `F` is `C.toPoly` (monic of degree `n` in `y`),
and every monomial `xʲyⁱ` of `F` has `i + j ≤ n`. -/
def ClassPShape (C : Curve K) : Prop :=
  3 ≤ C.n ∧ C.low.length = C.n ∧ ∀ i j, (C.toPoly.coeff i).coeff j ≠ 0 → i + j ≤ C.n

/-- **M4-D18 (top-level; H6).** `F(x_A, y) ∈ K[y]`. -/
noncomputable def fibre (C : Curve K) (xA : K) : K[X] := C.toPoly.map (evalRingHom xA)

/-- **M4-D19 (top-level; H9).** The `g` monomials `h = xⁱyʲ`, `i + j ≤ n − 3`, in this order. -/
def holoIdxP (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 2)).flatMap fun i => (List.range (n - 2 - i)).map fun j => (i, j)

open Classical in
/-- **M4-D20 (top-level; H9).** A's branch over `K`: the `Y ∈ K⟦s⟧` with `F(x_A + s, Y) = 0` and `Y(0) = y_A` (unique
when `F_y(A) ≠ 0`, which H10 gives). -/
noncomputable def branchA (C : Curve K) (xA yA : K) : PowerSeries K :=
  if h : ∃ Y : PowerSeries K, evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0 ∧
      PowerSeries.constantCoeff Y = yA then h.choose else 0

/-- **M4-D21 (top-level; H9).** The Taylor coefficient `M_{h,k+1}`: the coefficient of `sᵏ` in
`ω_h/ds = h(x_A + s, Y(s)) / F_y(x_A + s, Y(s))`, `h = xⁱyʲ`. -/
noncomputable def taylorEntry (C : Curve K) (xA yA : K) (i j k : ℕ) : K :=
  PowerSeries.coeff k
    (evalSerL (monomial j (monomial i 1)) (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA) *
      (evalSerL (derivative C.toPoly) (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA))⁻¹)

/-- **M4-D21′ (top-level; H9).** The `g × d` Taylor matrix, as the rows `leftInvPK` reads. -/
noncomputable def taylorP (C : Curve K) (xA yA : K) (d : ℕ) : List (List K) :=
  (holoIdxP C.n).map fun ij => (List.range d).map fun k => taylorEntry C xA yA ij.1 ij.2 k

/-- **M4-D22 (top-level; H1's integrality).** Every coefficient of `F` is `p`-integral at `R`. -/
def BivIntK (R : Risch.GC.K.DegOnePrime K) (F : K[X][X]) : Prop :=
  ∀ i j, R.isInt ((F.coeff i).coeff j) = true

/-- **M4-D23 (top-level; check (i)).** Reduction of a polynomial's coefficients through `R`, into `𝔽_p[T]`. -/
noncomputable def resPoly (R : Risch.GC.K.DegOnePrime K) (u : K[X]) : (ZMod R.p)[X] :=
  ∑ i ∈ u.support, monomial i (R.res (u.coeff i))

/-- **M4-D23′ (top-level; check (i), Lemma 8).** `u` is `p`-integral and `u ≡ (T − ā)ᵈ (mod p)`. -/
def CheckI (R : Risch.GC.K.DegOnePrime K) (u : K[X]) (a : K) (d : ℕ) : Prop :=
  (∀ i, R.isInt (u.coeff i) = true) ∧ resPoly R u = (X - C (R.res a)) ^ d

section Places

variable [DecidableEq K] [CharZero K]

/-- **M4-D24 (top-level).** `x` in `OC C`. -/
noncomputable def xOC (C : Curve K) [Fact (Irreducible C.toPolyK)] : OC C :=
  algebraMap (Polynomial K) (OC C) X

/-- **M4-D24′ (top-level).** `v` is the place of the point `A = (x_A, y_A)`: `x − x_A` and `y − y_A` lie in its prime. -/
def IsPlaceAt (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (OC C)) (xA yA : K) : Prop :=
  algebraMap (Polynomial K) (OC C) (X - Polynomial.C xA) ∈ v.asIdeal ∧
    yOC C - algebraMap (Polynomial K) (OC C) (Polynomial.C yA) ∈ v.asIdeal

/-- **M4-D25 (top-level; Lemma 8).** The characteristic polynomial over `K` of `c` on the residue field `κ(v)`:
`minpoly^[κ(v) : K(c̄)]`. Its roots over `K̄` are `c`'s values at the `K̄`-points over `v`. -/
noncomputable def charpolyAt (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (OC C))
    (c : OC C) : K[X] :=
  minpoly K (Ideal.Quotient.mk v.asIdeal c) ^
    (Module.finrank K (OC C ⧸ v.asIdeal) / (minpoly K (Ideal.Quotient.mk v.asIdeal c)).natDegree)

/-- **M4-D25′ (top-level; Lemma 8).** The coordinate norm of `E`'s finite part: `u_c(T) = Π_v charpoly_v(c)^{E(v)}`,
whose roots over `K̄` are `c(P)` for the `K̄`-points `P` of `E`, with multiplicity. -/
noncomputable def normCoord (C : Curve K) [Fact (Irreducible C.toPolyK)] (E : Divisor C) (c : OC C) : K[X] :=
  ∏ v ∈ E.support.preimage Sum.inl Sum.inl_injective.injOn, charpolyAt C v c ^ (E (.inl v)).toNat

end Places

/-- **M4-D26 (top-level).** The reduction of `F ∈ K[x][y]` through `σ`, into `𝔽̄_p[x][y]` (D-D2's `redPolyσ`,
coefficientwise in `y`). -/
noncomputable def redBivσ {p : ℕ} [Fact p.Prime] (σ : K →+* ℚ_[p]) (F : K[X][X]) :
    (Valued.ResidueField (PadicAlgCl p))[X][X] :=
  ∑ i ∈ F.support, monomial i (Risch.G5.K.redPolyσ σ (F.coeff i))

end ClassP

/-- **M4-D27 (top-level). Class P**, on the input curve over `ℚ`: H1's shape, H2 (`F_n` squarefree: `F_n(1, Y)`
separable), and the projective closure smooth over `ℚ̄` (§1.1). -/
def ClassP (C : Curve) : Prop :=
  ClassPShape C ∧ (topF C.n C.toPoly).Separable ∧
    SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))

/-- **M4-D27′ (top-level). Milestone 4's scope `S₄`**, cumulative as `S₃ ⊇ S₂` (the lead, 2026-12-08, on the review's
G1): milestone 3's scope or class P (R1: a predicate on the input alone). Its headline is
`completeOn_M4 : CompleteOn2 S4 integrateM4`, for one run that hands K1 inputs to milestone 3's run (§2.17). -/
def S4 (inp : AlgInput) : Prop := Risch.AlgC.M3.S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0)

/-! ### M4-D31: class P, decided (the lead, 2026-12-08, on the review's U1)

`classPB` decides `ClassP` (`classPB_iff`, `Top.lean`), as `kumIn` decides `S₃`'s class:
* H1's shape: read off `C.low`;
* H2: `gcd(F_n(1, Y), F_n′(1, Y)) = 1` over `ℚ`;
* smoothness at infinity: implied by H2 (at a root `β` of a separable `F_n(1, Y)`, `F_n′(1, β) ≠ 0`);
* affine smoothness over `ℚ̄`: in `B = ℚ[x, y]/(F)`, free over `ℚ[x]` with basis `1, y, …, yⁿ⁻¹` (`F` monic in `y`),
  the ideal `(F_x, F_y)` is the `ℚ[x]`-span of the `2n` vectors `yⁱF_x`, `yⁱF_y` reduced mod `F`. It is all of `B`
  iff the gcd of the `n × n` minors of that `2n × n` matrix is `1`; and it is all of `B` iff `F`, `F_x`, `F_y` have no
  common zero over `ℚ̄` (Nullstellensatz). -/

open CompPoly in
/-- `F`'s coefficients in `y` (`yⁿ + Σᵢ lowᵢ yⁱ`). -/
def fList (C : Curve) : List PQ := (List.range C.n).map (lget C.low) ++ [1]

open CompPoly in
/-- `∂F/∂y` and `∂F/∂x`, as coefficient lists in `y`. -/
def fyList (C : Curve) : List PQ :=
  (List.range C.n).map fun i => pC ((i + 1 : ℕ) : ℚ) * lget (fList C) (i + 1)
open CompPoly in
def fxList (C : Curve) : List PQ := (fList C).map CPolynomial.derivative

/-- The `2n` vectors `yⁱF_x`, `yⁱF_y` (`i < n`), reduced mod `F`. -/
def smoothRows (C : Curve) : Mat :=
  (List.range C.n).flatMap fun i =>
    [yreduce C.n C.low (List.replicate i 0 ++ fxList C), yreduce C.n C.low (List.replicate i 0 ++ fyList C)]

open CompPoly in
/-- The monic gcd of the `n × n` minors of `smoothRows` (`0` if all vanish). -/
def minorsGcd (C : Curve) : PQ :=
  ((List.range (2 * C.n)).sublistsLen C.n).foldl
    (fun g S => CPolynomial.gcdMonic g (mdet (S.map fun r => (smoothRows C).getD r []) C.n)) 0

open CompPoly in
/-- `F_n(1, Y)` over `ℚ`, computable. -/
def topB (C : Curve) : PQ :=
  ((List.range (C.n + 1)).map fun i => pC ((lget (fList C) i).coeff (C.n - i)) * pX ^ i).sum

open CompPoly in
/-- **M4-D31 (top-level). Class P, decided.** -/
def classPB (C : Curve) : Bool :=
  3 ≤ C.n && C.low.length == C.n && (List.range C.n).all (fun i => (lget C.low i).natDegree + i ≤ C.n) &&
    CPolynomial.gcdMonic (topB C) (CPolynomial.derivative (topB C)) == 1 && minorsGcd C == 1

/-! ### Bridge definitions (internal; for B1–B4 only) -/

section Bridge

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- **M4-D28 (bridge).** `σ` into `ℂ_p`. -/
noncomputable def embC (σ : K →+* ℚ_[p]) : K →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp σ

/-- **M4-D29 (bridge).** A `p`-adic number in `ℤ_p` (`0` off it). -/
noncomputable def toZp (x : ℚ_[p]) : ℤ_[p] := if h : ‖x‖ ≤ 1 then ⟨x, h⟩ else 0

/-- **M4-D29′ (bridge).** `F ∈ K[x][y]` through `σ`, into `ℤ_p[x][y]` (faithful when `F` is `p`-integral, H1). -/
noncomputable def bivσ (σ : K →+* ℚ_[p]) (F : K[X][X]) : Biv p :=
  ∑ i ∈ F.support, monomial i (∑ j ∈ (F.coeff i).support, monomial j (toZp (σ ((F.coeff i).coeff j))))

/-- **M4-D29″ (bridge).** `Σₖ bₖ(x)·yᵏ` as a bivariate polynomial. -/
noncomputable def bivOfVec {n : ℕ} (b : Fin n → K[X]) : K[X][X] := ∑ k : Fin n, monomial k (b k)

variable [DecidableEq K] [CharZero K]

/-- **M4-D30 (bridge).** The `ℂ_p`-point `(ξ, η)` lies over the finite place `v` (through `σ`): it is on the curve,
and every element of `v`'s prime vanishes there (G5-K's `OverPlσ` for a plane curve). -/
def OverPlC (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] (v : HeightOneSpectrum (OC C))
    (ξ η : ℂ_[p]) : Prop :=
  evalAt (C.toPoly.map (mapRingHom (embC σ))) ξ η = 0 ∧
    ∀ (z : FF C) (b : Fin C.n → K[X]), Risch.G5.K.InRK C z b → Place.val C (.inl v) z < 1 →
      Risch.G5.K.evKσ (embC σ) b ξ η = 0

end Bridge

end Risch.AlgC.M4
```

The statements (`Risch/AlgC/M4/Top.lean`, verbatim):

```lean
import Risch.AlgC.M4.TopDefs

/-!
# ADR 0062 §2.17: milestone 4's top-level statements (draft for sign-off; proofs `sorry`)

* **T1, Theorem PK′ over `K`** (`pkPrime`): under H1–H10, no positive multiple of `X = E − d·A` is principal. Every
  hypothesis that the checker reads `p`-adically is stated through the degree-one prime `R` (`pIntK`, `pUnitK`,
  `leftInvPK`, `CheckI`: what is computed over `K` and read in `𝔽_p`), and `R.Realizes σ` ties it to `σ : K → ℚ_p`.
  H2, H6 are stated over `K` (`Separable`), H4 over `𝔽̄_p` (`SmoothProjP` of `redBivσ`): their certificates are P1's.
* **T2, milestone 4's completeness** is `completeOn_M4 : CompleteOn2 S4 integrateM4`, milestone 3's form with the
  scope `S4` (M4-D27′); the run `integrateM4` is P2–P8's, so only `S4` is drafted here. Its §2.12 (c) is
  `primeSearch_cofinite` (internal).
* **B1–B4 (internal)**: where the argument passes from `ℂ_p` (Lemma 6′) to `K`, `ℚ_p` and `𝔽_p` (§2.17's table).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

section Top

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-T1 (Theorem PK′ over `K`; §2.1, §2.1a).** Under H1–H10 at the degree-one prime `R` (realized by `σ`), no
positive multiple of `X = E − d·A` is principal. -/
theorem pkPrime (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hp2 : R.p ≠ 2) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
    (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ a : FF C, PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a := by
  sorry

/-- **M4-C2 (§2.12 (c), internal; number fields only).** For a class P curve over a number field `K` and a base point
with H6 that is not a Weierstrass point in characteristic 0 (`det M_g ≠ 0`), the checks hold at every service prime
`find B 1` past some bound (`n = 1`: class P has no roots-of-unity condition). -/
theorem primeSearch_cofinite [NumberField K] (S : Risch.GC.K.DegOnePrimeSystem K) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hsep : (fibre C xA).Separable)
    (hW : Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B₀, ∀ B, B₀ ≤ B →
      letI : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
      ∀ σ : K →+* ℚ_[(S.find B 1).p], (S.find B 1).Realizes σ →
        (S.find B 1).p ≠ 2 ∧ BivIntK (S.find B 1) C.toPoly ∧ SmoothProjP C.n (redBivσ σ C.toPoly) ∧
        Risch.GC.K.pIntK (S.find B 1) xA = true ∧ Risch.GC.K.pIntK (S.find B 1) yA = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (evalAt (derivative C.toPoly) xA yA) = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true := by
  sorry

end Top

section Bridge

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime]

/-- **M4-B1 (places over `K` → points over `ℂ_p`).** At a `ℂ_p`-point over a finite place `v`, the order of
`z = Σ bₖ yᵏ` read through any local parametrization (Lemma 6′'s `ord_P`) is `v`'s valuation of `z` (`Place.val`, over
`K`): `F` is smooth over `ℂ_p`, and constant field extension does not ramify. -/
theorem order_parAt_eq_val (σ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1) (hsm : SmoothCp (bivσ σ C.toPoly))
    (v : HeightOneSpectrum (OC C)) (ξ η : ℂ_[p]) (hP : OverPlC σ C v ξ η)
    (Xs Ys : PowerSeries ℂ_[p]) (hpar : ParAt (bivσ σ C.toPoly) ξ η Xs Ys)
    (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b) (hb : ∀ k j, ‖σ ((b k).coeff j)‖ ≤ 1) (m : ℕ) :
    (evalSer (bivσ σ (bivOfVec b)) Xs Ys).order = m ↔
      Place.val C (.inl v) z = WithZero.exp (-(m : ℤ)) := by
  sorry

/-- **M4-B2 (check (i), Lemma 8: `K`/`𝔽_p` → `ℂ_p`).** If `A` is `p`-integral (H5) and both coordinate norms of `E`
pass check (i), every `ℂ_p`-point of `E` lies in A's residue disc (both coordinates). Without H5, `R.res` is
unconstrained off the integers and the statement is false (review E1). -/
theorem checkI_inDisc (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (C : Curve K) [Fact (Irreducible C.toPolyK)] (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0)
    (xA yA : K) (hxA : Risch.GC.K.pIntK R xA = true) (hyA : Risch.GC.K.pIntK R yA = true)
    (d : ℕ) (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (v : HeightOneSpectrum (OC C)) (hv : E (.inl v) ≠ 0) (ξ η : ℂ_[R.p]) (hP : OverPlC σ C v ξ η) :
    ‖ξ - embC σ xA‖ < 1 ∧ ‖η - embC σ yA‖ < 1 := by
  sorry

/-- **M4-B3 (Lemma 7 with Lemma 6′'s orders: `ℂ_p` → `𝔽_p`).** The Weierstrass degree of `f ∈ ℤ_p⟦t⟧` (the order of
`f mod p`) counts `f`'s zeros in the open unit disc of `ℂ_p`, with multiplicity (`orderAt`). -/
theorem weierstrass_count (f : PowerSeries ℤ_[p]) (hf : PowerSeries.map PadicInt.toZMod f ≠ 0) :
    (PowerSeries.map PadicInt.toZMod f).order = ∑ᶠ t₀ : {t : ℂ_[p] // ‖t‖ < 1}, orderAt t₀.1 f := by
  sorry

/-- **M4-B4 (check (ii): `K` → `ℂ_p`).** Through `σ`, the checker's Taylor coefficients over `K` are those of `ω_h/ds`
along A's branch over `ℂ_p` (the parametrization `(x_A + s, Y(s))` of Lemma 6′ at A). -/
theorem taylorEntry_embC (σ : K →+* ℚ_[p]) (C : Curve K) (hint : ∀ i j, ‖σ ((C.toPoly.coeff i).coeff j)‖ ≤ 1)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : ‖σ xA‖ ≤ 1) (hyA : ‖σ yA‖ ≤ 1)
    (hchart : ‖σ (evalAt (derivative C.toPoly) xA yA)‖ = 1)
    (Ys : PowerSeries ℂ_[p]) (hY0 : PowerSeries.constantCoeff Ys = embC σ yA)
    (hY : evalSer (bivσ σ C.toPoly) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys = 0) (i j k : ℕ) :
    embC σ (taylorEntry C xA yA i j k) =
      PowerSeries.coeff k
        (evalSer (bivσ σ (monomial j (monomial i 1))) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys *
          (evalSer (bivσ σ (derivative C.toPoly)) (PowerSeries.C (embC σ xA) + PowerSeries.X) Ys)⁻¹) := by
  sorry

end Bridge

section Scope

/-- **M4-S0 (as M3-S0c `S3_of_S2`).** `S₄` contains milestone 3's scope. -/
theorem S4_of_S3 (inp : AlgInput) (h : Risch.AlgC.M3.S3 inp) : S4 inp := Or.inl h

/-- **M4-S0b.** `classPB` decides class P (§2.17, M4-D31). -/
theorem classPB_iff (C : Curve) : classPB C = true ↔ ClassP C := by
  sorry

end Scope

section Bridge2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-B5 (§2.12 (c)'s consumer; review M5).** At a degree-one prime where `F` and `A` are integral, `F_y(A)` and
`det M_g` are units, the Taylor matrix has a left inverse mod `p` for every `d ≤ g` (H9 at every `d`; milestone 3's
`hL`). -/
theorem leftInv_of_det_unit (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (C : Curve K) (hC : ClassPShape C) (hint : BivIntK R C.toPoly)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : Risch.GC.K.pUnitK R (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true) :
    ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 →
      ∃ L : List (List K), Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true := by
  sorry

end Bridge2

end Risch.AlgC.M4
```

### 2.18 The checks of Appendix B (2026-12-08)

The files are in the repo on `adr62-m4` (`Risch/AlgC/M4/TopDefs.lean`, `Top.lean`) and in `~/scratch/adr62/lean/`.
Every compile ran as a light job (`scripts/heavy_run.sh --light`) under `scripts/capped.sh 16384`.

**The draft compiles** against `main`'s modules (adr62-m4 merged `origin/main` for this, `be9465bf`). The only
warnings are the six `sorry`s. Every library name it uses was `#check`ed first (`top/Inst.lean`).

**The statement check** (`gen_top.py`, `TopStatements.lean`, `test_top_statements.py`) is built as §2.16's. It
extracts §2.17's two blocks from this ADR and pins them against the repo modules: 27 definitions by `pin_def`, and
6 theorems by `#same_type` and `#same_binders`. It passes.

**After the review (2026-12-08):** the check pins 34 definitions and 9 theorems, and passes. Its negative control is
**25 of 25**: the 20 cases below, plus five that check the review's resolutions, each of which fails:
- `S4` not cumulative;
- `classPB` without its affine smoothness test;
- `classPB` without its H2 test;
- B2 without H5;
- B5 without `det M_g` a unit.

T8 on the changed modules: seven theorems with a map binder. The new one, B5 `leftInv_of_det_unit`, is class σ, realized
by `R` (PROPOSED). The controls pass 6 of 6.

The first run's negative control was **20 of 20**:
- The honest blocks and a whitespace-only change pass.
- 18 perturbations fail, none by a parse error:
  - T1 without H8, with H10 weakened to integrality, with check (i) on `x` only, without H3, and concluding for `X`
    instead of `N·X`;
  - `CheckI` with `(T − ā)^(d+1)`;
  - `holoIdxP` with `i + j ≤ n − 4`;
  - `taylorEntry` multiplying by `F_y` instead of dividing;
  - `SmoothProjP`'s "or" at infinity read as "and";
  - `ClassPShape` with `n ≥ 2`;
  - `S4` without `den ≠ 0`;
  - `ClassP` smooth over `ℚ` instead of `ℚ̄`;
  - `normCoord` ignoring multiplicities;
  - `IsPlaceAt` without the `y` condition;
  - `topF` reading the form of degree `n − 1`;
  - B2 on the closed disc;
  - B1 with the valuation's sign flipped;
  - C2 calling the service with `n = 2`.

**The T8 binder scan** (`BindersM4.lean`, `test_t8_m4.py`):
- **How it was run.** The scanner is copied verbatim from `Test/Adr57K03Binders.lean`, with the scope `Risch.AlgC.M4`.
  It runs over the Lemma 6′ modules and `Top.lean`.
- **Result.** Six theorems have a map binder: `recentre_ringHom` (A∃, agreed), and five binding `σ`, with the
  proposed class σ (§2.17, decision 6). With those rows the scan passes.
- **Controls: 6 of 6.** The honest file and a whitespace-only change pass. A row removed, a bogus row added, and a
  planted unlisted theorem each fail with the scan's own message. The same planted theorem outside the scope passes.

**T8 on `main`** (the lead: "extend the scan and check_t8_scope.py to milestone 4's module prefix now, as a separate
small trust-base change with a control"). Branch `t8-scope-m4` (`831f1c73`), for sign-off; not merged. On the committed tree, all of these pass: `test_pregate_t8.sh` (11 cases, including the M4 probe 4c and its control 4d), `test_lean_caps.py`, `test_preflight.sh`, `test_docs_only.sh`, `test_gate_merge.sh`, `test_ci_local.sh`, `test_adr57k03_scans.py`, and `pregate_t8.sh`. `test_lean_caps.py`'s static check caught an uncapped `lake` call in the first version of the probe; it is now under `proclimit` (`{sys.argv[1]}`).

**Sanity tests for the definitions** (`Test/Adr62TopTests.lean`, no `sorry`):
- `holoIdxP`: 1, 3 and 6 monomials at `n = 3, 4, 5`, in the stated order.
- `evalAt` on the Fermat cubic `y³ + x³ + 1` and on three concurrent lines `y³ − x³`.
- `topF 3` of the Fermat cubic is `Y³ + 1`.
- `SmoothProjP`: the Fermat cubic is smooth, affinely and at infinity (positive). Three concurrent lines are not, at
  the origin (negative).
- **Added at the lead's request** (`Test/Adr62NormTests.lean`, no `sorry`):
  - `ClassPShape` on actual curves: `y³ + x³ + 1` has class P's shape (positive), and `y³ + x⁴` does not, since the
    monomial `x⁴` has degree 4 > 3 (negative).
  - **Lemma 8's coordinate norms, hand-computed.** The curve is `y² = x` over `ℚ`, irreducible by Eisenstein at `x`.
    Its places at `A = (1, 1)` and `B = (1, −1)` are built from the library's evaluation ideals (`evIdealσ`), and
    their residue fields are shown to have degree 1. For `E = 2A + B`:
    - `normCoord E x = (T − 1)³` and `normCoord E y = (T − 1)²(T + 1)`;
    - negative: `normCoord E x ≠ (T − 1)²(T + 1)`.

    The example also shows why H7 reads both norms: `x`'s norm alone does not separate `A` from `B`.
  - The residue-field lemmas are stated for a general `K`. At `K = ℚ` the test context finds a different ℚ-algebra
    instance on the quotient than `charpolyAt`'s (they are equal, but not definitionally).
- **Added after the review** (lead, item 6; all in `Test/`, no `sorry`):
  - `ClassPShape` rejects `n = 2`;
  - `normCoord` of the zero divisor is `1`, and `normCoord (d·A) x = (T − 1)ᵈ` on `y² = x`;
  - `CheckI` and `resPoly` at a degree-one prime of `ℚ` at 5 (the library's `Rp 5`, by definition): `(T − 1)²` is
    accepted at `a = 1`, `d = 2`, and `(T − 2)²` is rejected;
  - `branchA`'s specification and uniqueness when `F(A) = 0` and `F_y(A) ≠ 0` (`Risch/AlgC/M4/BranchA.lean`,
    proved), and `taylorEntry … 0 0 0 = 1/F_y(A)`. On the Fermat cubic at `A = (0, −1)` this gives `M_{1,1} = 1/3`;
  - `classPB` on nine curves (`#guard`):
    - smooth, so accepted: the Fermat cubic, the Fermat quartic, and the Hesse cubic at λ = 2;
    - rejected: the Hesse cubic at λ = 1 (reducible and singular), three concurrent lines, the folium's node,
      `(x + y)³ + 1` (`F_n` not squarefree), `n = 2`, and `y³ + x⁴`;
  - Lemma 6′'s definitions' tests, moved from scratch to `Test/Adr62L6Tests.lean`.
- **Owed:**
  - a non-vacuity instance (one concrete curve satisfying all of T1's hypotheses) before P2 starts;
  - `IsPlaceAt`'s uniqueness, which needs Lemma 1;
  - `charpolyAt` monic of degree `[κ(v) : K]` in general;
  - `classPB_iff`'s proof (P1).
- **Not yet tested:**
  - `IsPlaceAt` directly. The places above satisfy it by construction (`x − 1`, `y ∓ 1` are in them), but it is not
    stated as a separate test.
  - `CheckI` and `resPoly`: these need a `DegOnePrime` instance in a test.
  - `branchA` and `taylorEntry`: P2's computable Taylor matrix will be compared with them by `#guard`.
  - `CheckI` and `resPoly`: these need a `DegOnePrime` instance in a test.

**Degenerate settings** (pre-sign-off checklist item 2). These are argued only, not yet machine-checked:
- `E = 0`: `normCoord = 1`, so `CheckI` forces `d = 0`, which `hd` excludes.
- `d = 0` is excluded by `hd`.
- `N = 0` is excluded by `hN`: `0·X` is principal.
- `E = d·A` is excluded by `hDA`: then `X = 0`.
- `p = 2` is excluded by `hp2`.
- `n < 3` is excluded by `ClassPShape`.

**Rule 9c.** In T1, the curve, `A` and `N` are the statement's data. The certificate is `E`, `d`, `vA` and `L`, and
each is a witness:
- `vA` is pinned by `IsPlaceAt`;
- `L` is checked by `leftInvPK`;
- check (i) is computed from `E` (`normCoord`);
- `taylorP` is computed from `C` and `A`.

No sub-problem is supplied.

### 2.19 Theorem PK′'s proof: the internal statements (2026-12-09)

The lead (2026-12-09): "Draft Lemmas 1–5, 7, 8 and the steps from Lemma S′ on as internal statements (record them in
the ADR; no sign-off needed, they're checked by composing into T1), prove them, then T1, the bridges B1–B5 and C2."

**How T1 composes.** `pkPrime` is proved from `pkPrime_of_steps`, which chains:
1. **step 1** (`pk_step1`): `ψ = (x − x_A)^{Nd}·c₀a` is `Σ_k b_k yᵏ`, with `deg b_k + k ≤ Nd`, integral, and not `≡ 0`;
2. **steps 2–4** (`pk_step234`): mod `p`, `b_0 ≡ c̄·(T − x̄_A)^{Nd}` and `b_k ≡ 0` for `k ≥ 1`;
3. **steps 5–6** (`pk_step56`): `g` discs for tiny Abel with the residues (step 6), the rank (H9), and `W = sᵈ ⇒ E = d·A`;
4. **step 7:** milestone 3's `disc_kernel5`, reused unchanged, gives `W = sᵈ`, so `E = d·A`, against H8.

**The lemmas behind the steps:**
- M4-I0 `smooth_of_goodRed`: H4 implies smoothness over `K̄`.
- Lemma 1 `lemma1_normal`.
- Lemma 2 `lemma2_cdeg`.
- Lemma 3 `lemma3_euler`.
- Lemma 4 `lemma4_trace`: the trace as a sum of `n` embeddings agreeing on `k(x)`.
- Lemma 5 `lemma5_hensel`: coprime factor lifting over `ℤ_p⟦t⟧`.
- Lemma 6 `lemma6_reduced`: the reduced tube in characteristic `p`, in the divisibility form step 3 uses.
- Lemma 6′ is `L6.lean` (proved); Lemma 7 is B3 `weierstrass_count`; Lemma 8 is B2 `checkI_inDisc`.

**Status (2026-12-09, about 9,870 lines of M4 code): T1 (`pkPrime`) and `classPB_iff` are proved.** `#print axioms Risch.AlgC.M4.pkPrime`:
`propext`, `Classical.choice`, `Quot.sound`. No `sorry` in `PKSteps.lean`.
- `pkPrime_of_steps` is proved: the composition has no gap.
- `pkPrime` is proved from it.
- **Proved** (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):
  - Lemma 1 (normality), by the local-DVR route (`Normality.lean`). `B = K[x][y]/(F)` embeds in `FF C` (division by
    the monic `F`), so it is a domain with fraction field `FF C`. At a maximal ideal `𝔪` (trace `(m)` on `K[x]`,
    `q` = its image mod `m`, `F ≡ qᵉ·T̄`), smoothness at a `K̄`-point over `𝔪` puts `F_y` or `F_x` outside `𝔪`. Then
    the maximal ideal of `B_𝔪` is `(m)` (`F_y ∉ 𝔪` forces `e = 1`) or `(q̃)` (`F_x ∉ 𝔪`, `e ≥ 2`: the cofactor of `m`
    in `F = q̃ᵉT̃ + m·H` is outside `𝔪`). So `B_𝔪` is a DVR, `B` is integrally closed
    (`IsIntegrallyClosed.of_localization_maximal`), and an element of `OC C` lies in `B`. `ClassPShape` is not used.
  - Lemma 6 (the reduced tube), by the same route over any field `k` (`ReducedTube.lean`, `reduced_tube`). In
    `Ā = k⟦t⟧[y]/(R̄)` an element is a unit iff `q ∤` its reduction mod `t` (through the resultant), so `Ā` is local.
    Its maximal ideal is `(t)` when `F̄_y ≠ 0` at the point (forcing `e = 1`), or `(q̃)` when `F̄_x ≠ 0` (Taylor in
    `t`: `t·G = −q̃ᵉ·T̃` with `G`, `T̃` units). So `Ā` is a DVR, and `ord_t Res(R̄, ψ) = M·deg R̄` gives `t^M | ψ` in
    `Ā`. **Statement change:** `R̄ ≡ qᵉ (mod t)` with `q` irreducible is now a hypothesis (`q`, `hq`, `e`, `hRq`).
    Without it the draft was false: a factor over several closed points of the fibre has a non-local `Ā`. Step 3
    applies it to the local factor at one closed point, which has this form.
  - The shared fact (`LocalDVR.lean`): a Noetherian local ring whose maximal ideal is `(π)`, `π` not nilpotent, is a
    domain (Krull intersection: every nonzero element is `πⁿ·unit`) and a DVR (`IsDiscreteValuationRing.TFAE`).
    Mathlib has the DVR equivalence only under `IsDomain`, so the domain step is new.
  - Lemma 3 (Euler: `Lagrange.coeff_eq_sum` over an algebraic closure);
  - Lemma 4 (trace = sum of the `n` embeddings: `AlgHom.card`, `trace_eq_sum_embeddings`);
  - B3 = Lemma 7 (the Weierstrass count: Mathlib's preparation over `ℤ_p`; units have no zeros in the disc;
    distinguished roots lie in it);
  - B4 (the Taylor coefficients over `K` read in `ℂ_p`: the `K`-branch mapped by `σ`, and Hensel uniqueness).
  - Lemma 5 (`HenselZpT.lean`): coprime factor lifting over an `I`-adically complete ring (`FactorLift.lean`, Newton
    on the first factor, coefficientwise limits), applied twice: `𝔽_p → ℤ_p` (Mathlib's completeness of `ℤ_p`) for
    `F mod t`, then `ℤ_p → ℤ_p⟦t⟧` (completeness for `(t)`); the `ℤ_p`-factors stay coprime through the resultant.
  - Lemma 2 (`InfDeg.lean`): `E = 1` under class P's shape and H2; `G(0, w) = F_n(1, w)` for `G` the curve at
    infinity; `t` is a uniformizer at every infinite place (Lemma 1's local machinery on `K[t][w]/(G)`, H2 keeping
    `G_w` outside every maximal ideal over `t = 0`, and a valuation dominating a DVR); `φ(z)·t^{cdeg} = Z ∈ K[t][w]/(G)`;
    a factor `q` of `F_n(1, ·)` not dividing `Z mod t` gives, by going up, an infinite place where `Z` is a unit.
  - Step 1 (`Step1.lean`), with I0 for the smoothness input: `ψ' ∈ OC C` (valuations at the finite places), Lemma 1,
    `cdeg = Nd` (Lemma 2 and `v(x − x_A) = exp 1` at infinity), scaling by the inverse of a coefficient of largest
    `σ`-norm.
  - **Statement change (internal):** in steps 1, 2–4 and 5–6 the bound `deg b_k + k ≤ Nd` now holds only for
    `b_k ≠ 0`. For `b_k = 0` it read `k ≤ Nd`, which is false when `Nd < n − 1` (e.g. `N = d = 1`, `n ≥ 3`).
    `cdegB` moved from `PKSteps.lean` to `InfDeg.lean` (same name).
  - B1 (`B1.lean`): at a finite place `v` and a `ℂ_p`-point over it, `ε : K[x][y]/(F) → ℂ_p⟦u⟧` from the
    parametrization; every `b ≠ 0` is `πⁿ·a/s` with `a, s ∉ 𝔪 = v ∩ B` (Lemma 1's local DVR), so `v(b) = exp(−n)` and
    `ord ε(b) = n·ord ε(π)`; `ord ε(π) = 1` because `m(x)` or the minimal polynomial of `η` over `K` lies in `𝔪` with a
    simple root, of order `ord(Xs − ξ)` or `ord(Ys − η)`, one of which is `1`.
  - **The reduced curve is irreducible** (`SmoothIrr.lean`, `factor_trivial_of_smooth`; §2.1's Bézout step, review
    M6), over an algebraically closed field, for class P's shape: through weights (`x ↦ t`, `y ↦ tY`) the factors have
    monic top forms; a common root of the top forms is a singular point at infinity; otherwise `Res_y(G, H)` either has
    a root (a singular affine point) or is a nonzero constant, which Bézout with degree bounds and the top weights
    exclude. No Nullstellensatz. Steps 2–4 need it (the reduced tube norms of `ψ̄` are nonzero).
  - I0 (`GoodRed.lean`, `Chart.lean`): smoothness over `ℚ̄_p` from H4 (integral singular points reduce to affine ones;
    others, in the chart `(1/ξ, η/ξ)` at infinity, to points at infinity of `F̄`), then over `K̄` (a `K`-embedding into
    `ℚ̄_p`). Step 1 is now `sorry`-free.
  - `SmoothCp` over `ℂ_p` (`SmoothCpProof.lean`; Lemma 6′ and B1 need it): a singular `ℂ_p`-point is algebraic over
    `K` (`Res_y(F, F_y) ≠ 0`), hence lies in `ℚ̄_p`.
  - Lemma 8's count (`PointCount.lean`): `deg charpolyAt(v, c) = [κ(v) : K]` (the owed degree) and the `ℂ_p`-points
    over a finite place `v` number `[κ(v) : K]` (bijection with the `K`-embeddings of `κ(v)`, through `OC C ≅ B`).
  - B2 (`B2.lean`): a point over `v` has `c(P)` a root of `charpolyAt(v, c)`, hence of the monic `p`-integral
    `normCoord`; check (i)'s congruence puts it in A's residue disc. No normality needed.
  - Steps 2–4, the zero count (`PointPlace.lean`, `Step234a/b/c.lean`, `TubeCount.lean`, `TubeAlg.lean`): for each tube
    `R_q` whose reduced norm is nonzero, `ord(N_q(Ψ) mod p) = Nd·deg R_q`. The place under a point exists when some
    nonzero element vanishes there and is unique; at each point `ord(Ψ) + Nd·[P = A] = Nd·ord(x − x_A) + N·Σ_v E(v)·[P
    over v]`; the only point over `v_A` is `(x_A, y_A)`; A's point and `E`'s points lie in A's tube (tubes coprime to
    `y − ȳ_A` have no roots near `y_A`); `Σ E(v)·#points(v) = d`.
  - Steps 2–4's assembly (`Step234d/e.lean`, `step234_main`): `F̄` irreducible (`SmoothIrr` over `𝔽_p`'s closure,
    H4), so the reduced tube norms of `Ψ̄ ≠ 0` are nonzero (resultants, `Ψ̄` of `y`-degree `< n`); the tubes from
    Lemma 5 with A's tube `y − ȳ_A` (`exists_tubes`); Lemma 6 per tube (smoothness carried to `𝔽_p`'s closure); the
    CRT; step 4's degree argument (`(x − x̄_A)^{Nd}` divides every reduced coefficient of degree `≤ Nd − k`).
  - Lemmas 3 and 4's proofs moved to `Lemma34.lean` (`lemma3_main`, `lemma4_main`), so steps 5–6 can use them;
    `PKSteps.lean` restates them unchanged.
  - Step 5 (`Step56a–d.lean`, `step5_main`): A's branch over `ℤ_p` by Hensel (H10); `ψ′ = c⁻¹·ψ(x_A + t, Y(t))`
    with `c` the natural-number lift of `c̄`, `≡ t^{Nd}` mod `p` (step 4); `W = u_x(x_A + t)` distinguished of degree
    `d` (check (i)); at every `t₀` of the disc, `ord_{t₀} ψ′ = N·E(v_P) ≤ N·ord_{t₀} W` (the point identity along
    the re-centred branch, and `u_x(x) ∈ 𝔭_v^{E(v)}`); with `ψ′`'s Weierstrass degree `Nd`, `Wᴺ` is its
    distinguished part (roots in `ℂ_p`, degrees), so `Wᴺ ∣ ψ′`. `W = tᵈ ⇒ E = d·A`: the order of `ψ′` at `0` is
    `≥ Nd` and equals `N·E(v_A)`, and `d = Σ E(v)·[κ(v) : K]`.
  - Step 6 (`Step56e–h.lean`, `residue_zero`): over `ℂ_p((s))`, the `n` sheets over `x_A` (H6: `n` simple roots,
    each with a branch; A's sheet is A's branch) give `n` embeddings of `FF C`; Lemma 4 for
    `ρ = Z/(F_y·(x − x_A)^{kNd})`, `Z = h·(ψ/c − (x − x_A)^{Nd})ᵏ`; Lemma 3 gives `Tr ρ = β_{n−1}/(x − x_A)^{kNd}`
    with `deg β_{n−1} ≤ kNd − 2` (Lemma 2: `Z` is integral, of pole order `≤ i + j + kNd ≤ kNd + n − 3` at
    infinity), so its residue is `0`; at the other sheets `ψ` has order `≥ Nd` (point identity, H6), so their
    residues are `0`. Hence A's residue, which is TA's residue condition, is `0`.
  - Steps 5–6's assembly (`Step56i.lean`, `step56_main`): milestone 2's `unit_split`, `disc5`, `disc5_hyp`, `res5`;
    the residue read in `ℚ_p`; the rank from H9 through B4 and `rank_of_leftInvPσ`.
- **`classPB_iff` (M4-S0b) is proved** (`ClassPBCore.lean`, `ClassPBRows.lean`, `ClassPB.lean`; 2026-12-09):
  - the shape is read off `C.low`;
  - H2 is `gcdMonic(F_n(1, Y), F_n′(1, Y)) = 1` iff `F_n(1, Y)` is separable;
  - smoothness at infinity follows from H2;
  - affine smoothness over `ℚ̄` holds iff the monic gcd of the `n × n` minors of `smoothRows` is `1` (`affine_iff`).
    A singular point `(ξ, η)` puts `(ηʲ)` in the kernel of every minor at `ξ`. Conversely, a common zero `ξ` of the
    minors gives a nonzero kernel vector of the `2n × n` matrix at `ξ`, through an `n`-row subset with nonzero
    determinant whenever the kernel is trivial (`exists_minor_ne_zero`). The functional it defines on
    `ℚ̄[y]/F(ξ, y)` kills `F_x(ξ, y)` and `F_y(ξ, y)` times every `P`, so `F(ξ, y)`, `F_x(ξ, y)` and `F_y(ξ, y)` have a
    common root.
  - No Nullstellensatz is needed (one variable after fixing `ξ`). The design note's adjugate/Cauchy–Binet route is
    replaced by this kernel argument.
  - Axioms: `propext`, `Classical.choice`, `Quot.sound`. The statement check still passes.
- **Proved, 2026-12-09:** B5 (`leftInv_of_det_unit`) and C2 (`primeSearch_cofinite`), both completeness and off T1's path. They were kept off `Risch/` in `notes/decisions/0062-draft/TopB5C2.lean` until proved; both are back in `Top.lean` with their text unchanged, and the draft file is removed (§2.21). Milestone 4's `Top.lean` has no unproved statement.
- **Checks after T1 (2026-12-09, the lead's overnight list):**
  - **Statement check** (§2.17 pinned to the repo modules, `~/scratch/adr62/lean/gen_top.py`): the generated
    `TopStatements.lean` compiles against the branch (exit 0). Its negative-control harness
    (`test_top_statements.py`) reports `25 of 25 cases ok`: the honest and whitespace-only texts pass, all 23
    perturbations fail by elaboration or a pin. **Harness fix:** the perturbations now apply to §2.17's text only.
    §2.19's restated `pkPrime_of_steps` binders made one target occur twice, so the harness's uniqueness assertion
    stopped it before any case ran.
  - **T8** (the binder scan on `Risch.AlgC.M4`, draft `~/scratch/adr62/lean/BindersM4.lean`; not yet in the repo
    scan's scope): **fails as expected**. It finds 129 theorems (151 names with their auxiliary lemmas) with a map
    binder that have no class row. They are the internal proof modules (σ through `bivσ`, `embC`, `OverPlC`;
    generic ring homomorphisms in `FactorLift`, `sheetL`, Lemma 4). The list is in
    `~/scratch/adr62/checks/t8_unlisted_2026-12-09.txt`. The draft's own controls (`test_t8_m4.py`) need the
    honest file to pass, so they fail until the rows are added. As in milestones 2–3, each row needs a proposed
    class for the lead's sign-off with the gate.
  - **`run_tests.py`** on the four M4 test files (`Adr62TopTests`, `Adr62L6Tests`, `Adr62NormTests`, `Adr39M4`):
    `tests fail=0`; slowest `Adr39M4.lean` 100.9 s, 4,809 MB; peak RSS 5,047 MB (3 jobs).
- **Non-vacuity instance** (`Test/Adr62NonVacuity.lean`, `nonvacuous`): the curve `y³ = x³ − 19x²/3 − 19x/3 + 1`
  over `ℚ`, `p = 5`, `A = (0, 1)`, `B = (5, −4)`, `E = B`, `d = 1`. Every hypothesis of `pkPrime` is discharged,
  and its conclusion reads: no positive multiple of `B − A` is principal.
  - Irreducibility: `x + 1` divides `f` exactly once, so `f` is not a cube in `ℚ(x)`.
  - H4: `f mod 5 = (x + 1)(x² + x + 1)` is squarefree, by an explicit Bézout identity.
  - H6, H10: the fibre `y³ − 1` at `x_A = 0` is separable, and `F_y(A) = 3` is a unit mod 5.
  - The places at `A` and `B` come from `exists_placeAt`. Check (i) uses `charpolyAt(v_B, x) = X − 5` and
    `charpolyAt(v_B, y) = X + 4` (`RationalPt.lean`).
  - H9 is `leftInvPK` on `taylorP = [[1/3]]`, by `decide +kernel`.
  - Axioms `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`.
  - `run_tests.py --only Test/Adr62NonVacuity.lean`: `tests fail=0`, 5.0 s, peak RSS 8,227 MB (mostly the imports).
- Lemma 1 also unblocks the owed `IsPlaceAt` uniqueness (it needs normality at a smooth point).

The statements (`Risch/AlgC/M4/PKSteps.lean`):

```lean
import Risch.AlgC.M4.TopDefs
import Risch.AlgC.M4.L6
import Risch.G5.Base.DiscKernel

/-!
# ADR 0062 §2.19: Theorem PK′'s proof, as internal statements (the lead, 2026-12-09: no sign-off needed; checked by
composing into T1)

* Lemmas 0–5, 6 (characteristic `p`), and the step statements: step 1 (`ψ`, its basis coefficients and their degrees),
  steps 2–4 (the coefficients mod `p`), steps 5–6 (the discs for tiny Abel, with the residues and the rank).
* Lemma 6′ is `L6.lean`; Lemma 7 is B3 (`weierstrass_count`); Lemma 8 is B2 (`checkI_inDisc`).
* `pkPrime_of_steps`: T1 from the steps and `disc_kernel5` (milestone 3's step 7, reused unchanged).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

/-! ### The lemmas of §2.2 (internal) -/

section Lemmas

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-I0 (§2.1's remark).** Good reduction (H4) and integrality (H1) give smoothness over `K̄`. -/
theorem smooth_of_goodRed (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly)) :
    SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  sorry

/-- **M4-I1 (Lemma 1, normality).** On a smooth affine curve, every element of the integral closure `OC C` is
`Σ_{k<n} b_k(x) yᵏ` with polynomial `b_k`. -/
theorem lemma1_normal (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (z : OC C) :
    ∃ b : Fin C.n → K[X], Risch.G5.K.InRK C (z : FF C) b := by
  sorry

/-- The canonical degree `cdeg(Σ b_k yᵏ) = max_k (deg b_k + k)` over the nonzero `b_k` (`0` if all vanish). -/
noncomputable def cdegB {n : ℕ} (b : Fin n → K[X]) : ℕ :=
  (Finset.univ.filter fun k => b k ≠ 0).sup fun k => (b k).natDegree + k

/-- **M4-I2 (Lemma 2, the degree at infinity).** Under H1 and H2, for `z = Σ b_k yᵏ ≠ 0`, the pole order of `z` at every
place at infinity is at most `cdeg`, with equality at one of them. -/
theorem lemma2_cdeg (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (z : FF C) (b : Fin C.n → K[X]) (hz : Risch.G5.K.InRK C z b)
    (hz0 : z ≠ 0) :
    (∀ w : InfPlace C, Place.val C (.inr w) z ≤ WithZero.exp (cdegB b : ℤ)) ∧
      ∃ w : InfPlace C, Place.val C (.inr w) z = WithZero.exp (cdegB b : ℤ) := by
  sorry

/-- **M4-I3 (Lemma 3, Euler).** `Tr_{K/k(x)}(yⁱ/F_y) = 0` for `i ≤ n − 2`, and `= 1` for `i = n − 1`. -/
theorem lemma3_euler (C : Curve K) [Fact (Irreducible C.toPolyK)] (i : ℕ) (hi : i < C.n) :
    Algebra.trace (RatFunc K) (FF C) (yF C ^ i / (Polynomial.aeval (yF C) (derivative C.toPolyK))) =
      if i = C.n - 1 then 1 else 0 := by
  sorry

/-- **M4-I4 (Lemma 4, the trace over an unramified fibre).** If `ι_1, …, ι_n` are ring homomorphisms `FF C → Ω` that
agree with `ι₀` on `k(x)` and send `y` to the `n` distinct roots of `F` over `ι₀(k(x))`, then
`ι₀(Tr ρ) = Σ_i ι_i(ρ)`. (With `Ω` the Laurent series in `x − x_A` and the branches of H6, the residues follow.) -/
theorem lemma4_trace (C : Curve K) [Fact (Irreducible C.toPolyK)] {Ω : Type*} [Field Ω]
    (ι₀ : RatFunc K →+* Ω) (ι : Fin C.n → (FF C →+* Ω))
    (hι₀ : ∀ i r, ι i (algebraMap (RatFunc K) (FF C) r) = ι₀ r)
    (hinj : Function.Injective fun i => ι i (yF C)) (ρ : FF C) :
    ι₀ (Algebra.trace (RatFunc K) (FF C) ρ) = ∑ i, ι i ρ := by
  sorry

/-- **M4-I5 (Lemma 5, Hensel factorization over `ℤ_p⟦t⟧`).** A monic polynomial whose reduction mod `(p, t)` is a
product of pairwise coprime monic factors is the product of monic lifts of them. -/
theorem lemma5_hensel {p : ℕ} [Fact p.Prime] (P : (PowerSeries ℤ_[p])[X]) (hP : P.Monic)
    {ι : Type} [Fintype ι] (g : ι → (ZMod p)[X]) (hg : ∀ i, (g i).Monic)
    (hcop : Pairwise fun i j => IsCoprime (g i) (g j)) (hprod : redPT P = ∏ i, g i) :
    ∃ Rf : ι → (PowerSeries ℤ_[p])[X], (∀ i, (Rf i).Monic) ∧ (∀ i, redPT (Rf i) = g i) ∧ P = ∏ i, Rf i := by
  sorry

/-- **M4-I6 (Lemma 6, the reduced tube in characteristic `p`).** Let `R̄` be a monic factor of
`F̄(x̄_A + t, y) ∈ 𝔽_p⟦t⟧[y]`, coprime mod `t` to its cofactor, with `F̄` smooth over `𝔽̄_p`. If the norm of `ψ̄` on `R̄` has
`t`-order `M·deg R̄` (`M` copies of `t`'s norm), then `ψ̄ ≡ t^M·σ (mod R̄)`. -/
theorem lemma6_reduced {p : ℕ} [Fact p.Prime] (Fbar : (ZMod p)[X][X]) (n : ℕ) (hsm : SmoothProjP n
      (Fbar.map (mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))))
    (xA : ZMod p) (Rbar T : (PowerSeries (ZMod p))[X]) (hR : Rbar.Monic) (hT : T.Monic)
    (hfac : Fbar.map (coeToPowerSeries.ringHom.comp (compRingHom (X + C xA))) = Rbar * T)
    (hcop : IsCoprime (Rbar.map PowerSeries.constantCoeff) (T.map PowerSeries.constantCoeff))
    (q : (ZMod p)[X]) (hq : Irreducible q) (e : ℕ) (hRq : Rbar.map PowerSeries.constantCoeff = q ^ e)
    (ψ : (PowerSeries (ZMod p))[X]) (M : ℕ)
    (hN : (resultant Rbar ψ).order = (M * Rbar.natDegree : ℕ)) :
    ∃ s : (PowerSeries (ZMod p))[X], Rbar ∣ ψ - Polynomial.C (PowerSeries.X ^ M) * s := by
  exact reduced_tube Fbar n hsm xA Rbar T hR hT hfac hcop q hq e hRq ψ M hN

end Lemmas

/-! ### The steps of §2.3–§2.7 (internal), under T1's hypotheses -/

section Steps

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
  (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
  (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  (hp2 : R.p ≠ 2) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
  (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
  (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
  (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
  (vA : HeightOneSpectrum (OC C)) (hvA : IsPlaceAt C vA xA yA)
  (E : Divisor C) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (d : ℕ) (hd : 1 ≤ d)
  (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
  (L : List (List K)) (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true)
  (N : ℕ) (hN : 1 ≤ N)

include hC hsq hR hp2 hint hgood hA hxA hyA hsep hchart hvA hE0 hEaff hd hix hiy hL hN

/-- **M4-I7 (step 1).** If `N·X = (a)`, then `ψ = (x − x_A)^{Nd}·c₀a` (`c₀ ≠ 0` a scaling) is `Σ_{k<n} b_k yᵏ` with
`deg b_k + k ≤ Nd`, every coefficient `p`-integral, and some coefficient a `p`-unit. -/
theorem pk_step1 (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a) :
    ∃ (c₀ : K) (b : Fin C.n → K[X]), c₀ ≠ 0 ∧
      Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b ∧
      (∀ k : Fin C.n, (b k).natDegree + k ≤ N * d) ∧ (∀ k i, R.isInt ((b k).coeff i) = true) ∧
      ∃ k i, R.res ((b k).coeff i) ≠ 0 := by
  sorry

/-- **M4-I8 (steps 2–4).** Mod `p`, `ψ ≡ c·(x − x_A)^{Nd}`: the coefficient of `y⁰` reduces to `c̄·(T − x̄_A)^{Nd}` with
`c̄ ≠ 0`, and the others to `0`. -/
theorem pk_step234 (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hdeg : ∀ k : Fin C.n, (b k).natDegree + k ≤ N * d) (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (hb1 : ∃ k i, R.res ((b k).coeff i) ≠ 0) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0 := by
  sorry

/-- **M4-I9 (steps 5–6, and the rank).** From step 4's congruence: `g` discs for tiny Abel (one per `ω_h`), with zeros
`Wᴺ` and poles `(sᵈ)ᴺ` (`W` the shifted norm `u_x(x_A + s)`), the vanishing residues (step 6), the rank condition
(H9 through B4 and `Realizes`), and `W = sᵈ ⇒ E = d·A`. -/
theorem pk_step56 (a : FF C) (ha : PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a)
    (c₀ : K) (b : Fin C.n → K[X]) (hc₀ : c₀ ≠ 0)
    (hb : Risch.G5.K.InRK C ((xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * a)) b)
    (hdeg : ∀ k : Fin C.n, (b k).natDegree + k ≤ N * d) (hbint : ∀ k i, R.isInt ((b k).coeff i) = true)
    (cbar : ZMod R.p) (hcbar : cbar ≠ 0)
    (hred : ∀ k : Fin C.n,
      resPoly R (b k) = if (k : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ (N * d) else 0) :
    ∃ (W : ℤ_[R.p][X]) (δ : Fin (holoIdxP C.n).length → Risch.Jac.Padic.Disc R.p),
      Risch.Jac.Padic.Dist W ∧ W.natDegree = d ∧ (∀ j, (δ j).Hyp) ∧
      (∀ j, (δ j).F = Risch.Jac.Padic.integ (δ j).ω) ∧ (∀ j, (δ j).Z = W ^ N) ∧ (∀ j, (δ j).D = (X ^ d) ^ N) ∧
      (∀ j k, 1 ≤ k → Risch.Jac.Padic.res ((δ j).D ^ k) ((δ j).ω * (δ j).B ^ k) = 0) ∧
      (∀ x : Fin d → ℚ_[R.p], (∀ k, ‖x k‖ ≤ 1) → (∃ k, ‖x k‖ = 1) →
        ∃ j, ‖∑ k : Fin d, PowerSeries.coeff (k : ℕ) (δ j).ω * x k‖ = 1) ∧
      (W = X ^ d → E = d • Finsupp.single (.inl vA) 1) := by
  sorry

omit hC hsq hR hp2 hint hgood hA hxA hyA hsep hchart hvA hE0 hEaff hd hix hiy hL hN in
/-- **T1 from the steps.** -/
theorem pkPrime_of_steps (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hR : R.Realizes σ) (hp2 : R.p ≠ 2) (hint : BivIntK R C.toPoly) (hgood : SmoothProjP C.n (redBivσ σ C.toPoly))
    (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true) (hsep : (fibre C xA).Separable)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hvA : IsPlaceAt C vA xA yA) (hE0 : 0 ≤ E) (hEaff : ∀ w, E (.inr w) = 0) (hd : 1 ≤ d)
    (hix : CheckI R (normCoord C E (xOC C)) xA d) (hiy : CheckI R (normCoord C E (yOC C)) yA d)
    (hDA : E ≠ d • Finsupp.single (.inl vA) 1)
    (hL : Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true) (hN : 1 ≤ N) :
    ¬ ∃ a : FF C, PrincipalRel C (N • (E - d • Finsupp.single (.inl vA) 1)) 0 a := by
  rintro ⟨a, ha⟩
  obtain ⟨c₀, b, hc₀, hb, hdeg, hbint, hb1⟩ := pk_step1 C hC hsq R σ hR hp2 hint hgood xA yA hA hxA hyA hsep hchart
    vA hvA E hE0 hEaff d hd hix hiy L hL N hN a ha
  obtain ⟨cbar, hcbar, hred⟩ := pk_step234 C hC hsq R σ hR hp2 hint hgood xA yA hA hxA hyA hsep hchart vA hvA E
    hE0 hEaff d hd hix hiy L hL N hN a ha c₀ b hc₀ hb hdeg hbint hb1
  obtain ⟨W, δ, hW, hWd, hδ, hF, hZ, hD, hres, hrank, hEA⟩ := pk_step56 C hC hsq R σ hR hp2 hint hgood xA yA hA
    hxA hyA hsep hchart vA hvA E hE0 hEaff d hd hix hiy L hL N hN a ha c₀ b hc₀ hb hdeg hbint cbar hcbar hred
  exact hDA (hEA (Risch.G5.disc_kernel5 hp2 δ hδ hF hW hWd hN hZ hD hres hrank))

end Steps

end Risch.AlgC.M4
```

### 2.23 P3: general Hermite reduction with completeness (design draft for sign-off, 2026-12-09; no Lean)

**Which stage this is.** ADR 0062 does not number the stages after P2. It points to the scoping report's nine stages
(§1.1). There, P3 is "general Hermite with completeness", estimated at 3,000–7,000 lines, with the trigger "system (11)'s
completeness needing more than the power basis". The scoping report's P1 and P2 (the front end; bases and places)
do not match this ADR's P1 (H2/H4 certificates) and P2 (T1's checker). **Decision 0 below asks the lead to confirm P3's
scope.**

**Source.** Trager's thesis (`trager1984-thesis.pdf`), Chapter 2 §2, printed pp. 45–48, equations (3)–(11), and
Lemmas [1] and [2]. I read it from the OCR text layer. Equations (6), (10) and (11) are partly garbled there, so they
must be checked against the page images before the build.

**What exists (the survey of 2026-12-09).**
- **Generic already, for any monic `Curve`, any `OrderBasis` and any derivative matrix:** the checkers `checkDeriv`
  and `checkHerm`, the certificate types `DerivW`, `BElt` and `HermW` (ADR 0032; `Risch/GCInt/Defs.lean`), and their
  soundness `herm_sound` (`Risch/GCInt/Herm.lean:249`). The decision chain in `Risch/GCInt/Run.lean` assumes only
  `checkHerm`.
- **Cyclic only:** the producers `derivOf` (M1-D11, diagonal, `E = nT`, through `superF`) and `hermOf` (M1-D12, Trager
  App. A: one coordinate at a time, Horowitz systems solved by `solveF`). Their completeness, `checkHerm_hermOf_of`
  (M1-S7) and `checkHerm_hermOf3` (K1), assumes `yⁿ = T` with `T` squarefree. It rests on `herm_kernel`'s `(n, k)`
  twist and on `hermL_surjective`.
- **Everything is over `ℚ`.** ADR 0058 kept Hermite over `ℚ`. The number-field residue code maps `hermOf`'s output
  into `NF(P)`.

**What P3 builds** (for class P, over `ℚ`; decision 1):
- **P3-D1 `derivP C : DerivW`**, the derivative matrix on the power basis: `E·(yⁱ)′ = Σₖ Mᵢₖ yᵏ`, from
  `y′ = −F_x/F_y` (Trager p. 45). `E := rad(Res_y(F, F_y))`, the squarefree part of the discriminant (decision 3).
  `M` is computed from the adjugate of multiplication by `F_y` on `ℚ(x)[y]/F`, fraction-free (Bareiss) over `ℚ[x]`.
- **P3-D2 `hermP C g : HermW`**, Trager's reduction (decision 2):
  - squarefree-factor the denominator `D = Π Dᵢⁱ`;
  - while the highest power `k + 1 ≥ 2`, take `V = D_{k+1}` and `U = D/V^{k+1}`, multiplied by the factor of `E`
    that makes `E | UV` (Trager's condition (4));
  - solve system (11) for `Bᵢ` modulo `V`: the `n × n` matrix `−kUV′·I + T·Mᵀ` (corrected per §2.23a) over `ℚ[x]/V`, by the adjugate and an
    inverse of its determinant modulo `V` (a Bézout pair; Cramer's rule, as Trager says);
  - subtract `(Σ Bᵢyⁱ/V^k)′` and repeat.

  The result is `h = Σ` of the steps, `r = g − h′`, and `r.d = rad(D·E)`. `hermP` is an untrusted producer.
  `checkHerm` decides every output.
- **Top-level statements (sign-off):**
  - **P3-S1 `checkDeriv_derivP`**: for `ClassP C`, `checkDeriv C (powB C.n) (derivP C) = true`.
  - **P3-S2 `checkHerm_hermP`**: for `ClassP C` and `g.d ≠ 0`,
    `checkHerm C (powB C.n) (derivP C) g (hermP C g) = true`.

  These are M1-S7's form with the cyclic hypotheses replaced by `ClassP`. P3-S2 is what completeOn_M4 consumes.
  Soundness is `herm_sound`, unchanged.

**Internal statements** (proved in P3, no sign-off):

| # | statement | source | new or reused |
|---|---|---|---|
| H1 | `E·(yⁱ)′ ∈ ⊕ ℚ[x]·yᵏ` for `E = rad(Res_y(F, F_y))` | Trager Lemma [1]. For smooth `F`, at a ramified place `p` over `x = a` (`F_y(p) = 0`, so `F_x(p) ≠ 0`, `t = y − b`): `F_y = −F_x·dx/dt`, so `v_p(F_y) = e − 1 ≤ e = v_p(x − a)`. Then integrality, using `OC C = ℚ[x][y]` (Lemma 1, `normal_main`) | new; uses the M4 places and `normal_main` |
| H2 | `derivP`'s `M` satisfies H1's identity (adjugate times `F_y` is `Res`, modulo `F`) | linear algebra | new; Mathlib's `mul_adjugate` and `detK`'s bridge |
| H3 | **system (11) is uniquely solvable modulo `V` for `k ≥ 1`**. The map `B ↦ (V^{k+1}U·(Σ Bᵢyⁱ/V^k)′ mod V)` on `(ℚ[x]/V)ⁿ` is injective: a `B` with `V ∤ B` gives a pole of order `> 0` at a place over a root of `V`, and differentiating adds exactly `e` (Trager Lemma [2]). It is bijective by dimension | Trager pp. 46–48 | **new; the main risk.** Lemma [2] needs the derivation in Laurent series at places. The GCInt realizations carry it (`ld`, `NN_of_ld`, `GReal.NN_v_finite`), as `hermL_surjective`'s dimension count does for the cyclic case |
| H4 | the solver: the adjugate and the determinant inverse modulo `V` give the unique solution | Cramer | new, small |
| H5 | one step lowers the top power, and keeps `gcd(U, V) = 1` and `E \| UV` | Trager (4), (5) | new |
| H6 | termination; the final `r.d = rad(D·E)` is squarefree, with the Bézout pair `checkHerm` reads | | new; as `hermOf`'s `Rd` |
| H7 | assembly: `checkHerm` passes | | as `checkHerm_hermOf_of` |

**Degenerate settings** (checklist item 2; each a `#guard` at the build):
- `g = 0`;
- `D` constant (no finite poles: `h = 0`, `r = g`);
- `D` sharing factors with `E` (the coupled case);
- `V | E` and `gcd(V, E) = 1` (Trager's two decoupled cases);
- a single factor to a high power;
- a polynomial part (poles at infinity, which stay in `r`: P3 is finite poles only, as `hermOf`);
- `n = 3`;
- a non-monic `D`;
- `D` not squarefree with `E = 1` (no ramification).

**Rule 9c.** `derivP` and `hermP` are producers. Their outputs (`DerivW`, `HermW`) are witnesses that `checkDeriv` and
`checkHerm` check, and both checkers compute everything from `f` and `g`. No problem data is supplied.

**Tests and evidence.**
- Completeness `#guard`s: `checkHerm … (hermP C g)` on the Fermat cubic, on the non-vacuity cubic (whose `E` is
  nontrivial: `f` has three simple roots) and on a smooth quartic, for `g` with poles of order 2–4 at ramified and
  unramified points.
- A numeric differentiation check of `h′ + r = g`, as ADR 0060 S6a's.
- The mutation table from the shared harness.

**Decisions for the lead.**
0. **P3's scope:** Hermite, as in the scoping report's stage table (recommended). The alternative is the scoping
   report's P1/P2 front-end items, if the lead counts those as not yet done.
1. **Over `ℚ` only** (recommended, as milestones 1–3 and ADR 0058). Over `K` would need `checkHermK` and a `K`-version
   of the decision chain.
2. **The producer: Trager's iteration modulo `V`** (recommended). Its proof is Trager's (H3), and it is fast. The
   alternative is a one-shot Horowitz system over `ℚ` as in `hermOf`. That reuses `solveF`, but its existence
   argument still needs H3 plus degree bounds.
3. **`E = rad(Res_y(F, F_y))`, with H1** (recommended). The alternative is the lcm of the computed denominators. That
   needs the same H1 for squarefreeness, and its producer is harder to prove complete.
4. **Out of P3:**
   - the decision step's bound (`bound_gcertOf`, which uses the cyclic `D_k`);
   - the `g₀ + upper` split (cyclic);
   - poles at infinity.

   These go to P4/P5, where the run body and `L(D∞)` live.

**Estimate.**

| piece | lines |
|---|---|
| H3, with Lemma [2] in the realization | 1,200–2,500 |
| H1 | 500–1,200 |
| `derivP` and H2 | 400–900 |
| the solver and H4 | 300–700 |
| H5–H7 and the producer | 600–1,200 |
| total | 3,000–6,500 |

This is inside the scoping report's 3,000–7,000. Trigger: H3 needing more than the power basis (the scoping report's
trigger), or Lemma [2] not reachable from the GCInt realizations.

#### 2.23a Sign-off, the source check, and the stage table (2026-12-09)

**The lead's decision (verbatim):**

> P3 design signed off: Hermite scope, ℚ only, Trager's iteration mod V, E = squarefree part of the discriminant with
> H1 from normal_main, deferrals to P4/P5 as listed. P3-S1 and P3-S2 signed off. Conditions: (a) add a table to ADR
> 0062 mapping the scoping report's stages to this ADR's phases, with status for each, including poles at infinity;
> (b) check Trager's (6), (10), (11) against the page images, and cross-check with Bronstein's tutorial §2.1, before
> building. Then P3 proofs, riskiest first (H3). Checkpoint at 2,000 lines, trigger at 7,000; report at the
> checkpoint without waiting.

**(b) Trager pp. 44–48, read from the page images** (PDF pages 44–48 rendered at 110 dpi;
`~/scratch/adr62/p3/tr-4*.png`). I quote the equations as printed. Here `wᵢ` is the integral basis, `D = UV^{k+1}`
and `V = D_{k+1}`.
- (3), p. 44: `∫ Σ Aᵢ wᵢ/(UV^{k+1}) dz = Σ Bᵢ wᵢ/V^k + ∫ Σ Cᵢ wᵢ/(UV^k) dz`. The OCR's "`U = D/V`" is
  `U = D/V^{k+1}`, as (3)'s denominator shows.
- (4), p. 45: `E | UV`, `gcd(U, V) = 1`, `gcd(V, V′) = 1`.
- (5), p. 45: `Σ Aᵢwᵢ = U Σ (VBᵢ′ + Bᵢ V^{k+1}(wᵢ/V^k)′) + V Σ Cᵢwᵢ`.
- (6), p. 46: `Σ Aᵢwᵢ ≡ Σ Bᵢ U V^{k+1}(wᵢ/V^k)′ (mod V)`.
- (9), p. 47: `E wᵢ′ = Σⱼ Mᵢⱼ wⱼ`, `TE = UV`, `UV wᵢ′ = T Σⱼ Mᵢⱼ wⱼ`.
- (10), p. 47: `Σ Aᵢwᵢ ≡ Σᵢ (−kUV′Bᵢ) wᵢ + Σᵢ Bᵢ T Σⱼ Mᵢⱼ wⱼ (mod V)`.
- (11), p. 48: `Aᵢ ≡ −kUV′Bᵢ + T Σⱼ Bⱼ Mⱼᵢ (mod V)`.

  **Correction to §2.23:** the coefficient matrix is `−kUV′·I + T·Mᵀ`, with `Mⱼᵢ`, not `T·M`. Also, `U` is
  `D/V^{k+1}` before it is multiplied by the factor of `E` (the condition `E | UV`).
- Lemma [1], p. 45 (`v_p w ≥ 0`, `v_p(z − a) > 0` ⇒ `v_p((z − a)w′) > 0`) and Lemma [2], pp. 46–47 (`v_p u ≠ 0`, `p`
  finite ⇒ `v_p u′ = v_p u − r`) are as quoted in §2.23.

**Bronstein's tutorial §2.1** (`bronstein1998-tutorial.pdf`, pp. 10–12) agrees, with `m = k + 1`:
- `V = D_m`, `U = D/V^m`;
- system (8) is `Σ fᵢSᵢ = Σ Aᵢwᵢ` with `Sᵢ = UV^m (wᵢ/V^{m−1})′` (his (9)). It is Trager's (6) read over `K(x)`;
- Trager's theorem as Bronstein states it: for an **integral** basis, (8) has a unique solution when `m > 1`, with a
  denominator coprime to `V`, and each `wᵢ′` has a squarefree denominator (our `E`).

Bronstein's Example 1 (`y⁴ + (x² + x)y − x²`, with the power basis, which is not integral there) shows the method
failing without integrality. For class P the power basis is integral (`normal_main`), which is what H3 uses.

**(a) The scoping report's stages and this ADR's phases.**

| scoping stage | content | this ADR | status (2026-12-09) |
|---|---|---|---|
| P0 | ADR; reviews of the plane K′, of Trager pp. 43–48, of Mathlib (smooth ⇒ normal, resultants); corpus generator | §2 (Theorem PK′), its review and re-check, signed off; Trager checked (above); smooth ⇒ normal proved (`normal_main`) | **done**, except **the corpus generator (open)** |
| P1 | front end: smoothness and transversality certificates, absolute irreducibility, coordinate change, read-back | `classPB`/`classPB_iff` (the scope decision, over ℚ); H2/H4's certificates (`bezK`, `affK`, `infK`, built inside P2); the coordinate change only as the documented fallback (§2.13) | **partly done**: the scope and certificates are done; the coordinate change and read-back are open (not needed for the x-chart path) |
| P2 | bases (power basis, local basis at ∞) as `BasisFacts`; places with ramified witnesses; `checkFibre` on the producers | the power basis is integral (`normal_main`); the witness checkers are generic (§2.22a) | **open**: `checkMax` certificates for the power basis; witness existence for plane-curve places (costed at 800–1,650, §2.22a); the end-to-end test's data came from milestone 3's producer |
| P3 | general Hermite with completeness | **P3** (§2.23, signed off) | **building** (H3 first) |
| P4 | residues place by place; the run body; residue-free and rational paths; R-B `refused`; partial gate | the deferrals from §2.23: the decision step's bound, the `g₀ + upper` split | open |
| P5 | the Hess loop on P, `L(D∞)`, reduced representatives | | open |
| P6 | P's reduction model: points, orders, D-S1, good reduction, `RedCompat` | T1's reduction pieces: `redBivσ`, the bridges B1–B5, C2's good reduction (`primeSearch_cofinite`) | **partly done**: what T1 needs is proved; `RedCompat` for P's datum and the torsion step's `ordRed`/`prinOf` are open |
| P7 | the plane K′: Lemma S′, Euler's trace, check (i), the prime search, `ordRed`/`prinOf` | **T1** (`pkPrime`) proved; **this ADR's P2** (`checkPK`, `checkPK_sound`) proved, gating; the prime search `primeSearch_cofinite` proved | **mostly done**: the producer of K′ certificates and the completeness side (I9′, C-sep, §2.22a) are open |
| P8 | the R-B path on P, `CompleteOn`, statement checks, corpus, timing guards | statement pins for §2.17 (Top) and §2.22c (P2) | open, except the pins |
| — | **poles at infinity** | §2.23 defers them from P3 (Hermite handles finite poles; the polynomial part stays in `r`, as `hermOf`); Trager Ch. 2 §3 | **open, assigned to P4/P5** (with `L(D∞)`). The infinity places' witnesses are P2's (scoping), open |
| — | mechanical restatements across P2–P8 | | open |

**This ADR's own phase names.** "P1" is H2/H4's certificates. "P2" is T1's checker. These are pieces of the scoping
report's P1 and P7, not its P1 and P2. From P3 on, the names follow the scoping report.

#### 2.23b P3's build so far (2026-12-09): H3 and H1 proved, 904 lines

| # | Lean | file | lines |
|---|---|---|---|
| H3a | `order_wronskian` (Trager Lemma [2] in series form: `ord X·(f·g′ − k·f′·g) = e + m` for `m ≠ ke`) | `P3/H3.lean` | — |
| H3 core | `dvd_of_trager`: if `V` divides every `Zⱼ` then `V ∣ Bᵢ`. S1 is Lemma 1 plus Dedekind; S2–S3 are a ℂ_p-point, S7, B1; S4 is the chain rule `deriv_εK` and `Z(X,Y)·X′ = U(X)(V(X)Φ′ − kV(X)′Φ)`; S5 is the orders; S6 is `Z ∈ V·K[x][y]` | `P3/H3.lean` | 469 |
| H3 | `dvd_of_trager_Q` (over ℚ, at a prime past every denominator, with smoothness over ℂ_p from C2's certificate, `smoothCp_of_cert`); **`det_coprime`**: `det(−kUV′·I + T·Mᵀ)` is coprime to `V` (Trager p. 48) | `P3/H3Q.lean` | 161 |
| H1 | `exists_matId`: for `F·P + F_y·Q = R(x)` and `E` squarefree with `R ∣ Eᴺ`, the derivative matrix exists (`MatId`). `order_Fy_le`: `ord F_y ≤ ord X′ = e − 1 < ord E(X)` at ramified points; `val_EFx_le` at every place, then `OC = ℚ[x][y]` | `P3/H1.lean` | 274 |

All are without `sorry`. Their axioms are `propext`, `Classical.choice` and `Quot.sound`. There are 15 new T8 rows, all
class σ.

**Two notes for the lead.**
- **H1 holds for any nonzero `R ∈ (F, F_y) ∩ ℚ[x]`**, not only the resultant. `derivP` will compute `R` as the
  determinant of multiplication by `F_y` on `ℚ(x)[y]/F` (the norm of `F_y`, which is the resultant up to sign). It will
  check `F·P + F_y·Q = R` exactly, and set `E` to its squarefree part. This is the signed decision 3 as computed.
- **The proofs go through ℂ_p points** (B1, S7), as T1's do. They choose a prime past the finitely many denominators
  involved. This is only a proof device: the statements are over ℚ.

**Next:** `derivP` and its completeness, P3-S1, through milestone 1's list/`yval` bridges (`leqN_of_yval`,
`yval_yreduce`); the solver modulo `V` (H4); `hermP`'s iteration and P3-S2 (H5–H7).

#### 2.23c P3-S1 and P3-S2 proved (2026-12-09), 1,799 lines

| # | Lean | file | lines |
|---|---|---|---|
| D1 | `derivP` (`R = det` of multiplication by `F_y`, `E = R / gcd(R, R′)`, `M` by Cramer); `derivP_eq_matId` (H1's hypotheses from `F·P + F_y·Q = R`, `exists_PQ`); **P3-S1 `checkDeriv_derivP`** | `P3/DerivP.lean` | 368 |
| D2 | `hermV`, `sysMat`, `solveModV`, `hermStep`, `hermLoop`, `hermP` | `P3/HermP.lean` | 66 |
| H4 | `solve_correct`: Cramer's rule modulo `V` solves system (11), by `Matrix.mulVec_cramer` in `ℚ[X]/(V)`, given `det` coprime to `V` and `V` monic | `P3/HermProof.lean` | 445 (whole file) |
| H5 | `deriv_vval`: `(B/Vᵏ)′ = S/Vᵏ⁺¹` with `Sᵢ = V·Bᵢ′ − k·V′·Bᵢ + T·Σⱼ Bⱼ Mⱼᵢ`, from `deriv_val` and `T·E = V` | 〃 | |
| H6 | `loop_val`: `A/V^{K+1} = h′ + A_fin/V` when every step solves (11) mod `V` | 〃 | |
| H7 | `checkHerm_of_val` (the converse of `herm_sound` on the power basis: `g = h′ + r` in `FF C` gives the coordinate identities, by `powers_indep`); `dvd_pow_of_primes` (`g.d ∣ V^{deg g.d + 1}`); **P3-S2 `checkHerm_hermP`** | 〃 | |

`checkHerm_hermP : ClassP C → g.d ≠ 0 → checkHerm C (powB C.n) (derivP C) g (hermP C g) = true`. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`. Neither file has a `sorry`.

**Producer choices (within the signed-off design).** `U = 1` and `V` is the monic radical of `g.d·E` (`hermV`). `V` is
made monic because CompPoly's `%` by a non-monic divisor carries a factor `lc⁻¹`; with a non-monic `V`, every
`checkHerm` test failed. `E ∣ V` holds because `E` is squarefree (`dvd_sq_of_squarefree`), so `T = V/E` is exact.
`det_coprime` (H3) is used at `U = 1`. One T8 row was added: `checkHerm_of_val`, class G, as for `resP_ne`. Its only map
binder is the scalar tower `ℚ[X] → ℚ(x) → FF C`, in an auto-generated simp lemma. The scan reports 1683/1223, all
classified.

**Next:** P3's statement pins and mutation table (as for P2), then P3's gate.

#### 2.23d P3's top-level texts, pinned (2026-12-09)

P3-D1 (`derivP` with its helpers), P3-D2 (`hermP` with its helpers), P3-S1 and P3-S2, as in
`Risch/AlgC/M4/P3/DerivP.lean`, `HermP.lean` and `HermProof.lean` (docstrings and comments omitted).
`~/scratch/adr62/lean/gen_p3.py` re-emits this block and pins it to the repo: `pin_def` for the definitions
(`hermLoop` through its equation lemma), `#same_type` and `#same_binders` for the theorems. `test_p3_statements.py` is
its negative control. The definitions are producers, not checkers: soundness does not depend on them (`checkDeriv` and
`checkHerm` are ADR 0032's). They are pinned because P3-S1 and P3-S2 are statements about them, and `completeOn_M4`
will use them.

**Results (2026-12-09).** `gen_p3.py` passes on this block: 15 `pin_def`, plus `#same_type` and `#same_binders` for
each of the two theorems. `test_p3_statements.py` gives 22 of 22 cases ok, exit 0. The honest block and a
whitespace-only change pass. All 20 perturbations fail at elaboration or at a pin, none at parsing. The perturbations:
`fyMat` transposed, `colRepl` with `e₁`, `radP` without the gcd, `wP`'s sign, `wP` with `yⁱ`, `E = R`, `M` without `/R`,
`V` not monic, the sign of `kV′` in (11), `M` for `Mᵀ`, Cramer without `det⁻¹`, the step without `/V`, the loop
without the factor `V`, `N = deg g.d`, `r.d = V²`, the Bézout pair swapped, S1 on `ClassPShape`, S1 and S2 with the
conclusion `false`, and S2 without `g.d ≠ 0`.

**Mutation table (checklist item 8).** The spec is `~/scratch/adr62/p3/mutants.json`: the draft is `DerivP` and
`HermP`, the tests are `Test/Adr62P3Tests.lean`, and the 21 proofs are `sorry`'d. Command:
`scripts/mutate_common.py … --root ~/scratch/wt-adr62 --memory-max 16384 --strict-listings`. It exits 0, with 27 caught
and 1 equivalent. BASE takes 5.1 s, with a peak of 5,317 MB.

The mutants cover:
- `ymon`, `fyMat`, `colRepl` and `radP`;
- `wP` ×3: the sign, `yⁱ`, and `F_y` for `F_x`;
- `derivP` ×2: `E = R`, and `M` without `/R`;
- `hermV` ×2: not monic, and `rad(g.d)` only;
- `sysMat` ×2: the sign, and `Mᵀ`;
- `solveModV` ×2, and `colReplV`;
- `hermStep` ×4: each of the three terms of `S`, and the division by `V`;
- `hermLoop` ×2: the factor `V`, and the step index;
- `hermP` ×6: `N`, `A0`, `h.d`, `r.d`, the Bézout pair, and `T`.

The one equivalent mutant is **Q15**, which drops the `% V` reduction in `solveModV`. Any `B` that solves (11) modulo
`V` works. `solve_correct` needs only the congruence, and the step's subtraction and division are exact. So
`g = h′ + r` still holds, with larger numerators. The reduction is for size only.

```lean
namespace Risch.AlgC.M4.P3

open CompPoly Risch.GC Risch.GCInt

def ymon (j : ℕ) : List PQ := (List.range (j + 1)).map fun k => if k = j then 1 else 0

def fyMat (C : Curve) : Mat :=
  (List.range C.n).map fun i => (List.range C.n).map fun j =>
    lget (yreduce C.n C.low (lmul (ymon j) (ldy (fL C)))) i

def resP (C : Curve) : PQ := mdet (fyMat C) C.n

def colRepl (A : Mat) (n k : ℕ) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j =>
    if j = k then (if i = 0 then 1 else 0) else mget A i j

def qP (C : Curve) : List PQ := (List.range C.n).map fun k => mdet (colRepl (fyMat C) C.n k) C.n

def radP (R : PQ) : PQ := R / (CPolynomial.normXgcd R (CPolynomial.derivative R)).1

def wP (C : Curve) (i : ℕ) : List PQ :=
  yreduce C.n C.low (lscale (-(pC (i : ℚ))) (lmul (ymon (i - 1)) (lmul (ldx (fL C)) (qP C))))

def derivP (C : Curve) : DerivW :=
  let R := resP C
  let E := radP R
  ⟨E, (List.range C.n).map fun i => (List.range C.n).map fun j => lget (wP C i) j * E / R⟩

def hermV (C : Curve) (gd : PQ) : PQ :=
  let R := radP (gd * (derivP C).E)
  pC (R.leadingCoeff)⁻¹ * R

def sysMat (n k : ℕ) (V T : PQ) (M : Mat) : Mat :=
  (List.range n).map fun j => (List.range n).map fun i =>
    (if i = j then -(pC (k : ℚ) * CPolynomial.derivative V) else 0) + T * mget M i j

def colReplV (A : Mat) (n i : ℕ) (v : List PQ) : Mat :=
  (List.range n).map fun r => (List.range n).map fun c => if c = i then lget v r else mget A r c

def solveModV (n : ℕ) (Nm : Mat) (A : List PQ) (V : PQ) : List PQ :=
  let dinv := (CPolynomial.normXgcd (mdet Nm n) V).2.1
  (List.range n).map fun i => (mdet (colReplV Nm n i A) n * dinv) % V

def hermStep (n : ℕ) (V T : PQ) (M : Mat) (k : ℕ) (A : List PQ) : List PQ × List PQ :=
  let B := solveModV n (sysMat n k V T M) A V
  let S : List PQ := (List.range n).map fun i =>
    V * CPolynomial.derivative (lget B i) - pC (k : ℚ) * CPolynomial.derivative V * lget B i +
      T * ((List.range n).map fun j => lget B j * mget M j i).sum
  (B, (List.range n).map fun i => (lget A i - lget S i) / V)

def hermLoop (n : ℕ) (V T : PQ) (M : Mat) : ℕ → List PQ → List PQ × List PQ
  | 0, A => ([], A)
  | K + 1, A =>
    let st := hermStep n V T M (K + 1) A
    let rest := hermLoop n V T M K st.2
    (ladd st.1 (lscale V rest.1), rest.2)

def hermP (C : Curve) (g : BElt) : HermW :=
  let n := C.n
  let w := derivP C
  let V := hermV C g.d
  let T := V / w.E
  let N := g.d.natDegree + 1
  let A0 := g.c.map fun c => c * (V ^ N / g.d)
  let L := hermLoop n V T w.M (N - 1) A0
  let bz := CPolynomial.normXgcd V (CPolynomial.derivative V)
  ⟨⟨L.1, V ^ (N - 1)⟩, ⟨L.2, V⟩, bz.2.1, bz.2.2⟩

theorem checkDeriv_derivP (C : Curve) [Fact (Irreducible C.toPolyK)] (hC : ClassP C) :
    checkDeriv C (powB C.n) (derivP C) = true := by
  sorry

theorem checkHerm_hermP (C : Curve) [Fact (Irreducible C.toPolyK)] (hC : ClassP C) (g : BElt) (hg : g.d ≠ 0) :
    checkHerm C (powB C.n) (derivP C) g (hermP C g) = true := by
  sorry

end Risch.AlgC.M4.P3
```

### 2.24 P4: residues on class P (design, 2026-12-09; signed off 2026-12-10)

> P4 design signed off as restructured (residue layer only; run body, residue-free path and partial gate at the end of
> P5; rational and R-B paths after P7). Decisions 1–5 agreed; label S₄⁰ in the ADR as a partial-gate scope, not
> milestone 4's claim. One check before proofs: at a finite point where x ramifies (F_y = 0, x − x₀ = tᵉ), the residue
> of (G/V)dx is e·G(P)/V′(x₀), while the eigenvalue of G·V′⁻¹ is G(P)/V′(x₀) with multiplicity e. Make P4-S1's
> statement exact there ("up to multiplicity m" must say what it means) and write the argument in the ADR; or show
> that V can't vanish at such points. […] Then proofs, riskiest first. Checkpoint at 2,000 lines, trigger at 11,000.
> (the lead, 2026-12-10)

The answer to the check is in §2.24.1a. `V` can vanish at a ramified point, so P4-S1 now names `m` exactly.

**What the scoping report's P4 needs, re-checked against the library.** The report's P4 row is "residues place by
place, the joined factor list; the run body with residue-free and rational paths, R-B `refused`; partial gate". Three
read-only inventories of the library (GI, milestone 3's residues, the answer types; 2026-12-09) found:

1. **Every residue polynomial on `main` needs `yⁿ = F(x)`.**
   - `resPoly` (`M1/ResZero.lean:32`) matches on `superF`, and on a non-cyclic curve returns `1`, which reads as
     "residue-free".
   - `rInf` (M3-D6c) and the soundness theorems `res_root3` (M3-S5) and `rInf_spec` (M3-S4) need `kumSqf`.
   - The only general residue reader is GI5's `readRes`, from quotient-series witnesses, stated over `GReal`.
2. **The residue-free path needs `L(D∞)`.**
   - After Hermite, `r` keeps its poles at infinity, so deciding `∃ v ∈ L, v′ = r` needs the bound and the linear
     system (GI-S5, GI-S6).
   - On `main` this comes from the Hess loop (`gcertOf3S`, `g1Loop`), whose bounds read `superF` (`bnd`, `precD`).
     The scoping report puts it in **P5**.
   - GI's own run (`rischGC`) needs `checkCurveG`'s full certificates. None of them has a producer proved complete,
     and there is no `checkMax` certificate for the power basis.
3. **The rational path's `notElementary` is a torsion statement.**
   - `ratBranch3` finds the order mod `p` (`ordRedK3`), then a principal certificate (`prinOf3`). If none exists, the
     divisor is not torsion, and `notElementary` rests on Theorem K′.
   - On P that is `ordRed` over `𝔽_p` and the plane K′: **P6/P7**. Only the checker `Risch.GC.checkPrin` is general.
4. **The `g₀ + upper` split is not available on P.**
   - Milestones 2–3 send `g₀ = num₀/den` to `ratPart2` and route on the residues of the rest.
   - That is justified by the cyclic Galois action: `g₀` is the trace part, so each part is elementary when `g` is.
   - A general plane curve has no such action, so `∫ g` elementary does not make `∫ (g − g₀)` elementary.

So **the scoping report's P4 cannot give a run with a working path by itself.** Its residue-free path waits for
P5's `L(D∞)`, and its rational path waits for P6/P7. A partial gate at P4 would have every path refusing.

**Proposal.**
- **P4 is the residue layer on P.** It has:
  - the residue polynomials at finite places and at infinity;
  - their soundness at every place;
  - the routing tests, with iff characterizations;
  - residue-free Liouville on P;
  - the places of a realization that these need.
- **No run body in P4.** The run and the residue-free path come with P5's `L(D∞)`.
- **The partial gate is at the end of P5,** with the scope
  `S₄⁰ := S₃ ∨ (ClassP C ∧ den ≠ 0 ∧ ResidueFree inp)`.
  - **`S₄⁰` is a partial-gate scope, not milestone 4's claim.** Milestone 4's claim stays `S₄` (M4-D27′,
    `CompleteOn2 S4 integrateM4`), proved after P7. `S₄⁰`'s `CompleteOn2` is an intermediate result.
  - This follows milestone 1's precedent, `S10` (M1-D3⁰).
  - `.outOfScope` on a class P input with residues then means `¬ S₄⁰`, so `CompleteOn2 S₄⁰ integrateM4⁰` can hold.
- **The rational path and R-B go after P7,** where the scope becomes `S₄`.

#### 2.24.1 The mathematics

The setting: `r = G/V` is `hermP`'s remainder, with `V = r.d` squarefree and monic, `G = Σ Gᵢ(x)yⁱ`, and the Bézout
pair `s·V + t·V′ = 1` that `checkHerm` reads (so `t ≡ V′⁻¹ mod V`). Write `a := G·t`.

**Finite places.** Take any `DPlace` `p` (any ring hom `φ : L → Ck⸨t⸩` compatible with `′`) at which `φ(x)` has
order `≥ 0`.
- Write `α = φ(x)₀`. Since `F` is monic in `y`, `φ(y)` is integral, with `β = φ(y)₀` and `F(α, β) = 0`.
- If `V(α) ≠ 0`, then `φ(r)` has order `≥ 0` and the residue is `0`.
- If `V(α) = 0`, write `φ(x) − α = c·tᵐ + …`, with `m ≥ 1`.
  - Then `r·dx = h·d log(φ(x) − α)`, where `h = φ(G)·(φ(x) − α)/φ(V)` has order `≥ 0` and `h(0) = G(α, β)/V′(α)`.
  - So `res_p = m·a(α, β)`.
- **No smoothness is used,** and `m` absorbs the factor `e` (ADR 0060 §3.3's trap).

**The finite residue polynomial.**
- Let `A = ℚ[x, y]/(V(x), F(x, y))`, a `ℚ`-algebra of dimension `n·deg V`, with basis `xᵃyᵇ`.
- `R_fin(Z)` is the characteristic polynomial of multiplication by `a` on `A`.
- **Soundness (every finite residue is `m` times a root):** evaluation at `(α, β)` is a `Ck`-algebra hom
  `A ⊗ Ck → Ck`, so `a − a(α, β)` is not a unit, and `a(α, β)` is an eigenvalue.
- **Completeness (every root is a residue):** an eigenvalue `λ` makes `a − λ` a non-unit of the finite
  `Ck`-algebra `A ⊗ Ck`. So `a − λ` lies in a maximal ideal, which over algebraically closed `Ck` is a point
  `(α, β)` with `V(α) = 0` and `F(α, β) = 0`. So `λ = a(α, β)`.
- This replaces the resultant `Res_x(V, Res_y(F, Z·V′ − G))`. Mathlib's bivariate resultants are unaudited (§2.11),
  and the characteristic polynomial reuses P2's `charPolyK` pattern (interpolated `mdet`) and
  `charpoly_leftMulMatrix_eq_minpoly_pow`.

**Places at infinity.**
- Set `F̃(t, Y) = tⁿ·F(1/t, Y/t)`. It is monic in `Y`, and `F̃(0, Y) = topF(Y)`, which is squarefree by H2.
- At a `DPlace` with `ord φ(x) < 0`, write `s = φ(1/x)`, of order `k ≥ 1`. Then `Y = φ(y/x)` is integral over
  `Ck⟦s⟧`, and `Y(0)` is a root `β` of `topF`.
- Because `β` is a simple root, Hensel's lemma gives uniqueness: `Y = Y_β(s)`. The coefficients of `Y_β` are
  polynomials in `β`, given by Newton's iteration modulo `topF` with `topF′(β)⁻¹`.
- So `res_p = k·ρ(β)`, where `ρ(β) = −[t¹](G(1/t, Y_β(t)/t)/V(1/t))` is computed in `ℚ[β]/(topF)` to the precision
  that `r`'s pole order at infinity needs.
- `R_∞(Z)` is the characteristic polynomial of multiplication by `ρ` on `ℚ[Y]/(topF)`. That is P2's `charPolyK` at
  `K = ℚ`.
- **Completeness:** every root of `R_∞` is `ρ(β)` for a root `β`, and each `β` has a place: the branch, with
  `k = 1`.

**Residue-free Liouville on P.**
- Liouville gives `r = v₀′ + Σ cᵢuᵢ′/uᵢ`. Residues are zero at every `DPlace`, and `res(u′/u) = ord u`
  (`res_logDeriv`), so over a `ℚ`-basis of the `cᵢ` each `wⱼ` has order 0 at every place. Then "order 0 everywhere
  ⇒ constant", which is milestone 1's `sup_complete` step, here for P.
- That step uses the characteristic polynomial of `w` over `Ck(x)`. At each `α ∈ Ck ∪ {∞}`, the `n` branches
  (counted with `e`) make its coefficients pole-free, so the coefficients are constants, `w` is algebraic over `Ck`,
  and `w ∈ Ck` by the realization's `constants`.
- It needs a place at every point of `L`:
  - at affine points, the chart `x − α` where `F_y ≠ 0` and the chart `y − β` where `F_y = 0` (then `F_x ≠ 0`, by
    smoothness);
  - at infinity, the `n` branches.
- It also needs `L ≅ Frac(Ck[x, y]/F)`. That uses `R.gen`, `x′ = 1` (so `x` is transcendental), and **absolute
  irreducibility**, which is `SmoothIrr.factor_trivial_of_smooth` (proved, §2.20 item 5).

#### 2.24.1a Ramified finite points: what `m` is (the lead's check, 2026-12-10)

**`V` can vanish at a ramified point.** `hermV` makes `V = rad(g.d·E)`. `E` is the squarefree part of `R = det(F_y)`,
and `R` vanishes at every `x₀` over which some point has `F_y = 0`. So `E(x₀) = 0`, and hence `V(x₀) = 0`, at every
ramified `x₀`, whatever `g` is.

Such residues are nonzero in general. On the Fermat cubic `y³ + x³ − 1`, take `g = 1/(x − 1)` (test `g3`'s
denominator). There is one point over `x = 1`: `P = (1, 0)`, with `F_y(P) = 0` and `F_x(P) = 3`, so `e = 3`.
- In the local parameter `t = y`, `x − 1 = −t³/3 + …`.
- So `res_P(dx/(x − 1)) = 3`.
- But `a(P) = G(P)/V′(1) = 1`, an eigenvalue of multiplication by `a` with multiplicity 3 (`A`'s local length at `P`).

**The argument at any `DPlace`.** Let `p` be a `DPlace` with `ord φ(x) ≥ 0`, and set `α = φ(x)₀`, `β = φ(y)₀`.
- If `V(α) ≠ 0`, the residue is `0`.
- If `V(α) = 0`, let `m := ord_t(φ(x) − α) ≥ 1`. Then
  `φ(r)·dφ(x)/dt = h·(dφ(x)/dt)/(φ(x) − α)`, with `h = φ(G)·(φ(x) − α)/φ(V)`.
  - `h` has order `≥ 0` and `h(0) = G(α, β)/V′(α) = a(α, β)`: here `φ(V) = (φ(x) − α)·φ(W)` with `W(α) = V′(α)`,
    where `V = (x − α)·W`.
  - `(dφ(x)/dt)/(φ(x) − α)` has a simple pole with residue exactly `m`.
  - So **`res_p = m·a(α, β)`**.
- For the normalized place at `P`, `m = e_P`:
  - unramified: `t = x − α`, so `m = 1`;
  - ramified: `t = y − β`, so `m = e`, the multiplicity of `β` in `F(α, Y)`.
- For a reparametrized `DPlace` (`t ↦ tᵏ`), `m = k·e_P`.

**At infinity.** `m := −ord_t φ(x) ≥ 1`, and `res_p = m·ρ(β)`, with `m = 1` at the normalized place.

So P4-S1 states `m` by these formulas, not "up to multiplicity". The residue is `m` times a root, where the root is the
value `a(P)` (finite) or `ρ(β)` (infinite). The root's multiplicity in `R_fin` is the sum of the local lengths of the
points with that value; for a single point that is `e_P`. Each point's own residue carries its own `e_P` through `m`.

**Consequences.**
- P4-S2 and P4-S3 are unaffected: `m ≥ 1` is an integer, so zero and rationality survive.
- **The R-B path (after P7) needs the actual residues `e_P·a(P)`.** It builds its divisor place by place, with each
  place's `e_P` read from the fibre (the multiplicity of `β` in `F(α, Y)`), not from `R_fin`'s factorization. That
  path's design must say so; it is recorded here as its first requirement.
- **A permanent test:** `g = 1/(x − 1)` on the Fermat cubic. `R_fin` has the root 1 (with multiplicity 3), the
  numerical residue at `P` is 3, and the residue theorem's sum includes it with weight 3.

#### 2.24.2 Definitions (computable, over `ℚ`) and statements

| # | name | what |
|---|---|---|
| P4-D1 | `mulMatP (C) (V a : …)` | the matrix of multiplication by `a` on `ℚ[x, y]/(V, F)` in the basis `xᵃyᵇ` (`V` monic, `F` monic in `y`: reduction by both) |
| P4-D2 | `resFinP (inp)` | `R_fin(Z) = Res_x(V, Res_y(F, Z − a))`, with `a = G·t` (`hermP`'s remainder `r = G/V` on `gP` and its Bézout pair, so `t ≡ V′⁻¹ mod V`), by interpolation in `Z` of nested Sylvester determinants over `ℚ` (**as amended 2026-12-10, decision 3′**) |
| P4-D3 | `infSerP (C) (N)` | the branch at infinity, `Y_β(t) = β + c₁t + … + c_N t^N` over `ℚ[β]/(topF)`, by Newton's iteration |
| P4-D4 | `resInfP (inp)` | `R_∞(Z) = Res_Y(topF, Z − ρ)`, with `ρ` read from `infSerP` at the precision `r`'s pole order at ∞ needs, by interpolation in `Z` of Sylvester determinants (**as amended 2026-12-10, decision 3′**) |
| P4-D5 | `resZeroP`, `resRatP` | `isMonoZ` of both polynomials; every `factorQ` factor of both linear |

| # | name | statement |
|---|---|---|
| P4-S1 | `res_root_P` | `ClassP inp.C → inp.den ≠ 0 →` in every realization `R`, at every `DPlace` `p`, two cases with `m` named (§2.24.1a). **(fin)** If `0 ≤ ord φ(x)`, with `α := φ(x)₀`, `β := φ(y)₀` and `m := ord (φ(x) − α)`: either `p.res R.gVal = 0`, or `V(α) = 0`, `1 ≤ m`, `p.res R.gVal = m · aEval α β` and `cval (aEval α β) (resFinP inp) = 0`. **(inf)** If `ord φ(x) < 0`, with `m := −ord φ(x)`: `1 ≤ m`, and `∃ β`, a root of `topF`, with `p.res R.gVal = m · ρ(β)` and `cval (ρ β) (resInfP inp) = 0`. Here `aEval α β = Σ Gᵢ(α)·tV(α)·βⁱ`. It refines `res_root3`'s shape `∃ m z, …`, which follows as a corollary (`res_root_P'`). Residues of `g` and `r` agree because `res_deriv` kills `h′` |
| P4-S2 | `resZeroP_iff` | `ClassP inp.C → inp.den ≠ 0 → (resZeroP inp = true ↔ ResidueFree inp)` |
| P4-S3 | `resRatP_iff` | `ClassP inp.C → inp.den ≠ 0 → (resRatP inp = true ↔ RationalResidues inp)` |
| P4-S4 | `elementary_iff_of_residueFree_P` | `ClassP inp.C →` in every realization, `(∀ p : DPlace Ck L, p.res R.gVal = 0) → (HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal)`. Same shape as M1's `elementary_iff_of_residueFree` |

**Internal lemmas:**
- L1: `L ≅ Frac(Ck[x, y]/F)` in a realization of a class P input.
- L2: a `DPlace` at every affine point, in both charts.
- L3: a `DPlace` at each branch at infinity.
- L4: `p_complete`, "order 0 at every `DPlace` ⇒ `w′ = 0`", as `sup_complete`.
- L5: eigenvalue ⇔ point, for `A ⊗ Ck`.
- L6: `infSerP` is the Hensel branch, with uniqueness.
- L7: the finite and infinite residue formulas.

**Statement-level controls** (checklist item 2; machine-checked at the build where feasible):
- `den ≠ 0` dropped: with `den = 0`, `gVal = 0` is residue-free, but `hermP`'s `g.d = 0` breaks the formulas.
- `ClassP` dropped from P4-S1: on a curve with a cusp, the power basis is not integral, so `G` need not be integral at
  the cusp and its residue escapes `R_fin` (the control comes with the build).
- P4-S4 without `ClassP`: no control is claimed. The statement may hold more widely; P4 proves it only for P.

#### 2.24.3 Checklist items

- **Rule 9c.** P4 has no witnesses. `R_fin` and `R_∞` are computed by the run from `f` and `g`, through `hermP`,
  whose output `checkHerm` checks (P3-S2). No sub-problem is chosen.
- **Degenerate settings** (each a `#guard` or a proved instance at the build):
  - `g = 0`;
  - `g` an exact derivative (`r = 0`, so `R_fin = Z^{n·deg V}`);
  - `V = 1` (no finite poles: `A = 0`, so `R_fin = 1`, which is monomial);
  - poles only at infinity (`g = x^k`);
  - a residue at a ramified point (the factor `m = e`; the Fermat cubic at `x = 1`);
  - residues summing to 0 over all places (the residue theorem, a cross-check);
  - a `y⁰`-only `g`;
  - `deg V` large with `n = 3`.
- **Honest-input controls:**
  - `resZeroP` must accept residue-free inputs with finite poles. Two on the Fermat cubic `y³ = 1 − x³`:
    - `g = x²y/(x³ − 1) = y′`, which is exact;
    - `g = y/(1 − x³) = 1/y²`, which is `3·dx/F_y` (first kind, holomorphic) and not exact. P5's path answers it
      `notElementary`.
  - `resZeroP` must also accept `g = x` (a pole at infinity only, residue 0).
  - `resRatP` must accept `1/x` on the Fermat cubic, whose residues at the places over 0 are 1.
- **Oracles.** Residues are checked numerically and independently of Lean, by series expansion at the points, in
  Python with exact rationals and `ℚ(β)`. Each place's residue is compared with `m·z`, and the residue theorem
  `Σ res = 0` is checked. FriCAS is used where it answers.
- **Path coverage.** P4 has no run branch; its statements feed P5's residue-free path (P4-S2, P4-S4) and the later
  rational and R-B paths (P4-S1, P4-S3). The end-to-end path test is P5's.
- **Failure sites:** P4-S1 at a place where `φ(y)` is not integral is excluded by `F` monic. At infinity with `Y(0)`
  not a root it is excluded by `F̃` monic. Hensel non-uniqueness is excluded by H2.

#### 2.24.4 Estimate

| piece | lines |
|---|---|
| P4-D1/D2 and the eigenvalue lemmas (L5) | 800–1,500 |
| P4-D3/D4 and Hensel uniqueness (L6) | 800–1,600 |
| L1–L3: the realization's places on P | 1,500–3,000 |
| P4-S1 (L7) | 800–1,500 |
| P4-S2, P4-S3 | 400–800 |
| P4-S4 with L4 | 1,200–2,500 |
| **Total** | **5,500–10,900** |

This is above the scoping report's 3,500–8,000 for P4, even though the run body is moved out: that row did not cost
the realization's places on P (L1–L3), which the scoping assumed would come from P2's witnesses.

#### 2.24.5 Decisions for the lead

1. **Restructure (recommended):**
   - P4 is the residue layer (this section).
   - The run, the residue-free path and the partial gate move to the end of P5, with `S₄⁰`.
   - The rational and R-B paths move after P7.

   The alternative is the scoping report's P4 as written. Its run would refuse on every class P input until P5, so
   its partial gate proves nothing beyond soundness.
2. **No `g₀ + upper` split on P** (recommended): route on all of `g`'s residues. The split rests on the cyclic action
   (item 4 above).
3. **Residue polynomials as characteristic polynomials of multiplication** (recommended), not resultants. The
   eigenvalue ⇔ point argument gives both directions of the iffs without Mathlib's unaudited bivariate resultants.
4. **Infinity by the Hensel branch over `ℚ[β]/(topF)`** (recommended; P's `e = 1`). The alternative is GI5's
   quotient-series witnesses (`readRes`), whose soundness is over `GReal`, not `AlgReal`.
5. **The scope `S₄⁰` for the partial gate** (with item 1): residue-free class P inputs, as milestone 1's `S10`.

#### 2.24.6 P4's build so far (2026-12-10): the residue layer's mathematics proved, 1,271 lines

| # | Lean | file |
|---|---|---|
| L1 | `smoothProjP_any` (smooth over every algebraically closed `Ck`), `irreducible_Ck`, `irreducible_RatFunc` (Gauss), `deg_P` (`[L : Ck⟮x⟯] = n`), `toGP` (GI's realization) | `P4/Irr.lean` |
| L2 | `exists_branch` (Hensel on `G(s, Z)`, `sᵉ·G(Z) = F(α + sᵉ, β + sZ)`, `G(0, Z) = F_x(P) + b₀ₑZᵉ`), `Q0_roots`, `exists_place_fin`, `embOver_fin` (`n` embeddings over `x ↦ α + tⁿ!`) | `P4/Branch.lean` |
| L3 | `atInf_eval` (`F̃(t, Y) = tⁿ·F(1/t, Y/t)`), `exists_place_inf`, `embOver_inf` | `P4/BranchInf.lean` |
| L4 | `p_complete` (pole-free at every place ⇒ constant, by GI's `mem_range_of_embeddings`) | 〃 |
| **P4-S4** | **`elementary_iff_of_residueFree_P`**, proved | 〃 |
| L7 (finite) | `irreducible_toPolyK`, `gP`, `gVal_herm` (`g = h′ + G/V` in every realization), `y_reg_P`, `res_fin_P`, **`res_g_fin`**: `res_p(g dx) = e·G(α, β)/V′(α)` if `V(α) = 0`, else `0` | `P4/ResFin.lean` |
| L7 (∞) | `lsubst` (substitution into Laurent series), **`res_lsubst`** (the chain rule `res(g(u)·u′) = ord(u)·res(g)`), `hensel_unique`, **`res_inf`**: at a place with `ord φ(x) = −e`, `res_p = e·res_{p₀}` for the normalized place `p₀` at a root `β` of `topF` | `P4/ResInf.lean` |

All are without `sorry`. Their axioms are `propext`, `Classical.choice` and `Quot.sound`. There are 30 new T8 rows, all of
class G: generic in `[Algebra ℚ A]` or in the realization's `[Algebra Ck L]`. The scan reports 1706/1244, all classified.

**Not yet built:** P4-D1–D5, the computable residue polynomials, and with them the assembly of P4-S1 and P4-S2/S3.
`res_g_fin` and `res_inf` already give each residue as `m·z`, with `m` as §2.24.1a requires:
- at a finite place, `m = ord(φ(x) − α)` and `z = G(α, β)/V′(α)`;
- at a place over `∞`, `m = −ord φ(x)` and `z = res_{p₀}(g)`.

What remains is to show that these values `z` are exactly the roots of the computed polynomials.

**A question for the lead: how P4-D2/D4 compute `R_fin` and `R_∞` (signed decision 3).** The signed design computes
both as characteristic polynomials of multiplication (interpolated `mdet`, as P2's `charPolyK`). Decision 3's reason was
that Mathlib's resultants were not audited. They are now:
- `Polynomial.resultant` is the determinant of `sylvester f g m n`;
- `resultant_map_map` says it commutes with ring homs;
- `resultant_eq_prod_eval` says `Res(f, g) = lc(f)^m·∏_{f(β)=0} g(β)` for `f` split over any domain.

All three are `#check`ed on the pinned Mathlib.

**Proposal:** compute
- `R_fin(Z) = Res_x(V, Res_y(F, Z − a))`, with `a = G·t` from `hermP`'s Bézout pair;
- `R_∞(Z) = Res_Y(topF, Z − ρ)`.

Both are computed by interpolation in `Z` of nested Sylvester determinants over `ℚ`. Over `Ck`, `resultant_map_map` and
`resultant_eq_prod_eval` then give `R_fin = ∏_{V(α)=0} ∏_{F(α,β)=0} (Z − a(α, β))`, with roots counted with their
multiplicity `e`, and `R_∞ = ∏_β (Z − ρ(β))`. Both directions of P4-S2/S3 follow at once.

These are the same polynomials as the signed ones, by the classical identity `det(Z − M_a) = Res(f, Z − a)` for monic
`f`. Only the definition text and the proof route change.

The alternative is to keep the characteristic polynomials. That requires proving "the norm on `K[y]/(f)`, for `f`
split, is the product of the values", which costs an estimated 300–600 lines more, including for the non-reduced
fibres at ramified points.

**Recommended:** resultants. The definitions are new P4-D2/D4 text, so they need the lead's sign-off.

**Decision 3′ (the lead, 2026-12-10).**

> P4-D2/D4: option 1 (resultants) signed off; update their definition text and pins, P4-S1 unchanged. State in the ADR
> that R_fin's roots are a(P) = G(P)/V′(α) while the residue is e·a(P), so the R-B path later uses residues, not roots.
> Note the nested-Sylvester cost as a performance item to measure once the run exists. Continue; same checkpoint and
> trigger.

- The P4-D2/D4 rows of §2.24.2 now carry the resultant text. The pins are made when P4's texts are pinned, as for P2
  and P3.
- **Roots are not residues.** `R_fin`'s roots are the values `a(P) = G(P)/V′(α)`, one for each point `P` over a root
  `α` of `V`, each counted with multiplicity `e_P`. The residue at the place of `P` is `e_P·a(P)` (§2.24.1a). So
  `R_fin` decides zero and rationality only, which survive scaling by `e_P`.
  - **The R-B path (after P7) must use residues, not roots.** Its divisor is `Σ_P e_P·a(P)·P`, built place by place,
    with `e_P` read from the fibre.
  - At infinity, every normalized place has `e = 1`, so there `R_∞`'s roots are the residues.
- **A performance item, to measure once the run exists.** `R_fin` interpolates nested Sylvester determinants. That is
  `n·deg V + 1` sample points, each an outer determinant of size about `deg V + deg_x N` over `ℚ`, after an inner one of
  size `2n − 1` over `ℚ[x]`. It is cheap for the tests' curves, but grows quickly with `deg V`. Measure it with P5's run,
  against a direct evaluation of the product formula if needed. It is recorded here; `notes/known-debt.md` is the main
  session's file.
- P4-D3 (the series at infinity, signed off as designed) does not depend on this choice, and is built next.
- P4-S1's statement names `resFinP` and `resInfP` only through `cval z (·) = 0`, so its text is unchanged either way.

#### 2.24.7 P4 at the 2,000-line checkpoint (2026-12-10): 2,020 lines

Built since §2.24.6, all without `sorry`:

| piece | Lean | file |
|---|---|---|
| P4-D3/D3′/D2/D4/D5 (decision 3′) | `infSerP`, `rhoP`, `sylL`/`resL`, `resFinP`, `resInfP`, `resZeroP`, `resRatP` | `P4/InfSer.lean`, `P4/ResPoly.lean` |
| D2's specification | `toPoly_resL` (`resL` is Mathlib's resultant), `inner_eval`, `rFinAt_map`, `interpMonic_map`, `hermV_monic`, **`resFinP_map`**: over `Ck`, `R_fin = ∏_{V(α)=0} ∏_{F(α,β)=0} (Z − a(α, β))` | `P4/ResPoly.lean` |
| D4's specification | **`resInfP_map`**: over `Ck`, `R_∞ = ∏_{topF(β)=0} (Z − ρ(β))` | `P4/ResPoly.lean` |
| the bridge (part) | `Agree` (agreement below `t^K`) for products, sums, `polySer`, Horner (`agree_fEval`), powers, the inverse series; `lin_step`; **`agree_infSerP`**: the computed branch at `β` is the Hensel branch below `t^K` | `P4/Bridge.lean` |

**Tests.** `Test/Adr62P4Tests.lean` has 21 `#guard`s on the Fermat cubic and on `y³ + xy + x³ − 1`. The values were
checked by hand, and the branch coefficient `c₃` and `ρ(xy) = −c₃` also in sympy (`~/scratch/adr62/p4/ser_check.py`). A
planted wrong guard fails.

**Remaining for P4:**
1. The last bridge step: `rhoP` at `β` is the residue at the normalized place over `β`. This is the identity
   `φ₀(r)·w₀ = −t^{D−B−2}·H` in Laurent series, by `recip_eval`, plus the agreements above.
2. The assembly of P4-S1 from `res_g_fin`, `res_inf` and the two specifications.
3. P4-S2 and P4-S3: their iffs, with the places from L2/L3 for the converse direction.
4. Pins, the mutation table, and P4-S1's `res_root_P'` corollary.

Estimate for the rest: 600–1,200 lines, so P4 totals about 2,600–3,200, below §2.24.4's 5,500–10,900. Most of the saving
came from GI's machinery (`placeOf`, `mem_range_of_embeddings`) and Mathlib's resultants.

#### 2.24.8 P4's top-level texts, pinned (2026-12-10)

These are P4-D0 (`gP`), D2–D5 with their helpers, P4-S1 (`res_root_P`, with `res_root_P'`), P4-S2, P4-S3 and P4-S4, as in
`Risch/AlgC/M4/P4/` (docstrings omitted).
- `~/scratch/adr62/lean/gen_p4.py` re-emits this block and pins it to the repo: `pin_def` for the definitions (`sPow`
  through its equation lemma), and `#same_type` and `#same_binders` for the theorems.
- `test_p4_statements.py` is its negative control.
- The definitions are the run's routing data. Every theorem holds for them as computed from `f` and `g`, with no
  witnesses (rule 9c).

**Results (2026-12-10).**
- `gen_p4.py` passes on this block: 27 `pin_def`, plus `#same_type` and `#same_binders` for each of the five theorems.
- `test_p4_statements.py` gives 29 of 29 cases ok, exit 0. The honest block and a whitespace-only change pass. All 27
  perturbations fail at elaboration or at a pin, none at parsing:
  - 21 in the definitions: each helper, the precision, the signs, the sizes, the degrees, the two routing tests;
  - 6 in the statements: S1's `m ≥ 0`, S1's residues without `m` or `e`, S2 with `RationalResidues`, S3 without
    `den ≠ 0`, S4's hypothesis weakened.

**Mutation table (checklist item 8).** The spec is `~/scratch/adr62/p4/mutants.json`: the draft is `InfSer` and
`ResPoly`, the tests are `Test/Adr62P4Tests.lean`, and 16 proofs are `sorry`'d. Command:
`scripts/mutate_common.py … --root ~/scratch/wt-adr62 --memory-max 16384 --strict-listings`. It exits 0, with 26 caught
and 2 equivalent.
- **R15** (`Ṽ` not reversed) survived the first run, because every test had precision `K = 0`. It is now caught by a
  new guard: `x²y/(x − 2)` on the Fermat cubic has `K = 3` and a non-palindromic `V`, and its residue at infinity is
  `−(23/3)β`, checked in sympy (`~/scratch/adr62/p4/res_check2.py`). The guard has a wrong-value control next to it.
- **R18** (`a = G·t` without `mod V`) is equivalent. `R_fin = Res_x(V, ·)` reads `a` only at the roots of `V`.
- **R21** (the inner resultant at sizes `(n, n)`) is equivalent. `F` is monic, so `resultant_eq_prod_eval` gives the
  same `∏ g(β)` for every size bound.

```lean
namespace Risch.AlgC.M4.P4

open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3
open scoped Differential

def gP (inp : AlgInput) : BElt := ⟨yreduce inp.C.n inp.C.low inp.num, inp.den⟩

def amod (C : Curve) (p : PQ) : PQ := p % topB C

def sMul (C : Curve) (K : ℕ) (a b : List PQ) : List PQ :=
  (List.range (K + 1)).map fun m => amod C (((List.range (m + 1)).map fun i => lget a i * lget b (m - i)).sum)

def sAdd (K : ℕ) (a b : List PQ) : List PQ := (List.range (K + 1)).map fun m => lget a m + lget b m

def polySer (p : PQ) : List PQ := (List.range (p.natDegree + 1)).map fun j => pC (p.coeff j)

def ftil (C : Curve) (j : ℕ) : PQ := if j = C.n then 1 else lget C.atInf.low j

def fEval (C : Curve) (K : ℕ) (Y : List PQ) : List PQ :=
  (List.range (C.n + 1)).reverse.foldl (fun acc j => sAdd K (sMul C K acc Y) (polySer (ftil C j))) []

def dInv (C : Curve) : PQ := (CPolynomial.normXgcd (topB C) (CPolynomial.derivative (topB C))).2.2

def infSerP (C : Curve) (K : ℕ) : List PQ :=
  (List.range K).foldl (fun Y m => Y ++ [amod C (-(lget (fEval C K Y) (m + 1)) * dInv C)]) [amod C pX]

def sInv1 (K : ℕ) (a : List PQ) : List PQ :=
  (List.range K).foldl (fun v m =>
    v ++ [-(((List.range (m + 1)).map fun j => lget a (j + 1) * lget v (m - j)).sum)]) [1]

def sPow (C : Curve) (K : ℕ) (Y : List PQ) : ℕ → List PQ
  | 0 => [1]
  | k + 1 => sMul C K (sPow C K Y k) Y

def bndG (n : ℕ) (c : List PQ) : ℕ := ((List.range n).map fun k => (lget c k).natDegree + k).foldl max 0

def rhoP (C : Curve) (r : BElt) : PQ :=
  let B := bndG C.n r.c
  let D := r.d.natDegree
  if B + 1 < D then 0 else
  let K := B + 1 - D
  let Y := infSerP C K
  let P : ℕ → List PQ := fun k => (List.range (B - k + 1)).map fun j => pC ((lget r.c k).coeff (B - k - j))
  let Vr : List PQ := (List.range (D + 1)).map fun j => pC (r.d.coeff (D - j))
  let S := ((List.range C.n).map fun k => sMul C K (P k) (sPow C K Y k)).foldl (sAdd K) []
  let H := sMul C K S (sInv1 K Vr)
  amod C (-(lget H K))

def sylL (f g : List PQ) (m n : ℕ) : Mat :=
  (List.range (m + n)).map fun i => (List.range (m + n)).map fun j =>
    if j < m then (if j ≤ i ∧ i ≤ j + n then lget g (i - j) else 0)
    else (if j - m ≤ i ∧ i ≤ j - m + m then lget f (i - (j - m)) else 0)

def resL (f g : List PQ) (m n : ℕ) : PQ := mdet (sylL f g m n) (m + n)

def coeffL (p : PQ) : List PQ := (List.range (p.natDegree + 1)).map fun j => pC (p.coeff j)

def aCoords (n : ℕ) (r : BElt) (t : PQ) : List PQ := (List.range n).map fun k => (lget r.c k * t) % r.d

def zMinus (n : ℕ) (a : List PQ) (z : ℚ) : List PQ :=
  (List.range n).map fun k => (if k = 0 then pC z else 0) - lget a k

def rFinAt (C : Curve) (V : PQ) (a : List PQ) (z : ℚ) : ℚ :=
  let N := resL (fList C) (zMinus C.n a z) C.n (C.n - 1)
  (resL (coeffL V) (coeffL N) V.natDegree N.natDegree).coeff 0

def interpMonic (D : ℕ) (val : ℚ → ℚ) : PQ :=
  pX ^ D + CPolynomial.CLagrange.interpolate (Finset.range D) (fun i : ℕ => (i : ℚ))
    (fun i => val (i : ℚ) - (i : ℚ) ^ D)

def resFinP (inp : AlgInput) : PQ :=
  let hw := hermP inp.C (gP inp)
  let V := hw.r.d
  let a := aCoords inp.C.n hw.r hw.t
  interpMonic (inp.C.n * V.natDegree) (rFinAt inp.C V a)

def resInfP (inp : AlgInput) : PQ :=
  let ρ := rhoP inp.C (hermP inp.C (gP inp)).r
  interpMonic inp.C.n fun z =>
    (resL (coeffL (topB inp.C)) (coeffL (pC z - ρ)) inp.C.n (inp.C.n - 1)).coeff 0

def resZeroP (inp : AlgInput) : Bool := Risch.AlgC.M1.isMonoZ (resFinP inp) && Risch.AlgC.M1.isMonoZ (resInfP inp)

def resRatP (inp : AlgInput) : Bool :=
  (factorQ (resFinP inp)).all (fun fe => fe.1.natDegree == 1) &&
    (factorQ (resInfP inp)).all fun fe => fe.1.natDegree == 1

section S1

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

local notation "Cc" => HahnSeries.C (Γ := ℤ) (R := Ck)
local notation "tp" => CompPoly.CPolynomial.toPoly

noncomputable def aEvalP (inp : AlgInput) (α β : Ck) : Ck :=
  aEval inp.C.n (aCoords inp.C.n (hermP inp.C (gP inp)).r (hermP inp.C (gP inp)).t) α β

noncomputable def rhoEvP (inp : AlgInput) (β : Ck) : Ck := evB β (rhoP inp.C (hermP inp.C (gP inp)).r)

theorem res_root_P (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ((0 : WithTop ℤ) ≤ (p.φ R.x).orderTop →
      ∃ m : ℤ, 1 ≤ m ∧ (p.φ R.x - Cc ((p.φ R.x).coeff 0)).orderTop = (m : WithTop ℤ) ∧
        (p.res R.gVal = 0 ∨
          (((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) = 0 ∧
            p.res R.gVal = (m : Ck) * aEvalP inp ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) ∧
            cval (aEvalP inp ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0)) (resFinP inp) = 0))) ∧
    (∀ e : ℤ, 0 < e → (p.φ R.x).orderTop = ((-e : ℤ) : WithTop ℤ) →
      ∃ β : Ck, ((topF inp.C.n inp.C.toPoly).map (algebraMap ℚ Ck)).IsRoot β ∧
        p.res R.gVal = (e : Ck) * rhoEvP inp β ∧ cval (rhoEvP inp β) (resInfP inp) = 0) := by
  sorry

theorem res_root_P' (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    ∃ (m : ℤ) (z : Ck), 1 ≤ m ∧ p.res R.gVal = (m : Ck) * z ∧
      (z = 0 ∨ cval z (resFinP inp) = 0 ∨ cval z (resInfP inp) = 0) := by
  sorry

end S1

theorem resZeroP_iff (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0) :
    resZeroP inp = true ↔ ResidueFree inp := by
  sorry

theorem resRatP_iff (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0) :
    resRatP inp = true ↔ RationalResidues inp := by
  sorry

theorem elementary_iff_of_residueFree_P {inp : AlgInput} (hC : ClassP inp.C)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (h0 : ∀ p : DPlace Ck L, p.res R.gVal = 0) :
    Risch.HasElementaryIntegralAnyConstants L R.gVal ↔ ∃ v : L, v′ = R.gVal := by
  sorry

end Risch.AlgC.M4.P4
```

### 2.25 P5: the residue-free path and the partial gate (design, 2026-12-10; signed off 2026-12-10)

> P5 design signed off: decisions 1–5 as recommended; P5-S1–S3 signed off. One condition: in §2.25, derive the degree
> bound K at infinity explicitly from r's pole orders (w's pole order is ρ + 1 where r has a pole of order ρ, since x
> has a simple pole at each infinite place), and show the K used is at least that, so the monomial set provably
> contains every antiderivative. Add a test whose antiderivative has the largest allowed degree. Proofs riskiest first
> (P5-L1: the realization's L as the curve's function field over Ck, so normal_main applies). Checkpoint at 2,000
> lines, trigger at 7,000; report at the checkpoint without waiting. (the lead, 2026-12-10)

The condition is answered in (d′) below. The test is in §2.25.3.

> Gate P4 on its own once P3's gate has merged (don't batch with P5). Meanwhile draft P5's design (L(D∞) bound and
> linear system, run body and scope, residue-free path, partial gate S₄⁰) and stop for sign-off. (the lead, 2026-12-10)

P5 decides `∫ g dx` for residue-free class P inputs, and closes the partial gate with `CompleteOn2 S₄⁰ integrateM40`.
`S₄⁰` is a partial-gate scope, not milestone 4's claim (§2.24, decision 3′'s note).

**What P5 can reuse.** A read-only inventory (2026-12-10) found:
- GI-S5's bound (`antideriv_bound`) needs `checkCurveG`'s full certificates, which have no producer on P (§2.24).
- Milestones 1 and 3 avoid `checkCurveG` with their own bound (`bound_gcertOf3S`, through the Hess loop `g1Loop`,
  whose bounds read `superF`) and their own iff (`linOf_iff₀`, `linOf_iff₀3S`).
- No realization-level "no finite poles ⇒ polynomial coordinates" lemma exists except per class (`coord_poly`,
  `coord_poly3`).
- `normal_main` (`M4/Normality.lean`) holds over any field `K` of characteristic 0: on a smooth curve the power basis is
  an integral basis.
- `Risch.Linear.solveF` and `solve_spec` are generic.

On P none of milestone 3's `L(D)` machinery is needed:
- the power basis is integral at finite places (`normal_main`);
- infinity is transversal, so `L(K·H)` is spanned by the monomials `xⁱyʲ`, `i + j ≤ K` (shown below, without the Hess
  loop).

#### 2.25.1 The mathematics

The setting: `g = h′ + r` with `r = G/V` (`hermP` on `gP`, P3-S2), and residue-free, i.e. `resZeroP = true`, which by
P4-S2 is `ResidueFree`. By P4-S4, `g` has an elementary integral iff `∃ w ∈ L, w′ = r`.

**(a) `r dx` is regular at every finite place.**
- At a `DPlace` with `ord φ(x) ≥ 0` and `V(α) ≠ 0`, `φ(r)` is regular.
- If `V(α) = 0`, then `φ(r)·w = h·ld(s)/s`, with `s = φ(x) − α` and `h(0) = a(α, β)` (§2.24.1a). Residue-free makes
  `m·a(α, β) = 0`, so `a(α, β) = 0`, so `h` has order `≥ 1`, and the product has order `≥ 0`.

**(b) An antiderivative has no finite poles.** If `w′ = r` and `φ(w)` had order `−m < 0`, then `ld φ(w) = φ(r)·φ(x)′`
would have order `−m − 1 ≤ −2` (characteristic 0). That contradicts (a).

**(c) Finite integrality, P5-L1.** An element of `L` with order `≥ 0` at every finite `DPlace` is
`Σ_{k<n} bₖ(x)·yᵏ` with `bₖ ∈ Ck[x]`.
- It is integral over `Ck[x]`: the coefficients of its minimal polynomial over `Ck(x)` are pole-free at every
  `α ∈ Ck`. This uses the `n` embeddings over each `α` (L2's `embOver_fin`), as in GI's `mem_range_of_embeddings`,
  restricted to finite `α`.
- It is in `Ck[x][y]` by `normal_main` at `K = Ck`, applied to the curve over `Ck`. Smoothness over `AlgebraicClosure Ck`
  is `smoothProjP_any` (L1).
- That needs the realization's `L` identified with `FF` of the base-changed curve. This is the riskiest piece of P5.

**(d) The pole order at infinity.**
- At a normalized place at infinity (`x ↦ t⁻¹`, `e = 1`), `ord φ(r) ≥ −(B − D)`, with `B = max_k(deg Gₖ + k)` and
  `D = deg V` as in `rhoP`. So `ord(r dx) ≥ −(B − D) − 2`.
- If `w′ = r` and `w` has a pole of order `m ≥ 1` there, then `d w` has a pole of order `m + 1`. So
  `m ≤ K := max(0, B + 1 − D)`, the same `K` as `rhoP`'s precision.

**(d′) `K` from `r`'s pole orders (the lead's condition).** Fix a normalized place at infinity, with parameter `t`,
`x = t⁻¹` and `y = t⁻¹·Y(t)`, where `Y(0) = β` is a root of `topF`. Write `ρ` for the pole order of `r` there:
`ord_t φ(r) = −ρ`.
1. **`w`'s pole order is `ρ + 1`.** `x` has a simple pole, so `dx = −t⁻²dt` and `ord(r dx) = −ρ − 2`. Suppose
   `w′ = r` and `w` has a pole of order `m ≥ 1`. Then `dw/dt` has order `−m − 1` (characteristic 0), and `dw = r dx`, so
   `m = ρ + 1`. If `ρ + 1 ≤ 0`, then `w` has no pole there: a pole would force `m = ρ + 1 ≥ 1`. So in all cases
   `m ≤ max(0, ρ + 1)`.
2. **`ρ ≤ B − D`.**
   - `r = (Σ_{k<n} Gₖ(x)yᵏ)/V(x)` with `D = deg V` and `B = max_k(deg Gₖ + k)`, which is `rhoP`'s `bndG`.
   - At the place: `ord x = −1`, and `ord y ≥ −1` (it is `−1` when `β ≠ 0`, and `≥ 0` when `β = 0`). So
     `ord(Gₖ(x)yᵏ) ≥ −deg Gₖ − k ≥ −B`. Hence `ord(Σ_k Gₖ yᵏ) ≥ −B` and `ord V(x) = −D`.
   - So `ord r ≥ −B + D`, that is, `ρ ≤ B − D`.
3. **Hence `m ≤ max(0, B − D + 1) = K`** at every place at infinity. This is exactly the `K` the run uses, read from
   `hermP`'s `r` by `bndG` and `natDegree` as in `rhoP`. The bound is reached when the leading terms do not cancel, and
   the test below reaches it.
4. **With (e), every antiderivative `w` lies in `Ck + span{xⁱyʲ : j < n, i + j ≤ K}`.**
   - (b) gives no finite poles.
   - P5-L1 gives polynomial coordinates `bₖ`.
   - Step 3 gives pole order `≤ K` at all `n` places at infinity.
   - P5-L2 gives `deg bₖ + k ≤ K`.

   The constants are the monomial `(0, 0)`, which is in the set because `K ≥ 0`. So the monomial set provably contains
   every antiderivative.

**(e) The degree bound, P5-L2.**
- Suppose `w = Σ_{k<n} bₖ(x)yᵏ` has order `≥ −K` at the `n` normalized places at infinity. Then
  `deg bₖ + k ≤ K` for every `k`.
- Proof: let `N = max_k(deg bₖ + k)`, and suppose `N > K`. At the place over `β`, `w·x^{−N} → Σ_{k ∈ J} lc(bₖ)·βᵏ`,
  where `J` is the set of indices attaining `N`. The bound forces this limit to be `0` for all `n` distinct roots `β` of
  `topF` (H2). A nonzero polynomial of degree `< n` cannot vanish at `n` points, so every `lc(bₖ)` with `k ∈ J` is `0`.
  That is a contradiction.
- This is the classical `L(K·H) = {polynomials of degree ≤ K}` for a transversal plane curve, proved here elementarily
  from the branches of L3.

**(f) The linear system.**
- Unknowns: `c_{ij} ∈ Ck` for `j < n`, `i + j ≤ K`.
- Equation: `(Σ c_{ij} xⁱyʲ)′ = r`.
- Multiplying by `E·V`, with `E` and `M` from `derivP` (P3-S1, `E·(yʲ)′ = Σₗ M_{jl} yˡ`), gives
  `Σ c_{ij}·[E·V·(xⁱyʲ)′]ₖ = E·Gₖ` coordinatewise in `Ck[x]`. The coordinates are unique by the independence of
  `1, …, yⁿ⁻¹` (`[L : Ck(x)] = n`, L1).
- Comparing coefficients in `x` gives a linear system over `ℚ`.
- A solution over `ℚ` solves it over `Ck`. If the system has a solution over `Ck`, it has one over `ℚ`: `solveF`
  returns either a solution or an inconsistency vector over `ℚ`, and the vector excludes solutions over every `Ck`.

**(g) The answer.**
- **`.sol c`:** `integral` with `v = h + Σ c_{ij}xⁱyʲ` and no log blocks.
- **`.incons λ`:** `notElementary`. By (b)–(e), any `w` with `w′ = r` is `a + Σ c_{ij}xⁱyʲ` with `c ∈ Ck`, and `λ`
  excludes that. So `¬∃ w, w′ = r`, and then `¬ elementary` by P4-S4.

#### 2.25.2 Definitions and statements

| # | name | what |
|---|---|---|
| P5-D1 | `monP (n K) : List (ℕ × ℕ)` | the monomials `(i, j)`, `j < n`, `i + j ≤ K` |
| P5-D2 | `linColsP inp`, `linRhsP inp` | the columns `[E·V·(xⁱyʲ)′]` and the right-hand side `E·G`, by coordinates (`derivP`, `hermP`, `dcoord`-style), with `K = max(0, B + 1 − D)` from `hermP`'s `r` |
| P5-D3 | `linP inp : LinW` | `solveF` on the coefficient matrix over `ℚ` (as M1's `linOf`, generic in the columns) |
| P5-D4 | `antiP inp cs : AElt` | `v = h + Σ cᵢⱼ xⁱyʲ` as an `AElt` (as M1's `antiderOf`) |
| P5-D5 | `residueFreeP inp : AlgResult2 inp` | `.sol cs ↦ .integral ⟨antiP inp cs, []⟩`, `.incons _ ↦ .notElementary` |
| P5-D6 | `S40 inp : Prop` | `S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0 ∧ ResidueFree inp)`, a **partial-gate scope** |
| P5-D7 | `integrateM40 inp` | `if classPB inp.C && inp.den != 0 && resZeroP inp then residueFreeP inp else integrateM3 inp` |

| # | name | statement |
|---|---|---|
| P5-L1 | `coord_poly_P` | `ClassP inp.C →` in every realization, `z` with order `≥ 0` at every finite `DPlace` is `Σ_{k<n} aeval x (bₖ)·yᵏ`, `bₖ ∈ Ck[X]` |
| P5-L2 | `deg_bound_P` | `ClassP inp.C →` `z = Σ aeval x (bₖ)·yᵏ` with order `≥ −K` at the `n` normalized places over `∞` `→ ∀ k, deg bₖ + k ≤ K` |
| P5-S1 | `antideriv_P` | `ClassP inp.C → inp.den ≠ 0 → ResidueFree inp →` in every realization, `w′ = r → ∃ a (c : ℕ × ℕ → Ck), w = a + Σ_{(i,j) ∈ monP n K} c(i,j)·xⁱyʲ` |
| P5-S2 | `linP_iff` | `ClassP inp.C → inp.den ≠ 0 → ResidueFree inp →` in every realization, `(∃ cs, linP inp = .sol cs) ↔ ∃ w : L, w′ = R.gVal` (as `linOf_iff₀`) |
| P5-S3 | `completeOn_M40` | `CompleteOn2 S40 integrateM40` |
| P5-S0 | `exists_algReal_P` (P4, proved) | non-vacuity on the class P part of `S₄⁰` |

`integrateM40`'s dispatch puts class P first. So `integrateM3` is reached only off the class P residue-free part, and
its refusals keep their meaning:
- `.outOfScope` from `integrateM3` means `¬S₃`. With the guard false, it means `¬S₄⁰`.
- `.zeroDenominator` means `den = 0`.
- Inputs in both `S₃` and the class P residue-free part (for example the Fermat cubic) take the class P path. That path
  is sound and total, so `completeOn_M3` is used only through `integrateM3`'s own fields.
- Class P inputs are valid (`AlgInput.Valid`): the curve is valid, `F` is irreducible over `ℚ(x)`
  (`irreducible_toPolyK`), and `den ≠ 0`. So `refused_of_invalid` never meets the class P path.

#### 2.25.3 Checklist items

- **Rule 9c.** P5 has no witnesses:
  - the system is computed from `f`, `g` and `hermP`'s output, which `checkHerm` checks;
  - `solveF`'s output is checked by `solve_spec` inside the proofs;
  - `K` is computed from `r`.
- **Degenerate settings** (each a `#guard` or a proved instance):
  - `g = 0`;
  - `g` an exact derivative of a polynomial (`h = 0`, `r = g`, `K ≥ 1`);
  - `K = 0` (`r dx` regular at infinity: only constants, so `notElementary` unless `r = 0`);
  - `n = 3` with a first-kind `r` (`dx/F_y`: `notElementary`);
  - a ramified finite pole that cancels;
  - an input in both `S₃` and the class P part (the Fermat cubic);
  - `den = 0`, which is refused by `integrateM3`'s branch.
- **The largest allowed degree (the lead's condition).** On the Fermat cubic, `g = (xy)′ = y·(2x³ − 1)/(x³ − 1)`
  (`y′ = x²y/(x³ − 1)`).
  - Hermite leaves `r = g`: `V = x³ − 1`, `D = 3`, `G₁ = 2x³ − 1`, `B = 3 + 1 = 4`, so `K = B + 1 − D = 2`.
  - The antiderivative `xy` has `i + j = 2 = K`, the largest allowed degree.
  - A guard checks `K = 2`, the answer `integral`, and the antiderivative's coordinates.
  - A control removes the monomials of degree `K` from the candidate space and shows that the system then becomes
    inconsistent.
- **Honest-input controls:**
  - `∫ y′ = y` and `∫ (x·y)′` on the Fermat cubic and on `y³ + xy + x³ − 1` give `integral`;
  - `∫ dx/y²` (`= 3·dx/F_y`, first kind) gives `notElementary`;
  - an `S₃` input not in class P is unchanged from milestone 3.
- **Oracles:** numeric differentiation of each `integral` answer (as P3), and FriCAS on the cubic (§2.9: it answers
  `∫ −3x²/(3y² + 1) = y`, and leaves `∫ dx/(3y² + 1)` unevaluated).
- **Path coverage:** class P residue-free inputs take `classPB → resZeroP → hermP → linP`. The end-to-end test is
  `∫ y′` on the non-vacuity cubic `C0`.
- **Failure sites:**
  - `linP` gives `.sol` but the antiderivative is wrong: excluded by (f)'s exact identity.
  - `.incons` on an elementary input: excluded by P5-S1 and P5-L1/L2.
  - A refusal on `S₄⁰`: excluded by the dispatch and P4-S2.

#### 2.25.4 Estimate

| piece | lines |
|---|---|
| (a), (b): regularity of `r dx` and of the antiderivative at finite places | 300–600 |
| P5-L1 (finite integrality: embeddings, then `normal_main` over `Ck` with the base change) | 600–1,500 |
| (d) and P5-L2 (the pole order and the degree bound at infinity) | 400–800 |
| P5-D1–D4, (f) and P5-S2 (the system's soundness and completeness) | 600–1,200 |
| P5-D5–D7, P5-S3 (`CompleteOn2`), tests, pins, mutation table | 500–1,000 |
| **Total** | **2,400–5,100** |

This is close to the scoping report's P5 row (1,000–3,000, "the Hess loop on P, `L(D∞)`, reduced representatives"),
with the run body and the partial gate moved in from P4 (decision 1 of §2.24.5).

#### 2.25.5 Decisions for the lead

1. **The candidate space `{xⁱyʲ : i + j ≤ K}`** (recommended). It is the monomial basis of `L(K·H)`, proved
   elementarily by P5-L2. There is no Hess loop and no `L(D)` certificate on P, because the power basis is integral and
   infinity is transversal. The alternative is to re-source milestone 3's `g1Loop`. That needs new bounds in place of
   `superF`'s, and buys nothing on P.
2. **Finite integrality through `normal_main`** (recommended), transported to realizations over `Ck` by the base change
   of the curve. The alternative is a direct trace and discriminant argument in the realization. It would duplicate
   `normal_main`'s smoothness work.
3. **The dispatch: class P residue-free first, else `integrateM3`** (recommended). The alternative is `integrateM3`
   first. Its `.outOfScope` on an input that is both cyclic and class P residue-free would then break
   `refused_meaning` for `S₄⁰`.
4. **The names `S40`, `integrateM40`, `completeOn_M40`** for the partial gate. They are replaced by `S4`/`integrateM4`
   after P7.
5. **A new, small linear system over `solveF`** (P5-D2/D3), not M1's `GCert`/`checkLinG`, whose columns are tied to
   `wElt` and the `L(D)` certificate.

#### 2.25.6 Status (2026-12-10)

All of P5's statements are proved on `adr62-m4`, with the standard axioms only. That is about 1,300 lines in
`Risch/AlgC/M4/P5/`, below the 2,000-line checkpoint.

| # | Lean | file | how |
|---|---|---|---|
| P5-L1 | `coord_poly_P` | `Coord.lean` | `integral_of_orders_P` (integral over `Ck[x]`, from the embeddings over every `α`, L2); the realization's `L` is `FF` of `inp.C.baseChange Ck` (`AdjoinRoot.lift`, onto by `R.gen`; irreducible by L1, smooth over `AlgebraicClosure Ck` by `smoothProjP_any`), so `normal_main` applies |
| (a), (b) | `nn_fin_r`, `nn_of_deriv` | `Orders.lean` | `G(α, β) = 0` where `V(α) = 0` (zero residue, `res_g_fin`), `V` separable; `ord(ld f) = ord f − 1` |
| (d′) | `nn_rL_inf`, `nn_anti_inf` | `Inf.lean` | `t^{B−D}·φ(r)` is a power series (`term_inf`, `Ṽ(0) = 1`); then `m ≤ max(0, ρ + 1) ≤ K` |
| P5-L2 | `deg_bound_P` (`deg_step`) | `Inf.lean` | the top-degree polynomial `Σ lc·βᵏ` vanishes at the `n` roots of `topF`; descending induction from `K + n + Σ deg bₖ` |
| P5-S1 | `antideriv_P` | `Anti.lean` | (a), (b), L1, (d′), L2; `c(i, j) = coeff_i(b_j)` |
| P5-S2 | `linP_iff` | `Lin.lean`, `LinIff.lean` | `sys_iff` (the system ⟺ the coordinate identities over any field of characteristic 0), `col_identity` (from `derivP`'s check), `coord_unique_P`, `wsum_iff`; the `.incons` vector, mapped to `Ck`, excludes S1's solution |
| P5-S3 | `completeOn_M40` | `Run.lean` | `residueFreeP_holds` (`.sol` by `eval_antiP` and `gVal_herm`; `.incons` by S2 and P4-S4), `guard_iff` (P4-S2), `valid_of_classP`, and `completeOn_M3` off the guard |

Two changes from §2.25.2's text, neither a change of statement:
- **P5-L2's conclusion** is stated by coefficients: `∀ k i, K < i + k → coeff_i(b_k) = 0`. This is `deg bₖ + k ≤ K`
  without the `natDegree 0` special case.
- **P5-S1's `r`** is `rL inp R`: `hermP`'s `r` evaluated in the realization (`gVal_herm`'s second term).

**Tests** (`Test/Adr62P5Tests.lean`, 15 s; peak 5.4 GB under the harness): every item of §2.25.3's degenerate and largest-degree lists.
- The largest allowed degree: `(xy)′` on the Fermat cubic gives `B = 4`, `D = 3`, `K = 2`. The solution is the
  monomial `(1, 1)`, and `antiP`'s coordinates are `(0, h_d·x, 0)`.
- **Control:** the system on the monomials of degree `≤ K − 1` (three columns) is inconsistent.
- `y′` gives `K = 1`, the monomial `(0, 1)`.
- `g = 0`.
- `(x²)′` gives `K = 2`, the monomial `(2, 0)`.
- `dx/y²` gives `K = 0`, `.incons` and `notElementary`.
- `(y²/(x − 1))′`, a pole at the ramified point that Hermite absorbs, gives `r = 0` and `integral`.
- `den = 0` gives `zeroDenominator`.
- Routing: `1/x` is not residue-free and gets a log block from `integrateM3`; `n = 2` is not class P.
- `colP` on `y³ + xy + x³ − 1`, whose `M` is not symmetric: the column of `(0, 1)` equals the coordinates of `E·y′`
  computed in sympy. This checks `colP` alone, not a run, so it avoids the performance item below.

**Mutation table (checklist item 8).** The spec is `~/scratch/adr62/p5/mutants.json`: the draft is the seven files of
`Risch/AlgC/M4/P5/`, the tests are `Test/Adr62P5Tests.lean`, and 45 proofs are `sorry`'d. Command:
`scripts/heavy_run.sh python3 scripts/mutate_common.py ~/scratch/adr62/p5/mutants.json --root ~/scratch/wt-adr62
--strict-listings` (memory cap 16384 MB per compile). It exits 0, with 21 caught and none equivalent:

```
Q1 monP: without the +1: 12 #guard failures -> caught
Q2 monP: drops the last y-power: 3 -> caught
Q3 kP: without the +1: 16 -> caught
Q4 colP: (xⁱ)′ without the power drop: 3 -> caught
Q5 colP: M transposed: 1 -> caught
Q6 colP: without V: 8 -> caught
Q7 colP: Kronecker reversed: 4 -> caught
Q8 colP: without E: 4 -> caught
Q9 linRhsP: without E: 8 -> caught
Q10 linP: the solution dropped: 4 -> caught
Q11 linP: sol and incons swapped: 10 -> caught
Q12 antiNsP: i for j: 2 -> caught
Q13 antiNsP: without h: 1 -> caught
Q14 antiNsP: power j for i: 1 -> caught
Q15 antiNsP: without h_d: 2 -> caught
Q16 antiP: denominator 1: 1 -> caught
Q17 residueFreeP: incons refused: 1 -> caught
Q18 residueFreeP: incons integral: 1 -> caught
Q19 integrateM40: guard without resZeroP: 1 -> caught
Q20 integrateM40: guard without den: 1 -> caught
Q21 integrateM40: branches swapped: 8 -> caught
summary: 21 caught, 0 equivalent, 0 unexplained survivors
```

The first run (exit 1) had three survivors. Each is now caught by a new guard:
- **Q5** (`M` transposed) survived because every tested curve was `yⁿ = f(x)`, where `M` is diagonal. It is caught
  by the `colP` guard on `y³ + xy + x³ − 1` (sympy: `E·y′ = −6x(x³ + 1) + x²(27x³ − 25)y − 9(x³ + 1)y²`).
- **Q16** (`antiP`'s denominator `1`) survived because the guards checked only the numerators. It is caught by
  `(antiP iRam [0]).den = h_d`, where `deg h_d ≥ 1`.
- **Q19** (the guard without `resZeroP`) survived because `1/x` was checked only at the guard, not through the run.
  It is caught by the honest control `∫ dx/x`: the run must answer with a log block. Under the mutant the class P
  branch answers `notElementary`.

**Performance item (as P4's nested-Sylvester note).** On `y³ + xy + x³ − 1` with the degree-6 denominators of `y′`
and `(xy)′`, the interpreted run did not finish in 900 s (probe, 2026-12-10). The non-vacuity cubic `C0` takes 0.8 s
(`∫ y′ = y`, in the tests). The slow inputs are not in the test file. Measuring which stage is slow is the
performance item noted at P4-D2.

**Stage timings** (2026-12-10, interpreted `#eval`, measured while a gate was running, so coarse; files
`~/scratch/adr62/p5/perf/`). The input is `∫ y′` on `y³ + xy + x³ − 1`, with `E = 27x⁶ − 50x³ + 27`:

| stage | time |
|---|---|
| `hermP` | 3 s (`deg r_d = 6`) |
| `linP` | 5 s (`sol [0, 0, 1]`, the right answer) |
| `resZeroP` | did not finish in 600 s |

So the slow stage is P4's residue test (`resZeroP`'s nested resultants), not P5's system.

#### 2.25.7 Pinned statements (P5-D1–D7, P5-L1, L2, S1–S3)

Machine-checked against the repo by `~/scratch/adr62/lean/gen_p5.py` (each definition by `pin_def`, each theorem by
`#same_type` and `#same_binders`); negative control `test_p5_statements.py`.

```lean
namespace Risch.AlgC.M4.P5

open CompPoly Risch.GC Risch.GCInt Risch.Hyp Risch.Hyp.Laurent Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P3 Risch.AlgC.M4.P4
open Polynomial
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

def kP (inp : AlgInput) : ℕ :=
  bndG inp.C.n (hermP inp.C (gP inp)).r.c + 1 - (hermP inp.C (gP inp)).r.d.natDegree

def monP (n K : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun j => (List.range (K + 1 - j)).map fun i => (i, j)

def colP (n : ℕ) (V : PQ) (D : DerivW) (ij : ℕ × ℕ) : List PQ :=
  (List.range n).map fun l =>
    V * (pC (ij.1 : ℚ) * pX ^ (ij.1 - 1) * D.E * (if l = ij.2 then 1 else 0) + pX ^ ij.1 * mget D.M ij.2 l)

def linColsP (inp : AlgInput) : List (List PQ) :=
  (monP inp.C.n (kP inp)).map (colP inp.C.n (hermP inp.C (gP inp)).r.d (derivP inp.C))

def linRhsP (inp : AlgInput) : List PQ :=
  (List.range inp.C.n).map fun l => (derivP inp.C).E * lget (hermP inp.C (gP inp)).r.c l

def linP (inp : AlgInput) : LinW :=
  let n := inp.C.n
  let cols := linColsP inp
  let rhs := linRhsP inp
  let M := linBound cols rhs
  match Risch.Linear.solveF (n * M) cols.length (linMat n M cols) (linVec n M rhs) with
  | .inl x => .sol ((List.finRange cols.length).map x)
  | .inr y => .incons ((List.range n).map fun k => (List.range M).map fun m =>
      if h : k < n ∧ m < M then y (finProdFinEquiv (⟨k, h.1⟩, ⟨m, h.2⟩)) else 0)

def antiNsP (inp : AlgInput) (cs : List ℚ) (k : ℕ) : PQ :=
  lget (hermP inp.C (gP inp)).h.c k + (hermP inp.C (gP inp)).h.d *
    ((List.range (monP inp.C.n (kP inp)).length).map fun t =>
      if ((monP inp.C.n (kP inp)).getD t (0, 0)).2 = k then
        pC (cs.getD t 0) * pX ^ ((monP inp.C.n (kP inp)).getD t (0, 0)).1 else 0).sum

def antiP (inp : AlgInput) (cs : List ℚ) : AElt :=
  ⟨(List.range inp.C.n).map fun k => aeltPoly (antiNsP inp cs k), aeltPoly (hermP inp.C (gP inp)).h.d⟩

def residueFreeP (inp : AlgInput) : AlgResult2 inp :=
  match linP inp with
  | .sol cs => .integral ⟨antiP inp cs, []⟩
  | .incons _ => .notElementary

def S40 (inp : AlgInput) : Prop := Risch.AlgC.M3.S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0 ∧ ResidueFree inp)

def integrateM40 (inp : AlgInput) : AlgResult2 inp :=
  if classPB inp.C && inp.den != 0 && resZeroP inp then residueFreeP inp else Risch.AlgC.M3.integrateM3 inp

section Real

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)

local notation "ι" => algebraMap Ck[X] (RatFunc Ck)

noncomputable def rL (inp : AlgInput) (R : AlgReal inp Ck L) : L :=
  (∑ k ∈ Finset.range inp.C.n, R.ψ (ι ((tp (lget (hermP inp.C (gP inp)).r.c k)).map (algebraMap ℚ Ck))) * R.y ^ k) /
    R.ψ (ι ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)))

theorem coord_poly_P (hC : ClassP inp.C) (z : L)
    (hz : ∀ p : DPlace Ck L, (0 : WithTop ℤ) ≤ (p.φ R.x).orderTop → NN (p.φ z)) :
    ∃ b : Fin inp.C.n → Ck[X], z = ∑ k, aeval R.x (b k) * R.y ^ (k : ℕ) := by
  sorry

theorem deg_bound_P (hC : ClassP inp.C) (b : Fin inp.C.n → Ck[X]) (K : ℕ)
    (hz : ∀ q : DPlace Ck L, q.φ R.x = T⁻¹ →
      NN ((T : LaurentSeries Ck) ^ (K : ℤ) * q.φ (∑ k, aeval R.x (b k) * R.y ^ (k : ℕ)))) :
    ∀ (k : Fin inp.C.n) (i : ℕ), K < i + (k : ℕ) → (b k).coeff i = 0 := by
  sorry

theorem antideriv_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (hd : inp.den ≠ 0)
    (hrf : ResidueFree inp) (w : L) (hw : w′ = rL inp R) :
    ∃ (a : Ck) (c : ℕ × ℕ → Ck), w = algebraMap Ck L a +
      ((monP inp.C.n (kP inp)).map fun ij => algebraMap Ck L (c ij) * R.x ^ ij.1 * R.y ^ ij.2).sum := by
  sorry

theorem linP_iff (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrf : ResidueFree inp) :
    (∃ cs, linP inp = .sol cs) ↔ ∃ w : L, w′ = R.gVal := by
  sorry

end Real

theorem completeOn_M40 : CompleteOn2 S40 integrateM40 := by
  sorry

end Risch.AlgC.M4.P5
```

### 2.26 `resZeroP`'s speed: diagnosis and fix (2026-12-10; signed off and built 2026-12-10)

The lead (2026-12-10): diagnose first, time-boxed to about half a day; propose a fix as a new definition proved equal
(`csimp`) or equivalent (iff) to the signed one, with an estimate; stop for sign-off; then P6's design.

#### 2.26.1 Diagnosis

The input is `∫ y′` on `C5 : y³ + xy + x³ − 1`. It has `G = (−6x(x³ + 1), x²(27x³ − 25), −9(x³ + 1))` and
`V = E = 27x⁶ − 50x³ + 27`, so `deg V = 6`. Files: `~/scratch/adr62/p5/perf/`.

| quantity | value | cost |
|---|---|---|
| interpolation degree `D = n·deg V` | 18 points | cheap |
| inner `Res_y(F, z − a)`: Sylvester size `n + (n − 1)` | 5 | 120 Laplace terms over `ℚ[x]` at each point |
| `deg a` (coordinates) | 5, 0, 4 | — |
| `deg N = deg_x Res_y(F, z − a)` | 18 (sympy) | — |
| **outer `Res_x(V, N)`: Sylvester size `deg V + deg N`** | **24** | **Laplace expansion (`mdet` → `detAux`): ~24! terms** |
| coefficient growth | none that matters | sympy computes all of `R_fin = c·Z¹⁸` in 5 ms |

**Measurements.** All were taken on a quiet machine (load 0.2), under the gate lock with `timeout`:
- one value of the signed `rFinAt` (at `z = 0`) did not finish in 900 s (rc 124);
- `hermP` takes 3 s and `linP` 5 s (§2.25.6).

`detAux` expands along the first row and recurses on every entry, the zeros of the Sylvester matrix included. So its
cost is factorial in the size: 24! ≈ 6·10²³. The interpolation degree and the inner resultant are not the problem.
On the Fermat-cubic tests, `deg V ≤ 4` and `deg N` is small, so the outer size stays near 10.

**Prototype** (unproved, scratch only: `perf/gauss.lean`). The outer determinant is replaced by Gaussian elimination
over `ℚ`, with the first nonzero entry of column 0 as pivot. Results:
- it agrees with `resFinP` on `iRam`, `iInv` and `iXY` (`#eval`);
- it gives `resFinP iY5 = Z¹⁸`, as sympy does, and `resZeroP iY5 = true`;
- the whole file runs in 5 s including the import, against more than 900 s for one point before.

#### 2.26.2 Proposed fix (recommended): a Gaussian determinant for the outer resultant, by `csimp`

The definitions are executable helpers. No signed definition's text changes.
- **P4-D2a** `detQ : ℕ → List (List ℚ) → ℚ`:
  - `detQ 0 _ = 1`;
  - otherwise pivot on the first row `i` with a nonzero head, giving `(−1)ⁱ·p₀·detQ k red`;
  - `red` is the other rows in order, each with its head removed by `r ↦ r.tail − (r₀/p₀)·p.tail`;
  - if there is no pivot, the result is `0`.
- **P4-D2b** `sylQ` (the Sylvester matrix over `ℚ`) and `rFinAtQ C V a z`: `rFinAt` with the outer
  `(resL (coeffL V) (coeffL N) …).coeff 0` replaced by `detQ` of `sylQ`.
- **`@[csimp] theorem rFinAt_eq_rFinAtQ : @rFinAt = @rFinAtQ`.** Compiled code, `#eval` and `#guard` then use
  `rFinAtQ` inside `resFinP`, `resZeroP`, `resRatP`, `integrateM40` and later runs. Kernel proofs keep the signed
  `rFinAt`. Every P4/P5 statement and pin is unchanged.

**Proof plan.**
1. `detQ_eq`: if `A` has `n` rows of length `n`, then `detQ n A = (Matrix.of fun i j : Fin n => A[i][j]).det`. By
   induction on `n`:
   - `Matrix.det_updateRow_add_smul_self`, applied once per row `r ≠ i`, clears column 0 except the pivot.
   - `Matrix.det_succ_column_zero` then has one nonzero term, `(−1)ⁱ·p₀·det(submatrix i.succAbove Fin.succ)`.
   - That submatrix is `red`, because `eraseIdx` keeps the order that `succAbove` gives.
   - With no pivot, column 0 is zero and every term of the sum vanishes.
   - No row swaps are needed (`Matrix.det_swap` does not exist; `det_permute` is not needed).
2. Bridge: `(resL (coeffL V) (coeffL N) m k).coeff 0 = detQ (m + k) (sylQ …)`. This uses `toPoly_mdet` and
   `RingHom.map_det` with `Polynomial.constantCoeff` (all `#check`ed). The entries of `sylL (coeffL V) (coeffL N)`
   are constants.
3. `funext` gives the `csimp` lemma.

**Tests** (`Test/Adr62P4Speed.lean` or added to P5's tests):
- `#guard resZeroP iY5` and `#guard isIntegral (integrateM40 iY5)`, the end-to-end path test the performance item
  lacked, with a BUDGET entry;
- a negative control on `C5`: an integrand with a nonzero residue, `resZeroP = false`;
- `detQ` guards:
  - a matrix whose first-column pivot is not in row 0, which tests the sign;
  - a matrix whose first column is zero;
  - a singular matrix with a nonzero first column;
  - `1×1` and `0×0` matrices;
  - each against `mdet`, at sizes where Laplace is fast.
- Mutants for the harness: the sign `(−1)ⁱ` dropped; the pivot taken as row 0 always; `r₀/p₀` inverted; `red` built
  from all rows. Agreement guards that compare `rFinAt` with `rFinAtQ` at run time are vacuous after `csimp`, so
  the guards compare `detQ` with `mdet` directly. The `csimp` does not touch `mdet`.

**Estimate.**

| piece | lines |
|---|---|
| `detQ_eq` | 250–400 |
| the bridge and `csimp` | 80–150 |
| tests | 60–100 |
| **total** | **400–650** |

Riskiest first: `detQ_eq`'s reindexing (`eraseIdx` against `succAbove`). The trust base is unchanged.

#### 2.26.3 Alternative considered: nilpotency of `a` in `A = ℚ[x, y]/(V, F)` (declined for now, 2026-12-10)

`R_fin` is the characteristic polynomial of multiplication by `a` on `A`, which has dimension `D`. So residue-free
at finite places ⟺ `a` is nilpotent in `A` ⟺ `a^D ≡ 0 mod (V, F)`.
- On `iY5`, `a³² ≡ 0` in 11 ms (sympy). Here `a ≢ 0`: `V`'s roots are branch points, so `A` is not reduced, and the
  test must be nilpotency, not vanishing.
- **Pro:** the fastest test, with no resultants.
- **Con:** it replaces only `resZeroP`'s finite half. `resRatP` (`factorQ` of `R_fin`) still needs `resFinP`, so the
  slow determinant stays on the rational path.
- It is an iff, not a `csimp`, so `integrateM40`'s guard text would change, which needs sign-off.
- Its proof needs either "resultant = norm = characteristic polynomial" with Cayley–Hamilton, or the Nullstellensatz
  for `(V, F)` over `Ck` with the bound `a^D` from `dim A = D`. That is about 800–1,500 lines, and the bivariate
  `MvPolynomial` bridge is a risk.
- After §2.26.2, `resZeroP iY5` already runs in seconds. So this buys little until the rational path is fast too, and
  §2.26.2 makes that path fast as well.

#### 2.26.4 Remaining limits (recorded, not proposed)

- **The inner resultant stays Laplace over `ℚ[x]`**, of size `2n − 1`:
  - `n = 3` gives 5 (120 terms) and `n = 4` gives 7 (5,040);
  - `n = 5` gives 9 (362,880 polynomial products per point), which would become the next bottleneck.
  - A fix there would evaluate at `x` too (a bivariate interpolation) or use fraction-free elimination over `ℚ[x]`.
- `resInfP`'s resultant has size `2n − 1` over constants. It is fast for `n ≤ 4` and could use `detQ` by the same
  `csimp`, at about 30 extra lines.

**Likely route for the inner resultant at `n ≥ 5`** (the lead, at sign-off). Either:
- **Bareiss** (fraction-free elimination) over `ℚ[x]`. Exact division keeps the entries polynomial, at `O(k³)`
  polynomial operations. Its correctness proof needs Sylvester's identity, or the `detGE` proof over `ℚ(x)` plus the
  divisibility of the intermediate minors.
- **Or evaluation in `x` plus interpolation.** Evaluate `Res_y(F, z − a)` at `deg_x N + 1` rational points `x = ξ`,
  each a `detGE` over `ℚ`, then interpolate `N`. This needs a degree bound for `N` (`n·max deg aₖ` plus the degrees of
  `F`'s coefficients), and it reuses `detGE_eq` and `interpMonic`'s Lagrange lemmas.
- The second is the smaller proof. Both are left until a class P input with `n ≥ 5` is in a corpus.

#### 2.26.5 Sign-off and build (2026-12-10)

**Sign-off** (the lead, 2026-12-10): §2.26.2 is signed off, with the tests and mutants as listed. §2.26.3 is
declined for now. `detGE` and its correctness are to be stated over any field, so they can be reused. §2.26.4 should
note the likely route for the inner resultant at `n ≥ 5` (above). Then P6's design, and stop for sign-off.

**Built** (commit `ed743214`, standard axioms only):

| Lean | file | content |
|---|---|---|
| `detGE`, `detGE_eq` | `Risch/GC/DetGE.lean` | over any field `K` with `DecidableEq`: `detGE k L = det (toMatL k L)` for `k` rows of length `k`. Clear column `0` by `Matrix.det_eq_of_forall_row_eq_smul_add_const`, then `Matrix.det_succ_column_zero` has one term; the minor is the reduced list (`List.getElem_eraseIdx` against `Fin.succAbove`) |
| `resGE`, `resGE_eq` | same | `resGE p.coeff q.coeff m n = p.resultant q m n` (Mathlib's `sylvester`) |
| `rFinAtQ`, **`rFinAt_eq_rFinAtQ`** (`@[csimp]`) | `Risch/AlgC/M4/P4/ResPoly.lean` | by `resL_coeffL`, `resGE_eq` and `CPolynomial.coeff_toPoly` |

**Changes from §2.26.2**, none a change of statement:
- The name is **`detGE`**, not `detQ`, because `Risch.G5.detQ` (a Laplace determinant over `ℚ`) exists.
- The `csimp` lemma must come before `resFinP`, because the compiler applies it only to code compiled after it. So
  `toMat_sylL`, `toPoly_resL`, `toPolyY_coeffL` and `resL_coeffL` moved up in `ResPoly.lean`, ahead of `resFinP`. No
  definition's text changed. P4's and P5's pins (`gen_p4.py`, `gen_p5.py`) compile unchanged.
- **Not considered at the design (noted 2026-12-10, while adding the Mathlib-feedback entry).** The library already
  had an executable resultant proved equal to Mathlib's, `Risch.Poly.resultantMN` (by the remainder
  sequence, `toPoly_resultantMN`, ADR 0005). A `csimp` through it would also have served. `detGE` is kept: it is
  built, reusable, and wanted by G5 (known debt 19).
- **No BUDGET entry.** BUDGET lives in `scripts/run_tests.py`, which is trust-base. The default limit of 300 s per file
  bounds `Test/Adr62P4Speed.lean`, which takes 13 s.

**Tests** (`Test/Adr62P4Speed.lean`, 13 s):
- `detGE` against `Risch.G5.detQ`: a pivot in row 1 (the sign, `det = −3`), a 4×4 with its pivot in row 2, a zero
  first column, a singular matrix with a nonzero first column, a second-step pivot, sizes 1 and 0, and `ZMod 7`
  (`det = 4`, checked in sympy);
- `resGE` against `resL`'s outer resultant (`Res(x² − 1, x − 2) = 3`);
- **end to end on `y³ + xy + x³ − 1`:** `deg r_d = 6`, `resFinP iY5 = Z¹⁸`, `resZeroP iY5`, and `integrateM40` answers
  `integral`;
- **negative control:** `1/x` on the same curve is not residue-free.

**Timings.**

| input | before | after |
|---|---|---|
| one point of `rFinAt` | more than 900 s | — |
| the whole end-to-end file | — | 12–13 s, measured while another session's gate ran |

T8 binder scan: clean (`detGE_eq` and `resGE_eq` have no map binder; 1275 listed). `DetGE` is imported by
`Risch.lean` and `Test/Adr57K03Binders.lean`.

**Test files.** The `detGE`/`resGE` guards are in their own file, `Test/Adr62DetGE.lean` (3 s). It adds four
`resGE` values by sympy, covering both argument orders and unequal block sizes. The harness's first run stopped
with a spec error (exit 2, before any compile): `Adr62P4Speed.lean` imports `P5.Run`, which imports `DetGE`, so
inlining the draft would also import an unmutated copy (the harness's rule 10). The end-to-end test stays in
`Test/Adr62P4Speed.lean`.

**Mutation table (checklist item 8).**
- Spec: `~/scratch/adr62/p26/mutants.json`. The draft is `Risch/GC/DetGE.lean`, and the tests are
  `Test/Adr62DetGE.lean`.
- Command: `scripts/heavy_run.sh python3 scripts/mutate_common.py ~/scratch/adr62/p26/mutants.json --root
  ~/scratch/wt-adr62 --strict-listings`.
- Result: exit 0, 6 caught, 0 equivalent.
- The "other errors" are in `detGE_eq`'s proof, whose equations the harness keeps. Every mutant also fails
  `#guard`s.

```
proofs sorried (rule 12): 8; kept: ['detGE_eq (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.9 s, peak 4901 MB)
D1 detGE: sign (-1)^i dropped: 5 #guard failures, 1 other errors -> caught
D2 detGE: pivot always row 0: 8 #guard failures, 2 other errors -> caught
D3 elimRow: r0/p0 inverted: 9 #guard failures, 0 other errors -> caught
D4 detGE: red from all rows: 4 #guard failures, 1 other errors -> caught
D5 detGE: no pivot gives 1: 2 #guard failures, 1 other errors -> caught
D6 sylGE: g for f: 3 #guard failures, 0 other errors -> caught
summary: 6 caught, 0 equivalent, 0 unexplained survivors
```

### 2.27 P6: the reduction model, bases and the torsion search on class P (design draft for sign-off, 2026-12-10; no Lean)

The lead (2026-12-10): "Then P6's design, and stop for sign-off."

#### 2.27.1 What the rational path on P needs, and what exists

The rational-residue path is milestone 3's `ratBranch3`, re-sourced on P. An inventory of the library (2026-12-10,
read-only) gives its steps and what each needs.

| step | milestone 3 | on P |
|---|---|---|
| 1. the residue divisor `D` (support `WSupp`, `Mults`) | `resDivOf3` (Kummer places) | P4 gives the residues (`resFinP`, `resInfP`, `res_root_P`); **the support with place witnesses is new** |
| 2. bases and their facts (`SuppFacts`) | `powB`/`mcPow` (Kummer structure constants), `biInf`/`mcInf`; `checkSuppP3` reads `kumSqf` | **new**: P's structure constants, the basis at infinity, `span` from `normal_main` |
| 3. a prime `p` | `primeQ3` | `primeSearch_cofinite` (C2, proved) gives the conditions; the run's search is new |
| 4. the order `N` of `D̄` in `Pic⁰(C̄)` | `ordRedK3` (`solvableN3`, `ordFuel3`); `ordRedK_sound3`/`_complete3` | **new**: P's reduced model, `ordRedP`, its soundness and completeness |
| 5. a principal certificate for `N·D` over `K` | `prinOf3` with `prinOf_spec3` (soundness and completeness) | **new**: `prinOfP`; the checker `checkPrin`/`prin_sound_of` is generic |
| 6. `notElementary` when step 5 fails | `torsion_iff_red_bK3` (reduction injective on torsion, through Theorem K′) | T1 `pkPrime` and P2 `checkPK_sound` are P's K′; the plane `torsion_iff_red` (§2.12 (a)–(d)) is new |
| 7. the remainder after the log part | `ratTail3`, `solveRest3` (the Hess `L(D∞)` system) | P5's `linP` |

**Generic and reusable:**
- `checkPrin`, `prin_sound`, `prin_sound_of` (which takes `SuppFacts`), `checkPrin_complete` and `PCert`;
- `TorInput5K`, `PessTorsionK`, `checkPK`/`checkPK_sound`/`pkPrime`;
- `InfDatum`'s shape;
- `scaleOf`/`divMults`, and `ratTail`'s block construction.

**Kummer-specific:** everything else on milestone 3's path. That covers the reduced model (`PtK3`'s `onCurveK3`,
`ordK3`, `LinEqK3`), `ordRedK3`, `ordFuel3` (`kumGenus`), `prinOf3`/`condInf3`, `checkSuppP3` and the torsion
theorems. `InfDatum.RedCompat` has no consumer in `Risch/`.

#### 2.27.2 Proposed split of the remaining stages

| stage | content |
|---|---|
| **P6 (this design)** | the bases and support on P with `SuppFacts`; P's reduced model (points, orders with D-S1, `LinEqP`, P's infinity datum with its `Spec` and `RedCompat`); `ordRedP` with soundness and completeness; `prinOfP` with soundness and completeness |
| **P7** | the plane `torsion_iff_red` (§2.12 (a)–(d), through `pkPrime`/`checkPK_sound`); the run's prime search; base points, including over extensions (§2.12 (c)'s boundary); the rational path `ratBranchP` with its `notElementary` and `ratTail` on P5's `linP`; a partial gate |
| **P8** | the R-B path, `completeOn_M4 : CompleteOn2 S4 integrateM4`, corpus and timing guards |

This moves `ordRed`/`prinOf` from the scoping report's P7 into P6, beside the model they need. P7 keeps the K′
consumer and the run.

#### 2.27.3 Definitions and statements (P6-D, P6-L, P6-S; names provisional)

**A. Bases and support.**
- **P6-D1** `mcPowP C : MaxCert`: the power basis's structure constants on a general `F`. These are the coordinates
  of `yⁱ⁺ʲ` reduced mod `F`, with `one = e₀`. The Round-2 fields are left at their defaults (decision 1).
- **P6-D2** `biP C`/`mciP C`: the basis at infinity. For P, `infExp = 1` and `C.atInf` is `tⁿF(1/t, w/t)`, the
  homogenized `F` at `x = ∞`, which is monic in `w` and transversal. Its power basis in `w` is used.
- **P6-D3** `supportP inp : WSuppK`: the fibres of `hermP`'s `V` (factors by `factorQ`) and at infinity, with place
  witnesses (`μ`, `ys`, `cinv`, `e`) for every place over each fibre, ramified ones included. For smooth `C`, the
  places over `x = α` are the points `(α, β)`, and `e` is the multiplicity of `β` in `F(α, ·)`.
- **P6-S1** `suppFacts_P (hC : ClassP C) … : SuppFacts S C (powB n) (mcPowP C) (biP C) (mciP C) (supportP inp)`:
  - `span` from `normal_main`;
  - `BasisFacts` from the structure constants;
  - `checkFibreK` passes on `supportP`, by completeness of the witness producer (§2.22a's open item, costed there
    at 800–1,650).

**B. The reduced model** (decision 2: §1.2 item 2's option (a), one model).
- **P6-D4** `onCurveP (F : K[X][X]) (D : InfDatum K) : PtK3 K → Prop`:
  - `.inl (ξ, η)` holds when `F(ξ, η) = 0`;
  - `.inr u` holds when `D.R.IsRoot u`.
- **P6-D5** `ordP F D b : PtK3 K → WithTop ℤ`:
  - at an affine point, the order of `Σ bₖ(x)yᵏ` at a smooth point, with parameter `x − ξ` if `F_y(ξ, η) ≠ 0`,
    else `y − η` (**D-S1 on P**);
  - at `.inr u`, `ordInfDatum D b u`, as milestone 3.
- **P6-D6** `PrinP`, `LinEqP`, `degP`: as `PrinK3`, `LinEqK3`, `degK3`, over `onCurveP`/`ordP`.
- **P6-D7** `infDatumP n F : InfDatum K`, with `a = b = e = 1`, `R = F_n(1, Y)`, and branches `y = u·x + …`.
  - **P6-S2** `InfDatum.SpecP`: the plane form of M3-S13. The branch satisfies `F(X, Y) = 0`, and completeness is
    `e·deg R = n`. Proved for `infDatumP` on P.
  - **P6-S3** `infDatumP_redCompat`: `(infDatumP n F).RedCompat (infDatumP n (redP F))` when `F` is `p`-integral
    and `F_n` is monic.
- **P6-L1 (K1 as an instance, decision 2):**
  - `onCurveK3 n f = onCurveP (Yⁿ − f) (infDatumK1 n f)`;
  - affine `ordK3 n f b P = ordP (Yⁿ − f) (infDatumK1 n f) b P` at the smooth affine points of `yⁿ = f`
    (`kumSqf`).
  - At infinity both read `ordInfDatum` of the same datum, so they agree by `rfl`.
  - Milestone 3's signed texts stay verbatim.

**C. The order of `D̄`.**
- **P6-D8** `ordRedP (R : DegOnePrime K) (C : Curve K) (s : WSuppK) (m : Mults) (fuel : ℕ) : Option ℕ`: the least
  `N ≤ fuel` such that `N·D̄` is principal on `C̄`. It decides this by a `ZMod p` kernel on the power basis mod `p`,
  with rows at the points of `s̄` and, at infinity, rows from `infDatumP`'s `e = 1` branches. The search is lazy, as
  `ordSearch3`.
- **P6-D9** `ordFuelP p n := (p·n + n + 1)^(g + n) · (g + n + 1)^n`, with `g = (n − 1)(n − 2)/2`. This is milestone
  3's pigeonhole form, with at most `p·n + n` points of `C̄` over `𝔽_p` (decision 3).
- **P6-S4** `ordRedP_sound`: under good reduction (H4's Bézout witnesses mod `p`), `p`-integrality of the support,
  separable reduction of the fibres, and `degWK s m = 0`, `ordRedP … = some N → 1 ≤ N ∧ LinEqP (N • D̄) 0`.
- **P6-S5** `ordRedP_complete`: under the same hypotheses with `ordFuelP p n ≤ fuel`, `∃ N, ordRedP … = some N`.
  This needs Riemann–Roch's lower bound `ℓ(D̄) ≥ deg D̄ + 1 − g` on `C̄`. It is proved by counting dimensions on the
  power basis mod `p`, as P5-L2 did over `ℚ`. *(Correction, 2026-12-10: this said "integral over `𝔽_p[x]` by
  `normal_main` over `ZMod p`, which is stated over any field". `normal_main` needs `CharZero`. The count does not
  need normality: `riemann_P` (§2.27.7) works with the orders of the power-basis vectors directly.)*

**D. The principal certificate.**
- **P6-D10** `prinOfP C s mD : Option PCert`. It solves for `a = u/δ` on the power basis, with the conditions at
  `s`'s places and at infinity (`e = 1`), and a `kernelF` vector. It self-checks with `checkPrinRest`, using
  `powB`/`mcPowP`/`biP`/`mciP`.
- **P6-S6** `prinOfP_spec`:
  - **soundness:** `prinOfP … = some pc → checkPrinRest … pc = true`, hence `PrincipalRel` by `prin_sound_of` with
    P6-S1;
  - **completeness:** `(∃ a, PrincipalRel C (wdiv s mD) 0 a) → (prinOfP C s mD).isSome`, with
    `checkPrin_complete`'s precision bound.

#### 2.27.4 Decisions for the lead

1. **Maximality through `normal_main` (recommended), not Round-2 certificates.**
   - On P, `SuppFacts.span` comes from `normal_main`, so the run never produces `MaxCert`'s Round-2 fields.
   - `checkPK` (signed, P2-D2) runs `checkSuppK`, hence `checkMax`. But it is consumed only inside P7's
     completeness proof, as `checkK5` was in milestone 3. So P7 adds an internal **`checkPK_sound_of`** taking
     `SuppFacts`. It is factored out of `checkPK_sound`'s proof, as `prin_sound_of` is out of `prin_sound`. **No
     signed text changes.**
   - The alternative is a Round-2 producer for P's power basis, with completeness: that a maximal order always has
     a passing certificate. Nothing in the library proves `checkMax` complete. It would add a Smith-form producer
     and its proof, roughly 1,500–3,000 lines.
2. **One reduced model, with K1 as an instance (P6-L1)** (recommended). This is §1.2 item 2's (a), made concrete:
   `ordP` takes the infinity datum as a parameter, so the infinity sides agree by `rfl`, and only the affine bridge
   is proved. The alternative is (b): P's model beside milestone 3's, with a known-debt entry. It saves about
   300–600 lines.
3. **`ordFuelP` by pigeonhole** (recommended), as milestone 3. The Hasse–Weil bound `#Pic⁰(𝔽_p) ≤ (1 + √p)^{2g}`
   would give a far smaller fuel, but it is not in Mathlib. Fuel only bounds the search: the lazy search stops at
   the true order, so a large bound costs nothing at run time.
4. **Ramified support points are in scope** (recommended). Residues can sit at points where `F_y = 0` (§2.24.1a), so
   `supportP`'s witnesses and `ordP` must handle `e > 1`. D-S1 uses `y − η` there. The scoping report's trigger "D-S1
   needing more than smoothness" applies here.
5. **The split in §2.27.2**, moving `ordRed`/`prinOf` into P6 and the K′ consumer and the run into P7.

#### 2.27.5 Checklist items (draft)

- **Rule 9c.**
  - `ordRedP`'s inputs are all computed from `f`: `C`; the support `s` (`supportP`, from `hermP`'s `V`); `m` (P4's
    residues, scaled); `R` (the run's search); `fuel` (`ordFuelP`).
  - `prinOfP` returns a witness (`PCert`), which `checkPrinRest` checks.
  - The place witnesses (`μ`, `ys`, `cinv`) are witnesses, which `checkFibreK` checks.
  - No sub-problem is supplied.
- **Degenerate settings**, as tests at the build:
  - `D = 0` (`ordRedP = some 1`; `prinOfP` gives a constant);
  - zero multiplicities on a listed place;
  - support only at infinity;
  - `p ≤ n` (rejected by the search's conditions);
  - a ramified support point;
  - a point where `F̄_y = 0` mod `p` while `F_y ≠ 0` over `ℚ` (the parameter changes under reduction);
  - degenerate witnesses: an empty support, a zero kernel vector, and `PCert` with `u = 0`.
- **Honest-input controls:** a torsion divisor on a smooth cubic must not reach `notElementary`. Ground truth comes
  from gp: a smooth plane cubic with a rational point of known order, and orders of `#E(𝔽_p)`.
- **Path coverage:** P6 has no run. P7's end-to-end tests are a rational-residue input on a smooth cubic that is
  torsion (`integral`, a log) and one that is non-torsion (`notElementary`), each through every stage.
- **Mutation tables** from `scripts/mutate_common.py`, as P3–P5.

#### 2.27.6 Estimate

Calibrated on milestone 3's corresponding code: M1's `OrdRed*` is 3,594 lines; M3's reduction model, `ordRed`,
`prinOf`, D-S1 and torsion is 4,514; M2's `prinOf` pieces bring the total with M1's `PrinOf*` to 6,042.

| piece | lines |
|---|---|
| A. bases, `supportP` and its completeness, `SuppFacts` on P | 1,500–3,000 |
| B. the model, D-S1 on P, `infDatumP` with `SpecP` and `RedCompat`, K1 bridges | 1,000–2,500 |
| C. `ordRedP` with soundness and completeness (with RR's lower bound mod `p`) | 2,000–4,000 |
| D. `prinOfP` with soundness and completeness | 800–2,000 |
| **total** | **5,300–11,500** |

The scoping report's P6 row was 4,000–10,000, without `ordRed`/`prinOf`.

**Riskiest first:**
1. P6-S5's Riemann–Roch count mod `p`;
2. `supportP`'s witnesses at ramified points (A);
3. D-S1 at points where `x` ramifies mod `p` only.

**Proposed checkpoint at 3,000 lines, trigger at 12,000** (the lead sets these).

**Not in P6:**
- the plane `torsion_iff_red`, with §2.12 (a)'s adjunction in characteristic `p`, which is P7's risk;
- the run;
- the R-B path.

**Decision for the lead:** decisions 1–5 in §2.27.4, and P6-D1 to D10 and S1 to S6 as drafted.

#### 2.27.7 Sign-off and build so far (2026-12-10)

**Sign-off** (the lead, 2026-12-10): decisions 1–5 as recommended. Proofs riskiest first: Riemann–Roch's lower bound
mod `p`, then place witnesses at ramified points. Checkpoint at 3,000 lines (report without waiting, and say whether
the Riemann–Roch piece went through), trigger at 12,000.

**Riemann's inequality on P: proved** (`riemann_P`, `Risch/AlgC/M4/P6/Riemann.lean`, commit `0af93f63`; axioms
`propext`, `Classical.choice`, `Quot.sound`).

```lean
theorem riemann_P {K k : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [Field k] [PerfectField k]
    [Algebra k K] [Algebra.IsAlgebraic k K]
    (n : ℕ) (hn : 1 ≤ n) (F : k[X][X]) (hshape : ∀ i, n < i → F.coeff i = 0) (hmon : F.coeff n = 1)
    (hsm : ∀ ξ η : K, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 →
      evalAt (dXL (F.map (mapRingHom (algebraMap k K)))) ξ η ≠ 0 ∨
        evalAt (derivative (F.map (mapRingHom (algebraMap k K)))) ξ η ≠ 0)
    (hsep : (topF n (F.map (mapRingHom (algebraMap k K)))).Separable)
    (D : PtK3 K →₀ ℤ) (hD : RatK3 k D) (hDc : ∀ P, D P ≠ 0 → onCurveP n (F.map (mapRingHom (algebraMap k K))) P)
    (q₀ : k[X]) (hq₀ : q₀ ≠ 0)
    (hpole : ∀ ξ η : K, evalAt (F.map (mapRingHom (algebraMap k K))) ξ η = 0 →
      ((D (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
        ordP n (F.map (mapRingHom (algebraMap k K))) (cstK n (q₀.map (algebraMap k K))) (.inl (ξ, η))) :
    ∃ (r : ℕ) (v : Fin r → (Fin n → k[X])), LinearIndependent k v ∧ (∀ j, v j ∈ LKqP k n F q₀ D) ∧
      degK3 D - (genusP n : ℤ) + 1 ≤ r
```

| module | content |
|---|---|
| `P6/Branch.lean` | D-S1's branches over any field: `brY` (`F_y ≠ 0`), `brX` (`F_x ≠ 0`), Hensel roots, unique (`root_unique`, by `binomExpansion`) |
| `P6/Ord.lean` | `parP`, `ordAff` (P6-D5 affine); `order_shift`; **`ordAff_xsub`**: `ord(x − ξ) = mult_η F(ξ, ·)` at every smooth point, x-branch points included; `ordAff_C`; the fibre sum; transport along field maps (`ordAff_mapP`); the affine conditions `exists_condP` |
| `P6/Inf.lean` | P's infinity datum `infDatumP` (P6-D7): `br u = (s⁻¹, s⁻¹·U(s))`, `U` the y-branch of `F* = Fst n F` at `(0, u)`; `evalBr_inf` by reflection; `ordInf_eq`; the conditions at infinity `exists_condInf` |
| `P6/Model.lean` | P6-D4 `onCurveP`, P6-D5 `ordP` (on `PtK3`, milestone 3's `ordInfDatum` at infinity), P6-D6 `LKqP`; `genusP`; `ordAff_algHom`, `ordInf_mapP`, `ordInf_cstK` (`−deg q` at infinity) |
| `P6/RiemAff.lean`, `RiemIdx.lean`, `RiemHelp.lean`, `RiemConj.lean` | the order of `q(x)` and its fibre sum `n·deg q`; the monomials of weight `≤ M` and their count; `n` points at infinity; conjugation (`oqP_conj`, `ordAff_transfer`, `vStar_order_transfer`) |
| `P6/Riemann.lean` | stage 1 `aff_setup`; `degK3_split`; **`riemann_P`** (milestone 3's count: `class_cost`, `exists_indep_ker`) |

About 1,620 lines. T8: 33 new G rows (generic in the field map and the class fields); the scan is clean (1,308 listed).

**Statement choices** (none changes a signed text):
- `riemann_P` assumes `Algebra.IsAlgebraic k K`. Milestone 3 derived the algebraicity of support points from
  `RatK3` instead. Every use (`k = 𝔽_p`, `K = 𝔽̄_p`; `k` a number field, `K = ℚ̄`) is algebraic.
- It assumes `F_n(1, ·)` separable over `K`, so that every point at infinity has `e = 1`. Over `ℚ` this is class P's
  H2. **Mod `p` it is a new condition on the prime** for `ordRedP`: `F̄_n(1, ·)` separable. It fails only at the
  primes dividing `disc F_n(1, ·)` (cofinite), and goes into the run's prime search beside C-sep. H4's smoothness at
  infinity does not imply it: a smooth point can be tangent to the line at infinity mod `p`.
- At infinity, P's order is milestone 3's `ordInfDatum` of `infDatumP` (decision 2), so the two models share the
  infinity side as planned.

**Next: place witnesses at ramified points** (the second risky piece). The witness checkers are generic
(`checkPlaceK`, `checkFibreK`; `checkFibreK_of_named` assembles a fibre from checked places). What is
Kummer-specific is the existence of new witnesses (`exists_checked_of_resMapK`, unramified, `e = 1`). P needs:
- the residue map `OC → K[z]/(μ)` on P, through `OC = K[x, y]/F` (`normal_main`);
- the expansion by Hensel on `F` instead of the binomial series;
- **at ramified points**, the normalization `x = α + c·tᵉ`. P6's x-branch gives `x − α = −u(s)·sᵉ` with `u` a unit
  (`ordAff_xsub`'s proof), so `t = s·(u(s)/u(0))^{1/e}` (an `e`-th root of a unit series, characteristic 0) and
  inversion give `y(t)`;
- the simple-root certificate (`z0`, `dinv`) for the next coefficient, whose equation has a nonzero linear term
  because `ord F_y = e − 1` along the branch.

#### 2.27.8 Place witnesses at ramified points: progress (2026-12-10)

**Proved** (standard axioms, no `sorry`; `Risch/AlgC/M4/P6/`):

| module | content |
|---|---|
| `ResField.lean` | the residue field of a finite place on P: `exists_sum_OC_P` (`OC = K[x][y]` by `normal_main`), `ringHom_ext_OC_P`, `exists_resField_P` (the image of `y` is integral over `K` through `K[x̄]`). T8 rows copy the originals' classes (A, A∃) |
| `Ram.lean` | `normalize_branch`: a series of order `e` becomes `c₀·tᵉ` under a substitution of order 1 (`e`-th root of a unit series with constant term 1, by Hensel; Mathlib's `substInvOfIsUnit`). No algebraic closure: `c₀` is kept in the witness |
| `RamOrd.lean` | `evalSerL_chain` (the chain rule); `order_Fy_branch` (`ord F_y(X, Y) = ord X′` when `F_x`, `Y′` are units); **`taylor_shift_div`** (the Hensel factorization: `P(y_N + tᴺZ) = t^{N+e−1}·Ft(Z)`, `Ft(Z₀) = 0`, `Ft′` a unit, for `N ≥ e`) |
| `RamWit.lean` | **`ram_branch`** (at `F_y = 0`, `F_x ≠ 0`: `x = a₀ + c₀tᵉ`, `y = b₀ + σ`, `F_y(x, y) = t^{e−1}·u`); `ram_hensel`; **`unif_order`** (`G(a₀, ·)` with a simple root `b₀` gives an element of order exactly 1, for `e ≥ 2`) |
| `RamPlace.lean` | the bridge to `Risch.GC.K` (`evalSerL_toPoly_map`); the ramified seed `ramSeed` (`M = N + e − 1`) with `fPS_ramSeed`; **`ramSeed_hensel`** (the seed meets the generic `extW_hensel`'s hypotheses); `exists_unif_poly` (a uniformizer polynomial over `K`: the minimal polynomial of `b₀` over `K(a₀)`, lifted) |

These confirm the survey's reading of the checker: `checkPlaceK` and the `Risch.GC.K` Hensel and extension lemmas are
stated for general `e`, and `M = N + e − 1` works with them as written (milestone 1's `ramW` does the same on `ℚ`).

**Remaining for the witnesses:**
1. the ramified witness theorem: `exists_checked_of_resMapK`'s assembly at a ramified place, with `ram_branch`,
   `ramSeed_hensel` and `extW_hensel`, the expansion through `epsQ`, the uniformizer from `exists_unif_poly` and
   `unif_order` (read through `sigma_zOC_mul` and `elem_approx`), the residue generator, and `PlaceIs` through
   `ringHom_ext_OC_P`;
2. the unramified witness on P: `exists_checked_of_resMapK` with `F` in place of `yⁿ − f`. Only the seed's root and
   its derivative (`F(a₀, b₀) = 0`, `F_y(a₀, b₀) ≠ 0`) change;
3. **the run's producer** (P6-D3 `supportP`): a computable producer of these witnesses over `K[z]/μ`, and its
   completeness (that its output passes `checkFibreK`). The proved theorems above give the witnesses' existence.
   The run needs to compute them: `e`, `c` and `ys` by Newton iteration modulo `μ`, which is implementable with
   `Risch.GC`'s list arithmetic, together with a proof that the computed witness is one of those whose existence is
   proved. **This was not separated out in §2.27.6's piece A (1,500–3,000).** It is the larger part of the witness
   work, and I expect it to push piece A towards the top of that range.

#### 2.27.9 Checkpoint report (3,000 lines; 2026-12-10)

**P6 is at 2,888 lines** (`Risch/AlgC/M4/P6/`, 21 modules). Everything is on the standard axioms, with no `sorry`.
The T8 scan is clean (1,315 listed).

**Did the Riemann–Roch piece go through? Yes.** `riemann_P` is proved (§2.27.7): `ℓ(D) ≥ deg D + 1 − g` on a smooth
plane curve over any perfect `k`, for a `k`-rational divisor on `PtK3 K`, with `K` algebraically closed and algebraic
over `k`. This covers `𝔽_p` with `𝔽̄_p`. It takes milestone 3's count, with P's D-S1 (`ordAff_xsub` at x-branch
points) and P's points at infinity. The trigger "D-S1 needing more than smoothness" did not fire: D-S1 needed only
smoothness (Hensel on the nonvanishing partial derivative) and characteristic-free power-series algebra.

**Place witnesses at ramified points: existence proved.**
- **Ramified case:** `exists_checked_ram_P`, at a point with `F_y = 0`.
- **Unramified case:** `exists_checked_unram_P`, milestone 3's K0-H6 with `F` in place of `yⁿ − f`.
- **Residue field on P:** `exists_resField_P`.
- **What they take:** a `K`-linear surjection `φ : OC → K[z]/μ`, as milestone 3's K0-H6 does. They give a witness
  that passes `checkPlaceK` and names `ker φ`.
- **How the ramified case works:** it normalizes P6's x-branch to `x = α + c₀tᵉ`, uses `M = N + e − 1` with the
  generic `extW_hensel`, and takes the uniformizer `G(x, y)` from the minimal polynomial of `b₀` over `K(a₀)`.

**Statement choices, none a signed text:**
- `riemann_P` assumes `Algebra.IsAlgebraic k K`.
- `F̄_n(1, ·)` separable mod `p` is a new prime condition, for `e = 1` at infinity mod `p` (§2.27.7).
- `exists_checked_ram_P` takes `F_x(a₀, b₀) ≠ 0` as a hypothesis. The fibre assembly will derive it from `hsm` (smooth
  over `K̄`) through an embedding `K[z]/μ → K̄`.
- §2.27.3's claim that `normal_main` holds over `ZMod p` is corrected; it needs `CharZero`.

**What remains in P6, and the revised estimate:**

| piece | status | lines left |
|---|---|---|
| A. witness existence (finite, ramified and not) | **done** | — |
| A. fibre assembly (`checkFibreK_of_named`, separators), `SuppFacts` on P (`span` from `normal_main`, `BasisFacts` for the power basis and the basis at infinity), the witnesses at infinity (`e = 1`) | open | 600–1,200 |
| A. **the run's computable producer** `supportP` and its completeness (computed witnesses pass the checks) | open; larger than §2.27.6 assumed (§2.27.8) | 1,200–2,500 |
| B. `infDatumP`'s `SpecP` and `RedCompat`; the K1 bridges (decision 2) | open | 400–900 |
| C. `ordRedP`, its soundness, and completeness through `riemann_P` (pigeonhole) | open (Riemann–Roch input done) | 1,500–3,000 |
| D. `prinOfP` and its specification | open | 800–2,000 |
| **total P6** | 2,888 done | **≈ 7,400–12,500** |

The upper end is at the trigger (12,000). The cause is the run's computable producer for ramified places. A ramified
`supportP` must compute Puiseux-type data (`e`, `c`, `y`'s coefficients) modulo `μ`, and prove the computed witness is
checked. The existence proofs above give the targets, not the computation.

**Option for the lead (no decision needed now):** the computation could be avoided by certifying rather than
computing. The producer would take `e`, `c` and the `ys` from a search the run already does: Newton iteration
modulo `μ` up to precision `N`, checked by `checkPlaceK` itself. Completeness then rests on the existence theorems
plus uniqueness of the truncated expansion (`ys` is determined by `x(t)`, up to the `e`-th roots of unity in `c`).
That is the route I would take next. It keeps the producer's proof to "the computed data equals the unique data the
existence theorem gives".

#### 2.27.10 The lead's points on the checkpoint (2026-12-10), and the new prime condition

**The lead (2026-12-10):** "(1) The new prime condition (F̄_n(1,·) separable mod p): add it to the prime search and to
C2's coverage. If C2's signed text changes, bring it to me; if it's implied by an existing hypothesis, say so in the
ADR. (2) supportP route agreed: Newton iteration, certified by checkPlaceK, proof via uniqueness. (3) Trigger raised
to 13,500; next report every ~2,500 lines without waiting. Add riemann_P to the upstream list in
notes/mathlib-feedback.md."

**(1) The condition is not implied by an existing hypothesis.** C2's conclusion includes `SmoothProjP` of the
reduction, whose clause at infinity is: at a root `β` of `F̄_n(1, ·)`, `F̄_n′(β) ≠ 0` **or** `F̄_{n−1}(1, β) ≠ 0`. The
second alternative allows a double root, which is a smooth point at infinity tangent to the line at infinity.
Separability of `F_n(1, ·)` over `K` is class P's H2, but it does not reduce mod `p` by itself.

**C2's signed text is unchanged.** The coverage is a companion lemma, proved, in `Risch/AlgC/M4/P6/TopSep.lean`:
- `topF_sep_red`: a Bézout identity `u·F_n + v·F_n′ = 1` over `K` with `σ`-integral data reduces to one over the
  residue field, so `F̄_n(1, ·)` is separable. It is C2's `smooth_inf_red` without `F_{n−1}`.
- `primeSearch_topSep`: for `F_n(1, ·)` separable over `K`, the reduction at `find B 1` is separable for every
  large `B`. It uses C2's `cofinite_listK` and `intB_of_list`.
- The run's prime search requires both C2's conditions and this one. It takes `B ≥ max(B₀^{C2}, B₀^{sep})`, so the
  search still terminates: the conditions are cofinite.
- T8: two σ rows, as C2's.

If you prefer one statement, C2's conclusion would gain the conjunct `(topF C.n (redBivσ σ C.toPoly)).Separable`,
with `ClassP`'s H2 as a new hypothesis. That is a change of signed text, so I have not made it.

**Decision** (the lead, 2026-12-10): "Keep primeSearch_topSep as a separate lemma; C2 stays as signed." 

**(2)** supportP: Newton iteration, certified by `checkPlaceK`, completeness through uniqueness. Recorded; it is the
next producer work.

**(3)** The trigger is now 13,500 lines; reports come every ~2,500 lines without waiting (the next near 5,400).
`riemann_P` is item 7 of `notes/mathlib-feedback.md` §3, with its reusable pieces.

#### 2.27.11 Progress at 3,554 lines, and a revised estimate for piece C (2026-12-10)

**Done since §2.27.9** (all standard axioms, no `sorry`; the T8 scan is clean):
- the new prime condition (§2.27.10, `TopSep.lean`);
- `basisFacts_powP` and `span_powP`: P's power-basis facts and span (`normal_main`), with no Round-2 certificate;
- `exists_placeW_P`, `exists_fibre_P`: a checked witness at every finite place, and a checked fibre over every monic
  irreducible `π`;
- `smoothProjP_atInf`: the curve at infinity is smooth; it is `Fst n F` (`atInf_toPoly`);
- `exists_fibreInf_P`, and **P6-S1 `suppFacts_P`**: a witnessed support with `SuppFacts` for any list of fibre
  polynomials;
- **P6-S2** `InfDatum.SpecP` and `specP_infDatumP`. One change of shape from M3-S13: `z` has order `≥ 0` with
  value `u`, because a root `u = 0` of `F_n(1, ·)` is allowed on P.

**Piece C is larger than estimated.** A survey of milestone 3's `ordRedK3` stack (read-only, 2026-12-10) gives these
sizes:
- **M3's own stack:** about 7,000 lines. Soundness is about 2,100; completeness and the bound about 4,550 (of which
  the Riemann and Frobenius files, about 2,200, are shared).
- **Built on:** about 4,200 lines of M1 machinery and 2,700 of M2's `K`-lift layer.

**What carries to P:**
- the `ZMod p` linear algebra (`exists_kernel_rows`, `kernel_any_of`);
- `ordSearch3`'s shape;
- `prinK3_of_ge`;
- the finite-row lemmas' structure.

**What P must replace:**
- **the finite rows:** M1's Newton branch for `Yⁿ = F(α + t)` becomes Hensel on `F(x, Y)`;
- **the rows at infinity:** one piece, since `e = 1`;
- **the reduced model's link** from the support to `PtK3` points (`redDiv_at_red3`, `inf_red_match`);
- **the Frobenius stability** of the reduced divisor;
- **the fuel bound:** the pigeonhole with `riemann_P` in place of `riemann_core3` (Riemann–Roch itself is done).

| piece | was | now |
|---|---|---|
| C. `ordRedP`, soundness, completeness, bound | 1,500–3,000 | **4,000–6,500** |

**Revised P6 total:**

| part | lines |
|---|---|
| done | 3,554 |
| the producer `supportP` | 1,200–2,500 |
| B's remainder (`RedCompat`, the K1 bridges) | 300–600 |
| C | 4,000–6,500 |
| D | 800–2,000 |
| **total** | **≈ 9,900–15,100** |

The upper end passes the trigger (13,500). I am continuing, and will report at ~5,400 lines as agreed, or at once if
the measured rate points past the trigger. To keep C near its lower end, I will reuse M1's and M2's
curve-independent layers (the `ZMod p` linear algebra, `Mults`/`WSupp` plumbing, the row restriction lemmas)
rather than restate them.

#### 2.27.12 The lead's reply to §2.27.11, and why `ord z ≥ 0` suffices in `SpecP` (2026-12-10)

**Lead:** continue with C, reusing milestones 1–2's curve-independent layers. The trigger is raised to **15,500**.
Report after C's finite rows with a revised estimate for the rest of C, and stop for a rethink if it is near the
top of the range. For P7's and P8's designs, survey the reused machinery before estimating.

**Where milestone 3 reads item 6 (`ord z = 0`).** Searched every consumer of M3-S13 (`InfDatum.Spec`, through
`infDatumK1_spec`, in `NonTors3a`, `PiecesConv3`, `SumInf3`, `InfCount3`, `InfWdeg3`, `BridgeTexts3`, `DS1Aff3`,
`RiemInf3`, `DS1Inf3`). Only three destructure item 6: `ordInfDatum_add_M` (DS1Inf3), `PiecesConv3:93` and
`RiemInf3:468`. All three pass it to one lemma, **`w_eq_ee`** (`M3/DS1Inf3.lean:151`). There it is used once,
through `eq_ofPS_of_orderTop_zero` (whose statement does need `= 0`: it writes `w = z` as the power series
`ofPowerSeries (powerSeriesPart z)`, without a shift), to make `z` a power series. Being a power series needs only
`ord z ≥ 0`; the exact `= 0` matters there only because Kummer's `z` is a unit (`u ≠ 0`). In the
same lemma `u ≠ 0` is derived from `lc F ≠ 0` (Kummer), not from item 6.

**Why `≥ 0` suffices for P.** P's orders at infinity do not pass through `w_eq_ee` or the auxiliary-curve identity
(`ordInfDatum_add_M`). They come from `ordInf_eq` and `vStar`, with `x = s⁻¹` and `y = s⁻¹·U(s)` directly (§2.27.7).
In P's proofs item 6 serves only to name the point. The value `z(0) = U(0) = u` identifies which root of
`F_n(1, ·)` the branch belongs to. Under reduction, `z` must be integral to have a residue, and order `≥ 0` is
exactly that. Requiring order `0` would exclude `u = 0`, which on P is an ordinary point at infinity
(`F` with no `xⁿ` term whose top form has `u = 0` as a simple root, e.g. top form `y³ − x²y`, roots `0, ±1`). So `= 0` would be false there, not merely
unnecessary. No P lemma reads `ord z = 0`, and none will: it is not available.

#### 2.27.13 Report after C's finite rows (2026-12-10, 4,363 lines)

**Done** (standard axioms, no `sorry`, T8 scan clean at 1,335 listed): the finite rows, about 810 lines.
- **Computation** (`OrdRows.lean`): `rowsPlaceP`/`rowsFinP`. One Hensel routine `hList` serves both branch types, as
  `parP` chooses:
  - `e = 1`: the y-branch, `κ = F̄_y⁻¹`, `c = a + N·m`;
  - `e ≠ 1`: the x-branch, `κ = F̄_x⁻¹`, `c = e·a + N·m`.

  Milestone 1's `oMul`/`oPow`/`oRedP` are reused unchanged. `Test/Adr62P6Rows.lean` checks the Fermat cubic mod 7:
  both branches against the hand series `−(1 + t³)^{1/3}`, residuals zero to 7 terms, and two negative controls
  (an off-curve `y₀`; a mislabelled `e`).
- **Series and Hensel** (`OrdRowsSpec`, `OrdRowsHensel`): `oEvalF_spec`; `hensel_trunc` (generic: any sequence obeying
  Hensel's linear step is the root's coefficients); `hList_spec`.
- **Soundness at a place** (`OrdRowsLocal`, `OrdRowsConv`): `rowsPlace_ge`, `c ≤ ordAff` at the reduced point, under
  `PtOK`.
- **Completeness at a place:** `rowsPlace_of_ord`. Over an algebraically closed field with `μ̄` separable, order `≥ c`
  at every root gives the rows.
- **`PtOK` from geometry** (`OrdRowsPt`): `ptOK_of`, from these conditions at every root of `μ̄`:
  - the point is on `F̄`;
  - for `e = 1`, `F̄_y ≠ 0`;
  - for `e ≠ 1`, `F̄_y = 0` and `F̄_x ≠ 0`.

  These are the reduction hypotheses of P6-S4/S5. That they hold at cofinitely many primes is P7's search.

**A correction to §2.27.11.** It listed `prinK3_of_ge` as carrying to P. It does not. It rests on `sum_ordK3_zero`
(the sum of orders of a function is 0), which milestone 3 proves through G5's Kummer norm `nrmK`. P and milestone 4
have no analogue (`sum_oq_fibre` covers only `b ∈ k[x]`). Soundness needs it: the rows give
`div(b/q̄) + N·D̄ ≥ 0` with degree 0, and equality needs `deg div = 0` on `C̄` over `𝓀`, in characteristic `p`.

**Revised estimate for the rest of C:**

| item | lines |
|---|---|
| (a) rows at infinity (`rowsPlaceP` on `F̄*`, remapped unknowns), both directions | 400–700 |
| (b) unknowns, degree bound at infinity (with `weight_of_span`) | 250–450 |
| (c) the reduced model's link: `redDivP`, one place per reduced point, off-support points, assembly | 800–1,400 |
| (d) **new:** `deg div f = 0` on P over `𝓀` (fibre sum = multiplicity in `Res_y(F, b)`, through Hensel factors at smooth points) | 900–1,600 |
| (e) completeness assembly and the fuel bound (pigeonhole with `riemann_P`, Frobenius, codes) | 900–1,600 |
| **rest of C** | **3,250–5,750** |

C in all: ≈ 4,060–6,560. The midpoint (≈ 5,300) is the range's (5,250); the top is 60 lines above it. P6 in all:
≈ 9,900–15,200, against the trigger of 15,500. (d) is the new risk: it was not in any earlier estimate, and it is the
piece most likely to run long.

#### 2.27.14 (d) `deg div f = 0` on P mod `p`: what milestone 4 already has, and the size (2026-12-10)

**Lead:** continue with (d) first. Check Lemma 6 (`ReducedTube.lean`) and Lemma 2 (`InfDeg.lean`) and reuse them if
they fit. Report once (d)'s size is known. The trigger stays at 15,500.

**Lemma 6 (`reduced_tube`) is not the fibre sum itself.** Its statement is one-directional, for one tube:
`ord_t Res(R̄, ψ) = M·deg R̄ ⇒ R̄ ∣ ψ − t^M·s`. The machinery under it is what (d) needs, and all of it is over any
field:
- `Ā = k⟦t⟧[y]/(R̄)` is local (`isLocalRing_adjoinRoot`). Its maximal ideal is `(t)` at `e = 1`
  (`maximalIdeal_eq_t`) and `(q̃)` otherwise (`maximalIdeal_eq_q`).
- `LocalDVR.exists_pow_mul_unit`: every nonzero element is `πᵛ·unit`.
- The resultant facts: `res_mul`, `res_C`, `order_res_unit`.

**The tube factorization over `𝓀⟦t⟧` is Lemma 5's second stage alone.** `FactorLift.liftMany` is generic (any
`I`-adically complete ring), and Lemma 5 (`hensel_zpt`) is two applications of it over `ℤ_p⟦t⟧`. Mathlib supplies
`resultant_prod_left`, `resultant_X_sub_C_pow_left`, `resultant_map_map`. `order_shift` (P6) and
`sum_rootMultiplicity` (P6) finish the affine half.

**Lemma 2 (`lemma2_main`) does not fit.** Its section assumes `[CharZero K]`. It is also stated for the valuations of
`Risch.GC.K`'s Dedekind places on `FF C`, not for P's series model (`ordInfDatum` through `vStar`). The infinity half
is short anyway, because P is transversal at infinity (`e = 1` at every point). `F*(s, w) = ∏_u (w − U_u(s))` over
`𝓀⟦s⟧` (the `n` branches `brInf`, simple roots of `F_n(1, ·)`). So `F(1/s, y) = ∏_u (y − U_u/s)`, and
`Res_y(F, b)(1/s) = ∏_u b(1/s, U_u/s)`. Taking orders: `Σ_u ordInf_u(b) = −deg Res_y(F, b)`.

**Route.** `R := Res_y(F̄, b) ∈ 𝓀[x]`, assumed nonzero (`b` not divisible by `F̄`).
- **Affine.** At `ξ`, `R(ξ + t) = ∏_η Res(R̄_η, b)` (`liftMany` and `resultant_prod_left`). Per tube,
  `ord_t Res(R̄_η, b) = ordAff_{(ξ,η)}(b)`:
  - write `b = πᵛ·unit` in `Ā`;
  - `ord Res(R̄, π) = 1`, since `π = t` at `e = 1`, and at `e > 1` `π = y − η` with `Res = ±R̄(t, η)` of order 1 because
    `F̄_x ≠ 0`;
  - the branch map `Ā → 𝓀⟦s⟧` sends `π ↦ s` and units to units, so `ord_s b(branch) = v`.

  So the fibre sum is `rootMultiplicity_ξ R`, and the affine total is `deg R`.
- **Infinity:** `−deg R`, as above.

**Size of (d): 1,100–1,800** (was 900–1,600):

| part | lines |
|---|---|
| tube factorization over `𝓀⟦t⟧` (`liftMany`) | 80–150 |
| per tube: `ord_t Res(R̄_η, b) = ordAff` (Lemma 6's ring facts; the branch map, through Mathlib's `PowerSeries.substAlgHom` for the x-branch) | 400–650 |
| fibre sum, base change, total over the affine part | 150–250 |
| infinity: `F* = ∏ (w − U_u)`, the `1/s` substitution, the resultant identity | 300–500 |
| assembly in `sum_ordK3_zero`'s shape (a finite `T` of points) | 150–250 |

**Risk:** the substitution `t ↦ X(s) − ξ` for the x-branch. Mathlib has `PowerSeries.subst`/`substAlgHom` but no
`order_subst`. The proof only needs units ↦ units, and `π ↦ s` exactly, so no general order lemma is needed.

**Totals:** rest of C ≈ 3,450–5,950; P6 ≈ **10,100–15,400**, against the trigger of 15,500.

#### 2.27.15 (d): the ramified-tube lemma works (2026-12-10, 4,536 lines)

**Lead:** go ahead with (d), the ramified-tube lemma first, and report as soon as it works or doesn't. The trigger
stays at 15,500.

**It works** (`P6/Tube.lean`, 173 lines; standard axioms, no `sorry`):
- **`tube_order_eq` (generic).** If `Ā = 𝓀⟦t⟧[y]/(R̄)` is local with maximal ideal `(π)`, `ord Res(R̄, π) = 1`, and a
  ring hom `ρ : Ā → 𝓀⟦s⟧` has `ord ρ(π) = 1`, then `ord Res(R̄, g) = ord ρ(g)` for all `g`. The proof writes
  `g = πᵛ·unit` (`LocalDVR.exists_pow_mul_unit`) and uses Lemma 6's `res_mul`, `res_pow` and `order_res_unit`.
- **`tube_order_ram`.** At a point with `F_x ≠ 0 = F_y`, for the tube `R̄` over `(y − η)ᵉ`, the tube's resultant gives
  `ordAff`:
  - the maximal ideal is `(y − η)`, by Lemma 6's `maximalIdeal_eq_q`, with the relation from `taylor_t`;
  - `ord Res(R̄, y − η) = ord R̄(t, η) = 1`, because `F(ξ + t, η) = t·G(η)` with `G(0, η) = F_x ≠ 0`;
  - `ρ` is `t ↦ brX − ξ`, `y ↦ η + s`, built with Mathlib's `PowerSeries.substAlgHom`.

  The risk named in §2.27.14 did not materialize. The proof needs only `subst_coe`, `substAlgHom.commutes` and
  `constantCoeff_subst_of_constantCoeff_zero`, not a general order lemma for substitution.

**Revised size of (d): 850–1,400** (was 1,100–1,800). The per-tube part was estimated at 400–650 and the ramified
case took 173. The unramified case (`π = t`, `ρ` the y-branch, no substitution) should take 100–200. P6 ≈
**9,850–15,000**.

#### 2.27.16 (d) done: `deg div f = 0` on P, in any characteristic (2026-12-10, 4,911 lines)

**Lead:** "Great work. Continue!"

`sum_ordP_zero` (`P6/DegZero.lean`) is the plane `sum_ordK3_zero`. Over an algebraically closed field, for `F` of class
P's shape, monic, `SmoothProjP`, with `F_n(1, ·)` separable, and `b` with `R = Res_y(F, b) ≠ 0`, the orders of `b`
over any finite set of points containing its support sum to 0. Standard axioms, no `sorry`; T8 clean.

| file | content | lines |
|---|---|---|
| `Tube.lean` | `tube_order_eq` (generic), `tube_order_ram`, `tube_order_unram` | ≈ 230 |
| `FibreSum.lean` | `fibre_sum`: the orders over `x = ξ` sum to `mult_ξ R` | ≈ 110 |
| `InfSum.lean` | `inf_sum`: the orders at infinity sum to `−deg R` | ≈ 125 |
| `DegZero.lean` | `sum_ordP_zero` | ≈ 135 |

**What was reused:**
- Lemma 6's ring layer (`isLocalRing_adjoinRoot`, `maximalIdeal_eq_q`/`_t`, `res_mul`, `res_pow`, `res_C`,
  `order_res_unit`, `taylor_t`, `shift_map_cc`);
- `LocalDVR.exists_pow_mul_unit`;
- Lemma 5's `FactorLift.liftMany`, alone over `𝓀⟦t⟧`;
- `order_shift` and `sum_rootMultiplicity` (P6);
- `specP_infDatumP` (P6-S2), for the roots at infinity;
- from Mathlib: `resultant_prod_left`, `resultant_map_map`, `resultant_X_sub_C_pow_right`,
  `resultant_eq_prod_eval` and `PowerSeries.substAlgHom`.

Lemma 2 is not used.

**Size:** 548 lines, against the estimate of 850–1,400.

**Revised totals:**
- **rest of C** (a, b, c, e): 2,350–4,150;
- **P6:** ≈ **9,300–13,800**, against the trigger of 15,500.

#### 2.27.17 Progress at 5,466 lines, and a sign-off request: the reduction of a divisor on P (2026-12-10)

**Done since §2.27.16** (standard axioms, no `sorry`; T8 clean at 1,338 listed):
- **(a) the rows at infinity** (`OrdInfRows.lean`, 224 lines; estimate 400–700). They are the finite rows on
  `F̄* = Fst n F̄` at an infinity place, with each unknown `(k, l)` remapped to `(k, M − k − l)` (`bVec_remapInf`: the
  reflection). `ordInf_of_ordAff` reads `ordInf_u(b)` as `ordAff` on `F*` at `(0, u)` minus `M`. Both directions are
  proved: `rowsInf_ge` and `rowsInf_of_ord`. Note for the definition of `ordRedP`: the bound `M` must be at least
  `n − 1` (`natDegree_bVec_le` needs `k ≤ M` for every `k < n`).
- **(b) the unknowns and the degree bound** (`UnkBound.lean`, 163 lines; estimate 250–450). `unkP` with
  `mem_unkP`/`unkP_nodup`, and `weight_le_of_ordInf` (any characteristic). If `ordInf_u(b) ≥ −M` at every point at
  infinity, then `deg bₖ + k ≤ M`: the top form misses one of the `n` roots of `F_n(1, ·)`.
- **(c), its curve-only core** (`PrinP.lean`, 168 lines). `PrinP` and `LinEqP` (P6-D6, as signed: M3-D29 on
  `onCurveP`/`ordP`) and `prinP_of_ge`, the plane `prinK3_of_ge`, through `sum_ordP_zero`.

**Request: P6-D11–D13, the reduction of a divisor on P.** P6-S4 states `LinEqP (N • D̄) 0`. The signed design
(§2.27.3 B) does not define `D̄`. Milestone 3's `OverPlσ3`/`redDivσ3` (M3-D31–D32) and G5's `OverPlσ` build in the
Kummer equation `ηⁿ = f(ξ)` and `z₀ = y^{n/g}/x^{d/g}`. Milestone 4's `OverPlC` (M4-D30) has the plane form, but is
over `ℂ_p` and covers finite places only. Proposed, each mirroring a signed milestone 3 definition:
- **P6-D11 `OverPlσP (σ : K →+* T) (C) : Place C → PtK3 T → Prop`:**
  - a finite place `v`, at `.inl (ξ, η)`: `F^σ(ξ, η) = 0`, and every `z ∈ 𝒪` with `v(z) < 1` (with `InRK C z b`)
    has `b^σ(ξ, η) = 0`. This is M4-D30's body for a general `σ`, i.e. G5's `OverPlσ` with the plane equation.
  - a place `w` at infinity, at `.inr u`: `topF n F^σ` has root `u`, and every `P ∈ K[X]` with `w(P(y/x)) < 1` has
    `P^σ(u) = 0`. This is M3-D32's infinity clause with `z = y/x` and `R = F_n(1, ·)`.
  - otherwise `False`.
- **P6-D12 `redPtP := redPt3 1 1`.** M3-D30 with `z = y/x` (`zExpK1 1 1 = (1, 1)`):
  - an integral `(ξ, η)` goes to `(rd ξ, rd η)`;
  - `‖ξ‖ > 1` goes to `.inr (rd (η/ξ))`;
  - `.inr u` goes to `.inr (rd u)`.

  On P, `η/ξ` is integral when `‖ξ‖ > 1`, because `F*` is monic in `w` with integral coefficients. Reusing M3-D30
  verbatim adds no new reduction map.
- **P6-D13 `ptsRedσP`, `redDivσP`:** M3-D32's `ptsRedσ3`/`redDivσ3` with `OverPlσP` and `redPtP`.

**Proposed sanity tests** (machine-checked at the build; the Fermat cubic `y³ + x³ + 1`, `p = 7`):
- the place over `(0, −1)` reduces to `.inl (0, 6)`, with multiplicity 1;
- a place at infinity (`u = −1`, a root of `y³ + 1`) reduces to `.inr 6`;
- `redDivσP 0 = 0`;
- **negative:** `(0, 1)` is not over the place at `(0, −1)`;
- **negative:** an affine point is never over a place at infinity.

**Rule 9c:** these are definitions of the specification, not inputs. The run never supplies a reduced divisor. It
computes the rows from `s` and the reduced curve, and P6-S4 relates them to `redDivσP` by proof.

**Revised estimate:**

| part | lines |
|---|---|
| done | 5,466 |
| rest of (c): the definitions above, the link lemmas, the soundness assembly | 700–1,200 |
| (e): completeness and the fuel bound | 900–1,600 |
| `supportP` | 1,200–2,500 |
| B's remainder (`RedCompat`, P6-L1) | 300–600 |
| D | 800–2,000 |
| **P6** | **≈ 9,400–13,400** |

The trigger is 15,500.

#### 2.27.18 P6-D11–D13 signed off (2026-12-10)

**Lead:** "P6-D11–D13 signed off as proposed, with the listed tests." Two additions were asked for: this note on
totality, and a test with `‖ξ‖ > 1` reducing through the `.inr` case.

**Why `redPt3 1 1` is total on P** (every `𝕂`-point of `C` over `σ` lands on a point of `C̄`, for `F` with
`p`-integral coefficients and `F_n(1, ·)` monic):
- **An integral `ξ` gives an integral `η`.** `F` is monic in `y` with integral coefficients, so `η` is a root of a
  monic polynomial over `𝒪_𝕂`. The branch `‖ξ‖ ≤ 1` reduces both coordinates.
- **`‖ξ‖ > 1` gives `‖η/ξ‖ ≤ 1`.** Divide `F(ξ, η) = 0` by `ξⁿ`. With `w = η/ξ` and `s = 1/ξ` (`‖s‖ < 1`), this reads
  `F*(s, w) = sⁿ·F(1/s, w/s) = 0`. `F*` is monic in `w` (its `wⁿ` coefficient is `F_n`'s, i.e. 1) with integral
  coefficients, so `w` is integral. At `s ≡ 0` the equation reduces to `F_n(1, w̄) = 0`. So `.inr (rd w)` is a point
  at infinity of `C̄`, a root of `F̄_n(1, ·)`.
- **`(0 : 1 : 0)` is never on the curve.** `F_n(1, ·)` monic of degree `n` means `yⁿ` appears in `F`, so `F`'s top
  form does not vanish at `(x : y) = (0 : 1)`. Every point at infinity has `x ≠ 0` and is `(1 : u : 0)`. The `.inr u`
  case therefore covers all of them, and `z = y/x` names them.

#### 2.27.19 Progress at 6,893 lines (2026-12-11)

**Done since §2.27.18** (standard axioms, no `sorry`; T8 scan clean at 1,363 listed).

- **P6-D11–D13** with their tests (`RedModelP`, `Test/Adr62P6RedModel.lean`).
- **P6-S3** `infDatumP_redCompat`, with `redBP` (`RedCompatP`).
- **(e), the order bound, complete:**
  - `ordP_mulRed`: orders of products add on the curve.
  - `irreducible_P` and `resultant_ne_zero_of_lt`: a nonzero function has a nonzero norm (Gauss's lemma).
  - `prinP_sub`: the difference of two principal divisors is principal (Mathlib's `exists_mul_add_mul_eq_C_resultant`).
  - `onCurveP_frob` and `ordP_frob`; `exists_clear_polesP`.
  - The counting family: `decodeP`/`mem_image_decodeP`, `codesP`/`card_codesP`/`mem_codesP`. Milestone 1's
    `decode` is reused, with `F̄(ξ, ·)`'s roots in place of `n`-th roots.
  - `torsion_of_frob_countP`, milestone 3's pigeonhole on P.
  - **P6-D9 `ordFuelP`**, as signed, and **`ordFuelP_bound`**.
- **(c), the link, at finite places:**
  - `PointsP`: milestone 4's `PointCount` for any `τ : K →+* T`, with `OverPlσP`.
  - `overPlσP_iff_root`, the plane `overPl_iff_root_ofσ'`: the points over a witnessed place are `(α(θ), y₀(θ))`,
    `θ` a root of `μ^τ`. It is proved through `resW` and the embeddings of `κ(v)`, with no Kummer evaluation.

**A deviation from the signed design, to settle.** P6-D4/D5 were signed as `onCurveP F D` and `ordP F D`,
parameterized by an infinity datum `D`. They were built with `D = infDatumP n F` fixed (`onCurveP n F`, `ordP n F`).
P6-L1 ("K1 as an instance") needs the parameterized form.
- **The wrapper is cheap:** `ordPD F D`, with `ordP n F = ordPD F (infDatumP n F)` by `rfl`.
- **The affine comparison is real work:** milestone 3's `ordK3` against `ordAff` at the smooth points of `yⁿ = f`.
  Estimate: 150–400 lines.

**Coming sign-off: the reduction hypotheses of P6-S4/S5.** The signed text reads "under good reduction, `p`-integrality
of the support, separable reduction of the fibres". Milestone 3 packaged its versions as signed definitions (`HintK`,
`SepRedK`, `goodRed5K`). P's proofs so far take the conditions raw:
- `μ̄` separable (`hsepμ`);
- the point conditions `PtOK`, by `ptOK_of`:
  - for `e = 1`: `F̄_y ≠ 0`;
  - for `e ≠ 1`: `F̄_y = 0` and `F̄_x ≠ 0`;
- `ᾱ ≡ 0` at the infinity places;
- `F̄` smooth, with `F̄_n(1, ·)` separable.

I will propose P's packaged definitions, with sanity tests, once the soundness assembly shows the exact list. P7's
prime search must then establish them at cofinitely many primes.

**Revised estimate:**

| part | lines |
|---|---|
| done | 6,893 |
| (c) at infinity: the bridge `OverPlσP (.inr w) ↔ OverPlσP` on `C.atInf` at `(0, u)` | 200–350 |
| (c) reduction: `redDivσP` at reduced points, distinctness, Frobenius stability and algebraicity of `redDivσP`, degree | 500–900 |
| `ordRedP`, P6-S4/S5 assembly (with `solvable_of_linEqP`) | 400–700 |
| P6-L1 | 150–400 |
| `supportP` | 1,200–2,500 |
| D | 800–2,000 |
| **P6** | **≈ 10,150–13,750** |

The trigger is 15,500.

#### 2.27.20 P6-L1 has no consumer: a proposed amendment to P6-D4/D5 (2026-12-11; for sign-off)

**The lead's question.** Does anything in P6–P8 need K1 as an instance of the plane model? `integrateM4` hands K1
inputs to milestone 3's run.

**Finding: nothing does.** Every consumer, checked:
- **K1 inputs that are not class P** go to `integrateM3` (`S4 := S3 ∨ (ClassP ∧ den ≠ 0)`, §2.17). Their soundness
  and completeness are milestone 3's, through `integrateM3`'s own fields, on milestone 3's model. P's model is never
  read.
- **Inputs in both `S3` and class P** (the Fermat cubic, for example) take the class P path, because the dispatch
  puts class P first (§2.25.2, P5-D7). Their proofs are P's, on P's model (`ordP`, `LinEqP`, P7's plane
  `torsion_iff_red`). Milestone 3's model is never read. If `integrateM4`'s final dispatch sent some of them to
  `integrateM3` instead, they would use milestone 3's proofs alone. Neither route compares the two models.
- **P6:** `ordRedP`, P6-S4/S5 and `prinOfP` are stated and proved on `onCurveP n F`/`ordP n F` only. The code agrees:
  `ordK3`, `onCurveK3`, `LinEqK3` and `infDatumK1` appear in `Risch/AlgC/M4/` only in docstrings (`PrinP`, `DegZero`,
  `TorsP`), which name the milestone 3 lemma each one adapts.
- **P7:** the plane `torsion_iff_red`, the prime search and `ratBranchP` are on P's model, over class P inputs.
- **P8:** `completeOn_M4` composes the class P path's results with `completeOn_M3`/`integrateM3`'s fields. It
  states nothing that relates `ordK3` to `ordP`.

The bridge's only purpose was decision 2's wording (§1.2 item 2, "every signed K1 text stays verbatim, as an
instance of the general one"; Q4's open item in §2.17). That is uniformity, which no proof consumes.

**What dropping it means.** In practice this is §2.27.4 decision 2's alternative (b): P's model sits beside milestone
3's. Milestone 3's signed texts stay verbatim, as before, but they are no longer literal instances of P's. That
reverses part of the lead's §1.2 item 2 and closes Q4's open item as "not needed". It is stated here so the sign-off
covers it.

**Proposed amendment (P6-D4/D5, fixed-datum form, as built in `P6/Model.lean`):**
- **P6-D4′** `onCurveP (n : ℕ) (F : K[X][X]) : PtK3 K → Prop`:
  - `.inl (ξ, η)` holds when `F(ξ, η) = 0`;
  - `.inr u` holds when `(topF n F).IsRoot u`, where `topF n F = F_n(1, Y)` is `(infDatumP n F).R`.
- **P6-D5′** `ordP (n : ℕ) (F : K[X][X]) (b : Fin n → K[X]) : PtK3 K → WithTop ℤ`:
  - at `.inl (ξ, η)`, `ordAff F (bivOfVec b) ξ η`, the order of `Σ bₖ(x)yᵏ` along `parP F ξ η`. This is D-S1 on P:
    the parameter is `x − ξ` when `F_y(ξ, η) ≠ 0`, else `y − η`, unchanged;
  - at `.inr u`, `ordInfDatum (infDatumP n F) b u`.
- **P6-D6, P6-S4/S5, P6-S6** read `onCurveP n F`/`ordP n F` in place of `onCurveP F D`/`ordP F D`. No other signed
  text changes.
- **P6-L1 is dropped.** §2.27.6's estimate loses its 150–400 lines.

**Proposed known-debt entry** (`notes/known-debt.md` is the main session's file, so the text is for the lead):
"Two reduction models: milestone 3's Kummer model (`onCurveK3`/`ordK3`) and milestone 4's plane model
(`onCurveP`/`ordP`, ADR 0062 P6). Inputs in both classes take the plane path. Unifying them needs the affine
comparison `ordK3 n f b P = ordP (Yⁿ − f) b P` at the smooth points of `yⁿ = f`, about 150–400 lines (ADR 0062
§2.27.20). No proof consumes it."

**The alternative**, if the lead keeps decision 2's (a): build `ordPD F D` (by `rfl` against `ordP`), and do P6-L1
after `supportP` and D, before P6's gate, as the lead directed.

#### 2.27.21 P6-D4′/D5′ signed off (the lead, 2026-12-11)

- **P6-D4′/D5′ are signed off** in the fixed-datum form of §2.27.20 (`onCurveP n F`, `ordP n F`), as built in
  `P6/Model.lean`. P6-D6, P6-S4/S5 and P6-S6 read them.
- **P6-L1 is dropped.**
- **§1.2 decision 2 and §2.17's Q4 are closed** as recorded in §2.27.20: P's model sits beside milestone 3's, whose
  signed texts stay verbatim.
- The `notes/known-debt.md` entry (text in §2.27.20) goes to the session that owns that file.
- The link at infinity is done: `overPlσP_inf_iff`/`overPlσP_inf_iff_P` (`P6/InfLink.lean`, 155 lines).

#### 2.27.22 The link at infinity and the reduction lemmas (2026-12-11, 8,292 lines)

Standard axioms, no `sorry`; T8 scan clean at 1,398 listed. 1,399 lines since §2.27.19.

| file | content | lines |
|---|---|---|
| `InfLink` | `overPlσP_inf_iff(_P)`: a point over a place `w` at infinity is a point over `w` as a finite place of `C.atInf` at `(0, u)` | 155 |
| `ELink` | `mult_eq_e`: at a point over a place with `v(π(x)) = exp(−e)`, `mult_η F(ξ, ·) = e` (B1 `order_parAt_eq_val` with `parP` as a `ParAt`, and `ordAff_C`) | 160 |
| `RedInj` | `red_inj_pt`: reduction is injective on points whose multiplicity does not grow under reduction | 100 |
| `RedDivP` | `redDivσP_at_fin` (the plane `redDiv_at_red3`), `place_uniqueP`, `pt_factsP` | 273 |
| `RedDivInfP` | `redDivσP_at_inf` | 134 |
| `RedDegP` | `redDivσP_deg`: `deg D̄ = degWK s m` (`ncard_ptsP_fin/_inf`) | 212 |
| `RedFrobP` | `redDivσP_frob`, `redDivσP_alg`, `redDivσP_onCurve` (`ptsRedσP_witnessed/_inf`) | 367 |

**A new raw hypothesis, `hmult`.** At each listed finite point, the multiplicity `e_w` of `η` in `F(ξ, ·)` does not grow
under reduction: `mult_{η̄} F̄(ξ̄, ·) ≤ e_w`. Without it two points of a ramified fibre can collide mod `p` while every
other condition holds: `F̄_y = 0` and `F̄_x ≠ 0` at the reduced point say nothing about how many points merged there.
The order search needs it anyway. Its rows clear denominators with `ord_{P̄}(x − ξ̄) = e_w` (`condP`), which is
`mult_{η̄} F̄(ξ̄, ·)` when `F̄_x ≠ 0` (`ordAff_xsub`). For `e_w = 1` it is the existing condition `F̄_y ≠ 0`.
`mult_eq_e` is what lets P7 show it at cofinitely many primes: over `𝕂` the multiplicity is `e_w`, so the `e_w`-th
Hasse derivative of `F(ξ, ·)` at `η` is a nonzero algebraic number. It goes into the packaged hypotheses at the
P6-S4/S5 sign-off, stated on reduced data at the roots of `μ̄`, as `PtOK` is.

The other raw hypotheses read so far: `π`'s `p`-integral with `Π π̄` separable (milestone 2's `sep_fibreK`, read with
`f = 0`, where its third clause is trivial); `HintK` and its analogue for the witnesses at infinity (`μ`, `ys₀`
integral); `F` integral; `SmoothCp`; `F̄_n(1, ·)` separable.

**Revised estimate.** The reduction lemmas took 1,244 lines against 500–900. The overrun was `mult_eq_e` and
`red_inj_pt`, which milestone 3 did not need because there `y = f^{1/n}` fixes every multiplicity. The link at
infinity took 155 lines against 200–350.

| part | lines |
|---|---|
| done | 8,292 |
| `ordRedP`, P6-S4/S5 assembly, the reduced-data form of the hypotheses | 600–1,000 |
| `supportP` | 1,200–2,500 |
| D | 800–2,000 |
| **P6** | **≈ 10,900–13,800** |

The trigger is 15,500.

#### 2.27.23 P6-S4 proved; sign-off request: the reduction hypotheses and `ordRedP`'s body (2026-12-11, ≈ 9,250 lines)

**Done since §2.27.22** (standard axioms, no `sorry`; T8 clean at 1,413 listed):
- `OrdRedP`: **P6-D8 `ordRedP`'s body** (below), `ordSearchP_some/_isSome`, and `Test/Adr62P6OrdRed.lean`.
- `PtPlaceP`: `exists_listed_of_ptP`. Every point over a root of `π` lies over a listed place: the kernel of
  evaluation is a prime over `(π)`, and `fibre_complete_of_basis` lists every such prime.
- `RedRowsP`: the run's reduced equations are `redBivσ σ₀ C.toPoly` and, at infinity, `Fst n` of it.
- `RedClassP`: `red_fibre_pt`/`red_inf_pt`. Every point of `C̄` over a fibre, or at infinity, is a reduced witness
  point `(ᾱ(t), ȳ(t))`.
- `OrdSoundP`/`OrdSoundP2`: `hge_fibP`, `hge_offP`, `hge_infP` (the plane `hge_*3`), with milestone 2's `qBarK` read
  through `SepRedK R σ₀ s 0`.
- `OrdSoundMainP`: **`ordRedP_sound_raw`**, P6-S4 with the raw hypotheses below.

**Test** (`Test/Adr62P6OrdRed.lean`, at the `ZMod 7` level). On the Fermat cubic, take `D = (0, 1) − (1, 0)`: two
flexes, one unramified and one with `e = 3`.
- The search answers 3, and `N·D` is solvable exactly at `N = 3, 6` among `1..6`.
- `3D` has order 1.
- Negative controls: a degree-1 divisor has no order (`none`); `2D` has order 3.

**Request 1: P6-D8's body, as built.**
- **Unknowns:** `unkP n M`, the coefficients of `xˡyᵏ` with `k < n` and `k + l ≤ M`.
- **The bound `M`:** `max(n − 1, dq − N·min(0, min m_∞))`, where `dq = Σ aᵢ·deg πᵢ = deg q̄`. `natDegree_bVec_le` needs
  `n − 1 ≤ M`, and the soundness proof needs `M ≥ dq − N·m_w` at each place at infinity.
- **Finite rows:** `rowsFinP` at each witnessed place, `ord(b) ≥ e·a + N·m` (`condP`).
- **Rows at infinity:** `rowsInfP` at each witnessed place at infinity. These are the finite rows on `F̄*`, with the
  unknowns remapped to `(k, M − k − l)` and the condition `M − dq + N·m_w`.
- **Search:** the lazy search from `N = 1`.
- **Inputs:** `F̄` and `F̄*` are the curve's and the curve at infinity's lower coefficients mod `p` (`redListP`), so
  every input is computed from `f`.

**Request 2: the packaged reduction hypotheses of P6-S4/S5, proposed as P6-D14 `RedHypP R σ₀ C s : Prop`.**
Soundness read exactly these:

| field | content | milestone 3 analogue |
|---|---|---|
| `intF` | `BivIntK R C.toPoly` (`F` is `p`-integral) | `goodRed5K`'s integrality |
| `good` | `SmoothProjP n F̄`, with `F̄ = redBivσ σ₀ C.toPoly` | `goodRed5K` |
| `topSep` | `F̄_n(1, ·)` separable | the leading-coefficient unit |
| `hint` | `HintK R s` (finite witnesses: `μ`, `α`, `ys₀` integral) | M2-D21, as signed |
| `hintInf` | the same for the witnesses at infinity | `HintInfK` |
| `piInt`, `piSep` | `πₖ` integral and `Π π̄ₖ` separable | `SepRedK`'s first two clauses |
| `ok` | at each finite witness `w` and each root `t` of `μ̄_w` in `𝓀[𝕂]`, at `P̄ = (ᾱ(t), ȳ(t))`: `F̄(P̄) = 0`; if `e_w = 1` then `F̄_y(P̄) ≠ 0`; if `e_w ≠ 1` then `F̄_y(P̄) = 0` and `F̄_x(P̄) ≠ 0`; and `mult_{ȳ(t)} F̄(ᾱ(t), ·) ≤ e_w` | `SepRedK`'s third clause; Kummer `e` is automatic |
| `okInf` | at each witness at infinity: `e_w = 1`, and the same point conditions on `F̄*` at `(0, ȳ(t))` | `HintInfK`'s side |

- **`ok` and `okInf` are stated geometrically.** `ptOK_of` converts them to the rows' computed form (`PtOK`: the
  computed `κ` inverts the derivative), so the rows' encoding stays out of the signed text.
- **Completeness should need nothing more.** `rowsPlace_of_ord` also needs `μ̄_w` separable. I expect to derive that,
  as milestone 3's `musep_redK3` does: distinct roots give distinct points (`ptsRedσP_witnessed`), and reduction is
  injective on them (`red_inj_pt`, using `ok`'s multiplicity bound).
- **P7's obligation:** show each field at all but finitely many primes. For `ok` that follows from `mult_eq_e`: over
  `𝕂` the multiplicity is exactly `e_w`, so the `e_w`-th Hasse derivative is a nonzero algebraic number.

**Proposed sanity tests**, on the Fermat cubic with the flex support of the test above:
- at `p = 7` the hypotheses hold;
- at `p = 3`, `good` fails (`F̄ = (x + y − 1)³`);
- with the ramified flex mislabelled `e = 1`, `ok` fails (`F̄_y = 0` there);
- with two fibres whose `π` coincide mod `p`, `piSep` fails.

**Then:** P6-S4/S5 restated on `RedHypP`, by a wrapper over `ordRedP_sound_raw`.

**Revised estimate.**

| part | lines |
|---|---|
| done | ≈ 9,250 |
| P6-S5 (completeness: `solvable_of_linEqP` from `rowsPlace_of_ord`/`rowsInf_of_ord`; `μ̄` separable) | 500–900 |
| `RedHypP`, its tests, the S4/S5 wrappers | 200–400 |
| `supportP` | 1,200–2,500 |
| D | 800–2,000 |
| **P6** | **≈ 11,950–15,050** |

The upper end is within about 450 lines of the 15,500 trigger. The wide ranges are `supportP` and D, which I
have not yet surveyed in detail. I will survey them before starting, as for C.

#### 2.27.24 P6-D8 and P6-D14 signed off; how P7 establishes `RedHypP` (2026-12-11)

**Sign-off** (the lead, 2026-12-11):
- P6-D8 `ordRedP`'s body is signed off as built (§2.27.23, request 1).
- P6-D14 `RedHypP` is signed off with the four sanity tests (§2.27.23, request 2).
- The known-debt entry for the two reduction models is in `notes/known-debt.md` §42 (`d1b9ee60`).

**Each field holds at all but finitely many primes, and is decidable from computed data.** Write `F̄` for `F`
reduced through `R` (`σ₀`), and for a witness `w` write `ᾱ_w`, `ȳ_w` for the reductions of `α_w`, `ys₀_w`. Almost
every field says that finitely many nonzero elements of `K`, each computed from `f` and the witnesses, are `R`-units.
A nonzero element of a number field is a unit at all but finitely many degree-one primes. The run decides each field
from the same computed elements (`pIntK`/`pUnitK`), or from a computed certificate reduced mod `p`. Neither needs
`𝓀[𝕂]`.

| field | why it holds at all but finitely many primes | decided from |
|---|---|---|
| `intF` | finitely many coefficients of `F` | `pIntK` on each coefficient (`BivIntK`) |
| `good` | milestone 4's C2 certificate (`primeSearch_cofinite`) | C2's certificate reduced mod `p` (`smooth_aff_red` and its infinity part) |
| `topSep` | `F_n(1, ·)` is separable over `K` (H2), so `Res(F_n(1,·), F_n′(1,·)) ∈ K` is nonzero | `pUnitK` of that resultant, or H2's Bézout pair mod `p` |
| `hint`, `hintInf`, `piInt` | finitely many witness coefficients | `polyIntK` |
| `piSep` | the `π_k` are distinct monic irreducibles, so `Π π_k` is separable and its discriminant is nonzero | `pUnitK` of `disc(Π π_k)`, as milestone 2's `SepRedK` |
| `ok`, point on `F̄` | automatic from `intF`, `hint`: `F(α_w, ys₀_w) ≡ 0 mod μ_w`, and reduction is a ring map on integral elements | — |
| `ok`, `e_w = 1`: `F̄_y ≠ 0` | `F_y(α_w, ys₀_w) ≢ 0 mod μ_w` (the point is unramified), so its norm `N_{w,y} = Res_t(μ_w, F_y(α_w(t), ys₀_w(t)))` is in `K` and nonzero; `F̄_y` is nonzero at every root of `μ̄_w` iff `N_{w,y}` is an `R`-unit (`μ_w` monic and integral) | `pUnitK N_{w,y}`, or the run's computed inverse (`oInvP`, as `PtOK`) |
| `ok`, `e_w ≠ 1`: `F̄_y = 0`, `F̄_x ≠ 0` | `F_y(α_w, ys₀_w) ≡ 0 mod μ_w` over `K` (a ramified point), so its reduction vanishes; `F_x(α_w, ys₀_w) ≢ 0` (smoothness), so `N_{w,x} = Res_t(μ_w, F_x(α_w(t), ys₀_w(t)))` is nonzero | `pUnitK N_{w,x}` |
| **`ok`, the multiplicity bound** | see below | `pUnitK N_{w,e}` |
| `okInf` | `e_w = 1` at infinity on P (`F_n(1, ·)` separable makes `t` a uniformizer); a witness property, checked as data. The point conditions on `F̄*` at `(0, ū)` are `F̄_n(1, ū) = 0` (automatic) and `∂_w F̄*(0, ū) = F̄_n′(1, ū) ≠ 0`, which is `topSep` | `w.e == 1`, and `topSep` |

**The discriminant-type condition behind the multiplicity bound.** Let `∂^{[k]}_y` be the `k`-th Hasse derivative in
`y`, so `∂^{[k]}_y yʲ = C(j, k) y^{j−k}`. For a polynomial `G(y)` over a field, `mult_η G ≤ e` iff
`(∂^{[e]}_y G)(η) ≠ 0`, given that `η` has multiplicity at least `e`. Over `𝕂`, `mult_eq_e` gives multiplicity exactly
`e_w` at every point over `w`, so `(∂^{[e_w]}_y F)(α_w(θ), ys₀_w(θ)) ≠ 0` at every root `θ` of `μ_w`. Equivalently
the norm

  `N_{w,e} := Res_t(μ_w(t), (∂^{[e_w]}_y F)(α_w(t), ys₀_w(t))) ∈ K`

is nonzero. Mod `p`, reduction cannot lower a multiplicity (`mult_le_red`). So the bound
`mult_{ȳ_w(t)} F̄(ᾱ_w(t), ·) ≤ e_w` holds at every root `t` of `μ̄_w` iff `(∂^{[e_w]}_y F̄)(ᾱ_w(t), ȳ_w(t)) ≠ 0` at every
root, iff `Res_t(μ̄_w, (∂^{[e_w]}_y F̄)(ᾱ_w, ȳ_w)) ≠ 0`, iff `N_{w,e}` is an `R`-unit (`μ_w` monic and integral, so
the resultant commutes with reduction). The Hasse derivative keeps this valid when `p ≤ e_w`. That case does not
arise here, since `p ≥ n + 2 > e_w`.

For `e_w = 1` this is the `F̄_y` condition: `N_{w,1} = N_{w,y}`. Both `N_{w,e}` and `N_{w,x}` are resultants of
`K`-polynomials built from `f` and the witness, so they are rule-9c computed data.

**P7's obligation**, then, is one lemma per row, in the shape of `primeSearch_cofinite`. For each field, the set of
degree-one primes where it fails is contained in the finite set where a listed nonzero element of `K` is not a unit,
or where C2's certificate does not reduce.

#### 2.27.25 P6-S4/S5 proved; the survey of `supportP` and D (2026-12-11, ≈ 10,500 lines)

**Done since §2.27.24** (standard axioms, no `sorry`; T8 clean at 1,439 listed):
- **P6-D14 `RedHypP`** with the four sanity tests (`Test/Adr62P6RedHyp.lean`: holds at `p = 7`; fails `good` at
  `p = 3`, `ok` with `e` mislabelled, `piSep` with colliding fibres). **P6-S4 `ordRedP_sound`** on `RedHypP`.
- **P6-S5 `ordRedP_complete`**, proved. Its pieces:
  - `DvdP`: `dvd_of_ordAff_ge`, the plane `dvd_of_ordK_ge`.
  - `MusepP`: `μ̄` separable at every witness. It is derived from `RedHypP`, as the ADR expected; no new hypothesis.
  - `CompHelpP`: `domP`, `qD_at_pt`, and orders at infinity under multiplication.
  - `OrdCompP`/`OrdCompP2`: `exists_b_of_linEqP` and `solvable_of_linEqP`.
  - `OrdCompMainP`: the theorem itself.
- **`ResAlgP`: `isAlgebraic_residue`.** `ordFuelP_bound` needs `𝓀[ℚ̄_p]` algebraic over `ZMod p`, which was not on
  the pin. It is proved from Mathlib's spectral norm, in about 50 lines (mathlib-feedback §2.13).

**Survey: `supportP` (P6-D3, with P6-S1's completeness).** Milestone 1's fibre producer (`FibreDefs`, `FibreQ`,
`FibreNF`, `FibreProof`, `FibreOf`: about 1,050 lines) and milestone 2's `supportNK` (about 1,030 lines) do this
for `yⁿ = T`.
- **Reusable unchanged:** factoring over `ℚ(α) = ℚ[x]/(π)` (F1/F2's deliverable), the residue data by primitive
  element (`resNF`, `alphaIn`, `resAB`), the separators, and the precision handling of `supportNK`.
- **Replaced for P:**
  1. the factored polynomial `Yⁿ − T(α)` becomes `F(α, Y)`;
  2. the unramified series `rootSer` (an `n`-th root) becomes P's Hensel series (`hList`'s algorithm over
     `ℚ[z]/(μ)`);
  3. the closed-form ramified place `ramW` (`x = z + c tⁿ`) becomes general Puiseux data at a multiple root of
     `F(α, ·)`: the x-branch in `s = y − η`, an `e`-th root of a unit series to reach `x = α + c tᵉ`, and series
     reversion for `y(t)`;
  4. at infinity, the unramified producer on `C.atInf` with `π = t`.
- **Proofs:** that each computed witness passes `checkPlaceK`, by the agreed route of uniqueness of the truncated
  expansion against `exists_checked_ram_P`/`exists_checked_unram_P` (§2.27.8–9); and fibre completeness from the
  factorization (`e` = the factor's multiplicity on a smooth curve).
- **Estimate: 1,500–3,000**, against §2.27.9's 1,200–2,500. The ramified producer and its proof are the uncertain
  part (600–1,200 of it).

**Survey: D (`prinOfP`, P6-D10/S6).** Milestone 3's `prinOfK3` stack is about 1,700 lines (`PrinOfInf3`, `PrinInf3`,
`InfCondSpec3`, `PrinCleared3`, `PrinHlen3`, `PrinKGen3`, `PrinKSpec3`, `PrinOfQ3`), on milestone 1/2's generic layer.
- **Reusable:** `condAll`/`condVec` (the conditions at a witnessed place read `elemSeries`, which is
  curve-generic); `combU`, `PCert`, `checkPrinRest`/`prin_sound_of`; milestone 2's generator and precision lemmas.
- **Soundness is by construction:** the body self-checks with `checkPrinRest`, as `prinOf3` does.
- **Replaced for P:**
  1. the unknowns, `unkP` with P's weighted bound;
  2. the conditions at infinity, which become `condVec` on `C.atInf`'s witnesses with reflected coordinates (as
     `rowsInfP` does), instead of milestone 3's Kummer `condInf3`/`condInfMono`;
  3. the inverse `invOf`, on `mcPowP`.
- **Completeness:** the precision bound and the pole-clearing at infinity. Milestone 3's `InfCondSpec3`,
  `PrinCleared3` and `PrinHlen3` are K1-specific, about 785 lines. P's versions should be shorter, because infinity is
  a finite place of `C.atInf`, but that is not yet shown.
- **The `K` version:** P8's R-B path reads it over the residue fields `Kᵢ`, as `prinOfK3`.
- **Estimate: 1,100–2,000.**

**Narrowed estimate.**

| part | lines |
|---|---|
| done | ≈ 10,500 |
| `supportP` and P6-S1's completeness | 1,500–3,000 |
| D (`prinOfP`, P6-S6, over `K`) | 1,100–2,000 |
| **P6** | **≈ 13,100–15,500** |

The upper end reaches the 15,500 trigger, so I stopped here (the lead's instruction) instead of starting `supportP`.

#### 2.27.26 The place producer of `supportP` (2026-12-11, ≈ 11,400 lines)

The lead (2026-12-11): the trigger is raised to 17,500; the ramified part of `supportP` comes first. Before writing it,
check whether `checkPlaceK`'s witness format can take the branch with `t = y − η` as the parameter, and if not, say what
the conversion costs.

**The format does not take it.** `PlaceWK.xs` (`Risch/GC/Generic.lean:66`) computes `x(t) = α + c·tᵉ` from `α`, `c` and
`e` alone. The checker (K0-E6, signed) has no field for a general `x`-series. The branch with parameter `t₀ = y − η`
(`x = α + τ(t₀)` by Hensel in `x`) would have to be converted:
- an `e`-th root of the unit `τ/(c·t₀ᵉ)`, to get `t = t₀·(τ/(c·t₀ᵉ))^{1/e}`;
- the reversion `t₀(t)`, to get `y(t)`.

Both would be computed mod `μ`, with proofs against Mathlib's `substInvOfIsUnit`. The cost would be about 300–500
lines on top of the producer.

**A normalization avoids the conversion.** Fix `x = α + c·tᵉ` and write `y = η + t·W`.
- Over `K[z]/(μ)⟦t⟧`, `F(α + c·tᵉ, η + t·Z) = tᵉ·H(Z)`, and `H mod t = c·F_x(α, η) + a₀ₑ·Zᵉ` (`shP_eq`). Here `a₀ₑ` is
  the `e`-th Taylor coefficient of `F(α, ·)` at `η`.
- With `c = −a₀ₑ/F_x(α, η)`, `W(0) = 1` is a simple root: the derivative is `e·a₀ₑ ≠ 0` in characteristic 0. Plain
  Hensel in `Z` then gives the branch (`branchH`). The parameter `t` is `y − η` up to the unit `W`.
- From `t²` on, each coefficient solves one linear equation: `Y_L·υ(0) = −[t^{L+e−1}] F(x, Y mod t^L)`.

This is the lead's "plain Hensel" with the roles of `x` and `y` exchanged. `ram_branch` already uses this
normalization: after rescaling, the coefficient of `t` in `σ` is 1. The signed witness format is unchanged. The same
producer covers `e = 1`, with `c = 1` and `W(0) = −F_x/F_y`.

**Built** (standard axioms, no `sorry`; T8 clean at 1,440 listed):
- `BranchH` (236 lines): `shP_eq`, `branchH`.
- `PlaceProdP` (194 lines):
  - the computable `invModK`, `coefF`, `liftYs`, `a10P`, `a0eP`, `cwP`, `dinvP`, `ysP`, `placeP`. Every value is read
    off `PlaceWK.G` of a prefix witness, the checker's own computation.
  - `ev_coefF` and `liftYs_spec`.
- `PlaceCheckP` (144 lines): `hensel_conj_of` (`extW_hensel`'s argument, for any witness), `fPS_eq_comp`, and the values
  of `a10P` and `a0eP`.
- `PlaceMainP` (299 lines), **`checkPlaceK_placeP`**. Under these hypotheses, `placeP`'s witness passes `checkPlaceK`
  on the power basis, with at least `N` coefficients:
  - `π(α) = 0`, with `π` separable;
  - `η` is a root of `F(α, ·)` of multiplicity exactly `e`;
  - `F_x(α, η) ≠ 0` when `e ≥ 2`;
  - a uniformizer: `π` when `e = 1`, and when `e ≥ 2` a `G(x, y)` with `η` a simple root of `G(α, ·)`;
  - a residue generator of value `z`.

**Size.** The place producer is 873 lines, the unramified case included. §2.27.25 estimated 600–1,200 for the ramified
part alone.

**Left for `supportP`** (estimate 800–1,400, so `supportP` ≈ 1,700–2,300; the §2.27.25 survey said 1,500–3,000):
- the fibre producer over a finite `π`:
  - factoring `F(α, Y)` over `K(α)`, with multiplicities;
  - the residue data `μ`, `α`, `η` and the generator, as milestone 1's `resNF`;
  - the uniformizer `G`, which is the factor `g` itself: `η` is a simple root of `g(α, ·)`, because `g` is irreducible
    over a field of characteristic 0;
  - the separators;
  - `checkFibreK`'s sum `Σ eᵢ·deg gᵢ = n`.
- the fibre at infinity: the same producer on `C.atInf`, with `π = t`;
- the assembly of `supportP`, and `SuppFacts` on it.

**Sign-off.** `supportP`'s body (P6-D3) fixes which witnesses the run uses and at what precision. It is a producer, as
`ordRedP`'s body is (P6-D8, signed off as decision 1). Its body will come for sign-off with the fibre assembly, before
P6's gate.

**Estimate.**

| part | lines |
|---|---|
| done | ≈ 11,400 |
| the rest of `supportP` | 800–1,400 |
| D (`prinOfP`, P6-S6, over `K`) | 1,100–2,000 |
| **P6** | **≈ 13,300–14,800** |

This is within the 17,500 trigger.

#### 2.27.27 D done (P6-D10, P6-S6); `supportP`'s body (2026-12-11, ≈ 13,100 lines)

The lead (2026-12-11): continue with D, then the rest of `supportP`; bring `supportP`'s body for sign-off with the
fibre assembly, before P6's gate.

**D is done** (1,573 lines; standard axioms, no `sorry`; T8 clean at 1,440 listed):
- `PrinOfP`: **P6-D10 `prinOfP`** (body over `K`), with `prinOfP_check` (an answer passes its self-check). The body:
  - `δ = Π πₖ^{Aₖ}` (`clearExpK`);
  - unknowns `unkP n M`, `M = max(n − 1, deg δ − min(0, min m_∞))`;
  - rows `condAllK ++ condInfP`. `condInfP` reads `ord_w(u*) ≥ M − deg δ + m_w` on `C.atInf`, with
    `u* = t^M·u` (`uStarP`);
  - a nonzero `kernelF` vector, the inverse `invOfP` on `mcPowP`, and the self-check `checkPrinRest` on
    `powBK`/`mcPowP`.
- `InfBoundP`, **the degree bound at infinity over `K`** (`weight_le_of_val`): poles of order `≤ M` at every place
  at infinity give `deg uₖ + k ≤ M`. The proof uses the radical of `(t)` on `C.atInf` and `topF` separable
  (`top_zero_of_mem`); it needs no algebraic closure and no points. It also gives `L(0) = K` on P
  (`eq_const_of_noPolesP`).
- `PrinLinP`, `PrinInfP`, `PrinRepP`, `PrinKerP`, `PrinGenP`: the remaining pieces.
  - The rows at infinity are linear.
  - Every place at infinity is listed.
  - `v(p(x)) = exp(e·deg p)` at infinity.
  - A row block vanishes iff the value bound holds.
  - The kernel and generator lemmas.
  - `invOfP_some`.
- `PrinSpecP`, **P6-S6**:
  - `prinOfP_sound`: self-check, then `prin_sound_mixed` on any `SuppFacts` support.
  - `prinOfP_complete`: on P, under `precPP`, a principal `wdiv s m` gives an answer.

**Two things for the lead:**
1. **`precPP`** (P6-S6's precision hypothesis) is milestone 2's `precPKFin` at the finite places, plus, at each place
   at infinity, `e = 1` and `M − deg δ + m_w < #ys`. The `e = 1` clause is checkable data. It is true on P, where
   `topF` is separable, and `supportP` produces it by construction. Completeness needs it because the rows at
   infinity read `ord_w(t) = 1`. P6-D10's signed text says "at infinity (`e = 1`)".
2. **A signature-only change in milestone 2/3 files** (`1634dfd0`). `condVecK_combUK`, `linL_condAllK`,
   `condVecK_zero_iff(_val)`, `condAllK_zero_iff`, `ordFin_exactK` and `ordInf_exact3(_S)` took
   `hmax : BasisFacts C (powBK n) (mcPowK C)`; they now take any structure constants. The proofs used `hmax` only as
   `BasisFacts`. No statement check pins these lemmas, and `lake build Risch` passes.

**`supportP`'s body** (P6-D3; `SupportP.lean`, for sign-off with the fibre assembly):
- `supportP F S inp N`: the fibres over the monic irreducible factors `π` of `hermP`'s `V` (`factorQ`), and the fibre
  at infinity.
- `deg π = 1` (`fibreQP`): the factors `(g, e)` of `F(a, Y)` over `ℚ`, each witnessed by `placeP`.
  - A linear `g` has `μ = π`, `y(0) = −g₀`, and residue generator `x`.
  - Any other `g` has `μ = g`, `x(0) = a`, `y(0) = z`, and residue generator `y`.
- `deg π ≥ 2` (`fibreNFP`): the factors of `F(α, Y)` over `ℚ(α)` (F2), with milestone 1's residue data `resNF`.
- At infinity: `fibreQP` on `C.atInf` over `t`.
- The uniformizer is `π(x)` when `e = 1`, and `g(x, y)` when `e ≥ 2`. The separators are the factors' coordinates.
- The precision is the parameter `N`. The run passes the precision `precPP` needs, as milestone 2's `supportNK` does.

`Test/Adr62P6SupportP.lean` (7.8 s, 4.7 GB) runs on `y³ = x³ + 1`. Every fibre passes `checkFibreK`, including the
totally ramified places over `x + 1` and over `x² − x + 1` (`e = 3`) and the two places at infinity. The negative
controls are rejected: `e` relabelled to 1, a coefficient of `y(t)` perturbed, and the place dropped.

**Left:** P6-S1's completeness for this body, i.e. that `supportP`'s fibres pass `checkFibreK`. This needs:
- the exact multiplicity from the factorization;
- `F_x ≠ 0` at the ramified points (smoothness, as `exists_placeW_P`);
- the uniformizer and residue generator;
- `Σ eᵢ·deg gᵢ = n`;
- the separators;
- the assembly into `SuppFacts`.

Estimate 900–1,300. Then P6's gate prerequisites: mutation tables and statement pins.

| part | lines |
|---|---|
| done | ≈ 13,100 |
| P6-S1 for `supportP` | 900–1,300 |
| **P6** | **≈ 14,000–14,400** |

#### 2.27.28 P6-S1 for `supportP`: the fibres over `ℚ` (2026-12-11, ≈ 13,900 lines)

Built since §2.27.27 (standard axioms, no `sorry`):
- `SuppAuxP`, `FibQAuxP`, the generic pieces:
  - the exact multiplicity of a root of one factor of a factorization (`mult_of_factors`);
  - `F_x ≠ 0` at points with `F_y = 0` (`fx_ne_zero_of_smooth`, smoothness over `ℚ̄` through an embedding);
  - `F(a, Y)` over the residue field (`fibAtQ_map`).
- `FibQPlaceP`, `checkPlace_placeQP`: every place of a fibre over `π = x − a` passes `checkPlaceK`, for linear and
  higher-degree factors and for ramified places.
- `FibQFibreP`, `checkFibre_fibreQP`: the fibre passes `checkFibreK`. The proof covers the degree sum
  `Σ eᵢ·deg gᵢ = n`, the separators (a factor vanishes at its own place and at no other) and the pairs.
- `fibreQP` now names its place `placeQP` (a definitional refactor; the test is unchanged).

**Left:**
- The fibres over `π` of degree `≥ 2` (`fibreNFP`, over `ℚ(α)`). Milestone 1's `placeNF_spec` derives the residue
  data facts of `resNF` (`μ` irreducible of degree `deg π·deg g`, the root `A` of `π` and the root `B` of `g`, the
  generator's value). It does so inside a Kummer-specific theorem, so those facts must be extracted. The multiplicity
  and separator arguments carry over with coprimality over `ℚ(α)` in place of minimal polynomials over `ℚ`. Estimate
  400–600.
- The fibre at infinity is `checkFibre_fibreQP` on `C.atInf` (smooth by `smoothProjP_atInf`), over `π = t`.
- The `SuppFacts` assembly for `supportP` (≈ 100).

#### 2.27.29 Sign-offs: `precPP`, and the `prinOf` signature change (2026-12-11)

The lead (2026-12-11): "precPP and the prinOf signature change (1634dfd0): signed off; note the latter in the ADR."
- **`precPP`** (P6-S6's precision hypothesis, §2.27.27) is signed off as built.
- **The signature change** (`1634dfd0`) is signed off. Seven proof lemmas of milestones 2 and 3 took
  `hmax : BasisFacts C (powBK n) (mcPowK C)` and now take `{mcB : MaxCert K} (hmax : BasisFacts C (powBK n) mcB)`:
  `condVecK_combUK`, `linL_condAllK`, `condVecK_zero_iff`, `condVecK_zero_iff_val`, `condAllK_zero_iff`,
  `ordFin_exactK` and `ordInf_exact3`/`ordInf_exact3_S` (with `OrdInfSome3`'s use).
  - The proofs used `hmax` only as `BasisFacts`.
  - No statement check pins these lemmas.
  - Every call site still elaborates, with `mcB` inferred.
  - `lake build Risch` passes.

  P's `prinOfP` uses them with `mcPowP`.

Next: the `ℚ(α)` fibres, the fibre at infinity and the `SuppFacts` assembly. Then `supportP`'s, `prinOfP`'s and
`precPP`'s bodies come together for sign-off, followed by the gate prerequisites.

#### 2.27.30 For sign-off: the bodies of `supportP` (P6-D3), `prinOfP` (P6-D10) and `precPP` (2026-12-11, ≈ 14,300 lines)

The lead (2026-12-11): continue with the `ℚ(α)` fibres, the fibre at infinity and the `SuppFacts` assembly, then bring
`supportP`'s, `prinOfP`'s and `precPP`'s bodies together for sign-off, then the gate prerequisites.

**Done** (standard axioms, no `sorry`; T8 clean at 1,448 listed, the 8 new rows class G):
- **P6-S1 for `supportP`: `suppFacts_supportP`.** The computed support has `SuppFacts` on P. It needs `ClassPShape`,
  `topF` separable, smoothness over `ℚ̄`, `F` irreducible, and any precision `N`. The proof is 1,396 lines:
  - `checkFibre_fibreQP` covers `deg π = 1` and, on `C.atInf` over `t`, the fibre at infinity;
  - `checkFibre_NFP_core`/`checkFibre_fibreNFP` cover `ℚ(α)`, with milestone 1's `resNF` facts extracted as
    `resNF_facts`;
  - each place goes through `checkPlace_placeQP`/`checkPlace_placeNFP`, from `checkPlaceK_placeP` (§2.27.26).
- `fibreQP` and `fibreNFP` now name their places `placeQP` and `placeNFP`. This is a definitional refactor; the tests
  are unchanged.
- **Tests:**
  - `Test/Adr62P6SupportP.lean` (§2.27.27).
  - `Test/Adr62P6PrinOfP.lean` (3.9 s, 4.7 GB) on `y³ = x³ + 1`:
    - `div x` is principal, with `u = [x, 0, 0]`;
    - `div y` is principal, with `u = [0, 1, 0]`, at the totally ramified places over `x + 1` and over `ℚ(α)`,
      `α² − α + 1 = 0`;
    - the zero divisor gives a constant;
    - `P₁ − Q₁`, `R₁ − Q₁` (genus 1) and a divisor of nonzero degree are rejected;
    - `precPP` holds on each input.

  Flipped guards fail in both files.

**The bodies for sign-off** (verbatim).

`supportP` (`Risch/AlgC/M4/P6/SupportP.lean`):

```lean
/-- `F(a, Y)` over `ℚ`, `a ∈ ℚ`. -/
def fibAtQ (C : Curve ℚ) (a : ℚ) : PQ :=
  ((List.range (C.n + 1)).map fun i => pC ((Risch.GC.K.coefA C i).eval a) * pX ^ i).sum

/-- `F(α, Y)` over `ℚ(α) = NF P`. -/
def fibAtNF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (C : Curve ℚ) : Poly (NF P) :=
  ((List.range (C.n + 1)).map fun i => CPolynomial.C (NF.ofCPoly (Risch.GC.K.coefA C i)) * CPolynomial.X ^ i).sum

/-- The uniformizer's coordinates: `π(x)` when `e = 1`, else the factor's. -/
def unifP (n e : ℕ) (π : PQ) (g : List PQ) : List PQ := if e = 1 then π :: List.replicate (n - 1) 0 else g

/-- **The place of a factor `(g, e)` of `F(a, Y)`** over `π = x − a`. -/
def placeQP (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) (ge : PQ × ℕ) : Risch.GC.K.PlaceWK ℚ W :=
  if ge.1.natDegree ≤ 1 then
    placeP S C π π pX (pC (-ge.1.coeff 0)) ge.2 N (unifP C.n ge.2 π (coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 0 then pX else 0)
  else
    placeP S C π ge.1 (pC (-π.coeff 0)) pX ge.2 N (unifP C.n ge.2 π (coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 1 then 1 else 0)

/-- **The fibre over `π = x − a`** (and, on `C.atInf` with `π = t`, the fibre at infinity). -/
def fibreQP (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) : Risch.GC.K.FibreWK ℚ W :=
  let gs := factorQ (fibAtQ C (-π.coeff 0))
  ⟨π, gs.map (placeQP S C π N), sepsOf (gs.map fun ge => coordsQ C.n ge.1)⟩

/-- **The place of a factor `(g, e)` of `F(α, Y)`** over `ℚ(α)`. -/
def placeNFP {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (S : IrrCertSystem ℚ W)
    (C : Curve ℚ) (π : PQ) (N : ℕ) (ge : Poly (NF P) × ℕ) : Risch.GC.K.PlaceWK ℚ W :=
  let r := resNF C.n π ge.1
  placeP S C π r.1 r.2.1 r.2.2.1 ge.2 N (unifP C.n ge.2 π (coordsNF C.n ge.1)) r.2.2.2

/-- **The fibre over `π` of degree `≥ 2`**: the factors of `F(α, Y)` over `ℚ(α)`. -/
def fibreNFP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) :
    Risch.GC.K.FibreWK ℚ W :=
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let P := nfParams π h.1
    let gs := (F P).factor (fibAtNF (P := P) C)
    ⟨π, gs.map (placeNFP S C π N), sepsOf (gs.map fun ge => coordsNF C.n ge.1)⟩
  else ⟨π, [], []⟩

/-- The fibre over a monic irreducible `π`. -/
def fibreP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) : Risch.GC.K.FibreWK ℚ W :=
  if π.natDegree ≤ 1 then fibreQP S C π N else fibreNFP F S C π N

/-- **P6-D3 `supportP`.** The fibres over the factors of `hermP`'s `V`, and at infinity, at precision `≥ N`. -/
def supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) : Risch.GC.K.WSuppK ℚ W :=
  let V := (Risch.AlgC.M4.P3.hermP inp.C (Risch.AlgC.M4.P4.gP inp)).r.d
  ⟨(factorQ V).map fun πe => fibreP F S inp.C πe.1 N, fibreQP S inp.C.atInf pX N⟩
```

`prinOfP` (`Risch/AlgC/M4/P6/PrinOfP.lean`). M2's `condVecK`, `condAllK`, `combUK`, `monoUK`, `clearExpK` and
`maxDegK` are milestone 2's, unchanged:

```lean
/-- The unknowns' bound for `a` with `div a ≥ D`: `max(n − 1, deg δ − min(0, min m_∞))`. -/
def boundPrinP (n dδ : ℕ) (m : Mults) : ℕ := max (n - 1) (((dδ : ℕ) : ℤ) - minInfP m).toNat

/-- The reflected coordinates on `C.atInf`: `k ↦ t^{M−k}·uₖ(1/t)`, so that `u = t^{−M}·u*` (`x = 1/t`, `y = w/t`). -/
def uStarP (n M : ℕ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => recip (lget u k) (M - k)

/-- The conditions at infinity: `ord_w(u*) ≥ M − deg δ + m_w` at every witnessed place at infinity. -/
def condInfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) : List K :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    M2.condVecK C.atInf wm.1 (((M : ℤ) - dδ + wm.2).toNat) (uStarP C.n M u)

/-- **The inverse's coordinates** `u′` (of `δ′·a⁻¹`), solved over `K` on `mcPowP` within `unkP n M′`. -/
def invOfP (C : Curve K) (u : List (Poly K)) (δ δ' : Poly K) (M' : ℕ) : Option (List (Poly K)) :=
  let n := C.n
  let us' := unkP n M'
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n (mcPowP C) u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') (mcPowP C).one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

/-- **P6-D10 `prinOfP`.** A principal certificate for `wdiv s m` on P, self-checked. -/
def prinOfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let col : ℕ × ℕ → List K := fun c =>
    M2.condAllK C s m (M2.monoUK n c.1 c.2) ++ condInfP C s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none
```

`precPP` (`Risch/AlgC/M4/P6/PrinKerP.lean`; signed off as a hypothesis in §2.27.29, here as a body):

```lean
/-- `δ` of `prinOfP`. -/
def deltaP (s : WSuppK K W) (m : Mults) : Poly K := piPow (s.fins.map (·.π)) (aexpOfK s m)

/-- `M` of `prinOfP`. -/
def boundOfP (C : Curve K) (s : WSuppK K W) (m : Mults) : ℕ := boundPrinP C.n (deltaP s m).natDegree m

/-- **P6-S6's precision hypothesis** (decidable): milestone 2's `precPKFin`, and at every place at infinity `e = 1`
and `M − deg δ + m_w < #ys`. -/
def precPP (C : Curve K) (s : WSuppK K W) (m : Mults) : Bool :=
  precPKFin s m && (s.inf.places.zip m.inf).all fun wm =>
    wm.1.e == 1 && decide (((boundOfP C s m : ℕ) : ℤ) - (deltaP s m).natDegree + wm.2 < wm.1.ys.length)
```

**Rule 9c table.**

| stage | input | kind |
|---|---|---|
| `supportP` | `inp` | problem data (`f`) |
| | `V = hermP(…).r.d` | computed from `f` (P3/P4) |
| | the fibre polynomials | `factorQ V`, computed |
| | each fibre's places | the factors of `F(a, Y)` / `F(α, Y)`, computed |
| | `μ`, `α`, `η`, `rg` | computed (`resNF`, or the factor itself) |
| | `e` | the factor's multiplicity, computed |
| | `c`, `ys`, `z0`, `dinv` | computed by `placeP` |
| | `N` | a precision parameter; the run passes the bound `precPP` needs (as milestone 2's `supportNK`) |
| | `F`, `S` | services (factorization, certificates); their outputs are checked |
| `prinOfP` | `C`, `s`, `m` | problem data / computed (`s` from `supportP`, `m` from P4) |
| | `δ`, `M`, the rows, the unknowns | computed |
| | `u`, `u′` | computed (`kernelF`, `solveF`) and self-checked by `checkPrinRest` |
| `precPP` | `C`, `s`, `m` | decides a computed predicate |

No stage takes a supplied witness or sub-problem.

**Degenerate settings.**
- `V` constant: `factorQ V = []`, so there are no finite fibres and the support is the fibre at infinity
  (`suppFacts_supportP` covers it).
- `N = 0`: `precP e N = max(N, e + 1) ≥ 2`, so every witness still has `≥ 2` coefficients.
- `e ≥ 2` with the factor's coordinates as uniformizer: `deg g < n` is proved, since `g² ∣ F(a, Y)`.
- `F_x = 0` at an unramified point: there `w₀ = 0`, the uniformizer `π(x)` needs no `y`-coefficient, and
  `checkPlaceK_placeP` holds.
- `m = 0`: `prinOfP` gives a constant (tested).
- `deg m ≠ 0`: `none` (tested).
- `precPP` false: `prinOfP` stays sound (`prinOfP_sound` needs no precision). Only completeness reads `precPP`.

**Requests.**
1. Sign-off of `supportP`'s body (P6-D3) and its helpers `fibAtQ`, `fibAtNF`, `unifP`, `placeQP`, `fibreQP`,
   `placeNFP`, `fibreNFP` and `fibreP`.
2. Sign-off of `prinOfP`'s body (P6-D10) with `boundPrinP`, `uStarP`, `condInfP` and `invOfP`.
3. Sign-off of `precPP`'s body with `deltaP` and `boundOfP`.

After that come the gate prerequisites: the statement pins for P6's signed statements, and the mutation table from
`scripts/mutate_common.py` on a spec beside the draft.

#### 2.27.31 Sign-off of the bodies; P7's obligation; P6's pinned texts (2026-12-11)

The lead (2026-12-11): "supportP (P6-D3) with its helpers, prinOfP (P6-D10) with its helpers, and precPP's body:
signed off. Record in P7's design (when drafted) the obligation that the run passes supportP a precision satisfying
precPP. Now the gate prerequisites (statement pins for P6's signed statements, the mutation table), then gate P6 on its
own."

**Signed off:** the bodies of §2.27.30, as built.

**Obligation for P7's design** (to be copied into it when drafted): the run must pass `supportP` a precision `N` such
that `precPP C (supportP F S inp N) m = true` for the multiplicities `m` it then gives `prinOfP`. `supportP`'s witnesses
have `#ys = max(N, e + 1)`, and `precPP` reads `#ys` at every listed place. A sufficient `N` is computable from `m` and
`δ`. Without it, P6-S6's completeness does not apply, although `prinOfP` stays sound.

**Pinned texts.** The block below is P6's signed definitions with their helpers, and its signed statements:
- P6-D1, D3 (with `placeP` and its helpers), D4′, D5′, D6, D7, D8 (with `ordRedP`'s helpers), D9, D10, D11–D13, D14;
- `precPP`;
- P6-S1 (`suppFacts_P`, `suppFacts_supportP`), S2, S3, S4, S5, S6 (`prinOfP_sound`, `prinOfP_complete`), with `CtxP`,
  the hypothesis bundle of `prinOfP_complete`.

The texts are verbatim from the repo, with each file's context (`open`, `variable`, `section` lines) and the proofs
replaced by `sorry`. `~/scratch/adr62/p6/make_block.py` built the block from the repo once.
`~/scratch/adr62/lean/gen_p6.py` checks it against the repo:
- every definition by `pin_def`;
- the structures `RedHypP` and `CtxP` by `#same_inductive`;
- every theorem by `#same_type` and `#same_binders`.

It passes (rc 0, 67 checks). Recursive definitions (`ordSearchP`, `liftYs`) are pinned by equality proofs by induction,
since `pin_def` does not apply to them.

The negative control is `~/scratch/adr62/lean/test_p6_statements.py`. It regenerates the check from a modified copy of
the ADR and expects:
- the honest block and a whitespace-only change to pass;
- each of 38 perturbations to fail, by an elaboration or pin error, not a parse error.

The perturbations cover every definition and statement listed above. It printed `test_p6_statements: 40 of 40 cases ok`
(exit 0).

```lean
-- P6/Basis.lean
section F_Basis
open Polynomial Risch.GC Risch.GC.K CompPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def mcPowP (C : Curve K) : MaxCert K :=
  { (default : MaxCert K) with
    one := [1]
    m := (List.range C.n).map fun i => (List.range C.n).map fun j => yreduce C.n C.low (unitL (i + j)) }

section Facts
variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
local notation "ιA" => algebraMap (Polynomial K) (FF C)
end Facts
section Span
variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
end Span
end F_Basis

-- P6/Model.lean
section F_Model
open Polynomial Risch.GC Risch.AlgC.M3 Risch.G5
section Model
variable {K : Type} [Field K]
def onCurveP (n : ℕ) (F : K[X][X]) : PtK3 K → Prop
  | .inl (ξ, η) => evalAt F ξ η = 0
  | .inr u => (topF n F).IsRoot u

noncomputable def ordP (n : ℕ) (F : K[X][X]) (b : Fin n → K[X]) : PtK3 K → WithTop ℤ
  | .inl (ξ, η) => ofENat (ordAff F (bivOfVec b) ξ η)
  | .inr u => ordInfDatum (infDatumP n F) b u

end Model
section Shape
variable {K : Type} [Field K] (n : ℕ) (F : K[X][X])
end Shape
section Transfer
variable {K L k : Type} [Field K] [Field L] [Field k] [Algebra k K] [Algebra k L]
end Transfer
end F_Model

-- P6/PrinP.lean
section F_PrinP
open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4
def PrinP {K : Type} [Field K] (n : ℕ) (F : K[X][X]) (D : PtK3 K →₀ ℤ) (b : Fin n → K[X]) (q : K[X]) : Prop :=
  q ≠ 0 ∧ (∀ P, D P ≠ 0 → onCurveP n F P) ∧
    ∀ P, onCurveP n F P → ordP n F b P = ordP n F (Risch.G5.cstK n q) P + ((D P : ℤ) : WithTop ℤ)

def LinEqP {K : Type} [Field K] (n : ℕ) (F : K[X][X]) (D E : PtK3 K →₀ ℤ) : Prop :=
  ∃ (b : Fin n → K[X]) (q : K[X]), PrinP n F (D - E) b q

variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L]
section Facts
variable (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n) (hmon : F.Monic)
  (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)
end Facts
end F_PrinP

-- P6/Inf.lean
section F_Inf
open Polynomial Risch.GC Risch.AlgC.M3
variable {E : Type} [Field E]
noncomputable def infDatumP (n : ℕ) (F : E[X][X]) : InfDatum E :=
  ⟨1, 1, 1, topF n F, fun u => (sInv, sInv * HahnSeries.ofPowerSeries ℤ E (brInf n F u))⟩

section CondInf
variable {k L : Type} [Field k] [Field L] [Algebra k L]
end CondInf
end F_Inf

-- P6/RedModelP.lean
section F_RedModelP
open Polynomial Valued Risch.GC Risch.AlgC.M3 Risch.AlgC.M4
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
def OverPlσP {T : Type} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)] :
    Risch.GC.K.Place C → PtK3 T → Prop
  | .inl v, .inl (ξ, η) =>
      evalAt (C.toPoly.map (mapRingHom σ)) ξ η = 0 ∧
      ∀ (z : FF C) (b : Fin C.n → Polynomial K), Risch.G5.K.InRK C z b →
        Risch.GC.K.Place.val C (.inl v) z < 1 → Risch.G5.K.evKσ σ b ξ η = 0
  | .inr w, .inr u =>
      (topF C.n (C.toPoly.map (mapRingHom σ))).IsRoot u ∧
      ∀ P : K[X], Risch.GC.K.Place.val C (.inr w) (Polynomial.aeval (yF C / xF C) P) < 1 → P.eval₂ σ u = 0
  | _, _ => False

variable {p : ℕ} [Fact p.Prime]
local notation "𝕂" => PadicAlgCl p
noncomputable abbrev redPtP : PtK3 𝕂 → PtK3 𝓀[𝕂] := redPt3 1 1

open Classical in
noncomputable def ptsRedσP (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (v : Risch.GC.K.Place C) : PtK3 𝓀[𝕂] →₀ ℤ :=
  if h : {P | OverPlσP (Risch.G5.K.embσ σ₀) C v P}.Finite then
    ∑ P ∈ h.toFinset, Finsupp.single (redPtP P) 1 else 0

noncomputable def redDivσP (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (D : Risch.GC.K.Divisor C) : PtK3 𝓀[𝕂] →₀ ℤ :=
  D.sum fun v m => m • ptsRedσP σ₀ C v

end F_RedModelP

-- P6/OrdRows.lean
section F_OrdRows
open CompPoly Risch.GC Risch.AlgC.M1
section OrdRows
variable (p : ℕ) [Fact p.Prime]
def rowsPlaceP (F : List (PF p)) (w : PlaceW) (c : ℕ) (U : List (ℕ × ℕ)) : List (List (ZMod p)) :=
  let μ := oRedP p w.μ
  let cols := colsP p c μ U (branchP p c F w)
  (List.range c).flatMap fun i => (List.range μ.natDegree).map fun r =>
    cols.map fun S => (S.getD i 0).coeff r

def condP (e a : ℕ) (N : ℕ) (m : ℤ) : ℕ := ((e : ℤ) * a + N * m).toNat

def rowsFinP (F : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  (List.range s.fins.length).flatMap fun i =>
    let fw := s.fins.getD i default
    let a := (denExp s m N).getD i 0
    (List.range fw.places.length).flatMap fun j =>
      let w := fw.places.getD j default
      rowsPlaceP p F w (condP w.e a N ((m.fin.getD i []).getD j 0)) U

end OrdRows
end F_OrdRows

-- P6/OrdInfRows.lean
section F_OrdInfRows
open Polynomial CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M3 Risch.AlgC.M4
def remapInf (M : ℕ) (U : List (ℕ × ℕ)) : List (ℕ × ℕ) := U.map fun kl => (kl.1, M - kl.1 - kl.2)

section Reflect
variable {R : Type*} [Semiring R]
end Reflect
variable {p : ℕ} [Fact p.Prime]
variable {E : Type} [Field E]
section Rows
variable {L : Type} [Field L] [Algebra (ZMod p) L] (w : PlaceW)
local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)
end Rows
section RowsC
variable {L : Type} [Field L] [Algebra (ZMod p) L] (w : PlaceW)
local notation "ᾱ" => CPolynomial.modByMonic (oRedP p w.α) (oRedP p w.μ)
local notation "ȳ" => CPolynomial.modByMonic (oRedP p (lget w.ys 0)) (oRedP p w.μ)
end RowsC
end F_OrdInfRows

-- P6/UnkBound.lean
section F_UnkBound
open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4
variable {E : Type} [Field E]
def unkP (n M : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun k => (List.range (M + 1 - k)).map fun l => (k, l)

end F_UnkBound

-- P6/OrdRedP.lean
section F_OrdRedP
open CompPoly Risch.GC Risch.AlgC.M1
section Search
variable (p : ℕ) [Fact p.Prime]
def redListP (low : List (PF p)) : List (PF p) := low ++ [1]

def dqP (s : WSupp) (m : Mults) (N : ℕ) : ℕ :=
  ((List.range s.fins.length).map fun i => (denExp s m N).getD i 0 * (s.fins.getD i default).π.natDegree).sum

def minInfP (m : Mults) : ℤ := m.inf.foldl min 0

def boundP (n : ℕ) (s : WSupp) (m : Mults) (N : ℕ) : ℕ :=
  max (n - 1) (((dqP s m N : ℕ) : ℤ) - N * minInfP m).toNat

def rowsInfP (Fs : List (PF p)) (s : WSupp) (m : Mults) (N M dq : ℕ) (U : List (ℕ × ℕ)) :
    List (List (ZMod p)) :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    rowsPlaceP p Fs wm.1 (((M : ℤ) - dq + N * wm.2).toNat) (remapInf M U)

def rowsAllP (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) : List (List (ZMod p)) :=
  rowsFinP p F s m N (unkP n (boundP n s m N)) ++
    rowsInfP p Fs s m N (boundP n s m N) (dqP s m N) (unkP n (boundP n s m N))

def solvableNP (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) (N : ℕ) : Bool :=
  (Risch.Linear.kernelF (rowsAllP p n F Fs s m N).length (unkP n (boundP n s m N)).length
    (fun i j => ((rowsAllP p n F Fs s m N).getD i []).getD j 0)).any fun v => decide (v ≠ 0)

def ordSearchP (n : ℕ) (F Fs : List (PF p)) (s : WSupp) (m : Mults) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | N, k + 1 => if solvableNP p n F Fs s m N then some N else ordSearchP n F Fs s m (N + 1) k

end Search
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
def ordRedP (R : Risch.GC.K.DegOnePrime K) (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults)
    (fuel : ℕ) : Option ℕ :=
  if h : R.p.Prime then
    haveI : Fact R.p.Prime := ⟨h⟩
    ordSearchP R.p C.n (redListP R.p (C.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q)))
      (redListP R.p (C.atInf.low.map fun q => oRedP R.p (Risch.AlgC.M2.liftP R q)))
      (Risch.AlgC.M2.liftS R s) m 1 fuel
  else none

end F_OrdRedP

-- P6/TorsP.lean
section F_TorsP
open Polynomial Risch.GC Risch.G5 Risch.AlgC.M1 Risch.AlgC.M3 Risch.AlgC.M4
variable {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
  [ExpChar K p]
def ordFuelP (p n : ℕ) : ℕ := (p * n + n + 1) ^ (genusP n + n) * (genusP n + n + 1) ^ n

end F_TorsP

-- P6/RedHyp.lean
section F_RedHyp
open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP oEv)
def PtCondP {L : Type} [Field L] (G : L[X][X]) (e : ℕ) (x y : L) : Prop :=
  evalAt G x y = 0 ∧ (e = 1 → evalAt (derivative G) x y ≠ 0) ∧
    (e ≠ 1 → evalAt (derivative G) x y = 0 ∧ evalAt (dXL G) x y ≠ 0) ∧
    (G.map (evalRingHom x)).rootMultiplicity y ≤ e

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
structure RedHypP (R : DegOnePrime K) [Fact R.p.Prime] (σ₀ : K →+* ℚ_[R.p]) (C : Curve K)
    (s : WSuppK K W) : Prop where
  intF : BivIntK R C.toPoly
  good : SmoothProjP C.n (redBivσ σ₀ C.toPoly)
  topSep : (topF C.n (redBivσ σ₀ C.toPoly)).Separable
  hint : HintK R s
  hintInf : ∀ w ∈ s.inf.places,
    polyIntK R w.μ = true ∧ polyIntK R w.α = true ∧ polyIntK R (lget w.ys 0) = true
  piInt : ∀ fw ∈ s.fins, polyIntK R fw.π = true
  piSep : (redPolyσ σ₀ (CPolynomial.toPoly (piProdK s))).Separable
  ok : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ∀ t : Valued.ResidueField (PadicAlgCl R.p),
    (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).eval t = 0 →
    PtCondP (redBivσ σ₀ C.toPoly) w.e ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t)
      ((redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t)
  okInf : ∀ w ∈ s.inf.places, w.e = 1 ∧ ∀ t : Valued.ResidueField (PadicAlgCl R.p),
    (redPolyσ σ₀ (CPolynomial.toPoly w.μ)).eval t = 0 →
    PtCondP (Fst C.n (redBivσ σ₀ C.toPoly)) 1 ((redPolyσ σ₀ (CPolynomial.toPoly w.α)).eval t)
      ((redPolyσ σ₀ (CPolynomial.toPoly (lget w.ys 0))).eval t)

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
local notation "𝕂" => PadicAlgCl R.p
variable (C : Curve K) [Fact (Irreducible C.toPolyK)] (s : WSuppK K W)
variable (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
include hR in
theorem ordRedP_sound (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hdeg : Risch.AlgC.M2.degWK s m = 0) (h : RedHypP R σ₀ C s)
    (fuel N : ℕ) (hN : ordRedP R C s m fuel = some N) (D : Divisor C) (hD : ⇑D = wdivFun C s m) :
    1 ≤ N ∧ LinEqP C.n (redBivσ σ₀ C.toPoly) (N • redDivσP σ₀ C D) 0 := by
  sorry

end F_RedHyp

-- P6/OrdCompMainP.lean
section F_OrdCompMainP
open Polynomial CompPoly Risch.GC Risch.G5 Risch.G5.K Risch.GC.K Valued IsDedekindDomain Risch.AlgC.M2
  Risch.AlgC.M4
open Risch.AlgC.M1 (PF oRedP)
open Risch.AlgC.M3 (degK3)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]} (hR : R.Realizes σ₀)
local notation "𝕂" => PadicAlgCl R.p
include hR in
theorem ordRedP_complete (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hsF : SuppFacts S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hdeg : Risch.AlgC.M2.degWK s m = 0) (h : RedHypP R σ₀ C s)
    (fuel : ℕ) (hfuel : ordFuelP R.p C.n ≤ fuel) :
    ∃ N, ordRedP R C s m fuel = some N := by
  sorry

end F_OrdCompMainP

-- P6/PlaceProdP.lean
section F_PlaceProdP
open Polynomial Risch.GC Risch.GC.K Risch.G5.K CompPoly
open Risch.AlgC (IrrCertSystem)
local notation "tp" => CPolynomial.toPoly
section Defs
variable {K : Type} [Field K] [DecidableEq K]
def invModK (μ a : Poly K) : Poly K :=
  let r := CPolynomial.normXgcd (a % μ) μ
  if r.1 == 1 then r.2.1 % μ else 0

def preW (μ α c : Poly K) (e : ℕ) (ys : List (Poly K)) : PlaceWK K Unit :=
  { πIrr := (), μ := μ, μIrr := (), α := α, e := e, c := c, cinv := 0, ys := ys, M := 0, z0 := 0, dinv := 0,
    unif := [], resgen := [] }

def coefF (C : Curve K) (μ α c : Poly K) (e : ℕ) (ys : List (Poly K)) (j : ℕ) : Poly K :=
  nred μ (lget (zget ((preW μ α c e ys).G C (j + 1)) 0) j)

def liftYs (C : Curve K) (μ α c dinv : Poly K) (e : ℕ) : ℕ → List (Poly K) → List (Poly K)
  | 0, ys => ys
  | k + 1, ys => liftYs C μ α c dinv e k (ys ++ [nred μ (-(coefF C μ α c e ys (ys.length + e - 1)) * dinv)])

def a10P (C : Curve K) (μ α η : Poly K) : Poly K := coefF C μ α 1 1 [η] 1

def a0eP (C : Curve K) (μ α η : Poly K) (e : ℕ) : Poly K := coefF C μ α 0 1 [η, 1] e

def cwP (C : Curve K) (μ α η : Poly K) (e : ℕ) : Poly K × Poly K :=
  if e = 1 then (1, nred μ (-(a10P C μ α η) * invModK μ (a0eP C μ α η 1)))
  else (nred μ (-(a0eP C μ α η e) * invModK μ (a10P C μ α η)), 1)

def dinvP (C : Curve K) (μ α η : Poly K) (e : ℕ) : Poly K :=
  invModK μ (nred μ (pCK (e : K) * a0eP C μ α η e * (cwP C μ α η e).2 ^ (e - 1)))

def precP (e N : ℕ) : ℕ := max N (e + 1)

def ysP (C : Curve K) (μ α η : Poly K) (e N : ℕ) : List (Poly K) :=
  liftYs C μ α (cwP C μ α η e).1 (dinvP C μ α η e) e (precP e N - 1) [nred μ η, (cwP C μ α η e).2]

def placeP {W : Type} (S : IrrCertSystem K W) (C : Curve K) (π μ α η : Poly K) (e N : ℕ) (u r : List (Poly K)) :
    PlaceWK K W :=
  let ys := ysP C μ α η e N
  let L := precP e N
  { πIrr := S.produce π, μ := μ, μIrr := S.produce μ, α := α, e := e, c := (cwP C μ α η e).1,
    cinv := invModK μ (cwP C μ α η e).1, ys := ys.take L, M := L + e - 1, z0 := lget ys L,
    dinv := dinvP C μ α η e, unif := u, resgen := r }

end Defs
section Values
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
end Values
end F_PlaceProdP

-- P6/SupportP.lean
section F_SupportP
open CompPoly Risch Risch.GC Risch.NumField Risch.AlgC Risch.AlgC.F2 Risch.AlgC.M1
open Risch.AlgC (IrrCertSystem)
variable {W : Type} [Inhabited W]
def fibAtQ (C : Curve ℚ) (a : ℚ) : PQ :=
  ((List.range (C.n + 1)).map fun i => pC ((Risch.GC.K.coefA C i).eval a) * pX ^ i).sum

def fibAtNF {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (C : Curve ℚ) : Poly (NF P) :=
  ((List.range (C.n + 1)).map fun i => CPolynomial.C (NF.ofCPoly (Risch.GC.K.coefA C i)) * CPolynomial.X ^ i).sum

def unifP (n e : ℕ) (π : PQ) (g : List PQ) : List PQ := if e = 1 then π :: List.replicate (n - 1) 0 else g

def placeQP (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) (ge : PQ × ℕ) : Risch.GC.K.PlaceWK ℚ W :=
  if ge.1.natDegree ≤ 1 then
    placeP S C π π pX (pC (-ge.1.coeff 0)) ge.2 N (unifP C.n ge.2 π (coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 0 then pX else 0)
  else
    placeP S C π ge.1 (pC (-π.coeff 0)) pX ge.2 N (unifP C.n ge.2 π (coordsQ C.n ge.1))
      ((List.range C.n).map fun i => if i = 1 then 1 else 0)

def fibreQP (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) : Risch.GC.K.FibreWK ℚ W :=
  let gs := factorQ (fibAtQ C (-π.coeff 0))
  ⟨π, gs.map (placeQP S C π N), sepsOf (gs.map fun ge => coordsQ C.n ge.1)⟩

def placeNFP {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)] (S : IrrCertSystem ℚ W)
    (C : Curve ℚ) (π : PQ) (N : ℕ) (ge : Poly (NF P) × ℕ) : Risch.GC.K.PlaceWK ℚ W :=
  let r := resNF C.n π ge.1
  placeP S C π r.1 r.2.1 r.2.2.1 ge.2 N (unifP C.n ge.2 π (coordsNF C.n ge.1)) r.2.2.2

def fibreNFP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) :
    Risch.GC.K.FibreWK ℚ W :=
  if h : 2 ≤ π.natDegree ∧ checkIrrZ π (zcertOf π) = true then
    haveI := fact_irreducible_of_checkIrrZ π h.1 (zcertOf π) h.2
    let P := nfParams π h.1
    let gs := (F P).factor (fibAtNF (P := P) C)
    ⟨π, gs.map (placeNFP S C π N), sepsOf (gs.map fun ge => coordsNF C.n ge.1)⟩
  else ⟨π, [], []⟩

def fibreP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (C : Curve ℚ) (π : PQ) (N : ℕ) : Risch.GC.K.FibreWK ℚ W :=
  if π.natDegree ≤ 1 then fibreQP S C π N else fibreNFP F S C π N

def supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) : Risch.GC.K.WSuppK ℚ W :=
  let V := (Risch.AlgC.M4.P3.hermP inp.C (Risch.AlgC.M4.P4.gP inp)).r.d
  ⟨(factorQ V).map fun πe => fibreP F S inp.C πe.1 N, fibreQP S inp.C.atInf pX N⟩

end F_SupportP

-- P6/PrinOfP.lean
section F_PrinOfP
open CompPoly Risch Risch.GC Risch.Linear
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
def boundPrinP (n dδ : ℕ) (m : Mults) : ℕ := max (n - 1) (((dδ : ℕ) : ℤ) - minInfP m).toNat

def uStarP (n M : ℕ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => recip (lget u k) (M - k)

def condInfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) (M dδ : ℕ) (u : List (Poly K)) : List K :=
  (s.inf.places.zip m.inf).flatMap fun wm =>
    M2.condVecK C.atInf wm.1 (((M : ℤ) - dδ + wm.2).toNat) (uStarP C.n M u)

def invOfP (C : Curve K) (u : List (Poly K)) (δ δ' : Poly K) (M' : ℕ) : Option (List (Poly K)) :=
  let n := C.n
  let us' := unkP n M'
  let Ps : List (List (Poly K)) := us'.map fun c => prodCoords n (mcPowP C) u (M2.monoUK n c.1 c.2)
  let rhs := lscale (δ * δ') (mcPowP C).one
  let D2 := max (Ps.foldl (fun a P => max a (M2.maxDegK P)) 0) (M2.maxDegK rhs)
  let rows := n * (D2 + 1)
  let A : Matrix (Fin rows) (Fin us'.length) K := fun r c =>
    (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1))
  let b : Fin rows → K := fun r => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1))
  match solveF rows us'.length A b with
  | .inr _ => none
  | .inl x => some (M2.combUK n us' fun c => if h : c < us'.length then x ⟨c, h⟩ else 0)

def prinOfP (C : Curve K) (s : Risch.GC.K.WSuppK K W) (m : Mults) : Option (PCert K) :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let aexp := (s.fins.zip m.fin).map fun fd => M2.clearExpK fd.1 fd.2
  let aexp' := (s.fins.zip (M1.negM m).fin).map fun fd => M2.clearExpK fd.1 fd.2
  let δ := piPow ps aexp
  let δ' := piPow ps aexp'
  let M := boundPrinP n δ.natDegree m
  let us := unkP n M
  let col : ℕ × ℕ → List K := fun c =>
    M2.condAllK C s m (M2.monoUK n c.1 c.2) ++ condInfP C s m M δ.natDegree (M2.monoUK n c.1 c.2)
  let rows := (col (0, 0)).length
  let cols : List (List K) := us.map col
  let A : Matrix (Fin rows) (Fin us.length) K := fun r c => (cols.getD c []).getD r 0
  match (kernelF rows us.length A).find? (fun v => decide (v ≠ 0)) with
  | none => none
  | some v =>
    let u := M2.combUK n us fun c => if h : c < us.length then v ⟨c, h⟩ else 0
    match invOfP C u δ δ' (boundPrinP n δ'.natDegree (M1.negM m)) with
    | none => none
    | some u' =>
      let pc : PCert K := ⟨u, aexp, u', aexp'⟩
      if Risch.GC.K.checkPrinRest C (powBK n) (mcPowP C) s m (M2.zeroOnK s) pc then some pc else none

end F_PrinOfP

-- P6/PrinKerP.lean
section F_PrinKerP
open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear Polynomial Risch.AlgC.M2 IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
def deltaP (s : WSuppK K W) (m : Mults) : Poly K := piPow (s.fins.map (·.π)) (aexpOfK s m)

def boundOfP (C : Curve K) (s : WSuppK K W) (m : Mults) : ℕ := boundPrinP C.n (deltaP s m).natDegree m

def precPP (C : Curve K) (s : WSuppK K W) (m : Mults) : Bool :=
  precPKFin s m && (s.inf.places.zip m.inf).all fun wm =>
    wm.1.e == 1 && decide (((boundOfP C s m : ℕ) : ℤ) - (deltaP s m).natDegree + wm.2 < wm.1.ys.length)

section Supp
variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}
local notation "ιA" => algebraMap (Polynomial K) (FF C)
end Supp
end F_PrinKerP

-- P6/PrinGenP.lean
section F_PrinGenP
open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear Polynomial Risch.AlgC.M2 IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
section Supp
variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}
local notation "ιA" => algebraMap (Polynomial K) (FF C)
structure CtxP (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (mc : MaxCert K)
    (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) : Prop where
  hs : SuppFacts S C B mc Bi mci s
  hC : ClassPShape C
  hsq : (topF C.n C.toPoly).Separable
  hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))
  hmaxP : BasisFacts C (powBK C.n) (mcPowP C)
  hspan : OrderBasis.span C (powBK C.n) = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C))
  hmaxI : BasisFacts C.atInf (powBK C.atInf.n) (mcPowP C.atInf)

end Supp
end F_PrinGenP

-- P6/PrinSpecP.lean
section F_PrinSpecP
open CompPoly Risch Risch.GC Risch.GC.K Risch.Linear Polynomial Risch.AlgC.M2 IsDedekindDomain Matrix
open Risch.AlgC (IrrCertSystem)
local notation "tp" => CPolynomial.toPoly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
section Complete
variable {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)]
  {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {s : WSuppK K W}
local notation "ιA" => algebraMap (Polynomial K) (FF C)
set_option maxHeartbeats 1600000 in
theorem prinOfP_complete (hc : CtxP S C B mc Bi mci s) (m : Mults) (hm : checkMults s m = true)
    (hp : precPP C s m = true)
    (hpr : ∃ (E : Divisor C) (a : FF C), ⇑E = wdivFun C s m ∧ PrincipalRel C E 0 a) :
    (prinOfP C s m).isSome := by
  sorry

end Complete
theorem prinOfP_sound {S : IrrCertSystem K W} (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K)
    (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W) (hs : SuppFacts S C B mc Bi mci s)
    (hmaxP : BasisFacts C (powBK C.n) (mcPowP C)) (m : Mults) (pc : PCert K) (h : prinOfP C s m = some pc) :
    checkPrinRest C (powBK C.n) (mcPowP C) s m (zeroOnK s) pc = true ∧
      ∃ D E : Divisor C, ⇑D = wdivFun C s m ∧ ⇑E = wdivFun C s (zeroOnK s) ∧
        PrincipalRel C D E (aElem C (powBK C.n) s pc) := by
  sorry

end F_PrinSpecP

-- P6/AtInf.lean
section F_AtInf
open Polynomial Risch.GC Risch.AlgC.M4
section Forms
variable {L : Type} [Field L] (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
end Forms
section Smooth
variable {L : Type} [Field L] (n : ℕ) (F : L[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
end Smooth
section Curve
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
end Curve
section FibreInf
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
end FibreInf
section Supp
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : Risch.AlgC.IrrCertSystem K W}
theorem suppFacts_P (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hZ : ∀ q : Poly K, q.leadingCoeff = 1 → Irreducible (CompPoly.CPolynomial.toPoly q) → ∃ c, S.check q c = true)
    (πs : List (Poly K)) (hnd : πs.Nodup)
    (hπs : ∀ π ∈ πs, π.leadingCoeff = 1 ∧ Irreducible (CompPoly.CPolynomial.toPoly π))
    (hXm : (Risch.GC.pXK : Poly K).leadingCoeff = 1)
    (hXirr : Irreducible (CompPoly.CPolynomial.toPoly (Risch.GC.pXK : Poly K))) :
    ∃ s : Risch.GC.K.WSuppK K W, s.fins.map (·.π) = πs ∧
      Risch.GC.K.SuppFacts S C (powBK C.n) (mcPowP C) (powBK C.atInf.n) (mcPowP C.atInf) s := by
  sorry

end Supp
end F_AtInf

-- P6/SuppFactsP.lean
section F_SuppFactsP
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.NumField
open Risch.AlgC (IrrCertSystem FactorDeliverable)
local notation "tp" => CPolynomial.toPoly
variable {W : Type} [Inhabited W]
theorem suppFacts_supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : Risch.AlgC.AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassPShape inp.C) (hsq : (topF inp.C.n inp.C.toPoly).Separable)
    (hsm : SmoothProjP inp.C.n (inp.C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))))) (N : ℕ) :
    SuppFacts S inp.C (powBK inp.C.n) (mcPowP inp.C) (powBK inp.C.atInf.n) (mcPowP inp.C.atInf)
      (supportP F S inp N) := by
  sorry

end F_SuppFactsP

-- P6/SpecP.lean
section F_SpecP
open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4
section Proof
variable {E : Type} [Field E]
theorem specP_infDatumP (n : ℕ) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hmon : F.coeff n = 1) (hsep : (topF n F).Separable) : InfDatum.SpecP n F (infDatumP n F) := by
  sorry

end Proof
end F_SpecP

-- P6/RedCompatP.lean
section F_RedCompatP
open Polynomial Valued Risch.JacK Risch.AlgC.M3 Risch.AlgC.M4
variable {p : ℕ} [Fact p.Prime]
local notation "𝕂" => PadicAlgCl p
theorem infDatumP_redCompat (n : ℕ) (F : 𝕂[X][X]) (hint : ∀ i, IntPoly (F.coeff i)) :
    (infDatumP n F).RedCompat (infDatumP n (redBP F)) := by
  sorry

end F_RedCompatP
```

#### 2.27.32 P6's mutation table (checklist item 8; 2026-12-11)

The spec is `~/scratch/adr62/p6/mutants.json`:
- the draft is the 19 modules from `OrdRows` to `SupportP`: the signed-off executable bodies, and every module between
  them and the tests' imports;
- the tests are `Test/Adr62P6Rows`, `Adr62P6OrdRed`, `Adr62P6SupportP` and `Adr62P6PrinOfP`;
- 103 proofs are `sorry`'d (rule 12).

The 32 mutants cover `placeP` and its helpers (S1–S9), `supportP`'s fibres (S10–S16), `prinOfP` and `precPP` (P1–P8),
and `ordRedP`'s search and rows (O1–O8).

Command: `scripts/heavy_run.sh python3 scripts/mutate_common.py ~/scratch/adr62/p6/mutants.json --root
~/scratch/wt-adr62 --memory-max 16384 --strict-listings`. BASE took 13.6 s, peak 5524 MB. It exits 0:

```
S1 precP: max N e: 1 #guard failures -> caught
S2 cwP: w₀ sign (e = 1): 2 -> caught
S3 cwP: c sign (e ≥ 2): 6 -> caught
S4 liftYs: index + e: 16 -> caught
S5 placeP: M + 1: 11 -> caught
S6 placeP: z0 off by one: 11 -> caught
S7 dinvP: pivot without e: 6 -> caught
S8 a10P: coefficient 0: 8 -> caught
S9 a0eP: y = η: 16 -> caught
S10 unifP: swapped: 11 -> caught
S11 placeQP: residue generator y for x: 7 -> caught
S12 placeQP: η = 0 for z: 12 -> caught
S13 fibreQP: no separators: 5 -> caught
S14 fibreP: threshold 2: 1 -> caught
S15 supportP: infinity on C: 1 -> caught
S16 supportP: fibres over the derivative's factors: 1 -> caught
P1 boundPrinP: min dropped: 4 -> caught
P2 condInfP: deg δ dropped: 4 -> caught
P3 uStarP: no reflection: 2 -> caught
P4 prinOfP: self-check dropped: 1 -> caught
P5 prinOfP: rows at infinity dropped: 4 -> caught
P6 prinOfP: inverse bound for m: 1 -> caught
P7 precPP: e = 1 dropped: 1 -> caught
P8 precPP: finite clause dropped: 1 -> caught
O1 ordRedP: search from 0: 4 -> caught
O2 ordSearchP: answers N + 1: 7 -> caught
O3 boundP: N·min → min: 2 -> caught
O4 rowsInfP: dq dropped: 6 -> caught
O5 condP: N·m → m: 6 -> caught
O6 remapInf: k dropped: 9 -> caught
O7 unkP: without + 1: 10 -> caught
O8 redListP: leading 0: 1 -> caught
summary: 32 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors
```

The first run (exit 1) had 10 survivors. Each is now caught by a new guard (commit 0a414a11):

| survivor | why it survived | new guard |
|---|---|---|
| S1 | every test used `N ≥ e + 1` | fibres at precision 1 |
| S14 | over `x² − x + 1` the two fibres coincide (`y = 0` on all of `x³ + 1 = 0`) | `fibreP` over `x² − 2`, where `fibreQP` fails `checkFibreK` |
| S15 | on `y³ = x³ + 1`, `C` over `x = 0` and `C.atInf` over `t = 0` have the same fibre | `supportP` on `y³ = x³ + 2` |
| P3 | the conditions at infinity were never active (equal multiplicities at `Q₁`, `Q₂`) | `div (y − x) = 2Q₁ − Q₂`, `div (y² + xy + x²)` |
| P5, P6 | as P3; and no inverse needed a larger bound than `m`'s | `(y − 1)²/x³` (inverse `(y² + y + 1)²/x³`), `(y² + y + 1)/x⁶`, `x³/(y − 1)` at precision 12 |
| P8 | `precPP` was never false through its finite clause | `div x³` at precision 1 |
| O1, O8 | nothing called `ordRedP` (only `ordSearchP`) | `ordRedP` over `ℚ` at `p = 7` on `y³ = x³ + 1` |
| O3 | every tested `m_∞` was 0 | `P₁ − Q₁` and `2P₁ − Q₂` (order 3) |

The edited tests take 2.6 s, 4.1 s and 9.9 s, peak 4.7 GB each.

### 2.28 P7: the plane torsion theorem, the rational path and the partial gate (design draft for sign-off, 2026-12-11; no Lean)

**The lead (2026-12-11):** "While P6's gate runs: start P7's design in ADR 0062 (docs only, no Lean). P7 covers the
plane torsion theorem, the run's rational path and the next partial gate. As agreed: survey the reused machinery
(milestone 3's torsion theorem and rational path, P6's ordRedP/prinOfP, T1/checkPK) before estimating; include the
obligation that the run passes supportP a precision satisfying precPP; say what the partial gate's scope would be and
how it relates to S4. If P6's gate fails, stop and report that first. Otherwise stop with the design for sign-off."

**P6's gate passed:** merge `f77a9b33`, record `8adb8238` (local CI 0 h 43 min).

#### 2.28.1 The survey (read-only, 2026-12-11)

**Milestone 3's rational path** (`RunK1.lean`, M3-D44 `ratBranch3`). In order:
1. the residue divisor `resDivOf3` (support and multiplicities), scaled by `scaleOf`/`divMults`;
2. the prime `primeQ3`: the least prime passing its tests at a base point `basePt3`, else at `x0A3` (a non-Weierstrass
   `x`, over an extension). The search is a `Nat.find`-style search whose termination proof (`exists_primeQB3`,
   `exists_nonWeierA3`) is part of the definition;
3. `ordRedK3` at that prime, then the support at precision `precNK3`, then `prinOf3`;
4. `prinOf3 = none` gives `notElementary`, and `some pc` gives `ratTail3` (the log term, then `solveRest3` on the
   remainder).

Its proofs (`PathRat3.lean`, 768 lines) are:
- totality (`ratBranch3_ne_refused`, through `ordRedK_complete3_core`);
- `notElementary` (`notElem_prinNone3`: Trager's step `trager_super3U`, Galois descent `principal_descent3'`, and the
  torsion theorem);
- the tail (`logTerm_eval3`, `remTail_holds3`, `resFree_tail3`, `remTail_notElem3`).

**Milestone 3's torsion theorem** (`torsion_iff_red_bK3`, `TorTexts3.lean`). It says: with `N·D̄ ~ 0` mod `p` and
`D` torsion over `K`, `N·D` is principal. By contradiction:
1. `nontorsion_redσ3_core` (`NonTors3b.lean`):
   - Riemann over `K` (`exists_reducedK3`, through `riemann_core3`) gives `E ≥ 0` affine and `d ≤ g` with
     `N·D ~ E − d·A`;
   - the reduction of principal divisors (`linEqK_redDivσ3_core`, `RedPrinK3.lean`) gives `Ē ~ dĀ`;
   - **F-S1** (`eq_dA_of_linEqσ3`, `RiemDA3.lean`) gives `Ē = dĀ` from the Taylor matrix's full rank.
2. `witnessExt_holds_Fσ` adds place witnesses for `E`'s support (Kummer place producers).
3. `exists_cert3` assembles a `KCert5K`, and `checkK5_sound3` makes `D` non-torsion: a contradiction.

The pieces total about 4,340 lines. Their Kummer-specific parts are:
- F-S1 (M2's `eq_dA_generic`: a **character sum over the sheets** of `yⁿ = f`);
- the Riemann count (`riemann_core3`);
- the reduction of principal divisors;
- the witness producers.

**P6 (merged).**
- `ordRedP` (P6-S4/S5) and `prinOfP` (P6-S6) are on P's reduced model `ordP`/`LinEqP`.
- `supportP` with `suppFacts_supportP` (P6-S1).
- `riemann_P` (Riemann's inequality on P, any perfect base field).
- Tools on P's model in any characteristic: `dvd_of_ordAff_ge`, `weight_le_of_ordInf`, `sum_ordP_zero`, and the tube
  lemmas.
- `redDivσP`/`ptsRedσP` and `place_uniqueP`.
- `RedHypP` (P6-D14), with the cofinite table §2.27.24.

**T1 and P2.**
- `pkPrime` (T1) is **Prop-level**. Its hypotheses are:
  - `SmoothProjP` mod `p` as a `Prop`;
  - check (i) as `CheckI` of the coordinate norms `normCoord C E x`, `normCoord C E y`;
  - H8 as `E ≠ d·v_A`;
  - H9 as a left inverse of `taylorP`.

  So the consumer can apply T1 directly, with no certificate.
- `checkPK`/`checkPK_sound` (P2) check a certificate. They are needed only to *produce* certificates, which P7's run
  does not do (decision 1 below).
- `primeSearch_cofinite` (C2) and `leftInv_of_det_unit` (B5) give H1–H5, H9 and H10 at cofinitely many primes, given a
  base point with H6 and `det M_g ≠ 0`.

**P4 and P5.**
- `res_root_P` (P4-S1) says what a residue is at each `DPlace`, at finite places and at infinity.
- `resFinP`, `resInfP` and `resZeroP` (with `resZeroP_iff`).
- `residueFreeP`, with `elementary_iff_of_residueFree_P` (P5).

**Milestone 1's Trager step** `trager_super_of` is generic except that it is stated for `gVal − g0Val`. On P there is
no `g₀` split (§2.24, item 4), so it is restated for `gVal` (same proof).

**What does not carry over.**
- F-S1's character sum: on P there are no sheets. It is replaced by Euler's formula (Lemma 3's idea, §2.6) in
  characteristic `p`.
- The Kummer witness producers: `supportP` replaces them, and with T1's Prop form no witness extension is needed.
- `checkK5`: replaced by T1.
- `resDivOf3` (the residue divisor; about 3,050 lines with its specs): Kummer places and `resPoly`'s `superF`.
- `ratTail3`/`bReduce`/`remBlocks`: Kummer coordinates.

#### 2.28.2 The mathematics

**(A) The plane torsion theorem** (`torsion_iff_red_P`, P7-S1). It is milestone 3's statement on P, over a number
field `K` (so P8's R-B path can use it over residue fields).
- **Hypotheses:**
  - class P over `K` and `RedHypP` at `R`;
  - a base point `A = (x_A, y_A) ∈ C(K)` with H5, H6, H10, `det M_g` an `R`-unit, and **H6 mod `p`** (decision 2);
  - `D` with `degWK = 0`, `1 ≤ N`, and `LinEqP (N • D̄) 0`.
- **Conclusion:** `(∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k ≥ 1, ∃ a, PrincipalRel C (k • D) 0 a`.

Proof of `⇐`, by contradiction: assume `k·D ~ 0` and `N·D ≁ 0`.
1. **Riemann over `K`** (`exists_reducedP`). There are `E ≥ 0`, affine, with `E(v_A) = 0`, and `d ≤ g`, such that
   `N·D ~ E − d·A`. This is `riemann_P` with `k := K` and `K := K̄`, transferred to `Risch.GC.K`'s divisors as
   `exists_reducedK3_core` does. `d ≥ 1`, since `d = 0` would make `N·D` principal.
2. **Reduction of principal divisors on P** (`linEqP_redDivσP`; §2.12 (d)). `PrincipalRel C D₁ D₂ a` over `K`
   implies `LinEqP D̄₁ D̄₂` on `C̄`. The orders of `ā` at the points over a place come from P6's tube lemmas
   (`tube_order_eq`), as `sum_ordP_zero` did. With step 1 and `N·D̄ ~ 0`, this gives `Ē ~ dĀ`.
3. **F-S1 on P in characteristic `p`** (`eq_dA_of_linEqP`, P7-S2; the main new mathematics). Let `Ē − dĀ =
   div(z)` with `z = b/q`. Then:
   - **`w := z·tᵈ` is polynomial** (`t = x − x̄_A`). By `dvd_of_ordAff_ge`, since `z` has poles only at `Ā`.
     Its weights satisfy `deg w_k + k ≤ d` (`weight_le_of_ordInf`; `z` is regular at infinity).
   - **The residue sums vanish (Euler).** Take `h` with `deg h ≤ n − 3`. By H6 mod `p` the fibre of `C̄` over
     `x̄_A` has `n` simple points, so `F̄(x̄_A + t, Y) = ∏_i (Y − Y_i(t))` over `𝓀⟦t⟧` (`FactorLift`, as in
     P6). The sum over the branches of `h·w/F̄_y` is `coef_{n−1}(h·w mod F̄)`. That is Lemma 3's partial fractions
     over `𝓀((t))`, where `F̄` is separable; it holds in any characteristic. By the weights it has degree `≤ d − 2`.
     So the coefficient of `t^{d−1}` in `Σ_i (h·w/F̄_y)(Y_i)` is 0.
   - **Only `Ā`'s branch contributes.** At the other points over `x̄_A`, `w` vanishes to order `d` (`Ē ≥ 0` and
     `Ē` is supported at `Ā`), so `w/tᵈ` is regular there.
   - **Full rank kills the pole.** At `Ā`, `[t^{d−1}]((h/F̄_y)(Y_A)·w(Y_A))` is the Taylor matrix row of `h`
     applied to `z`'s principal part. Full rank (H9 at `d`) gives principal part 0, so `tᵈ ∣ w`.
   - **So `z` is constant.** The weights give `w = c·tᵈ`, so `z = c` and `Ē = dĀ`.

   This replaces the character sum with Euler's formula, as §2.6 does in characteristic 0. It needs no residue
   theorem and no `H⁰(Ω¹)` basis. So §2.12 (a)'s adjunction in characteristic `p`, listed as P7's risk, is
   **not needed**: H9 is used as the rank of the residue system directly, as F-S1 used it in milestone 3.
4. **Check (i)** (`checkI_of_redDiv`). `Ē = dĀ` implies `CheckI R (normCoord C E x) x_A d`, and likewise for `y`.
   Write `normCoord C E x = ∏_v charpolyAt v x ^ E(v)`. Reduced, each `charpolyAt v x` is `∏ (T − x̄(P̄))` over the
   points `P̄` over `v` (P6's `ptsRedσP`, `RedDegP`). Every such `P̄` is `Ā`.
5. **H8.** `E(v_A) = 0` and `d ≥ 1`, so `E ≠ d·v_A`.
6. **T1** (`pkPrime`, with H9 at `d` from B5's `leftInv_of_det_unit`) gives `¬ ∃ a, PrincipalRel C (k·(E − d·A)) 0
   a`. But `k·(E − d·A) ~ k·N·D ~ 0`: a contradiction.

**(B) Base points.**
- **Over `ℚ`:** a search for `(x_A, y_A) ∈ ℚ²` on `C` with H6 and `det M_g ≠ 0`, as `basePt3`.
- **Otherwise, over an extension.** Take the least `x_A ∈ ℤ` (in `zOrder`, as `x0A3`) with:
  - H6 (`F(x_A, Y)` separable);
  - `det M_g ≠ 0` at a root `y_A` of an irreducible factor `φ` of `F(x_A, Y)`.

  Set `K := ℚ[Y]/(φ)` and `A := (x_A, Y)`.
- **Torsion transfers.** `D` is torsion over `ℚ` iff over `K`: one way by base change, the other by the norm, as
  `tora_K3`. This needs `Irreducible (C.baseChange K).toPolyK`, which follows from absolute irreducibility
  (`irreducible_Ck`, as `irreducible_toPolyK` uses it).
- **Existence** (P7-S3 `exists_nonWeierP`). Some `x_A ∈ ℤ` passes. H6 fails at the roots of `disc_Y F ≠ 0` only.
  `det M_g` vanishes at finitely many points of `C` in characteristic 0: it is, up to a unit, the Wronskian of the
  `g` differentials `h·dx/F_y` along the branch, and in characteristic 0 a Wronskian of linearly independent
  functions is nonzero. `exists_nonWeierA3` (250 lines) did this for Kummer curves through an explicit `taylorDetR`.
  On P the Wronskian argument is new. **This is P7's main risk** (decision 3 has the fallback).

**(C) The prime** (`primeP`). This is the least prime that the run's search reaches, passing **computed** tests that
imply:
- T1's hypotheses at `A` (C2's list);
- `RedHypP`'s fields (§2.27.24's table);
- H6 mod `p` (decision 2).

Each test is a `pIntK`/`pUnitK` of an element of `K` computed from `f` and the witnesses, or a reduced certificate:
- H4 (`good`) is read from a smoothness certificate over `ℚ` reduced mod `p`. The run computes it from `classPB`'s
  minors (adjugate Bézout coefficients). This is the "producer of K′ certificates" left open in §2.22a, here needed
  only for the run's test, not for a `PKCertK`.

Termination is cofiniteness: C2's `primeSearch_cofinite`, plus one lemma per row of §2.27.24 and one for H6 mod `p`.
As in `primeQ3`, the termination proof is part of the definition.

**(D) The rational path** (`ratBranchP`), on class P inputs whose residues are all rational and not all zero.
1. **The residue divisor** (`resDivP`).
   - The support is `supportP F S inp N` (P6-D3).
   - The multiplicity at a finite place `w` is `e_w·c_w`, where `c_w ∈ ℚ` is the constant `aEvalP(α_w, ys₀_w) mod μ_w`
     (`res_root_P`'s value `m·aEvalP`, with `m = e_w`).
   - At infinity it is `e_w·rhoEvP(ū_w)`.
   - The multiplicities are scaled to integers by `scaleOf`/`divMults`.
   - Its spec, `resDivP_spec` (P7-S5), says each multiplicity is the residue at the matching `DPlace`. The matching is
     between `supportP`'s witnesses (`checkPlaceK`) and the realization's places, as milestone 3's `ResDivSpec3`.
2. **The precision obligation** (`precNP`; P6 §2.27.31). The run calls `supportP` at `N := precNP inp m`. This is a
   bound computed from `m` and the precision-independent skeleton: the fibres `πs = factorQ V`, the `e_w`, and `deg δ`
   (from `m` and the `π`'s). **P7-S6 `precPP_supportP`:** `precPP C (supportP F S inp N) m = true` for every
   `N ≥ precNP inp m`. It holds because `placeP`'s `ys` has length `precP e N ≥ N`, and `boundOfP`, `deltaP` and the
   `e_w` do not depend on `N`.
3. **The search.** `ordRedP R C s m (ordFuelP p n)` at `primeP`'s prime. `none` is impossible on scope (P6-S5); the
   run answers `.refused .outOfScope` there, as milestone 3, and totality shows it never happens.
4. **`prinOfP C s (N • m)`.**
   - `none` gives `notElementary`, through:
     - P6-S6's completeness (no principal relation);
     - P7-S1 (so `D` is not torsion);
     - Trager's step on P (`trager_P`: elementary with rational residues implies `D` torsion).
   - `some pc` gives `ratTailP`, below.
5. **`ratTailP`.**
   - The log term is `c·log a`, with `a = u/δ` and `c = g/(scale·N)`.
   - The remainder `g − c·a′/a` is formed as an `AlgInput` on the same curve:
     - ~~`a⁻¹` comes from `pc`'s `u′`, `δ′`~~ `1/u` is `adj(M_u)·e₀ / det M_u` (amended §2.28.27);
     - `y′ = −F_x/F_y`, with ~~`F_y` inverted through its Bézout pair with `F` (H2/H4)~~ `1/F_y = adj(M_{F_y})·e₀ / det M_{F_y}`, the norm nonzero by separability (amended §2.28.27).
   - The remainder is residue-free by construction, since the residues of `c·a′/a` are `c·ord(a) = res g`. So it goes
     to P5's `residueFreeP`: its `integral` gives the antiderivative plus the log term, and its `notElementary` is
     `notElementary` for `g` (the log term is elementary).

#### 2.28.3 The partial gate and its scope

`S₄¹ inp := S₃ inp ∨ (ClassP inp.C ∧ inp.den ≠ 0 ∧ RatResidues inp)`.

`RatResidues inp` says every residue of `g dx` at every place of a realization is in `ℚ`. Zero counts as rational,
so `ResidueFree` inputs are included.
- **The run** `integrateM41`:
  - if `classPB ∧ den ≠ 0 ∧ resZeroP`, then `residueFreeP` (P5);
  - else if `classPB ∧ den ≠ 0 ∧ ratResP`, then `ratBranchP`;
  - else `integrateM3`.
- **`ratResP`** decides `RatResidues` on class P. It tests whether `resFinP` and `resInfP` split over `ℚ`: their
  squarefree parts are products of linear factors (`factorQ`). Its spec is `ratResP_iff` (P7-S9), from P4-S1 in both
  directions, as `resZeroP_iff`.
- **The gate's claims:**
  - `completeOn_M41 : CompleteOn2 S₄¹ integrateM41` (P7-S10);
  - soundness of every answer on every input, as for `integrateM40`.

**How it relates to `S₄`.** `S₄⁰ ⊂ S₄¹ ⊂ S₄ = S₃ ∨ (ClassP ∧ den ≠ 0)`.
- What `S₄¹` leaves out is the class P inputs with a non-rational residue. That is the R-B path, P8.
- `S₄¹`, like `S₄⁰`, is a **partial-gate scope, not milestone 4's claim**. `completeOn_M41` is an intermediate result.
  P8 replaces the run by `integrateM4` and proves `completeOn_M4 : CompleteOn2 S4 integrateM4`.
- `integrateM41` answers `.refused .outOfScope` exactly off `S₄¹`'s decided part (`classPB`, `den`, `ratResP`).
- P7-S1 is stated over number fields with `RedHypP`, so P8's R-B path uses it over the residue fields unchanged.

#### 2.28.4 Definitions and statements (P7-D, P7-S; names provisional)

| name | kind | content |
|---|---|---|
| P7-D1 `ratResP` | def | residues rational: `resFinP`, `resInfP` split over `ℚ` |
| P7-D2 `resDivP` | def | the residue divisor on `supportP`'s places (multiplicities `e_w·c_w`, scaled) |
| P7-D3 `precNP` | def | the precision passed to `supportP` (the obligation) |
| P7-D4 `basePtP`, `xAP` | def | base point over `ℚ`, else `x_A ∈ ℤ` with the extension `K = ℚ[Y]/(φ)` |
| P7-D5 `primeP` | def | the least prime passing the computed tests; termination proof in the definition |
| P7-D6 `ratTailP` | def | the log term and the remainder `AlgInput`, then `residueFreeP` |
| P7-D7 `ratBranchP` | def | (D)'s steps 1–5 |
| P7-D8 `S41`, P7-D9 `integrateM41` | def | §2.28.3 |
| P7-S1 `torsion_iff_red_P` | thm | (A), over number fields |
| P7-S2 `eq_dA_of_linEqP` | thm | F-S1 on P in characteristic `p` (A, step 3) |
| P7-S3 `exists_nonWeierP` | thm | a base point exists (B) |
| P7-S4 `primeP_spec` | thm | the prime passes the tests, hence T1's and `RedHypP`'s hypotheses |
| P7-S5 `resDivP_spec` | thm | multiplicities are the residues |
| P7-S6 `precPP_supportP` | thm | **the obligation**: `precPP C (supportP F S inp N) m` for `N ≥ precNP inp m` |
| P7-S7 `ratBranchP_holds` | thm | soundness |
| P7-S8 `ratBranchP_ne_refused` | thm | totality on `S₄¹` with non-zero rational residues |
| P7-S9 `ratResP_iff` | thm | `ratResP = true ↔ RatResidues` on class P |
| P7-S10 `completeOn_M41` | thm | `CompleteOn2 S₄¹ integrateM41` |

Internal lemmas, not for sign-off: `exists_reducedP`, `linEqP_redDivσP`, `checkI_of_redDiv`, `trager_P`, one
cofiniteness lemma per test, and absolute irreducibility over `K`.

#### 2.28.5 Decisions for the lead

1. **Consume T1 directly, not through `checkPK` (recommended).**
   - `pkPrime` takes Prop hypotheses. P7-S1 proves them (steps 3–5) and applies T1, so no `PKCertK` is assembled and
     no witness extension for `E`'s support is needed (milestone 3's `witnessExt_holds_Fσ`, `exists_cert3`).
   - P6's decision 1 provided for an internal `checkPK_sound_of`. It is then not needed in P7. P8 builds it only if
     the R-B path needs certificates.
   - The alternative is milestone 3's route through a certificate: about 800–1,500 more lines.
2. **H6 mod `p` as a prime condition (recommended).** F-S1's Euler step reads all `n` branches over `x̄_A` as power
   series in `t`, which needs `F̄(x̄_A, Y)` separable.
   - It fails at finitely many primes: H6 over `K` makes `disc_Y F(x_A, Y)` nonzero.
   - The run tests it with `pUnitK`.
   - The alternative handles ramified points over `x̄_A` with Puiseux branches (tame, since `p > n`): about 400–800
     more lines.
3. **Base points over extensions in P7 (recommended, as §2.27.2), with the Wronskian argument for P7-S3.**
   - If the Wronskian proof turns out heavier than estimated, the fallback is to stop and report. An option then
     would be a narrower `S₄¹` with "has a base point found by a bounded search" as a scope clause. I do not
     recommend that as a plan: it would leave a scope clause in `S₄¹` that `S₄` does not have.
4. **`S₄¹` as in §2.28.3** (residue-free and rational residues), with `ratResP` deciding it.
5. **One partial gate at the end of P7** (recommended, as asked). A library-only gate after (A)–(C) is possible: it
   changes no run, and lands the torsion theorem for P8. It is worth it only if P8 must start before (D) ends.

#### 2.28.6 Checklist items (draft)

- **Rule 9c.**
  - Problem data, all computed from `f`:
    - `C` and `inp`;
    - `V` (`hermP`), the support (`supportP` at `precNP`), `m` (`resDivP`, from P4's residues);
    - the prime (`primeP`), the base point (`basePtP`/`xAP`) and the fuel (`ordFuelP`).
  - Witnesses:
    - `supportP`'s place witnesses, checked by `checkFibreK`;
    - `pc` (`PCert`), checked by `checkPrinRest`;
    - the smoothness certificate, whose reduction is checked.
  - No sub-problem is chosen.
- **Degenerate settings**, as tests at the build:
  - `D = 0` after scaling (all residues zero, so the input goes to P5);
  - a single place at infinity;
  - a ramified support point with a rational residue;
  - `p ≤ n` (refused by the search);
  - a curve with no `ℚ`-point satisfying H6 that is non-Weierstrass (the extension branch);
  - a base point at which H6 mod `p` fails at the first few primes;
  - `prinOfP` returning `u = 1` (a constant log argument);
  - a remainder that is 0.
- **Honest-input controls.**
  - A torsion residue divisor on a smooth cubic must reach `integral`, not `notElementary`, with ground truth from
    gp (`ellorder` on a cubic with a rational flex).
  - A non-torsion divisor must reach `notElementary`.
  - F-S1: a principal `Ē − dĀ` with `d ≤ g` must give `E = dĀ` only at full rank, with a control at a point that is
    Weierstrass mod `p` (rank below `d`), found by search at the build. (The Hermitian quartic mod 3, where every point
    is Weierstrass, is excluded by `p ≥ n + 2`.)
- **Path coverage.** End-to-end tests on smooth cubics, each through every stage (residues, support, prime, `ordRedP`,
  `prinOfP`, tail): one `integral` (a log term plus an algebraic part) and one `notElementary`. Also one input whose
  base point needs the extension branch.
- **Mutation tables** from `scripts/mutate_common.py`, as P3–P6.
- **Statement pins** for P7-D1–D9 and P7-S1–S10, with a negative control, as P6's.

#### 2.28.7 Estimate

Calibrated on milestone 3's corresponding code:
- the torsion pieces: 4,340 lines;
- the residue divisor: 3,050;
- the prime and base point: 1,080;
- the rational path, descent and tail: 1,440.

Also on P6's sizes: `sum_ordP_zero`'s tube lemmas took 548 lines against an estimate of 850–1,400.

| piece | reuse | lines |
|---|---|---|
| A1. F-S1 on P in char `p` (P7-S2): Euler over `𝓀((t))`, branches over `x̄_A`, the rank step | P6's `dvd_of_ordAff_ge`, `weight_le_of_ordInf`, `FactorLift`; M2's F-S1 structure | 900–1,800 |
| A2. Riemann over `K` to `E` (`exists_reducedP`) | `riemann_P`; `ReducedK3`'s transfer (387) | 400–900 |
| A3. reduction of principal divisors on P | P6's tube lemmas, `ptsRedσP` | 400–900 |
| A4. check (i) from `Ē = dĀ`; the assembly with T1 (P7-S1) | T1, B5 | 400–800 |
| B. base points: the `ℚ` search, the extension, torsion transfer, irreducibility over `K`; P7-S3 (Wronskian) | `tora_K3`'s structure; `irreducible_Ck` | 1,300–3,000 |
| C. `primeP`: the tests, their soundness, cofiniteness per row; the smoothness certificate's producer | C2, B5, §2.27.24 | 1,300–3,000 |
| D1. `ratResP` with its iff; `resDivP` with its spec (place matching) | P4-S1, `checkPlaceK` | 1,000–2,500 |
| D2. `precNP` and P7-S6 (the obligation) | P6's `placeP` facts | 150–300 |
| D3. `ratTailP` and the remainder; Trager on P | P5's `residueFreeP`; `trager_super_of` | 900–1,900 |
| D4. `ratBranchP`'s soundness and totality; the run, `completeOn_M41`; tests, pins, mutation table | `PathRat3`'s structure | 1,000–2,000 |
| **total** | | **7,750–17,100** |

**Riskiest first:**
1. P7-S3's Wronskian (non-Weierstrass points exist);
2. A1 (F-S1 by Euler in characteristic `p`);
3. D1's place matching for the residue divisor.

**Proposed checkpoint at 3,000 lines, trigger at 12,000** (the lead sets these). The range is wide because of B and
D1. I will report each risk's size as soon as it is known, as for P6.

**Not in P7:**
- the R-B path;
- `completeOn_M4` on `S₄`;
- corpus and timing guards (P8).

**Decision for the lead:** decisions 1–5 in §2.28.5, and P7-D1 to D9 and S1 to S10 as drafted (names provisional;
the exact statements come for sign-off with the definitions, as in P6).

#### 2.28.8 Sign-off (the lead, 2026-12-11)

> P7 design signed off. (1) T1 directly. (2) Fibre over x̄_A separable mod p as a prime condition. (3) Base points over
> number-field extensions in P7, Wronskian first; stop and report if it proves heavy. (4) S₄¹ as proposed. (5) Instead
> of one gate: a library gate as soon as the torsion theorem, base points and prime condition are proved, then the
> partial gate at the end of P7. Checkpoint at 3,000 lines or when the Wronskian succeeds or fails, whichever first,
> with a narrowed estimate; provisional trigger 12,000 until then.

So P7 has two gates:
- **the library gate**, after (A) the torsion theorem (P7-S1, S2), (B) base points (P7-S3) and (C) the prime (P7-S4);
- **the partial gate**, after (D) and the run (`completeOn_M41`).

#### 2.28.9 Checkpoint: the Wronskian succeeded (P7-S3 proved; 2026-12-11, 753 lines)

**P7-S3 `exists_nonWeierP`** (`Risch/AlgC/M4/P7/WronskiExists.lean`, commit `08ca8296`; axioms `propext`,
`Classical.choice`, `Quot.sound`; T8: 4 new rows, all class G, 1,452 listed). For a class P curve over `ℚ` there is a
nonzero `R ∈ ℚ[x]` such that at every `x₀ ∈ ℚ` with `R(x₀) ≠ 0`, **every** point `(x₀, y₀)` over **any** field `K ⊇ ℚ`
has `F_y ≠ 0`, a separable fibre (H6), and `det M_g ≠ 0`. So the base-point search over `x₀ ∈ ℤ` terminates, and its
extension branch (`K = ℚ[Y]/(φ)`) needs no further condition on the factor `φ`.

| file | content | lines |
|---|---|---|
| `Wronski.lean` | P7-W1 `det_wmat_ne_zero`: over a field of characteristic 0, independent power series have a nonzero Wronskian (by `W(w·h) = w^g·W(h)`, factoring out `X^o` and a unit, and expanding along the row of 1's) | 185 |
| `WronskiTaylor.lean` | the chain rule along a branch; `D^k(Φh/Φ F_y) = Φ(P_k h)/Φ(F_y)^{2k+1}`; P7-W2 `detK_taylorP_ne_zero_iff`: `det M_g(A) ≠ 0 ↔ B(A) ≠ 0` for one polynomial `B = det[P_k h_i]` | 209 |
| `WronskiRes.lean` | along a branch, `Φ(P) = 0 ↔ F ∣ P` (resultants; Gauss over `K(x)`) | 103 |
| `WronskiExists.lean` | the `ω_h/ds` are independent; specialization of resultants at a fibre; `B` and the resultants commute with base change; P7-S3 | 256 |

**How the argument went, against §2.28.2 (B).** As designed, except that no Wronskian over the function field was
needed: the Wronskian is taken of power series along one branch over `ℚ̄`, where independence comes from
`Φ(H) = 0 ⇒ F ∣ H`. `B` is a polynomial computed from `F` alone (the iterated `F_y·d/dx`), so the bad `x₀` are the
roots of `Res_y(F, F_y)·Res_y(F, B)`.

**Narrowed estimate** (P7 total; the Wronskian part of B is done):

| piece | §2.28.7 | now |
|---|---|---|
| A1. F-S1 by Euler in char `p` | 900–1,800 | 950–1,900 (Lagrange's identity over `𝓀((t))` 200–400; the `n` branches over `x̄_A` and `F̄ = ∏(Y − Y_i)` 150–300; the argument on `ordP` 400–800; the reduced Taylor matrix 200–400) |
| A2–A4 | 1,200–2,600 | 1,200–2,600 |
| B. base points | 1,300–3,000 | 753 done + 500–1,200 (the search, the extension, torsion transfer, irreducibility over `K`) |
| C. the prime | 1,300–3,000 | 1,300–3,000 |
| D. the rational path and the run | 3,050–6,700 | 3,050–6,700 |
| **total** | 7,750–17,100 | **7,750–16,150** (753 done) |

The trigger stays at 12,000 (provisional, the lead's §2.28.8). If the estimate's upper half materializes, the trigger
falls inside D; I will report when the total passes 12,000. Next, in risk order: A1, then D1's place matching.

#### 2.28.10 A1 proved (F-S1 on P in characteristic `p`); D1's place matching scoped (2026-12-11, 1,471 lines)

**P7-S2's core, `eq_dA_of_linEqP`, is proved** (`EqDAP.lean`, commit `01c4e1a6`; axioms `propext`,
`Classical.choice`, `Quot.sound`; T8 unchanged). On a smooth plane curve of class P's shape over an algebraically
closed field of **any** characteristic, at a point `A = (ξ, η)` whose fibre over `ξ` is separable, if the `g × d`
Taylor system of the `ω_h` has full rank, then an effective `D` linearly equivalent to `d·A` is `d·A`. As §2.28.2
(A), step 3:

| file | content | lines |
|---|---|---|
| `EulerP.lean` | Euler's identity `[Yⁿ⁻¹]G = Σ G(v_i)/N′(v_i)` (Lagrange's leading coefficient); weights under products and reduction mod `F` | 136 |
| `EulerBranch.lean` | over a separable fibre, `Σ_i G(ξ+s, Y_i)/F_y(ξ+s, Y_i) = [yⁿ⁻¹]G(ξ+s)` (`F(ξ+s, Y) = ∏(Y − Y_i)` over `E((s))`) | 78 |
| `EqDAPa.lean` | helpers: P6's weight bound entrywise (without its `n ≤ M + 1`), `ordAff` of `(x − ξ)ᵈ`, weights of `F` and of `bivOfVec` | 200 |
| `EqDAP.lean` | `euler_A` (the Taylor system at `A` from Euler over the `n` branches) and `eq_dA_of_linEqP` | 304 |

What remains of A1 is the bridge from H9 over `K` (`leftInvPK` of `taylorP`, read through `R`) to `hrank` over
`𝓀[𝕂]`, through the reduced branch (P6's `brY_mapP`). That was costed in §2.28.9 at 200–400.

**D1's place matching, scoped.** Milestone 1's `res_listed_of` (`M1/ResDivListed.lean`, 181 lines) and
`exists_theta_of` (`M1/ResDivTheta.lean`, 151 lines) do exactly the matching D1 needs:
- at a realization place `p` lying over the place of a witness `w` (`DOver R p P k`), the centre is
  `(α_w(θ), ys₀_w(θ))` for a root `θ` of `μ_w`;
- the order of `x − x(p)` is `k·e_w`.

Their only Kummer-specific input is `BasisFacts` for the power basis (through `superF`), which P6 supplies on P
(`mcPowP`). The residue formula there (`DPlace.res_fin_of`) is replaced by P4-S1's `res_root_P`. The friction is that
`supportP` produces `GC.K` witnesses over `ℚ` (`FibreWK ℚ W`), while milestone 1's matching is stated for the `ℚ`
witnesses (`FibreW`). D1 is narrowed to **800–1,800** (from 1,000–2,500).

**Order from here.** The three risks are proved or scoped, so I am now building towards the library gate (§2.28.8):
1. A1's bridge;
2. A2 (Riemann over `K` to `E`);
3. A3 (reduction of principal divisors on P);
4. A4 (check (i) and the assembly with T1, P7-S1);
5. B's rest (the search and the extension);
6. C (the prime).

**Lines so far:** P7 1,471 (`wc -l` over `Risch/AlgC/M4/P7/`). **Estimate:** 7,750–16,150 → **7,550–15,450**.

#### 2.28.11 Progress: A1 complete; A2 under way (2026-12-11, 2,013 lines)

**A1 is complete.** The bridge from H9 over `K` to P7-S2's full-rank hypothesis over `𝓀[𝕂]` is proved
(`TaylorRedP.lean`, commit `ace70467`):
- `taylorEntry_red`: the reduction of each Taylor entry is the coefficient of `ω_h/ds` along the branch of `C̄` at
  `Ā`. The branch is lifted to `ℤ_p⟦s⟧` by Hensel (`F_y(A)` a unit), so its image over `ℚ_p` and its reduction over
  `𝓀` are the branches there, by uniqueness.
- `hrank_of_leftInv`: H9 (`leftInvPK`) gives the full rank, through milestone 3's `ker_red_of_leftInvPσ`.

**A2 (Riemann over `K` to `E`).** As milestone 3's `exists_reducedK3_core`, on point divisors over `𝕂`. Done so far:
- `ordAff_val_fin` (`LiftP.lean`): at a `𝕂`-point over a finite place, the order of `z = Σ bₖyᵏ` (`b`
  `σ`-integral) is the place's valuation. This is B1 through `𝕂 → ℂ_p`.
- `ordInf_val` (`LiftInfP.lean`): the same at the points at infinity. On P, `t^M·φ(z)` has reflected coordinates
  on `C.atInf` (`phiInf_mul_pow`), and `v_w(t) = exp(−1)`. P6's `ordInf_eq` converts to `ordInfDatum`.

Left in A2:
- the lift `X ↦ X_𝕂` and its degree;
- `deg X_𝕂 ≥ 0` when `L(X) ≠ 0`. A point over no place contributes nothing negative, except where the denominator
  vanishes. There `ξ` is algebraic, and an algebraic point lies over a finite place (the kernel of evaluation through
  `psiD`; to be proved);
- nonemptiness through `riemann_P` over `𝕂`;
- milestone 3's maximal-`r` argument, which is generic.

**A2 re-estimated at 1,000–1,600** (from §2.28.7's 400–900): the order bridges were not in the library on P.
**P7 total:** 7,550–15,450 → **8,000–16,100**. The provisional trigger (12,000) still sits in D's range.

#### 2.28.12 A2 complete: reduced representatives on P over `K` (2026-12-11, 3,371 lines)

**`exists_reducedP`** (`ReducedP.lean`, commit `b1390599`; axioms `propext`, `Classical.choice`, `Quot.sound`):
for every place `A` and divisor `D` there are `E`, `r` and `a` with `E` reduced along `A` (`E ≥ 0`,
`L(E − A) = 0`) and `D = E + r·A + (a)`. This is Hess's construction, as milestone 3's `exists_reducedK3_core`, with
P's own inputs:

| file | content | lines |
|---|---|---|
| `LiftP`, `LiftInfP` | orders at `𝕂`-points over finite places and over places at infinity are valuations (B1 through `𝕂 → ℂ_p`; on P, `t^M·φ(z)` in reflected coordinates on `C.atInf`) | 75 + 202 |
| `LiftDivP` | an algebraic point lies over a finite place; the lift `X ↦ X_T` of a divisor to points | 198 |
| `LiftDegP` | coordinates (`σ`-integral after scaling); `L(X) ≠ 0 ⇒ deg X_𝕂 ≥ 0` | 357 |
| `LiftRatP`, `LiftRiemP` | the lift over `K̄` is rational over `K`; point counts are residue degrees, so degrees do not depend on the point field | 137 + 102 |
| `LiftTransP` | points and orders transported along a field map (`K̄ → 𝕂`) | 114 |
| `LiftPoleP`, `LiftMemP`, `LiftLSpaceP` | the pole-clearing `q₀`; `L(X) ≠ 0` once `deg X ≥ g` (Riemann over `K̄`, read at places through `𝕂`) | 77 + 110 + 263 |
| `ReducedP` | the maximal-`r` argument | 163 |

**How it went, against §2.28.11's plan.** `riemann_P` needs the point field algebraic over the base, so Riemann runs
over `K̄`, while the order bridges run over `𝕂`. Points move between them by an embedding `K̄ → 𝕂` extending `σ`,
which preserves orders and the over-a-place relation. Degrees agree because point counts are residue degrees.

**A2 actual: about 1,770 lines**, against §2.28.11's re-estimate of 1,000–1,600. **P7 so far: 3,371.**

**Remaining before the library gate:** A3 (reduction of principal divisors on P mod `p`), A4 (check (i) from `Ē = dĀ`,
and the assembly with T1, P7-S1), B's search and extension, and C (the prime). **Narrowed remaining estimate:**
A3 500–1,000, A4 400–800, B 500–1,200, C 1,300–3,000. **P7 total:** 8,800–14,500 (D unchanged at 3,050–6,700).
The provisional trigger (12,000) is within this range. I will report when the total passes it.

#### 2.28.13 A3 scoped: specialization of principal divisors on P is the remaining risk (2026-12-11)

A3 needs `PrincipalRel C D₁ D₂ a` over `K` to imply `LinEqP D̄₁ D̄₂` on `C̄`. Its core is the specialization of the
divisor of a function: `ord_{P̄}(ā) = Σ_{P ↦ P̄} ord_P(a)` over the `𝕂`-points reducing to `P̄`.
- The supports are **arbitrary**: `E` comes from Riemann's inequality. So P6's reduction lemmas, which assume
  `RedHypP` (places reducing to distinct points, as for `supportP`), do not apply.
- Milestone 3 had the Kummer version (`red_principalσ3_core`, through D-S1 at every point and norms).
- On P the tools are T1's: Lemma 6′'s tube norms (S3–S5, at a point of any ramification), Lemma 6
  (`reduced_tube`) and B3's Weierstrass count. T1 assembled them only for `A`'s disc, over `ℤ_p` (`step234_main`).
- A second route is fibre sums along a generic linear coordinate `x + c·y`, which separates the finitely many
  reduced points that matter, through norms and root counting in residue discs.

**Route chosen** (after surveying milestone 2's `spec_disc`, `RedDisc.lean`). For integral `b` with `b̄ ≠ 0`, let
`δ(P̄) = ord_{P̄}(b̄) − Σ_{P ↦ P̄} ord_P(b)` at each point `P̄` of `C̄`.
1. **`δ(P̄) ≤ 0` at every point**, by one lemma for a branch over a complete `𝒪_r` (K6's `Gen`, through
   `exists_gen_point`): a centre `c` lifting `x̄(P̄)` and `Y ∈ 𝒪_r⟦t⟧` with `F(c + t, Y) = 0` (Hensel, Mathlib's
   `IsAdicComplete (span {X})`). Then:
   - write `g = b(c + t, Y)` as `Z·unit` (Weierstrass), so `ord ḡ = deg Z = ord_{P̄}(b̄)`;
   - at each root `β` of `Z`, `ord_{P_β}(b) ≥ mult_β Z` (milestone 2's `evS` modulo `t^μ`, with a simple root
     unique modulo `t^μ`).

   The lemma is used three times:
   - at affine points with `F̄_y ≠ 0`, directly;
   - at affine points with `F̄_y = 0`, along `y`, since `parP` uses `brX` there;
   - at the points at infinity, on `F* = Fst n F`, where `ordInf = ord(vStar) − M` (P6's `ordInf_eq`).
2. **`Σ_{P̄} δ(P̄) = 0`**: both totals are 0 (`sum_ordP_zero` over `𝕂` and over `𝓀`). So `δ = 0` everywhere.
3. **Assembly**: apply this to `b` and to `q` (the cleared denominator), then read the result through the bridges and
   `ptsRedσP`.

**A3 re-estimated at 1,500–2,500** (from 500–1,000). **P7 total:** 9,800–16,000. This is not a stop condition yet:
no approach has failed, and the projected total passes 12,000 only within D. I will report if A3 passes its
upper bound or if a route fails.

#### 2.28.14 A3 complete: reduction of principal divisors on P (2026-12-11, 5,416 lines)

**`linEqP_redDivσP`** (`RedPrinP.lean`, commit `47bb19ba`; axioms `propext`, `Classical.choice`, `Quot.sound`):
`PrincipalRel C D₁ D₂ a` over `K` gives `LinEqP C.n (redBivσ σ C.toPoly) (redDivσP σ C D₁) (redDivσP σ C D₂)`.

Hypotheses:
- class P, `F_n(1, ·)` separable over `K`;
- `C` smooth over `K̄` and over `𝕂`;
- `σ`-integral coefficients, `SmoothCp` for `C` and for `C.atInf`;
- good reduction (`SmoothProjP` of `redBivσ`), and `F̄_n(1, ·)` separable.

These are the prime conditions §2.28 already lists for C.

The route is §2.28.13's, as built:

| step | file | content |
|---|---|---|
| 1–3 | `SpecBrP`, `SpecSumP`, `SpecCentreP` | along a branch over `𝒪_r`: `ord_{P̄}(ā) = deg Z ≤ Σ_β ord_{P_β}(a)` (`ordAff_ge_of_dvd`, `ord_red_le_sum`); centres and branches at a point with `F̄_y ≠ 0` (`exists_centreP`) |
| 4–5 | `ParIndepP`, `SwapP` | orders over `𝕂` along any parametrization (through `ℂ_p`); `x ↔ y` |
| 6 | `SpecAffP` | the bound at every smooth affine point of `C̄` |
| 7–8 | `InfChartP`, `InfOrdP`, `InfSpecP` | the chart `Fst` at infinity: orders on it, the one point at infinity over `ū`, the bound there |
| 9 | `SpecGlobP` | `spec_eq`: `ord_{P̄}(B̄) = Σ_{P ↦ P̄} ord_P(B)` (bounds everywhere, both totals 0) |
| 10 | `RedPrinP` | primitive `b`, `q`; one finite set of algebraic `𝕂`-points, each over a place; the bridges; the count over places |

The total is **about 2,045 lines**, against the 1,500–2,500 of §2.28.13. **P7 so far: 5,416.**

**Remaining before the library gate:** A4 (400–800), B (500–1,200), C (1,300–3,000). **P7 projected:** 10,700–17,100
with D (3,050–6,700). The projection now likely passes the 12,000 trigger within D. Per the overnight instruction I
continue until the actual total passes it, and report then.

#### 2.28.15 P7-S1 proved: the plane torsion theorem (2026-12-11, 6,121 lines)

**`torsion_iff_red_P`** (`TorsionP.lean`, commit `e52c7072`; axioms `propext`, `Classical.choice`, `Quot.sound`).
It follows §2.28.2 (A) step by step. Its Lean hypotheses, for the record (the signed text is prose):
- class P (`ClassPShape`, `F_n(1, ·)` separable, smooth over `K̄`);
- `R` with `R.Realizes σ`, `p ≠ 2`, and `RedHypP R σ C s`. Only its `intF`, `good` and `topSep` fields are used;
- the base point: `evalAt F x_A y_A = 0`; `x_A`, `y_A` `p`-integral (H5); `fibre C x_A` separable (H6); `F_y(A)` a
  `p`-unit (H10); `det M_g` a `p`-unit; and H6 mod `p` (`(F̄(x̄_A, ·))` separable);
- `D = wdivFun s m` with `SuppFacts` and `degWK s m = 0`, `1 ≤ N`, `LinEqP (N • D̄) 0`.

`K` is any field of characteristic 0, not necessarily a number field. That is more general than §2.28.2 (A)'s "over a
number field" and changes no use of it.

The new pieces of A4 (about 610 lines):

| file | content |
|---|---|
| `GoodSmP` | smoothness over `𝕂` and `SmoothCp` at infinity, from good reduction |
| `CheckIP` | `checkI_of_redDiv` (roots of `charpolyAt` are coordinates of points over the place, `exists_hom_of_root`) |
| `TorsAuxP` | `degP`, degree 0 of principal divisors, linearity of `redDivσP`, the rational place |
| `TorsionP` | the assembly |

**(A) is complete:** A1 (F-S1 in characteristic `p`), A2 (`exists_reducedP`), A3 (`linEqP_redDivσP`) and A4.
**P7 so far: 6,121.** Remaining before the library gate: B (base points; 500–1,200) and C (the prime; 1,300–3,000).

#### 2.28.16 Stop for sign-off before (C): the library gate's remaining piece needs new definitions (2026-12-11)

**State.**
- The library gate covers P7-S1 to S4 (§2.28.8). P7-S1 `torsion_iff_red_P`, P7-S2 `eq_dA_of_linEqP` and P7-S3
  `exists_nonWeierP` are proved (§2.28.9, §2.28.10, §2.28.15).
- B's other parts (the search over `ℚ`, the extension `ℚ[Y]/(φ)` and torsion transfer) are run code, which the
  partial gate covers. Only P7-S3 is in the library gate.
- Branch `adr62-m4` at the commit after `e52c7072`. **P7: 6,121 lines.**

**Why stop.** P7-S4 `primeP_spec` is about `primeP`, the least prime passing **computed** tests. `primeP` and its
tests are new definitions that P7-S10 (`completeOn_M41`) will depend on, so CLAUDE.md requires sign-off before they
are created. The Lean texts of P7-S1 to S4 are also for sign-off (§2.28.4's table): S1 to S3 are as built (§2.28.15
lists S1's hypotheses); S4 is proposed below.

**Requests.**
1. **P7-S1, S2 and S3 as built** (files `TorsionP.lean`, `EqDAP.lean`, `WronskiExists.lean`). Note on S1: it is stated
   for any field `K` of characteristic 0, not only number fields.
2. **(C)'s definitions, before I build them.** `primeTestsP R C s A data : Bool` is the conjunction of the following
   tests. Each is a `pIntK`/`pUnitK`/`polyIntK` of an element computed from `f` and the witnesses (rule 9c), one per
   row of §2.27.24 and of C2's list:

| test | gives | element |
|---|---|---|
| `R.p ≠ 2`, `R.p ≥ n + 2` | T1's `hp2`; §2.27.24's Hasse-derivative remark | — |
| `curveIntK R C` | `intF` (`BivIntK`) | `F`'s coefficients |
| `goodK R C cert` | `good` | a smoothness certificate `a·F + b·F_x + c·F_y = 1`, and its infinity part, **computed** by a new producer `smoothCertP C` (§2.22a's open "producer of K′ certificates"), its coefficients `R`-integral |
| `pUnitK R (Res(F_n(1,·), F_n′(1,·)))` | `topSep`, `okInf`'s point condition | resultant over `K` |
| `polyIntK` on the witnesses | `hint`, `hintInf`, `piInt` | witness coefficients |
| `pUnitK R (disc Π π_k)` | `piSep` | discriminant |
| `pUnitK R N_{w,e_w}` for each listed `w` | `ok` (the multiplicity bound, and `F̄_y ≠ 0` when `e_w = 1`) | `Res_t(μ_w, (∂^{[e_w]}_y F)(α_w, ys₀_w))` |
| `pUnitK R N_{w,x}` when `e_w ≠ 1` | `ok` (`F̄_x ≠ 0`) | `Res_t(μ_w, F_x(α_w, ys₀_w))` |
| `w.e == 1` at infinity | `okInf` | data |
| `pIntK` of `x_A`, `y_A`; `pUnitK` of `F_y(A)` and of `det M_g(A)` | T1's H5, H10, and H9 at every `d ≤ g` (through B5) | values at `A` |
| `pUnitK R (disc_y F(x_A, y))` | H6 mod `p` (decision 2) | discriminant of the monic fibre |

   `primeP := (S.find B (Nat.find hex))`, where `hex` is the existence of a passing index. It is proved by one
   cofiniteness lemma per row (C2's `primeSearch_cofinite` shape), as `primeQ3` does.
3. **P7-S4's statement**: `primeTestsP R C s A data = true → R.Realizes σ →` `RedHypP R σ C s` ∧ T1's prime
   hypotheses at `A` (`BivIntK`, `good`, `p ≠ 2`, `pIntK x_A`, `pIntK y_A`, `pUnitK F_y(A)`, H9 for every `d ≤ g`) ∧
   H6 mod `p`. Its second half is `primeP_passes`: `primeTestsP` holds at `primeP`.

**Estimate.**

| part | lines |
|---|---|
| (C) | 1,300–3,000 |
| the producer `smoothCertP` (the largest unknown) | 300–800 of that |
| P7 projected | 10,700–17,100 |

D's range keeps the projection across the 12,000 trigger. The actual total is 6,121.

#### 2.28.17 Sign-off of P7-S1 to S4 and (C)'s definitions (the lead, 2026-12-11)

> P7-S1–S3 signed off as built (S1 over any char-0 field is fine). C's definitions (§2.28.16: one test per RedHypP
> field and T1 hypothesis, plus fibre separability; primeP via one cofiniteness lemma per test) signed off. P7-S4's
> statement signed off. Build C, smoothCertP first; report its size when done. Library gate as soon as S4 is proved.
> Trigger raised to 17,500.

#### 2.28.18 `smoothCertP` built (2026-12-11, 588 lines)

`SmoothCertP.lean` (commits `341a3055`, `52e451ee`, `b0e637ef`; axioms `propext`, `Classical.choice`, `Quot.sound`).
- **The producer.**
  - Rows `y^i·G mod F` (`G ∈ {F_x, F_y}`) by list division.
  - All maximal minors of C2's `2n × n` matrix, with their first-row cofactors (list Laplace determinant over
    `Poly K`).
  - A Bézout chain over the minors. Then `a = −Σ c_j·cof·Q`, `b`, `c = Σ c_j·cof·y^i`.
  - At infinity, `gcdWit(F_n(1, ·), F_n′(1, ·))`.
- **Completeness.**
  - `smoothAffP_ok`: on a smooth class P curve the certificate passes `affK`. The listed minors are C2's, and their
    gcd is 1 by `exists_minor_eval_ne_zero`.
  - `smoothInfP_ok`: when `F_n(1, ·)` is separable, the infinity certificate passes `infK`.
- **Sanity (`#eval`).** The Fermat cubic passes both checks. The cusp `y³ = x²` fails `affK`.

**P7: 6,709 lines.** The estimate for the rest of (C) is unchanged.

#### 2.28.19 Stop for sign-off: (C)'s coprimality rows as Bézout pairs, not resultant units (2026-12-11)

**Why stop.** §2.28.16's signed table names each coprimality row's element as a resultant or discriminant, tested
with `pUnitK`. The tests built so far (C steps 2–3, commits `6ec9de2e`, `f058417c`, `2a16da26`) use a different
element: a `gcdWit` Bézout pair computed over `K`, tested with `polyIntK`. They also add on-curve rows that the
table does not list. This changes signed definitions, so I stopped before assembling `primeTestsP`. **Nothing that
uses these tests has been built:** no `primeTestsP`, no `primeP` and no cofiniteness lemma for them.

**Proposed substitution.** In each row, the "gives" column is unchanged.
- `copTestK R a b` checks that `gcdWit a b` returns `g = 1` with `s`, `t`, `a` and `b` all `R`-integral. The identity
  `s·a + t·b = 1` then reduces mod `p`, so `ā` and `b̄` have no common root (`copTest_sound`, `copTest_coprime`).
  For cofiniteness, `copTest_cofinite` needs only `a` and `b` coprime over `K`.
- `divTestK R μ H` checks `(H /ₘ μ)·μ == H` with an `R`-integral quotient. Then `μ̄ ∣ H̄`, by `divTest_sound`.

| row | signed element (§2.28.16) | proposed |
|---|---|---|
| `topSep`, `okInf`'s point condition | `pUnitK R (Res(F_n(1,·), F_n′(1,·)))` | `copTestK R F_n(1,·) F_n′(1,·)` |
| `piSep` | `pUnitK R (disc Π π_k)` | `copTestK R Π Π′` |
| `ok`, the multiplicity bound (and `F̄_y ≠ 0` when `e_w = 1`) | `pUnitK R Res_t(μ_w, (∂^{[e_w]}_y F)(α_w, ys₀_w))` | `copTestK R μ_w ((∂_y)^{e_w} F)(α_w, ys₀_w)` |
| `ok`, `F̄_x ≠ 0` when `e_w ≠ 1` | `pUnitK R Res_t(μ_w, F_x(α_w, ys₀_w))` | `copTestK R μ_w F_x(α_w, ys₀_w)` |
| **new:** `ok`, the point lies on `C̄` | — (not in the table) | `polyIntK` of `μ_w`, `α_w`, `ys₀_w`, `F(α_w, ys₀_w)`, and `divTestK R μ_w F(α_w, ys₀_w)` |
| **new:** `ok`, `F̄_y = 0` when `e_w ≠ 1` | — (not in the table) | `divTestK R μ_w F_y(α_w, ys₀_w)` |
| H6 mod `p` | `pUnitK R (disc_y F(x_A, y))` | `copTestK R F(x_A, T) F_y(x_A, T)` |

The other rows are unchanged:
- `p ≠ 2` and `p ≥ n + 2`;
- `curveIntK`;
- `goodK` through `smoothCertP`;
- `polyIntK` on the witnesses;
- `w.e == 1` at infinity;
- `pIntK` of `x_A` and `y_A`;
- `pUnitK` of `F_y(A)` and of `det M_g(A)`.

**Reasons.**
1. **No resultant theory.** A resultant row needs `Res` computed over `K`, the fact that reduction commutes with
   `Res` (which needs units as leading coefficients), and `Res ≠ 0 ⇔` no common root over `𝓀`. A Bézout pair needs
   only the reduction of a ring identity, which is already proved (`redPoly_mulσ`, `addσ`, `oneσ`).
2. **The new on-curve rows close a gap in the table.** `PtCondP` mod `p` asks that the reduced point lie on `C̄`, and
   when `e_w ≠ 1` that `F̄_y` vanish there. Over `K`, the witnesses give `μ_w ∣ F(α_w, ys₀_w)`. Mod `p`, this needs
   the quotient to be integral. No row of the signed table supplies that.
3. **Ordinary `∂^e` in place of Hasse `∂^{[e]}`.** Soundness uses `isRoot_iterate_derivative_of_lt_rootMultiplicity`,
   which holds in every characteristic. Completeness needs `e_w! ≠ 0 mod p`, which `p ≥ n + 2 > e_w` gives.
4. **Same cofiniteness shape.** Each row is cofinite by one lemma, from `polyIntK_cofinite` and `copTest_cofinite`
   (from coprimality over `K`). The cofiniteness for the `ok` rows still goes through P6's `overPlσP_iff_root` and
   `mult_eq_e` at a good prime.

**Built (proved, no `sorry`).**
- `PrimeAuxP.lean` (124 lines): `evalPtK` (computable `G(α, y)`), `eval₂_evalPtK`, `copTestK`, `copTest_sound`,
  `polyIntK_cofinite`, `copTest_cofinite`.
- `PrimeTestsP.lean` (234 lines):
  - `red_evalPtK`;
  - reduction commutes with `∂_y`, `∂_x` and `∂_y^e`;
  - `divTestK` and `divTest_sound`;
  - the point test `ptTestP` and `ptTest_sound` (`PtCondP` mod `p` at every root of `μ̄_w`);
  - `copTest_coprime` and `redPoly_fibre`.
- If the substitution is refused, `ptTestP`, `copTestK` and `divTestK` are replaced by resultant tests. The
  reduction lemmas stay.

**Request.** Sign-off of the substitution table above. P7-S4's signed statement is unchanged: its conclusions do not
name the test elements.

**P7: 7,067 lines** (trigger 17,500).

#### 2.28.20 Sign-off of the §2.28.19 substitution (the lead, 2026-12-11)

> §2.28.19 replacement table signed off: Bézout-pair coprimality (copTestK), the p-integral divisibility test
> (divTestK), ordinary derivatives in the multiplicity row (valid for p > e, guaranteed by p ≥ n + 2), and the two
> new on-curve rows. Build primeTestsP, primeP, the per-row cofiniteness lemmas and P7-S4, then run the library gate.

#### 2.28.21 (C) built: P7-S4 `primeP_spec` proved (2026-12-11)

All of (C) is built and pushed (`1fdff038` to `b24a1789`). Axioms of `primeP_spec`, `primeTestsP_cofinite` and
`torsion_iff_red_P`: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

| file | lines | content |
|---|---|---|
| `SmoothCertP.lean` | 588 | the producer `smoothCertP` (§2.28.18) |
| `PrimeAuxP.lean` | 124 | `evalPtK`, `copTestK` with `copTest_sound` and `copTest_cofinite` |
| `PrimeTestsP.lean` | 234 | reduction commutes with `G(α, y)` and with `∂_y`, `∂_x`, `∂_y^e`; `divTestK`; `ptTestP` with `ptTest_sound` |
| `PrimeP.lean` | 152 | `primeTestsP` and its rows; `primeTests_sound` (P7-S4's core) |
| `WitKP.lean` | 162 | `witK`: each witness row's facts over `K`, read at a root of `μ` in `ℂ_p` |
| `PrimeCofP.lean` | 358 | one cofiniteness lemma per row; `primeTestsP_cofinite`; `primeP`, `primeP_passes`, `primeP_exists`, `primeP_spec` |

**`primeTestsP R C s x_A y_A`** is §2.28.16's rows with §2.28.19's substitution. Each `ok` row is `ptTestP` at the
witness, on `csC C` with `e_w`; at infinity it is `ptTestP` on `csC C.atInf` with `e = 1`, plus `w.e == 1`.

**P7-S4.**
- `primeTests_sound`: `primeTestsP R C s x_A y_A = true` and `R.Realizes σ` give
  - `RedHypP R σ C s`;
  - T1's prime hypotheses at `A` (`p ≠ 2`, `BivIntK`, `SmoothProjP` mod `p`, `pIntK x_A`, `pIntK y_A`,
    `pUnitK F_y(A)`, and H9 for every `d ≤ g` through B5);
  - H6 mod `p`: `(redPolyσ σ (fibre C x_A)).Separable`.
- `primeP_spec` adds `primeP_passes`.
- **Hypotheses over `K` not named in §2.28.16's prose:** `ClassPShape C` and `F_n(1, ·)` separable over `K`
  (`okInf` reads `F*` through `C.atInf.toPoly = Fst n F`), and `A ∈ C` (B5 and `taylorPK_eq`). All three are T1's
  own hypotheses, so P7-S10 has them. The conclusions are as signed.

**Cofiniteness.** Every row is cofinite by one lemma.
- The witness rows read their facts over `K` from `witK`, at one service prime where:
  - `F` is integral;
  - `F̄` is smooth;
  - `F̄_n(1, ·)` is separable;
  - every `π` is integral.
- From these, `witK` gets the facts over `K` at a root of `μ` in `ℂ_p`:
  - `overPlσP_iff_root` puts the point over `w`'s place;
  - `mult_eq_e_C` gives its multiplicity `e_w`;
  - `SmoothCp` gives `F_x ≠ 0` where `F_y = 0`.
- `e_w = 1` at infinity follows because `F_n(1, ·)` is separable.
- `primeP_exists` gives the search's existence on a smooth class P curve with C2's base-point hypotheses
  (H6, `det M_g ≠ 0`).

**Tests** (`Test/Adr62P7PrimeP.lean`; 11 s, 4.9 GB peak RSS). The curve is `y³ = x³ + 1` with `A = (0, 1)`, and the
support is computed by `fibreQP` over `x = 0` and `x = −1` (`e = 3`) and at infinity.
- **Honest controls.**
  - The tests pass at `p = 5, 7, 11, 13` and fail at `p = 2, 3`.
  - The service search finds `p = 5`.
- **Negative controls**, all rejected:
  1. the cusp;
  2. a forged `e` at a finite witness;
  3. a forged `e` at infinity;
  4. an off-curve `y₀`;
  5. `F_y(A)` not a unit (`p = 3`);
  6. a square in `sepTestK`;
  7. `μ = 0`;
  8. the ramified witness relabelled `e = 1`.

**P7: 7,739 lines** (trigger 17,500). Next: the library gate (§2.28.8), then (D) and the run.

#### 2.28.22 Library gate passed; stop for sign-off before (D): its definitions and P7-S5–S10 (2026-12-11)

**Library gate.** `gate_merge.sh adr62-m4` passed and pushed: merge `dc940c7f`, record `603d7c75`, 43 min,
`Busy: no`. P7-S1 to S4 are on `main`.

**Survey of (D)** (read-only):
- **Already built.**
  - P7-D1/S9 exist as P4-D5 `resRatP` and P4-S3 `resRatP_iff` (signed off 2026-12-10): `resRatP inp = true ↔
    RationalResidues inp` on class P. **Proposal: use them; no new `ratResP`.**
  - Also built: `supportP` and its `SuppFacts`; `ordRedP` and its spec (P6-S4/S5); `prinOfP` and its spec (P6-S6);
    `precPP`; `res_root_P`; `residueFreeP`; `scaleOf`/`divMults`; M2's general `divBC` (`LiesOver`).
- **The extension branch (§2.28.2 (B)) needs a decision (E1 below).**
  - P7-S1 needs the support over the field of `A`.
  - But its proof uses the support only for `deg D = 0` (`redDivσP_deg`) and for `RedHypP`'s `intF`, `good` and
    `topSep`.
  - So a variant for **any degree-0 divisor** (`torsion_iff_red_P_div`) is a refactor of P7-S1's proof (about 50
    lines). P7-S1 then becomes its corollary, and its signed statement is unchanged.

**Decisions.**
- **E1. The extension branch keeps the support over `ℚ` (recommended).** Let `A = (x_A, Y)` over `K = ℚ[Y]/(φ)`
  (`nfParams φ`). The run then:
  - computes the support, `m`, `ordRedP` and `prinOfP` over `ℚ`, as the `ℚ` branch does;
  - applies the torsion argument over `K` to `divBC D` on `C_K = C.baseChange K`, through `torsion_iff_red_P_div`.

  This needs, on class P:
  - `deg (divBC D) = deg D`;
  - reduction compatibility: `redDivσP σ_K C_K (divBC D) = redDivσP σ C D` when `σ_K` extends `σ`. These are M3's
    `b3_redDivσ3_divBC` and `redEq_baseChange3`, which are for Kummer curves only;
  - torsion transfer: `D` is torsion iff `divBC D` is, as `tora_K3`, by the norm.

  The alternative, **E1′**, is a support over `K`: `supportP` over `NF`, with places over `K(α)`. That needs number
  field towers or primitive elements, which the repo does not have. Estimate 1,500–3,000 lines. Not recommended.
- **E2. The prime in the extension branch.** Search `R_K = degOnePrimeNF.find B 1` over `K`, with `p = R_K.p`. Test:
  - over `ℚ`, at `Rp p`: `primeTestsP`'s rows without the base point (`suppTestsP`);
  - over `K`, at `R_K`: `baseTestP` and `curveIntK`/`goodTestP` for `C_K`.

  Each half is cofinite in `B` (`p > B`), so the existing per-row lemmas cover both. This needs one new composite
  definition, `primeTestsExtP`, with its own soundness and cofiniteness (about 150 lines). On the `ℚ` branch
  `primeP` is used as signed.

**Definitions for sign-off (P7-D2–D9; all problem data computed from `f`, rule 9c).**

| name | content |
|---|---|
| `resDivP F S inp N : ℕ × WSuppK ℚ W × Mults` | the scale `m = denLcm`; the support `supportP F S inp N`; at a finite witness `e_w·c_w`, with `c_w` the constant `aEvalP(α_w, ys₀_w) mod μ_w` (rational on scope); at infinity `e_w·rhoEvP(ū_w)`; all multiplied by `m` |
| `precNP inp m : ℕ` | the precision for `supportP` (§2.28.2 step 2), from `m`, the `e_w` and `deg δ`; independent of `N` |
| `basePtP C : Option (ℚ × ℚ)`, `xAP C : ℤ × PQ` | a `ℚ` point with H6, `F_y ≠ 0` and `det M_g ≠ 0` by a bounded search, as `basePt3`; else the least `x_A` in `zOrder` with H6 and `det M_g ≠ 0` at a root of an irreducible factor `φ` of `F(x_A, Y)`, with `φ`. Termination by P7-S3 (`Nat.find` inside the definition, as `x0A3`) |
| `suppTestsP`, `primeTestsExtP`, `primeExtP` | E2's split tests and search (`primeTestsP = suppTestsP && baseTestP`, definitionally) |
| `ratTailP inp s pc c` | the log block `(x, [(c, u/δ)])` and the remainder `remIn inp (bReduce (`~~`remBlocks inp bs`~~ **`remP inp pc c`**`))` (amended §2.28.27), sent to `residueFreeP`, whose `integral` gets the block added and whose `notElementary` stays |
| `ratBranchP F S inp` | §2.28.2 steps 1–5: `resDivP`, scaled; **if `degWK s m₁ ≠ 0`, `notElementary` (amended §2.28.25)**; the prime (`primeP` or `primeExtP`); `ordRedP … (ordFuelP p n)` (`none` ↦ `.refused .outOfScope`); `supportP` at `precNP` of `N·m₁`; `prinOfP` (`none` ↦ `notElementary`, `some pc` ↦ `ratTailP` with `c = scale/(m·N)`) |
| `S41`, `integrateM41` | §2.28.3, with `resRatP` for `ratResP` |

**Statements for sign-off.**
- **P7-S5 `resDivP_spec`**, on class P with `den ≠ 0` and `RationalResidues inp`, for every `N`, in the form of
  `resDiv_spec3U`:
  - `1 ≤ m`;
  - `checkMults s mults`;
  - ~~`degWK s mults = 0`~~ (dropped, §2.28.25);
  - for every realization `R`, `DPlace p`, place `P` and `k` with `DOver R p P k`:
    `(m : Ck) * p.res R.gVal = k * wdivFun inp.C s mults P`.
- **P7-S6 `precPP_supportP`**: `checkMults (supportP F S inp N) m → N ≥ precNP inp m → precPP inp.C (supportP F S
  inp N) m = true`.
- **P7-S7 `ratBranchP_holds`**: `(ratBranchP F S inp).Holds R` for every realization, on `ClassP inp.C`,
  `inp.den ≠ 0` and `resRatP inp = true`.
- **P7-S8 `ratBranchP_ne_refused`**: on `ClassP`, `den ≠ 0` and `RationalResidues`, `ratBranchP F S inp ≠ .refused
  why`.
- **P7-S10 `completeOn_M41 : CompleteOn2 S41 integrateM41`**.
- **Internal, no sign-off asked:**
  - `torsion_iff_red_P_div` (E1), with P7-S1 its corollary;
  - the base-change compatibilities on P;
  - torsion transfer;
  - `trager_P` (Trager's step on P, from `trager_super3`'s structure).

**Estimate for (D) and the run, on E1 and E2.**

| part | lines |
|---|---|
| `resDivP` and P7-S5 | 500–900 |
| `precNP` and P7-S6 | 150–300 |
| `ratTailP` (the log term's value, the remainder residue-free) and `trager_P` | 600–1,100 |
| base points: `basePtP`/`xAP`, the extension, `divBC` compatibility on P, transfer | 700–1,500 |
| the run, P7-S7/S8/S10 | 400–800 |
| **total** | **2,350–4,600** |

P7 is projected at 10,100–12,300, under the 17,500 trigger.

#### 2.28.23 Sign-off of §2.28.22 (the lead, 2026-12-11)

> §2.28.22 signed off: E1 as recommended (support over ℚ, divisor moved to K by divBC, torsion_iff_red_P_div with
> P7-S1 as corollary); E2 split prime tests with primeTestsExtP; reuse P4's resRatP/resRatP_iff; P7-D2–D9 and
> P7-S5–S8, S10. In the extension branch's termination proof, note that the K-side primes form an infinite (not
> cofinite) set via Schur/degOnePrimeNF, and that it meets the cofinite ℚ-side set. Build, then the partial gate.

#### 2.28.24 Progress on (D), and a stop: P7-S5's degree-0 conjunct needs the residue theorem on P (2026-12-11)

**Built** (all pushed; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`):

| piece | file | commit |
|---|---|---|
| `torsion_iff_red_P_div` (P7-S1 is now its corollary; signed statement unchanged) | `TorsionP.lean` | `5104532f` |
| E1: `curveMap ι C` is class P; `bc_incl`, `bc_cover`, `bc_e_one` (no ramification under constant field extension: `val x = exp 1` at infinity, and `mult_eq_e_C` at an auxiliary prime of `K'` at finite places), `bc_redDivσP` | `BaseChP.lean` | `f0487ffa`–`9b2d2dd3` |
| E1: `torsion_iff_red_ext` | `TorsExtP.lean` | `ceba07d2` |
| E2: `suppTestsP`, `primeTestsExtP`, `primeExtP`, their soundness, `primeExtP_exists` (the `K'`-side primes past every `B` meet the cofinite `ℚ`-side set, as the lead noted) | `PrimeExtP.lean` | `7feeb3bf` |
| P7-D4: `basePtP`, `xAP`, soundness, `xAP_exists` (from P7-S3) | `BasePtP.lean` | `9de610a9`, `a7b3dd48` |

**P7: 8,809 lines** (trigger 17,500).

**The stop.** P7-S5 as signed concludes `degWK s mults = 0`: the residue divisor has degree 0. On class P this is the
residue theorem (the residues of `g dx`, weighted by degree, sum to 0). The repo has no residue theorem for P:
- M1–M3 obtain degree 0 fibre by fibre (`fibre_res_sum_of`, `fibre_V_sum`): the residues over each fibre `π` sum to
  0 because the trace of `y^k` vanishes on superelliptic curves (power sums of `n`-th roots);
- on a general plane curve the traces of `y^k` do not vanish, so the per-fibre sums are not 0, and only the sum over
  all places, infinity included, is.

**Where the run needs degree 0.** `ordRedP`'s spec (P6-S4/S5) and `torsion_iff_red_P_div` both assume it. A divisor
`D` with `k·D` principal has degree 0, since principal divisors do (`degP_principal`).

**Options (a decision that changes signed text).**
- **(a) Prove the residue theorem on P** (Euler–Jacobi in `x` over the roots of `V`, the power sums of the fibres,
  and the places at infinity, including ramified places), keeping P7-S5 as signed. Estimate 1,000–2,500 lines, with
  the ramified places the risk.
- **(b) Test the degree in the run (recommended).** In `ratBranchP` after step 1: if `degWK s m₁ ≠ 0`, answer
  `notElementary`.
  - This is sound without the residue theorem. If the integral were elementary, Trager's step makes `D` torsion, so
    `deg D = 0` (`degP_principal`, at any good prime), contradicting `degWK s m₁ ≠ 0` (`redDivσP_deg`).
  - Totality (P7-S8) is unaffected, since either branch answers. By the residue theorem the branch never fires, but
    nothing depends on that.
  - P7-S5 then drops its `degWK = 0` conjunct and keeps `1 ≤ m`, `checkMults` and the per-place identity.
  - About 150 lines. Changes: one line in `ratBranchP`'s steps (signed in §2.28.22) and P7-S5's statement.

**Next, unaffected by the choice:** `resDivP`'s per-place identity, `precNP` (P7-S6), `trager_P`, `ratTailP`.

#### 2.28.25 Sign-off of option (b) (the lead, 2026-12-11)

> Option (b) signed off: ratBranchP answers notElementary when degWK s m₁ ≠ 0 (sound via Trager's step plus torsion
> ⇒ degree 0); P7-S5 drops its degree conjunct; update §2.28.22's signed texts and pins accordingly, with a mutant
> that removes the test and a test that exercises the check on a forced nonzero-degree divisor. Add "residue theorem
> on smooth projective curves" to notes/mathlib-feedback.md (missing theory), noting class C will face the same
> choice. Continue.

Done in this commit:
- §2.28.22's `ratBranchP` row and P7-S5 are amended in place (marked);
- `notes/mathlib-feedback.md` §2.2 has the entry.

At the build: the mutant (the degree test removed) goes into the statement pins' mutation spec, and the test forces a
nonzero-degree divisor through the check.

#### 2.28.26 Progress on (D), and a stop: `ratTailP`'s signed row names the superelliptic remainder (2026-12-11)

**Built since §2.28.25** (branch `adr62-m4`; no `sorry`; T8 rows added for each):

| piece | file | commit |
|---|---|---|
| `cl_inf_P` (CL at an infinite place) | `DescP.lean` | `3f25b0e4` |
| `phi_y_nonneg`, `mult_ge_of_branch` (a polynomial vanishing to order `e` on a branch has a root of multiplicity `≥ e`; `e ≥ 2` by smoothness) | `CoordP.lean` | `d57f3066` |
| `noPole_P`, `coord_poly_P` (order `≥ 0` at every finite branch place ⇒ polynomial coordinates) | `CoordP.lean` | `f3a57a20` |
| `principal_descent_P` (the descent core: `u` with orders `e·D(P)`, `degP D = 0` ⇒ `D` principal over `ℚ`) | `DescCoreP.lean` | `168560c3` |

`principal_descent_P` takes the negative-degree step as a hypothesis `hL` (a nonzero element of `L(E)` gives
`0 ≤ degP E`), which `degK3_liftDivP_nonneg` with `degK3_liftDivP_eq` supplies at the run's prime. P7 is at 10,915
lines.

**The stop.** §2.28.22's signed row for `ratTailP` forms the remainder as `remIn inp (bReduce (remBlocks inp bs))`.
`remBlocks` (M2-D18) is the superelliptic remainder:
- it reads `T := (superF J.C).getD 0` and differentiates with `y′ = T′y/(nT)` and `yⁿ = T` (`yDer`, `mulMatG`, `ldTr`);
- its soundness (`gVal_remBlocks`, `remTail_holds3`) assumes `superM1` or `SupBase`.

On a class P curve that is not superelliptic, such as `y³ + xy + x³ + 1`, `superF` is `none`, so `T = 0` and the
value is meaningless. §2.28.2 step 5, which was signed earlier, describes a different computation: `y′ = −F_x/F_y`,
with `F_y` inverted through a Bézout pair with `F`, and `a⁻¹` from `pc`. So the row and the design disagree. Following
the row would make P7-S7 false.

**Proposal: a new P7-D6′ `remP inp pc c : BElt`, the remainder `g − c·a′/a` on `powB` over `ℚ[x]`**, computed from
`inp` and the witness `pc` only (rule 9c):
- `a = u/δ`, with `u` given by `pc.u` in coordinates on `powB` and `δ = piPow ps pc.aexp`;
- `a′/a = u′/u − δ′/δ`;
- `u′ = Σₖ (uₖ′ yᵏ + k·uₖ yᵏ⁻¹·y′)`;
- `y′ = −F_x/F_y`, with `1/F_y = adj(M_{F_y})·e₀ / det M_{F_y}`. Here `M_b` is multiplication by `b` on `powB`, through
  `mcPowP`'s structure constants. The determinant is the norm of `F_y`, which is nonzero because `F` is separable in
  `y` (characteristic 0).
- `1/u = adj(M_u)·e₀ / det M_u` in the same way, so no inverse witness needs checking. `pc.u'` is not used.
- The result goes through `bReduce` and then `remIn`.

Then `ratTailP` sends `remIn inp (remP inp pc c)` to `residueFreeP`, as the row says, with only the remainder's name
changed. Its soundness lemma is `gVal_remP`: the remainder's value is `g − c·a′/a` in every realization. P7-S7 is
unchanged.

**Options.**
- **(a) `remP` by adjugates for both `F_y` and `u` (recommended).** One mechanism (M2's `ldTr` already computes
  adjugates of `mulMatG`, so `Matrix.adjugate` is computable), and no witness check. About 500–900 lines: the
  definition, the coordinate derivative, and `gVal_remP`.
- **(b) `remP` using `pc.u'` for `1/u`.** This needs `prinOfP`'s certificate to carry `u·u′ = δ·δ′` checked, which
  `invOfP`'s self-check gives. The adjugate is still needed for `F_y`. It saves little.

Either way, §2.28.22's row is amended in place (`remBlocks` → `remP`), and `remP` joins P7-D6 for sign-off. Its
sanity tests are one non-superelliptic class P curve (`remP` against a direct computation of `g − c·a′/a`) and a
degenerate `c = 0` (the remainder is `g`).

**Unaffected, and next after the decision:** `trager_P` (Trager's step plus P7-S5 into `principal_descent_P`),
`ratBranchP`'s `notElementary` branches (degree test, `prinOfP = none`), and P7-S8's totality.

#### 2.28.27 Sign-off of `remP`, option (a), and the audit for superelliptic-only helpers (the lead, 2026-12-11)

> remP option (a) signed off: adjugate inverses for F_y (norm nonzero by separability) and u; amend the §2.28.22 row
> (remBlocks → remP), add remP to P7-D6, with the two sanity tests (a non-superelliptic class P curve against a direct
> computation; c = 0 gives g). Before building, audit all of P7's signed rows and statements for other
> superelliptic-only helpers (superF, remBlocks, SupBase, superM1, yⁿ = T) and report any in one batch. Then remP,
> then trager_P, ratBranchP's branches and P7-S8.

**Amended in place (marked):**
- §2.28.22's `ratTailP` row: `remBlocks inp bs` → `remP inp pc c`;
- §2.28.2 step 5: `1/u` and `1/F_y` by adjugates, replacing "`a⁻¹` from `pc`'s `u′`, `δ′`" and "a Bézout pair".
  Option (a) makes both phrases obsolete.

**P7-D6 now has two parts:**
- `ratTailP`, as amended;
- **`remP inp pc c : BElt`**: `g − c·a′/a` on `powB` over `ℚ[x]`, with `a = u/δ`, `u = pc.u`, `δ = piPow ps pc.aexp`,
  `y′ = −F_x/F_y`, and `1/F_y`, `1/u` by adjugates of the multiplication matrices (through `mcPowP`).

Its sanity tests are a non-superelliptic class P curve against a direct computation of `g − c·a′/a`, and `c = 0`
giving `g`.

**The audit.** The search covered §2.28 (P7-D1–D9, P7-S1–S10, the design §2.28.2–3, the amendments) for `superF`,
`remBlocks`, `SupBase`, `superM1`, `kumSqf`, `checkEis`/`eisOf`, `yⁿ = T`, `ratPart2`, `solveRest`, `gcLog`/`ldElt` and
milestone 3's helpers. It also checked the helpers the rows use without naming them.

| finding | where | kind | resolution |
|---|---|---|---|
| `remBlocks` (`y′ = T′y/(nT)`) | `ratTailP` row | signed text | replaced by `remP` (above) |
| "`a⁻¹` from `pc`'s `u′`", "Bézout pair" | §2.28.2 step 5 | signed prose | amended to adjugates (above) |
| `gVal_remIn`, `eVal_bReduce_E` stated through `R.toGE` (Eisenstein) | M1/M2 lemmas used by `ratTailP`'s proof | proof only | restated through `toGP` on P; the definitions `remIn`, `bReduce` are generic |
| `logTerm_eval3` (the log block's value) assumes `kumSqf` | M3 lemma | proof only | a P version for `bAElt n ⟨pc.u, δ⟩` |
| `resDivOf3`, `primeQ3`, `basePt3`, `x0A3`, `ordRedK3`, `prinOf3`, `ratTail3` | §2.28.1 (the survey), and "as `basePt3`", "as `x0A3`" | description, comparison | none: P7 uses `resDivP`, `primeP`/`primeExtP`, `basePtP`/`xAP`, `ordRedP`, `prinOfP` |
| `integrateM3` | the run's last branch | by design | runs only off class P, on milestone 3's scope |
| "trace of `y^k` vanishes on superelliptic curves" | §2.28.24 | the reason for option (b) | none |

**Checked generic:**
- the definitions `bAElt`, `remIn`, `bReduce`, `scaleOf`/`divMults`;
- `AlgResult2.Holds`, which reads blocks through `R.eval`, `R.kx`, `blockVal`;
- P4–P6's `resRatP`, `residueFreeP`, `supportP`, `ordRedP`, `ordFuelP` and `prinOfP`.

The P7 code built so far (`Risch/AlgC/M4/P7/`) has no use of a superelliptic helper. A grep over P4–P7 finds only
a docstring in `P4/ResFin.lean` that notes `superF` is avoided.

No other finding needs a decision. Next: `remP`, then `trager_P`, `ratBranchP`'s branches and P7-S8.

#### 2.28.28 P7 built: P7-S5 to S10 proved, the run, and the pinned texts (2026-12-11)

(Progress note; the gate prerequisites' results are below the block.)

**Pinned texts.** The block below is P7's signed definitions with their helpers, and its signed statements, verbatim
from the repo with each file's context lines and the proofs replaced by `sorry`:
- P7-D2 `resDivP` (with `aListP`, `rhoListP`, `resReadFinP`, `resReadInfP`); P7-D3 `precNP` (with `skelP`, `cE`);
  P7-D4 `basePtP`, `xAP` (with `fibSepQ`, `ptTestQ`, `baseFactorP`, `extTestP`, `nonWeierP`); P7-D5 `primeP` with
  (C)'s rows (`CK`, `compK`, `evalPtK`, `copTestK`, `sepTestK`, `goodTestP`, `finRowsP`, `infRowsP`, `baseTestP`,
  `primeTestsP`) and E2's `suppTestsP`, `curveK`, `primeTestsExtP`, `primeExtP`; P7-D6 `ratTailP` and `remP` (with
  `mulMatP`, `invNumP`, `invDenP`, `fyP`, `fxP`, `yDerNumP`, `truncP`, `uDerNumP`, `ldP`); P7-D7 `ratBranchP` (with
  `xAPx`, `primeRatP`, `degGateP`); P7-D8 `S41`; P7-D9 `integrateM41` (with `guard2_iff`);
- P7-S1 `torsion_iff_red_P`, S2 `eq_dA_of_linEqP`, S3 `exists_nonWeierP`, S4 `primeP_spec`, S5 `resDivP_spec`,
  S6 `precPP_supportP`, S7 `ratBranchP_holds`, S8 `ratBranchP_ne_refused`, S10 `completeOn_M41` (P7-D1/S9 are P4's
  `resRatP`/`resRatP_iff`, pinned with P4).

`~/scratch/adr62/p7/make_block.py` built the block from the repo once; `~/scratch/adr62/lean/gen_p7.py` checks it.

```lean
-- P7/TorsionP.lean
section F_TorsionP
open Polynomial Valued Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M3
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]
theorem torsion_iff_red_P (S : Risch.AlgC.IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ) (hp2 : R.p ≠ 2)
    (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (s : WSuppK K W)
    (hs : SuppFacts S C B mc Bi mci s) (hRH : RedHypP R σ C s)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : pIntK R xA = true) (hyA : pIntK R yA = true)
    (hsep : (fibre C xA).Separable) (hchart : pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : pUnitK R (detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true)
    (hfibp : ((redBivσ σ C.toPoly).map (evalRingHom (Risch.JacK.rd (embσ σ xA)))).Separable)
    (m : Mults) (hm : checkMults s m = true) (hdeg : Risch.AlgC.M2.degWK s m = 0)
    (D : Divisor C) (hD : ⇑D = wdivFun C s m) (N : ℕ) (hN : 1 ≤ N)
    (hred : LinEqP C.n (redBivσ σ C.toPoly) (N • redDivσP σ C D) 0) :
    (∃ a, PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel C (k • D) 0 a := by
  sorry

end F_TorsionP

-- P7/EqDAP.lean
section F_EqDAP
open Polynomial Risch.GC Risch.AlgC.M3 Risch.AlgC.M4 Risch.AlgC.M4.P6
variable {E : Type} [Field E] [IsAlgClosed E] [DecidableEq E]
theorem eq_dA_of_linEqP {n : ℕ} (hn3 : 3 ≤ n) (F : E[X][X]) (hsh : ∀ i j, (F.coeff i).coeff j ≠ 0 → i + j ≤ n)
    (hFm : F.Monic) (hdeg : F.natDegree = n) (hsm : SmoothProjP n F) (hsep : (topF n F).Separable)
    (ξ η : E) (hA : evalAt F ξ η = 0) (hfib : (F.map (evalRingHom ξ)).Separable) (d : ℕ) (hd : 1 ≤ d)
    (hrank : ∀ v : Fin d → E,
      (∀ ij ∈ holoIdxP n, ∑ l : Fin d, PowerSeries.coeff (l : ℕ) (fHP F ξ η ij) * v l = 0) → v = 0)
    (D : PtK3 E →₀ ℤ) (hD0 : 0 ≤ D) (hlin : LinEqP n F D ((d : ℤ) • Finsupp.single (.inl (ξ, η)) 1)) :
    D = (d : ℤ) • Finsupp.single (.inl (ξ, η)) 1 := by
  sorry

end F_EqDAP

-- P7/WronskiExists.lean
section F_WronskiExists
open Polynomial Risch.GC
open Risch.AlgC.M4
section Spec
variable {K : Type} [Field K]
end Spec
section Indep
variable {K : Type} [Field K] [CharZero K]
variable (C : Curve K) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
  (hfy : evalAt (derivative C.toPoly) xA yA ≠ 0)
local notation "Φ" => evalHomL (PowerSeries.C xA + PowerSeries.X) (branchA C xA yA)
include hA hfy
end Indep
section BaseChange
variable {K E : Type} [Field K] [Field E]
end BaseChange
section Final
theorem exists_nonWeierP (C : Curve) (hC : ClassP C) :
    ∃ R : ℚ[X], R ≠ 0 ∧ ∀ x₀ : ℚ, R.eval x₀ ≠ 0 → ∀ (K : Type) [Field K] [DecidableEq K] [CharZero K] (y₀ : K),
      evalAt (C.baseChange K).toPoly (x₀ : K) y₀ = 0 →
        evalAt (derivative (C.baseChange K).toPoly) (x₀ : K) y₀ ≠ 0 ∧ (fibre (C.baseChange K) (x₀ : K)).Separable ∧
          Risch.GC.K.detK (taylorP (C.baseChange K) (x₀ : K) y₀ ((C.n - 1) * (C.n - 2) / 2)) ≠ 0 := by
  sorry

end Final
end F_WronskiExists

-- P7/PrimeAuxP.lean
section F_PrimeAuxP
open Polynomial CompPoly Risch.AlgC.M4.P2
variable {K : Type} [Field K] [DecidableEq K]
def CK : K →+* Poly K where
  toFun := CPolynomial.C
  map_one' := CPolynomial.toPoly_injective (by rw [CPolynomial.C_toPoly, CPolynomial.toPoly_one, map_one])
  map_mul' a b := CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, CPolynomial.C_toPoly, CPolynomial.C_toPoly, map_mul])
  map_zero' := CPolynomial.toPoly_injective (by rw [CPolynomial.C_toPoly, CPolynomial.toPoly_zero, map_zero])
  map_add' a b := CPolynomial.toPoly_injective (by
    rw [CPolynomial.toPoly_add, CPolynomial.C_toPoly, CPolynomial.C_toPoly, CPolynomial.C_toPoly, map_add])

def compK (q α : Poly K) : Poly K := CPolynomial.eval₂ CK α q

def evalPtK (G : List (Poly K)) (α y : Poly K) : Poly K :=
  ((List.range G.length).map fun j => compK (G.getD j 0) α * y ^ j).sum

section Cop
open Risch.GC.K Risch.G5.K
variable [CharZero K]
def copTestK (R : DegOnePrime K) (a b : Poly K) : Bool :=
  let x := Risch.Run.gcdWit a b
  x.g == 1 && polyIntK R x.s && polyIntK R x.t && polyIntK R a && polyIntK R b

end Cop
end F_PrimeAuxP

-- P7/PrimeP.lean
section F_PrimeP
open Polynomial Valued CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
section Defs
def sepTestK (R : DegOnePrime K) (f : Poly K) : Bool := copTestK R f (CPolynomial.derivative f)

def goodTestP (R : DegOnePrime K) (C : Curve K) : Bool :=
  affK C (smoothCertP C).1 && listIntK R (smoothCertP C).1.1 && listIntK R (smoothCertP C).1.2.1 &&
    listIntK R (smoothCertP C).1.2.2 && infK C (smoothCertP C).2 && polyIntK R (smoothCertP C).2.1 &&
    polyIntK R (smoothCertP C).2.2.1 && polyIntK R (smoothCertP C).2.2.2

def finRowsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) : Bool :=
  s.fins.all fun fw => polyIntK R fw.π && fw.places.all fun w => ptTestP R (csC C) w.e w.μ w.α (lget w.ys 0)

def infRowsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) : Bool :=
  s.inf.places.all fun w => w.e == 1 && ptTestP R (csC C.atInf) 1 w.μ w.α (lget w.ys 0)

def baseTestP (R : DegOnePrime K) (C : Curve K) (xA yA : K) : Bool :=
  pIntK R xA && pIntK R yA && pUnitK R (evalK (csD (csC C)) xA yA) &&
    pUnitK R (detK (taylorPK C xA yA ((C.n - 1) * (C.n - 2) / 2))) && sepTestK R (fibK C xA)

def primeTestsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) (xA yA : K) : Bool :=
  R.p != 2 && decide (C.n + 2 ≤ R.p) && curveIntK R C && goodTestP R C && sepTestK R (topK C) &&
    sepTestK R (piProdK s) && finRowsP R C s && infRowsP R C s && baseTestP R C xA yA

end Defs
section Sound
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
end Sound
end F_PrimeP

-- P7/PrimeCofP.lean
section F_PrimeCofP
open Polynomial CompPoly Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2
  Risch.AlgC.M4.P6 Risch.AlgC.M2
open Risch.AlgC (IrrCertSystem)
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W]
section Comb
end Comb
section Rows
variable (D : DegOnePrimeSystem K)
end Rows
section Wit
variable {S : IrrCertSystem K W} (D : DegOnePrimeSystem K)
end Wit
section Prime
def primeP (D : DegOnePrimeSystem K) (C : Curve K) (s : WSuppK K W) (xA yA : K)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) : DegOnePrime K :=
  D.find (Nat.find hex) 1

theorem primeP_spec (D : DegOnePrimeSystem K) (C : Curve K) [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsq : (topF C.n C.toPoly).Separable) (s : WSuppK K W) (xA yA : K) (hA : evalAt C.toPoly xA yA = 0)
    (hex : ∃ B, primeTestsP (D.find B 1) C s xA yA = true) :
    letI : Fact (primeP D C s xA yA hex).p.Prime := ⟨D.prime _ 1⟩
    primeTestsP (primeP D C s xA yA hex) C s xA yA = true ∧
    ∀ σ : K →+* ℚ_[(primeP D C s xA yA hex).p], (primeP D C s xA yA hex).Realizes σ →
      RedHypP (primeP D C s xA yA hex) σ C s ∧
      ((primeP D C s xA yA hex).p ≠ 2 ∧ BivIntK (primeP D C s xA yA hex) C.toPoly ∧
        SmoothProjP C.n (redBivσ σ C.toPoly) ∧ pIntK (primeP D C s xA yA hex) xA = true ∧
        pIntK (primeP D C s xA yA hex) yA = true ∧
        pUnitK (primeP D C s xA yA hex) (evalAt (derivative C.toPoly) xA yA) = true ∧
        ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 →
          ∃ L : List (List K), leftInvPK (primeP D C s xA yA hex) L (taylorP C xA yA d) d = true) ∧
      (redPolyσ σ (fibre C xA)).Separable := by
  sorry

end Prime
end F_PrimeCofP

-- P7/PrimeExtP.lean
section F_PrimeExtP
open Polynomial Valued CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2
  Risch.AlgC.M4.P6
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
def suppTestsP (R : DegOnePrime K) (C : Curve K) (s : WSuppK K W) : Bool :=
  R.p != 2 && decide (C.n + 2 ≤ R.p) && curveIntK R C && goodTestP R C && sepTestK R (topK C) &&
    sepTestK R (piProdK s) && finRowsP R C s && infRowsP R C s

section Sound
variable (R : DegOnePrime K) [Fact R.p.Prime] {σ : K →+* ℚ_[R.p]} (hR : R.Realizes σ)
end Sound
section Cof
open Risch.AlgC (IrrCertSystem)
end Cof
section Ext
open Risch.NumField CompPoly.Extension
open Risch.AlgC (IrrCertSystem)
variable {P : ExtensionParams ℚ} [Fact (Irreducible P.poly)]
abbrev curveK (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)] (C : Curve ℚ) : Curve (NF P) :=
  curveMap (algebraMap ℚ (NF P)) C

def primeTestsExtP (R' : DegOnePrime (NF P)) (C : Curve ℚ) (s : WSuppK ℚ W) (x₀ : ℚ) : Bool :=
  suppTestsP (Risch.K0.G5C.Rp R'.p) C s && curveIntK R' (curveK P C) && goodTestP R' (curveK P C) &&
    sepTestK R' (topK (curveK P C)) && baseTestP R' (curveK P C) (x₀ : NF P) NF.gen

def primeExtP (C : Curve ℚ) (s : WSuppK ℚ W) (x₀ : ℚ)
    (hex : ∃ B, primeTestsExtP ((degOnePrimeNF P).find B 1) C s x₀ = true) : DegOnePrime (NF P) :=
  (degOnePrimeNF P).find (Nat.find hex) 1

end Ext
end F_PrimeExtP

-- P7/BasePtP.lean
section F_BasePtP
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2 Risch.NumField
  Risch.AlgC
def fibSepQ (C : Curve ℚ) (x₀ : ℚ) : Bool :=
  (Risch.Run.gcdWit (fibK C x₀) (CPolynomial.derivative (fibK C x₀))).g == 1

def ptTestQ (C : Curve ℚ) (x₀ y₀ : ℚ) : Bool :=
  fibSepQ C x₀ && evalK (csC C) x₀ y₀ == 0 && evalK (csD (csC C)) x₀ y₀ != 0 &&
    detK (taylorPK C x₀ y₀ ((C.n - 1) * (C.n - 2) / 2)) != 0

def basePtP (C : Curve ℚ) : Option (ℚ × ℚ) :=
  ((List.range 5).map fun k => ((zOrder k : ℤ) : ℚ)).findSome? fun x₀ =>
    ((factorQ (fibK C x₀)).map (·.1)).findSome? fun φ =>
      if φ.natDegree = 1 ∧ ptTestQ C x₀ (-φ.coeff 0) = true then some (x₀, -φ.coeff 0) else none

def baseFactorP (C : Curve ℚ) (x₀ : ℚ) : PQ :=
  match ((factorQ (fibK C x₀)).map (·.1)).find? (fun φ => φ.natDegree == 1) with
  | some φ => φ
  | none => ((factorQ (fibK C x₀)).map (·.1)).headD 1

def extTestP (C : Curve ℚ) (x₀ : ℚ) (φ : PQ) : Bool :=
  if h : 2 ≤ φ.natDegree ∧ checkIrrZ φ (zcertOf φ) = true then
    haveI := fact_irreducible_of_checkIrrZ φ h.1 (zcertOf φ) h.2
    evalK (csD (csC (curveK (nfParams φ h.1) C))) (x₀ : NF (nfParams φ h.1)) NF.gen != 0 &&
      detK (taylorPK (curveK (nfParams φ h.1) C) (x₀ : NF (nfParams φ h.1)) NF.gen
        ((C.n - 1) * (C.n - 2) / 2)) != 0
  else false

def nonWeierP (C : Curve ℚ) (x₀ : ℚ) : Bool :=
  fibSepQ C x₀ &&
    if (baseFactorP C x₀).natDegree = 1 then ptTestQ C x₀ (-(baseFactorP C x₀).coeff 0)
    else extTestP C x₀ (baseFactorP C x₀)

def xAP (C : Curve ℚ) (hex : ∃ k, nonWeierP C ((zOrder k : ℤ) : ℚ) = true) : ℤ × PQ :=
  (zOrder (Nat.find hex), baseFactorP C ((zOrder (Nat.find hex) : ℤ) : ℚ))

section Sound
end Sound
section Exists
end Exists
end F_BasePtP

-- P7/ResDivP.lean
section F_ResDivP
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P3
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P6
variable {W : Type} [Inhabited W]
def aListP (inp : AlgInput) : List PQ := aCoords inp.C.n (hermP inp.C (gP inp)).r (hermP inp.C (gP inp)).t

def rhoListP (inp : AlgInput) : List PQ :=
  (List.range ((rhoP inp.C (hermP inp.C (gP inp)).r).natDegree + 1)).map fun k =>
    pC ((rhoP inp.C (hermP inp.C (gP inp)).r).coeff k)

def resReadFinP (inp : AlgInput) (w : PlaceWK ℚ W) : ℚ :=
  ((evalPtK (aListP inp) w.α (lget w.ys 0)).modByMonic w.μ).coeff 0

def resReadInfP (inp : AlgInput) (w : PlaceWK ℚ W) : ℚ :=
  ((evalPtK (rhoListP inp) w.α (lget w.ys 0)).modByMonic w.μ).coeff 0

def resDivP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ) : ℕ × WSuppK ℚ W × Mults :=
  let s := supportP F S inp N
  let qs : List (List ℚ) := s.fins.map fun fw => fw.places.map fun w => (w.e : ℚ) * resReadFinP inp w
  let qi : List ℚ := s.inf.places.map (resReadInfP inp)
  let m := denLcmL (qs.flatten ++ qi)
  (m, s, ⟨qs.map (·.map fun q : ℚ => (q * (m : ℚ)).num), qi.map fun q : ℚ => (q * (m : ℚ)).num⟩)

section Basic
variable (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (N : ℕ)
end Basic
end F_ResDivP

-- P7/ResDivInfThm.lean
section F_ResDivInfThm
open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P4 Risch.AlgC.M4.P3
local notation "tp" => CompPoly.CPolynomial.toPoly
variable {W : Type} [Inhabited W]
section Main
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]
end Main
theorem resDivP_spec (F : FactorDeliverable) (S : IrrCertSystem ℚ W) {inp : AlgInput}
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrat : RationalResidues inp) (N : ℕ) :
    1 ≤ (resDivP F S inp N).1 ∧
    Risch.GC.K.checkMults (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 = true ∧
    ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal inp Ck L) (p : DPlace Ck L) (P : Place inp.C) (k : ℕ), DOver R p P k →
      ((resDivP F S inp N).1 : Ck) * p.res R.gVal =
        (k : Ck) * (Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 P : Ck) := by
  sorry

end F_ResDivInfThm

-- P7/PrecNP.lean
section F_PrecNP
open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M2
variable {W : Type} [Inhabited W]
section Skel
variable (S : IrrCertSystem ℚ W) (C : Curve ℚ)
def skelP (s : Risch.GC.K.WSuppK ℚ W) : List (List ℕ) := s.fins.map fun fw => fw.places.map (·.e)

end Skel
section Clear
def cE (l : List ℕ) (ds : List ℤ) : ℕ := ((l.zip ds).map fun ed => (((ed.1 : ℤ) - 1 - ed.2) / (ed.1 : ℤ)).toNat).foldl max 0

end Clear
def precNP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (m : Mults) : ℕ :=
  let s0 := supportP F S inp 0
  let finB := (((skelP s0).zip m.fin).map fun ld =>
    ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0).foldl max 0
  let infB := (((s0.inf.places.map (·.e)).zip m.inf).map fun ed =>
    boundOfP inp.C s0 m + (deltaP s0 m).natDegree + ed.2.natAbs + ed.1).foldl max 0
  finB + infB + 1

theorem precPP_supportP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (N : ℕ) (m : Mults)
    (hN : precNP F S inp m ≤ N) : precPP inp.C (supportP F S inp N) m = true := by
  sorry

end F_PrecNP

-- P7/RemP.lean
section F_RemP
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P6 Matrix
open scoped Differential
open Risch.AlgC.M4.P4 (toGP gP eVal_gP)
open Risch.AlgC.M1 (gin)
open Risch.AlgC.M2 (bReduce)
def mulMatP (C : Curve) (b : List PQ) : Matrix (Fin C.n) (Fin C.n) PQ :=
  fun i j => lget (cmul (mcPowP C) C.n b (M2.monoUK C.n j 0)) i

def invNumP (C : Curve) (b : List PQ) : List PQ :=
  (List.range C.n).map fun i => if h : i < C.n ∧ 0 < C.n then (mulMatP C b).adjugate ⟨i, h.1⟩ ⟨0, h.2⟩ else 0

def invDenP (C : Curve) (b : List PQ) : PQ := (mulMatP C b).det

def fyP (C : Curve) : List PQ := ldy (fL C)

def fxP (C : Curve) : List PQ := ldx (fL C)

def yDerNumP (C : Curve) : List PQ := (cmul (mcPowP C) C.n (fxP C) (invNumP C (fyP C))).map Neg.neg

def truncP (n : ℕ) (u : List PQ) : List PQ := (List.range n).map (lget u)

def uDerNumP (C : Curve) (u : List PQ) : List PQ :=
  (List.range C.n).map fun k =>
    invDenP C (fyP C) * lget (ldx u) k + lget (cmul (mcPowP C) C.n (ldy u) (yDerNumP C)) k

def ldP (C : Curve) (u : List PQ) (δ : PQ) : BElt :=
  ⟨(List.range C.n).map fun k =>
      δ * lget (cmul (mcPowP C) C.n (uDerNumP C (truncP C.n u)) (invNumP C (truncP C.n u))) k -
        (if k = 0 then CPolynomial.derivative δ * invDenP C (fyP C) * invDenP C (truncP C.n u) else 0),
    invDenP C (fyP C) * invDenP C (truncP C.n u) * δ⟩

def remP {W : Type} (inp : AlgInput) (s : Risch.GC.K.WSuppK ℚ W) (pc : PCert) (c : ℚ) : BElt :=
  bsub inp.C.n (gP inp) (ldP inp.C pc.u (piPow (s.fins.map (·.π)) pc.aexp)) c

section FF
variable {C : Curve} [Fact (Irreducible C.toPolyK)]
local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
end FF
section Real
variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
end Real
end F_RemP

-- P7/RunP.lean
section F_RunP
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M4.P2 Risch.AlgC.M2
  Risch.NumField Risch.AlgC.M4.P6
def xAPx (C : Curve ℚ) (hC : ClassP C) : ℚ := ((xAP C (xAP_exists C hC)).1 : ℚ)

section Prime
variable {W : Type} [Inhabited W]
def primeRatP (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C) : DegOnePrime ℚ :=
  match hA : basePtP inp.C with
  | some (x₀, y₀) =>
    primeP degOnePrimeQ inp.C (supportP F S inp 0) x₀ y₀
      (primeRat_exists F S inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA))
  | none =>
    if h1 : (baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1 then
      primeP degOnePrimeQ inp.C (supportP F S inp 0) (xAPx inp.C hC) (-(baseFactorP inp.C (xAPx inp.C hC)).coeff 0)
        (primeRat_exists F S inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1))
    else
      haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      Risch.K0.G5C.Rp (primeExtP inp.C (supportP F S inp 0) (xAPx inp.C hC) (primeExt_exists F S inp hC h1)).p

end Prime
def ratTailP {W : Type} (inp : AlgInput) (s : WSuppK ℚ W) (pc : PCert) (c : ℚ) : AlgResult2 inp :=
  let bs : List (PQ × List (PQ × AElt)) :=
    [(pX, [(pC c, M1.bAElt inp.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)])]
  match P5.residueFreeP (M1.remIn inp (bReduce (remP inp s pc c))) with
  | .integral a => .integral ⟨a.v, a.blocks ++ bs⟩
  | .notElementary => .notElementary
  | .refused why => .refused why

def degGateP {W : Type} (rd : ℕ × WSuppK ℚ W × Mults) : Bool :=
  M2.degWK rd.2.1 (divMults (scaleOf rd.2.2) rd.2.2) != 0

def ratBranchP {W : Type} [Inhabited W] (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput)
    (hC : ClassP inp.C) : AlgResult2 inp :=
  let rd := resDivP F S inp 0
  let g := scaleOf rd.2.2
  let m₁ := divMults g rd.2.2
  if degGateP rd then .notElementary
  else
    let R := primeRatP F S inp hC
    match ordRedP R inp.C rd.2.1 m₁ (ordFuelP R.p inp.C.n) with
    | none => .refused .outOfScope
    | some N =>
      let mN := M1.Mults.smul (N : ℤ) m₁
      let s' := supportP F S inp (precNP F S inp mN)
      match prinOfP inp.C s' mN with
      | none => .notElementary
      | some pc => ratTailP inp s' pc ((g : ℚ) / ((rd.1 : ℚ) * N))

end F_RunP

-- P7/RunM41.lean
section F_RunM41
open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
def S41 (inp : AlgInput) : Prop := Risch.AlgC.M3.S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0 ∧ RationalResidues inp)

theorem guard2_iff (inp : AlgInput) :
    (classPB inp.C && inp.den != 0 && P4.resRatP inp) = true ↔
      ClassP inp.C ∧ inp.den ≠ 0 ∧ RationalResidues inp := by
  sorry

def integrateM41 (inp : AlgInput) : AlgResult2 inp :=
  if classPB inp.C && inp.den != 0 && P4.resZeroP inp then P5.residueFreeP inp
  else if h : (classPB inp.C && inp.den != 0 && P4.resRatP inp) = true then
    ratBranchP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp ((guard2_iff inp).1 h).1
  else Risch.AlgC.M3.integrateM3 inp

end F_RunM41

-- P7/RatBranchSound.lean
section F_RatBranchSound
open Polynomial CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M4 Risch.AlgC.M2
  Risch.AlgC.M4.P6
open Risch.AlgC.M4.P4 (toGP)
open scoped Differential
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L] {W : Type} [Inhabited W]
theorem ratBranchP_holds (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C)
    (hd : inp.den ≠ 0) (hrr : P4.resRatP inp = true) (R : AlgReal inp Ck L) :
    (ratBranchP F S inp hC).Holds R := by
  sorry

theorem ratBranchP_ne_refused (F : FactorDeliverable) (S : IrrCertSystem ℚ W) (inp : AlgInput) (hC : ClassP inp.C)
    (hd : inp.den ≠ 0) (hrat : RationalResidues inp) (why : AlgRefuse) :
    ratBranchP F S inp hC ≠ .refused why := by
  sorry

end F_RatBranchSound

-- P7/CompleteM41.lean
section F_CompleteM41
open CompPoly Risch.GC Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
theorem completeOn_M41 : CompleteOn2 S41 integrateM41 := by
  sorry

end F_CompleteM41
```

**The pin check.** `python3 ~/scratch/adr62/lean/gen_p7.py > P7Statements.lean`, compiled against the branch, passes
(rc 0, 71 checks):
- every definition by `pin_def`;
- every theorem by `#same_type` and `#same_binders`, and proved from the repo theorem (applied to its explicit
  binders by name: `apply` cannot infer `R` and `C`, which `torsion_iff_red_P`'s conclusion does not mention).

The negative control, `~/scratch/adr62/lean/test_p7_statements.py`, printed `test_p7_statements: 54 of 54 cases ok`
(exit 0):
- the honest block and a whitespace-only change pass;
- 52 perturbations fail, by an elaboration or pin error, never a parse error.

The perturbations cover every pinned definition and statement.

**What was built since §2.28.27** (branch `adr62-m4`; no `sorry`; T8 rows for every theorem with a map binder):

| piece | file | commit |
|---|---|---|
| `remP` (D6′): adjugate inverses, `valF_ldP` (`a′/a` in `FF C`), `gVal_remP` (the remainder's integrand in every realization) | `RemP.lean` | `79b0e6bf`, `46822c6e`, `44c60459` |
| the two sanity tests of §2.28.27 (`y′` against sympy; the remainder against `F_x/(F_y·y)` by `yreduce`; `c = 0` gives `g`) | `Test/Adr62P7RemP.lean` | `136d7867` |
| `trager_P` (Trager's step on P: `ord u = e·M·wdivFun(resDivP)`, `0` where unseen) | `TragerP.lean` | `a65fa232` |
| `primeRatP`, `ratTailP`, `degGateP`, `ratBranchP` (D5–D7) | `RunP.lean` | `72d5335d`, `397ea4ff` |
| `GoodPrime` for `primeRatP` in all three cases (rational base point; `xAP`'s linear factor; `NF(φ)` with `torsion_iff_red_ext`), `hL_of_good`, `degP_eq_degWK`, `redPolyσ_fibre` | `RunSpecP.lean` | `1152c2b6`, `6544f27a` |
| `exists_mem_L_P` and `degP_eq_zero_P` (option (b)'s soundness: `u`, `u⁻¹` give `degP D = 0`) | `DescCoreP.lean` | `100be3e2` |
| `supportP_prec` (`wdivFun`, `checkMults` independent of the precision) | `SupportPrecP.lean` | `ded90a23` |
| `ratTailP_holds` (the remainder residue-free; P5's `residueFreeP_holds`; the log block) | `RatTailP.lean` | `241b0ec5` |
| **P7-S7** `ratBranchP_holds`, **P7-S8** `ratBranchP_ne_refused` | `RatBranchSound.lean` | `ae2a25a0`, `216b85c0` |
| **P7-D8** `S41`, **P7-D9** `integrateM41`, **P7-S10** `completeOn_M41` | `RunM41.lean`, `CompleteM41.lean` | `b4851f26`, `b633ee4b` |

`#print axioms` for `completeOn_M41`, `ratBranchP_holds`, `ratBranchP_ne_refused`, `resDivP_spec`,
`precPP_supportP`: `propext`, `Classical.choice`, `Quot.sound`. P7 is at about 12,400 lines.

**Three changes of form, for the lead to note (no signed content changed):**
1. **`degGateP`.** `ratBranchP`'s degree test (§2.28.25) is a separate `Bool` definition, `degGateP rd`, with the
   same meaning as the inline `degWK s m₁ ≠ 0`. A test cannot force a divisor into `ratBranchP`, which computes it, so
   without this seam no test could exercise the check.
2. **`ratBranchP` takes the class P proof** (`hC : ClassP inp.C`), as milestone 3's `ratBranch3` takes `kumSqf`: the
   primes carry their termination proofs (P7-D5). `integrateM41` passes it from its guard (`guard2_iff`).
3. **File layout.** Imports were narrowed so that the mutation harness can compile the definitions without P7's
   proofs, and `completeOn_M41` moved to `CompleteM41.lean`. No statement changed.

**Tests** (each confirmed to fail when one of its guards is flipped):
- `Test/Adr62P7Run.lean` (28 s CPU, peak 4.9 GB), on the Fermat cubic `y³ + x³ − 1`:
  - `∫ (x + y)′/(x + y) dx` gives `integral` with one log block (`μ = x`, `c = 1`). Its residue divisor lies at
    infinity (`2, −1` on places of degree `1, 2`; degree `0`). The prime is `5` at `(0, 1)`, and `ordRedP` gives
    `N = 1`.
  - `(1/3)·(y − 1)′/(y − 1)` gives `c = 1/3` with `m = 3`.
  - `g + dx/y²` gives `notElementary` (`ratTailP`'s remainder).
  - **The degree test (the lead, §2.28.25):** honest (`degGateP` false on the real divisor) and forced
    (multiplicities `3, −1`, degree `1`: `degGateP` true).
  - Routing: residue-free input to P5, `n = 2` to milestone 3.
- `Test/Adr62P7RunTors.lean`: the 3-torsion divisor `(0, 1) − ∞₀` gives `c = 1/3` with `N = 3`.
  - It takes 117 s CPU (4:06 wall at 47% of a loaded machine), under the default 300 s budget on a quiet machine but
    not by a wide margin. If the lead prefers, it can get a `BUDGET` entry in `run_tests.py` (a trust-base change, so
    not made here).
- `Test/Adr62P7RemP.lean`: also a numerator with a `y³` term (`gP`, not `gFull`), and coordinates past `n`
  (`truncP`).

**Mutation table (checklist item 8).**
- Spec: `~/scratch/adr62/p7/mutants.json`. The draft is `RemP`, `RunP`, `RunM41`, `RunSpecP`, `SupportPrecP`,
  `RatTailP` and `RatBranchSound` (rule 12: their proofs are `sorry`'d in the executable phase). The tests are the
  three files above.
- Command: `scripts/heavy_run.sh python3 scripts/mutate_common.py ~/scratch/adr62/p7/mutants.json --root
  ~/scratch/wt-adr62 --memory-max 16384 --strict-listings`.
- Result (exit 0): 25 mutants, 21 caught, 1 equivalent, 3 required by a statement, 0 unexplained survivors. BASE
  took 146 s at a peak of 5.6 GB.
  - Caught: R1–R12 (`remP`'s helpers: `mulMatP`, `invNumP`, `invDenP`, `fyP`, `yDerNumP`, `truncP`, `uDerNumP`, `ldP`
    ×3, `remP` ×2); B1 (`degGateP ↦ false`); B3, B4 (`c` without `N`, `m` and `g` swapped); B6 (`supportP` at `0`); B7
    (`mN` without `N`); B10–B12 (`ratTailP`'s block); G1 (`integrateM41` without P5's branch).
  - R6 (`truncP` as identity) survived the first run (exit 1, also with four orphan listings keyed by full names).
    The guard on coordinates past `n` was then added (`db7be2c6`), and the second run is the one above.
  - Equivalent: B5 (`resDivP` at `N = 1`). The readings use only `α`, `μ`, `e` and `ys₀`, which do not depend on the
    precision, and `supportP_prec` gives the same divisor.
  - Required (rule 7), each checked by applying the mutant and rebuilding through `RatBranchSound`:
    - B2 (the degree test removed) breaks `ratBranchP_holds` (lines 135–158: the branch's `degWK = 0` is gone);
    - B8 (`ordRedP = none ↦ notElementary`) breaks `ratBranchP_holds` (line 160);
    - B9 (`prinOfP = none ↦ refused`) breaks `ratBranchP_ne_refused` (line 238) and `ratBranchP_holds` (line 171).

    This is the lead's requested mutant (B2): no test can reach it on a real input (the residue theorem), the forced
    test catches B1, and P7-S7's proof catches B2.

**Not covered by an end-to-end test (known gaps):**
- the extension branch's prime (`primeExtP`, no rational base point among the searched abscissae);
- `prinOfP = none` (a non-torsion residue divisor; the Fermat cubic has rank 0).

Both are proved (P7-S7, S8), and their pieces have unit tests from (C) and E2. An end-to-end example needs a curve with
positive rank, or one with no small rational point.

**Pre-flight** (`scripts/ci_local/preflight.sh`): passed. **Next:** the partial gate,
`scripts/ci_local/gate_merge.sh adr62-m4`.

#### 2.28.29 The two untested branches, end to end (the lead, 2026-12-11)

> P7 merged; well done. Add end-to-end tests for the two untested branches, after verifying the curve facts
> independently: x³ + y³ = 3 (no rational points, I believe; exercises primeExtP) and x³ + y³ = 7 (rank 1, integral
> point (2, −1); a non-torsion divisor should give prinOfP = none and notElementary). Then P8's design (non-rational
> residues, the R-B path, completeOn_M4 on S4): survey reused machinery before estimating, and stop for sign-off.

**The curve facts, checked independently** (`~/scratch/adr62/p7/curves.gp`, PARI/GP; the change of variables checked
in sympy):
- `x³ + y³ = A` is `Y² = X³ − 432A²` by `X = 12A/(x + y)`, `Y = 36A(x − y)/(x + y)`: sympy gives
  `Y² − X³ + 432A² = 1728A²·(x³ + y³ − A)/(x + y)³`. The rational point `[1 : −1 : 0]` at infinity goes to `O`.
- `A = 3`: `ellrank` gives rank `[0, 0]`, `elltors` torsion `1`, conductor 243. So the only rational point is the one
  at infinity: no affine rational point, as the lead believed.
- `A = 7`: rank `[1, 1]`, torsion `1`, conductor 441. `(2, −1)` maps to `(84, 756)`, which is on the curve
  (`ellisoncurve`), has height `0.298`, and `n·P ≠ O` for `n ≤ 12` (Mazur's bound). So `(2, −1) − ∞₀` is not torsion.

**The tests** (`Test/Adr62P7RunExt.lean`, `32aec154`; 30 s CPU, peak RSS 5.7 GB; flipped guards confirmed to fail):
- **`x³ + y³ = 3`, `∫ (x + y)′/(x + y) dx`.** `basePtP` is `none`; `xAP` takes `x_A = 0` with the irreducible
  factor `Y³ − 3`, so the prime is `primeExtP`'s over `ℚ(∛3)` (`p = 5`, used over `ℚ` as `Rp 5`). The answer is
  `integral` with one log block.
- **`x³ + y³ = 7`, the third-kind differential `(Y + 756)/(2Y(X − 84)) dX`** pulled back
  (`~/scratch/adr62/p7/third_kind.py`; checked numerically at random points of the curve). It is
  `[(x³ − 7) + (−x² + 5x − 7)y + (x − 1)y²] / (3(x − 2)(x³ − 7))`.
  - Its residues are `1` at `(2, −1)`, `−1` at `∞₀` and `0` elsewhere, and `resRatP` is true.
  - `resDivP`'s divisor is `(2, −1) − ∞₀`: `[[1, 0], [0]]` over `π = x − 2, x³ − 7`, and `[−1, 0]` at infinity.
  - `ordRedP` finds an `N`, and `prinOfP` on `N·D` (at `precNP`) is `none`. The answer is `notElementary`.

A first attempt, `(y² − y + 1)/(3(x − 2))` (residue `1` at `(2, −1)`, `0` at its two conjugates), has non-rational
residues at the two conjugate places at infinity (`resRatP` false). That input belongs to the R-B path (P8).

### 2.29 P8: the R-B path on class P and `completeOn_M4` (design draft for sign-off, 2026-12-11; no Lean)

**Scope.** These are the class P inputs with a residue that is not rational. For each irreducible factor `Rᵢ` of
degree `≥ 2` of the residue polynomial, the path works over `Kᵢ = ℚ[z]/(Rᵢ)`:
- the residue divisor over `Kᵢ`, split into `deg Rᵢ` ℚ-coordinate divisors;
- the torsion order of each by reduction;
- principal functions over `Kᵢ`;
- log blocks, and a remainder handed to P5's `residueFreeP`.

Then the final run `integrateM4` and **T2 `completeOn_M4 : CompleteOn2 S4 integrateM4`**, with
`S4 = S3 ∨ (ClassP ∧ den ≠ 0)` (signed, §2.17).

#### 2.29.1 The survey (read-only, 2026-12-11)

A sub-agent swept milestone 2's `RB/` and milestone 3's R-B path, and P2–P7. I spot-checked its key claims (`b2_G` and
`b2_H` generic, `trager_span3`'s Kummer use only through `S2K`, `DOverK` generic, `cl_infK3` cyclic-specific, the
types of `prinOfP` and `ordRedP`).

Milestone 3's R-B path: `integrateK1` calls `rbBranch3` (`RunK1.lean:155`). `rbFactor3` runs, in order: `resDivNFC3`,
`primeRBS3`, `ordRedK3` for each coordinate, `supportNK3` at `precNK3`, `prinOfK3`, `aeltOfK`. Then `logBlocks3`, and
`remBlocks` to `solveRest3`.

| piece (milestone 3) | lines | Kummer through | class P status |
|---|---|---|---|
| `resPoly3`, `resFactors3`, `resField3`, `logBlocks3` | 41 | `resPoly3` only (`upper`, `rInf`) | P4's `resFinP`, `resInfP` exist; no factor list or fields |
| `resDivNFU3'`/`resDivNFC3` (divisor over `Kᵢ`), `avgK`, `suppFacts_resDivNFU3`, `resDivNF_spec3` | ~5,000 with M2's `B2`, `ResDivK` | `resDivOf3`'s support, `hermOf`, `mcPow`, `betaInf3`, `checkEis` | **missing.** The base change of a ℚ support to `Kᵢ`-places (`b2_G`, `b2_H`, `sepFK`, `trK`, `crdK`) is generic. P7's `resDivP` is over ℚ |
| `supportNK3`, `precNK3`, `prinOfK3` | ~1,200 | `fibreOfN`, `mcPowK`, `thetaW`, `infExp` | `prinOfP` (and its soundness and completeness) is **generic over `K`**. The support and precision are missing over `Kᵢ` |
| `primeRBS3` (with `primeOKRBS3`, `checkNF3`) | ~250 | `basePt3`, `taylorM`, `kumGenus` | `primeTestsP`, `primeP`, `primeP_exists` are **generic over `K`** (given `SuppFacts` over `K`) |
| `ordRedK3`, `ordFuel3` | ~150 | `superF`, `kumGenus` | `ordRedP`, `ordRedP_sound`, `ordRedP_complete`, `ordFuelP`: **generic over `K`** |
| TD-S over `Kᵢ` (`TorK3a/b`, `RedPrinK3`), the compositum route (`PathRBNEA3`, `TdsComp3`, `RedEqK3`) | ~2,100 | `superF`, `goodRed5K`, `primeOKA3` | `torsion_iff_red_P` (P7-S1) **is over any char-0 `K`**. `torsion_iff_red_ext` takes a curve and divisor over ℚ only. `BaseChP` is generic `K → K'`. M2's `exists_compositum` is proof-only but specific to `Yⁿ − a` |
| Trager's step: `trager_span3`, `torsion_of_elementary3` | 233 | the hypothesis `S2K` only | P7's `trager_of_any` covers rational residues only. A λ-span version is a copy |
| descent over `K`: `principal_descentK_core3`, `coord_poly3`, `cl_finK3`, `cl_infK3`, `const_of_noPoles3`, `dplace_surjK3` | ~2,850 | `checkEis`, `kumSqf`, `cl_infK3` "cyclic-specific" | `DOverK`, `embRK`, `dplace_overK` are generic. P7's descent (`dplace_surj_P`, `cl_fin_P`, `cl_inf_P`, `coord_poly_P`, `exists_mem_L_P`, `principal_descent_P`, about 1,500 lines) is over ℚ with M1's `DOver` |
| `remBlocks`, `ldTr`, `gVal_remBlocks_B` | ~1,600 | `T = superF`, `mulMatG`, `yDer` (`y′ = T′y/(nT)`), `SupBase` | **missing.** The z-trace layer (`trQ`, `zMat`, `zInv`) is generic. P7's `remP` (adjugates of `F_y` and `u`) is the class P y-side, over ℚ, for one ℚ coefficient |
| the branch's soundness and totality, `completeOn_M3` | ~2,100 | `S2K` throughout | P7's `ratBranchP_holds`, `ratBranchP_ne_refused` and `completeOn_M41` give the shape |
| `psiOf`, `logEntries`, `aeltOfK`, `scaleOf`/`divMults`, `blockVal`, `Holds`, `CompleteOn2` | — | none | reusable as is |

**Summary.** Already generic and reused over `Kᵢ`:
- the order search and the principal-function search, with their specs;
- the prime tests and search;
- P7-S1 (the torsion theorem);
- the reduction model (`RedHypP`, `redDivσP`);
- base change `K → K'`;
- `DOverK`/`embRK`;
- the answer format.

Missing on class P: a support over `Kᵢ` with `SuppFacts`; the residue divisor over `Kᵢ` with its spec; the precision
obligation over `Kᵢ`; the prime over `Kᵢ` without a `Kᵢ`-base point (compositum); Trager's span step; the descent over
`K`; the remainder with traces; the branch and the run.

#### 2.29.2 The mathematics (design)

1. **Factors and fields** (`resFactorsP`, `resFieldP`): the joined, squarefree, irreducible factors of degree `≥ 2`
   of P4's `resFinP · resInfP`, as `resFactors3`. Linear factors are the rational residues, handled by `ratBranchP`'s
   machinery inside the same divisor.
2. **The support over `Kᵢ`** (`supportPK`): the base change of P6's `supportP` to `Kᵢ`. Each ℚ-place's `μ_w` is
   factored over `Kᵢ` (F2's factor system over `NF`). Each factor is one `Kᵢ`-place (`b2_H`, `PlaceWK.bcAt`), with
   separators by `sepFK` and irreducibility certificates over `Kᵢ` (`(F P).toIrrCert`, as milestone 3).
   - `SuppFacts` over `C.baseChange Kᵢ` come from P6's place checks, transported:
     - P6's bases are generic over `K` (`basisFacts_powP`);
     - smoothness transfers by `BaseChP`;
     - the place checks need the expansions over `Kᵢ(α)` and the base-changed `μ`-factors.

   This is the largest new piece.
3. **The residue divisor over `Kᵢ`** (`resDivPK`), as `resDivNF3`:
   - residues at the `Kᵢ`-places are averaged traces (`avgK`) of P7's readings (`resReadFinP`, `resReadInfP`);
   - they are written in a ℚ-basis of `Kᵢ` (`crdK`) and scaled to integers;
   - each coordinate `k` gives `Mults` on the one `Kᵢ`-support.

   **P8-S1 `resDivPK_spec`:** `1 ≤ m`, `checkMults` for each coordinate, and the reading
   `m·λ_k(res_p g) = e·wdivFun(s, m_k)(Q)` at every `DOverK` place.
4. **The precision obligation over `Kᵢ`** (`precNPK`): as P7-D3, on the base-changed skeleton. **P8-S2**: `precPP`
   holds on `supportPK` at `precNPK`.
5. **The prime over `Kᵢ`** (`primeRBP`): the least degree-one prime of `Kᵢ` (`degOnePrimeNF`) passing `primeTestsP`
   for `C.baseChange Kᵢ` and the support.
   - **At a ℚ base point** (`basePtP`): the point is a `Kᵢ`-point, and P7-S1 applies over `Kᵢ` directly.
   - **Otherwise**, at `xAP`'s `(x_A, φ)`, the tests add a simple root of `φ` mod `p`. In the proof only, a compositum
     `K′ ⊇ Kᵢ, ℚ[Y]/(φ)` with `σ′` extending `σ` (generalizing M2-S20 from `Yⁿ − a` to any irreducible `φ` with a root
     in `ℚ_p`) carries P7-S1 over `K′`. This uses a `Kᵢ`-curve version of `torsion_iff_red_ext`.
   - Cofiniteness as in P7 (each row's lemma, over `Kᵢ`). **P8-S3 `primeRBP_spec`.**
6. **Trager's span step** (`trager_span_P`, internal): `trager_span3`'s proof for `r = g`. For every ℚ-linear `λ`,
   `u_λ` has `ord u_λ = m_λ·λ(res)`. With P8-S1 and `res_unseen_P`, each coordinate divisor `D_k` is principal up to
   a multiple, through the descent.
7. **The descent over `K`** (`principal_descent_PK`, internal): P7's descent with `τ : Kᵢ →+* Ck`, `DOverK` and
   `embRK`, so `u` with `ord u = e·D(Q)` and `degP D = 0` make `D` principal over `Kᵢ`. P7's proofs are written
   without Kummer facts; `cl_inf_P` uses P's infinity, which is not cyclic. So this is a generalization of P7's ~1,500
   lines, not a port of milestone 3's.
8. **The remainder** (`remBlocksP`): `g − Σ_b blockVal b`.
   - Each block's value is a trace over `ℚ[z]/(μ_f)` of `c(z)·u′/u`.
   - `u′/u` is P7's `ldP`, written over `ℚ[x][z]` (adjugates of `M_{F_y}` and `M_u` over `ℚ(z)`) and reduced to ℚ by
     M2's generic `trQ`, `zMat` and `zInv`.
   - Value theorem `gVal_remBlocksP`; then `bReduce`, `remIn`, P5's `residueFreeP`, as P7's `ratTailP`.
9. **The branch and the run.**
   - `rbBranchP`: `psiOf`; per factor, `rbFactorP` (steps 3–5, `ordRedP` per coordinate with `N` their lcm, `supportPK`
     at `precNPK`, `prinOfP` per coordinate, `aeltOfK`); `logBlocks`; the remainder.
   - The degree test of §2.28.25 applies per coordinate, as in `ratBranchP` (sound by Trager's step and P7-S1's degree
     lemma).
   - `integrateM4`, the final run: on class P with `den ≠ 0`, residue-free goes to P5, all-rational to P7's
     `ratBranchP`, otherwise to `rbBranchP`; everything else goes to `integrateM3`. **P8-S4 `rbBranchP_holds`**,
     **P8-S5 `rbBranchP_ne_refused`** (on class P, `den ≠ 0`, a non-rational residue), **T2 `completeOn_M4`**.
10. **Corpus and timing guards:**
    - a class P corpus (about 20 inputs: cubics and quartics, each path, including P7's four end-to-end examples and R-B
      examples such as `∫ dx/(x³ − 2)`-type integrands on a cubic);
    - `Test/` guards on each path's time.

    A `BUDGET` entry, if one is needed, is a trust-base change and comes for sign-off separately.

#### 2.29.3 Definitions and statements (P8-D, P8-S; names provisional)

| name | kind | content |
|---|---|---|
| P8-D1 `resFactorsP`, `resFieldP` | def | factors of degree `≥ 2` of `resFinP · resInfP` (squarefree, joined), and their fields |
| P8-D2 `supportPK` | def | `supportP` base-changed to `Kᵢ`-places, with separators and certificates over `Kᵢ` |
| P8-D3 `resDivPK` | def | the residue divisor over `Kᵢ`: averaged traces, ℚ-coordinates, scaled |
| P8-D4 `precNPK` | def | the precision for `supportPK` |
| P8-D5 `primeRBP` | def | the prime of `Kᵢ` (base point over ℚ, else `xAP`'s factor's root mod `p`); termination proof inside |
| P8-D6 `rbFactorP`, `rbBranchP` | def | §2.29.2 steps 3–9 |
| P8-D7 `remBlocksP` | def | the remainder with traces over the blocks' factor fields |
| P8-D8 `integrateM4` | def | the final run (dispatch above) |
| P8-S1 `resDivPK_spec` | thm | support facts over `Kᵢ`, `checkMults`, the residue reading |
| P8-S2 `precPP_supportPK` | thm | the precision obligation |
| P8-S3 `primeRBP_spec` | thm | `RedHypP` over `Kᵢ` and P7-S1's transfer (directly or through the compositum) |
| P8-S4 `rbBranchP_holds` | thm | soundness |
| P8-S5 `rbBranchP_ne_refused` | thm | totality on class P with a non-rational residue |
| T2 `completeOn_M4` | thm | `CompleteOn2 S4 integrateM4` (statement signed, §2.17) |
| internal | thm | `trager_span_P`, `principal_descent_PK`, the `Kᵢ`-curve `torsion_iff_red_ext`, the compositum lemma, `gVal_remBlocksP` |

#### 2.29.4 Decisions for the lead

1. **The divisor over `Kᵢ` by base change of P6's ℚ support (recommended)**, as milestone 3 does. The alternative,
   building fibres over `Kᵢ` from scratch, needs factorization over towers `Kᵢ(α)`, which the repo does not have.
2. **No `Kᵢ`-base point: the compositum in proofs only (recommended)**, as M2-S20. The run tests a simple root of
   `φ` mod `p`. The alternative is a computed primitive element of `Kᵢ(β)`; the repo has none for number fields, and
   it is slower.
3. **The descent over `K` by generalizing P7's class P descent (recommended)**, rather than porting milestone 3's
   cyclic one.
4. **The remainder with `u′/u` from P7's adjugate construction over `ℚ[x][z]` and M2's z-trace layer
   (recommended).** The alternative, `ldP` generic over `K` then `trK`, needs every block's `u` over each factor field
   `ℚ[z]/(μ_f)` as a number field, and traces of `BElt`s over `K`.
5. **The degree test per coordinate (recommended)**, as §2.28.25 for the rational path (no residue theorem on P).
6. **Statement pins, tests and mutation table as P7's**, with a corpus.

#### 2.29.5 Estimate

| part | analogue (lines) | estimate |
|---|---|---|
| factors and fields | `JoinDefs3` (41) | 100–250 |
| `supportPK` and `SuppFacts` over `Kᵢ` | `B2`, `ResDivNF3Supp`, part of P6's place checks | 1,800–3,500 |
| `resDivPK` and P8-S1 | `resDivNF3`, `ResDivNF3Deg`; P7's `resDivP` + S5 (~1,200) | 1,200–2,500 |
| `precNPK`, P8-S2 | P7-S6 (~300) | 200–500 |
| `primeRBP`, P8-S3, the compositum, the `Kᵢ`-curve transfer | P7's (C) + E1/E2 (~2,000); M2-S20 (130) | 1,000–2,200 |
| Trager's span step | `trager_span3` (~120) | 150–300 |
| the descent over `K` | P7's descent (~1,500) | 1,200–2,200 |
| `remBlocksP` and its value theorem | P7's `RemP` (~420), M2's `RemDefs`/`RemBlocks` (~600) | 800–1,600 |
| the branch, `integrateM4`, P8-S4/S5, `completeOn_M4` | P7's run and S7/S8/S10 (~1,000); M3's (~2,100) | 1,300–2,500 |
| tests, corpus, pins, mutation table | P7's | 400–900 |
| **total** | | **8,150–16,450** |

Milestone 3's R-B path, measured as the files above, is about 15,000 lines, with Kummer-specific parts. P7 came in at
the top of its range (12,432 against 10,100–12,300). So the calibrated expectation is the upper half,
**12,000–16,000**.

**Proposed trigger: 18,000.** The largest risk is step 2, the place checks over `Kᵢ` for base-changed places. The
build order follows risk: steps 2–3 first (with a checkpoint after `SuppFacts` over `Kᵢ`), then 5, 7, 8, 9.

**Requests:** decisions 1–6, P8-D1–D8 and P8-S1–S5 as drafted (names provisional; the bodies come for sign-off as
P7's did), and the trigger.

#### 2.29.6 Sign-off (the lead, 2026-12-11)

> P8 design signed off: decisions 1–6, P8-D1–D8 and P8-S1–S5 as drafted; bodies to come for sign-off as for P7.
> Trigger 18,000; build the places of the base-changed support over Kᵢ first and report at that checkpoint with a
> narrowed estimate. Keep the x³ + y³ = 7 integrand with non-rational residues at infinity as one of P8's end-to-end
> tests.

The end-to-end test kept for P8: on `x³ + y³ = 7`, `(y² − y + 1)/(3(x − 2))`. Its residue is `1` at `(2, −1)` and `0`
at the two conjugates over `x = 2`, with non-rational residues at the two conjugate places at infinity (`resRatP` is
false).

#### 2.29.7 First checkpoint: the places of the base-changed support over `Kᵢ` (2026-12-11, 901 lines)

**Built** (`Risch/AlgC/M4/P8/`, branch `adr62-m4`; no `sorry`; T8 rows added):

| piece | file | lines | commit |
|---|---|---|---|
| the base-changed power basis is P6's over `K`; its basis facts (finite and at infinity) and its span over `K` | `BasesK.lean` | 58 | `f0b2e76c` |
| `pt_root_injective_P`, `overPlσP_down`, **`place_complete_P`**, **`place_distinct_P`** | `LocalP.lean` | 233 | `48839fe9` |
| `b2_local_P`, `b2_local_w_P`, `b2_fibre_ok_P` | `B2P.lean` | 303 | `1e3137f4`, `fd81cb39` |
| `sepFK_fibre_ok_P`, `suppFacts_b2_P` | `SepP.lean` | 215 | `208170d2` |
| **P8-D2 `supportPK`** and **`suppFacts_supportPK`** | `SupportPK.lean` | 92 | `208170d2` |

**What made it cheap.** The risk was that M2's base-change proofs (`B2`, `LocalBC`, `ResDivKSuppOk`, M3's
`ResDivNF3Supp`) were superelliptic throughout. They are not:
- `checkPlaceK_bcAt`, `sepFK`, `b2_G`/`b2_H` and the fibre-completeness lemmas are generic.
- The Kummer inputs (`checkC01`, `superF`, squarefree `T`) entered only through three facts: the basis facts over
  `K`, the span over `K`, and `n ≥ 2`. On P these come from `BasesK` (P6's `basisFacts_powP`, `span_powP`, and
  `BaseChP`'s smoothness).
- M2's superelliptic place lemmas (`lift_eq_of_res_eqK`, `pt_place_unique`, `overPl_iff_root_ofσ'`) were replaced by
  P6's point model (`OverPlσP`, `overPlσP_iff_root`, `place_uniqueP`, `ncard_ptsP_fin`).
  - The one new argument is `pt_root_injective_P`: the roots of `μ_w` cover the `deg μ_w` points over the place, so
    distinct roots give distinct points.

So `b2_fibre_ok_P`, `sepFK_fibre_ok_P` and `suppFacts_b2_P` are M2/M3's proofs with the Kummer hypotheses replaced
(generated from their texts, then compiled unchanged).

**Check on an example.** `supportPK` on `x³ + y³ = 7` over `ℚ(ω)` (the field of the kept non-rational-residue
integrand) evaluates in under 3 s of CPU: fibres with 3 and 1 places, and 3 places at infinity. The conjugate pairs
over `x = 2` and at infinity split over `ℚ(ω)`.

**P8-D2's body, for sign-off** (as P7's bodies):
- `supportPK F P S₀ inp N` is `supportP F S₀ inp N` base-changed to `NF P`:
  - the finite fibres by `b2_G` with `sepFK n (bc (mcPowP C))`;
  - the fibre at infinity over `(b2_facs (mapP π∞)).headD x` with `b2_H` and `sepFK n (bc (mcPowP C.atInf))`;
  - multiplicities `zeroOnK` carried, so that `b2_H` pairs every place;
  - witnesses `Unit`, certificates `(F P).toIrrCert`.
- This is milestone 3's `resDivNFU3'` support, with P6's support and bases in place of the Kummer ones.

**Narrowed estimate.**

| part | §2.29.5 | now |
|---|---|---|
| `supportPK` and `SuppFacts` over `Kᵢ` | 1,800–3,500 | **901 (done)** |
| factors and fields | 100–250 | 100–250 |
| `resDivPK` and P8-S1 (averaged traces of P7's readings; M3's `avgK` reads `hermOf`, so it needs a P reading) | 1,200–2,500 | 900–1,800 |
| `precNPK`, P8-S2 | 200–500 | 200–400 |
| `primeRBP`, P8-S3, the compositum, the `Kᵢ`-curve transfer | 1,000–2,200 | 900–1,800 |
| Trager's span step | 150–300 | 150–300 |
| the descent over `K` | 1,200–2,200 | 1,000–2,000 |
| `remBlocksP` and its value theorem | 800–1,600 | 800–1,500 |
| the branch, `integrateM4`, P8-S4/S5, `completeOn_M4` | 1,300–2,500 | 1,300–2,300 |
| tests, corpus, pins, mutation table | 400–900 | 400–900 |
| **total** | 8,150–16,450 | **6,650–12,150** |

The same method (generic cores from milestones 2/3 with P's inputs) applies to the descent over `K` and the support's
residue readings. Expected **8,500–11,500**, under the 18,000 trigger. **Next:** P8-D1 and P8-D3 (`resDivPK`)
with P8-S1, then `precNPK`, then the prime.

#### 2.29.8 Sign-off of `supportPK`'s body (the lead, 2026-12-11)

> supportPK's body (§2.29.7) signed off. Continue: the residue divisor over Kᵢ (P8-D1, P8-D3, P8-S1), then the
> precision bound, then the prime. Bring the bodies for sign-off as you go; same trigger.

#### 2.29.9 P8-D1 and P8-D3's bodies, for sign-off (2026-12-11)

Built in `Risch/AlgC/M4/P8/ResDivPK.lean` (`f36bfcbc`; no `sorry`). P8-S1's proof follows.

**P8-D1**, milestone 3's `resPoly3`/`resFactors3`/`resField3` with P4's polynomials:
- `resPolyP inp = resFinP inp · resInfP inp`;
- `resFactorsP inp`: the monic irreducible factors over `ℚ` (`factorQ`, normalized);
- `resFieldP inp i`: `nfParams` of the `i`-th factor when its degree is `≥ 2`, else a default field;
- `factResFieldP`: irreducibility from `checkIrrZ`, as M2's `factResField`.

**P8-D3 `resDivPK F S₀ inp i N`**, milestone 3's `resDivNFU3'` on P:
- the support is `supportPK F (resFieldP inp i) S₀ inp N` (P8-D2, signed);
- **the residue at a ℚ-place `w`** is P7's reading kept as a polynomial in `z`, instead of P7's constant coefficient:
  - finite: `resPolyFinP inp w = e_w·(evalPtK (aListP inp) α_w ys₀_w mod μ_w)`;
  - at infinity: `resPolyInfP inp w = evalPtK (rhoListP inp) α_w ys₀_w mod μ_w` (`e_w = 1` at infinity on P);
- at each `Kᵢ`-place `(w, μₖ)` (in `b2_G`/`b2_H`'s order) the averaged trace `Tr(r_w mod μₖ)/deg μₖ` (M3's
  generic `avgInfK`, used for the finite fibres too);
- written in `Kᵢ`'s ℚ-basis (`crdK`) and scaled by the lcm `m` of all denominators;
- one `Mults` per coordinate `k < deg Rᵢ`.

**Check on the kept example** (`x³ + y³ = 7`, `(y² − y + 1)/(3(x − 2))`).
- `resFactorsP` gives `z + 7/3`, `z − 1`, `z² − (4/3)z + 7/9`, `z`. The residues are `1` at `(2, −1)`, `−7/3` at `∞₀`,
  and the conjugate roots `ρ`, `4/3 − ρ` of the quadratic at the conjugate places at infinity. They sum to `0`.
- `resDivPK` on the quadratic's field gives `m = 3`.
  - Coordinate 0: `3` at `(2, −1)`, `−7` at `∞₀`, `4` and `0` at the two `Kᵢ`-places at infinity.
  - Coordinate 1: `−3` and `3` there.
  - Both coordinate divisors have degree `0`.

  This is the hand computation (`ρ ↦ (0, 1)`, `4/3 − ρ ↦ (4/3, −1)`, times `3`).

#### 2.29.10 Sign-off: P8-D1 and P8-D3 (lead, 2026-12-11)

> P8-D1 and P8-D3 (§2.29.9) signed off. Continue: the reading at infinity, the step to Kᵢ-places via the averaged
> trace, and resDivPK_spec; then the precision bound and the prime. If the kernel OOM on resFactorsP is a different
> case from the existing FQ entry in notes/mathlib-feedback.md §1.8, add a line for it.

#### 2.29.11 P8-S1 and P8-S2 proved; `precNPK`'s and `primeRBP`'s bodies for sign-off (2026-12-11)

**P8-S1 `resDivPK_spec`** (`Risch/AlgC/M4/P8/ResDivPKSpec.lean`, `02efa1f4`). It is proved on class P, with
axioms `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`. The statement:
- `1 ≤ m`;
- `SuppFacts` over `Kᵢ`;
- one coordinate per degree of `Rᵢ`, each passing `checkMults`;
- at every `DPlace` over a `Kᵢ`-place `Q` (via `τ`, index `e`):
  `∃ a, τ a = avgOver (τ ρ) (res_p g) ∧ m·crd_k(a) = e·wdivFun_k(Q)`.

There is no degree conjunct (decision 5). Hypotheses: `ClassP`, `den ≠ 0`, the two irreducibility facts. Unlike M3,
it needs no `i < length` and no `2 ≤ deg`.

The proof reads residues at the `Kᵢ` level, with no descent to the ℚ-place:
- **Finite places, listed** (`res_at_bc`): the `Kᵢ`-place check gives `ord φ(π(x)) = e·e_w`, so the multiplicity of
  `x − x₀` is `e·e_w`. `center_over_fin_K` and P6's `overPlσP_iff_root` over `Kᵢ` give a root `θ` of `τ(μₖ)` at the
  center. So `res_p g = e·r_w(θ)`. Then `avg_step` (M2's averaging) and `resDivPK_entry_fin` give the entry.
- **Finite places, not listed**: a root of `V` at the center would put a `Kᵢ`-factor's `π` in `v`
  (`mem_of_root_K`), so `v` would be listed (`listed_PK`). Hence the residue and the multiplicity are `0`.
- **Infinite places** (`center_inf_K`): `val(x) = exp 1` over `Kᵢ` (class P base-changes), so `ord φ(x) = −e`. P4's
  `res_inf_center` gives `res = e·ρ(β)`. `β` lies over the place and is `ys₀(θ)` through P6's link to `C_K^∞`.

The ℚ-level readings first drafted (`res_read_fin_P`, `res_read_inf_P`) were not needed and were removed
(`c807cd68`).

**P8-D4 `precNPK` (body for sign-off) and P8-S2 `precPP_supportPK` (proved)**, `Risch/AlgC/M4/P8/PrecNPK.lean`
(`e307b383`). The body is P7's `precNP` read off `supportPK` at `N = 0`:

```lean
def precNPK (F) (P) [Fact (Irreducible P.poly)] (S₀) (inp) (m : Mults) : ℕ :=
  let s0 := supportPK F P S₀ inp 0
  let finB := (((s0.fins.map fun fw => fw.places.map (·.e)).zip m.fin).map fun ld =>
    ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0).foldl max 0
  let infB := (((s0.inf.places.map (·.e)).zip m.inf).map fun ed =>
    boundOfP (inp.C.baseChange (NF P)) s0 m + (deltaP s0 m).natDegree + ed.2.natAbs + ed.1).foldl max 0
  finB + infB + 1
```

P8-S2: `precNPK F P S₀ inp m ≤ N → precPP (C.baseChange (NF P)) (supportPK F P S₀ inp N) m = true`. Three facts
carry it:
- the skeleton is `N`-free: base change keeps `μ`, `α`, `e` of each ℚ-witness, and `placeP` takes them as arguments;
- `ys = ys_w.map mapP` has length `≥ N`;
- `e = 1` at infinity (P7's `inf_e_one` on `supportP`).

On the kept example's quadratic factor: `m = 3`, and `precNPK` is `20` and `11` for the two coordinates.

**`primeRBP` (P8-D5), proposed body for sign-off before building P8-S3.** It is §2.29.2 step 5 made concrete. Write
`Pᵢ = resFieldP inp i`, `C_K = C.baseChange (NF Pᵢ)`, `s = supportPK … 0`.
- **(A) A rational base point** `(x₀, y₀)`: `basePtP`, or `xAP` with a linear factor. Then
  `primeP (degOnePrimeNF Pᵢ) C_K s x₀ y₀ hex`, P7's generic search over `Kᵢ`. Existence comes from P7's generic
  `primeP_exists` (point, fibre separability and `det` transferred from ℚ).
- **(B) No rational point**: `xAP` gives `(x_A, φ)` with `deg φ ≥ 2`; let `P_φ = nfParams φ`. The least
  `R = (degOnePrimeNF Pᵢ).find B 1` passing:

  ```lean
  primeTestsRBP R :=
    R.p != 2 && decide (C.n + 2 ≤ R.p) && curveIntK R C_K && goodTestP R C_K && sepTestK R (topK C_K) &&
    sepTestK R (piProdK s) && finRowsP R C_K s && infRowsP R C_K s &&            -- primeTestsP without its base rows
    isDegOnePrime P_φ 1 R.p &&                                                       -- φ has a simple root mod p
    baseTestP (nfAt P_φ R.p) (curveK P_φ C) (x_A : NF P_φ) NF.gen                     -- P7's E2 base rows at that root
  ```

  The base rows are P7's E2 test, read at the degree-one prime of `NF(φ)` over the same `p` (`nfAt`, the first simple
  root `r` of `φ` mod `p`). The run builds no compositum.

  In the proof, `σ : Kᵢ → ℚ_p` realizes `R`, and the Hensel lift `β_r` of `r` is a root of one `Kᵢ`-factor `h` of
  `φ`. Take `K' = Kᵢ[Y]/(h)` and `σ'` extending `σ` with `root h ↦ β_r`. Then `σ' ∘ ι₂` realizes `nfAt P_φ p`, so
  the base rows hold over `K'` at `(x_A, ι₂ gen)`, and the support rows hold through `σ = σ' ∘ ι₁`. P7-S1 applies over
  `K'` and transfers down to `Kᵢ`.

  **Existence**: a degree-one prime of the compositum `NF P'` (`exists_degOnePrimeNF`) at a large `p` gives degree-one
  primes of `Kᵢ` and `NF(φ)` at the same `p`. With `B = p − 1`, `find B 1 = p`, and P7's cofinite rows hold past a
  bound. This generalizes M2-S20 from `Yⁿ − a` to any irreducible `φ` with a simple root mod `p`.

**Lines:** P8 is 2,136 so far (`supportPK` 901, P8-S1 about 980, P8-D4/S2 about 250), under the 18,000 trigger.
Remaining estimate: as §2.29.7.

#### 2.29.12 Sign-off: P8-D4 and P8-D5 (lead, 2026-12-11)

> P8-D4 precNPK and P8-D5 primeRBP (§2.29.11) signed off. In P8-S3's proof, make explicit (1) that h is the factor of
> φ over Kᵢ whose root reduces to the root mod p that nfAt reads, so the base-point test and the torsion theorem
> concern the same point and one degree-one prime of K′ lies over both R and the NF(φ) prime; and (2) termination as
> an infinite set (degree-one primes of K′, by Schur) meeting the cofinite set of primes passing Kᵢ's support rows.
> Continue with P8-S3.

#### 2.29.13 P8-D5 built and P8-S3 proved (2026-12-11)

**`primeRBP`** (`Risch/AlgC/M4/P8/PrimeRBP.lean`, `9f649964`) is the signed body. In case (B), `primeTestsRBP` uses
`suppTestsP`, which is P7's definition of `primeTestsP`'s support rows, verbatim.

**Termination of (B)** (§2.29.12 (2)), in `primeRBB_exists`:
- `degOne_of_root`: for each of `P` and `P_φ` there is an integer polynomial `M` such that, past a bound, a root of
  `M` mod `p` makes `p` a service prime.
- Schur for two polynomials (`exists_prime_gt_root2_mod_one`): the primes where both `M`s have a root mod `p` form an
  infinite set. These are the degree-one primes of the compositum.
- `find_pred_NF`: at such a `p`, `find (p − 1) 1 = nfAt _ p` for both fields.
- That infinite set meets the cofinite sets `suppTests_cofinite` (Kᵢ's support rows) and `baseTest_cofinite` (NF(φ)'s
  base rows).

Evaluated: `p = 5` for `x³ + y³ = 7` (case A) and for `x³ + y³ = 3` (case B: `φ = Y³ − 3`, root `2` mod `5`), both over
`ℚ(i)`.

**P8-S3 `primeRBP_spec`** (`PrimeRBPSpec.lean`, `08e13f3b`) concludes `GoodPrimeK`:
- `R.p` is prime;
- `R` is realized by some `σ`;
- at **every** realizing `σ`, `RedHypP` holds for `C_K` and `supportPK … 0`, and P7-S1's torsion transfer holds over
  `Kᵢ` (`TorsTransferK`).

It uses no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and contains no `sorry`.
- **(A)** `primeRBA_spec`: P7's `primeTests_sound` and `torsion_iff_red_P_div` applied over `Kᵢ`. The ℚ point's facts
  move to `Kᵢ` along `algebraMap` (`TaylorMapP`: `evalAt`, `branchA` by uniqueness, `taylorP`, `detK`, `fibre`).
- **(B)** `good_of_primeTestsRBP`, with §2.29.12 (1) made explicit:
  - `β` is the Hensel lift (`nf_hensel_root`) of the root `r` of `φ` mod `p` that `nfAt P_φ p` reads.
  - `exists_compositumP` takes `h` to be the irreducible factor of `φ` over `Kᵢ` with `h^σ(β) = 0`. Then `σ'` on
    `K' = Kᵢ[Y]/(h)` satisfies `σ' ∘ ι₁ = σ` and `σ'(ι₂ gen) = β`.
  - `σ' ∘ ι₂ = nfSigma P_φ β` (`eq_nfSigma`), which realizes `nfAt P_φ p` (`nfSigma_realizes`). So the single prime
    `degOneOfσ p σ'` of `K'` lies over both `R` and `NF(φ)`'s prime.
  - The base rows read at `nfAt` therefore hold at `(x_A, ι₂ gen)` over `K'`. They move along `ι₂` through the
    norms, together with `TaylorMapP` and the curve identity `curveMap ι₁ C_K = curveMap ι₂ C_φ`.
  - `torsion_iff_red_extK` then applies. It is P7's `torsion_iff_red_ext` with the divisor over a number field.

**Lines:** P8 is 2,808 so far. The prime part is about 670 lines (`TaylorMapP` 130, `PrimeRBP` 160, `CompositumP` 100,
`TorsExtPK` 80, `PrimeRBPSpec` 200), against the 900–1,800 estimate.

**Next:** Trager's span step, the descent over `K`, `remBlocksP` (P8-D7), `rbBranchP` (P8-D6) with P8-S4/S5,
`integrateM4` (P8-D8), and `completeOn_M4`. Bodies come for sign-off as before.

#### 2.29.14 Trager's span, the descent over `Kᵢ` and the torsion of the coordinate divisors (2026-12-11)

All the internal results of §2.29.2 steps 6–7 are built, with no `sorry`:
- `torsion_of_elementary_PK`: if `g` has an elementary integral (any constants), then for every coordinate `k`, some
  `N ≥ 1` makes `N·D_k` principal over `Kᵢ`. It is milestone 3's `torsion_of_elementary3` on class P. Axioms:
  `propext`, `Classical.choice`, `Quot.sound`.

**The descent over `Kᵢ`** (`principal_descent_PK`, `DescKP.lean`, `0eef9fde`) needs no degree hypothesis and no prime.
- Milestone 3's descent over `K` (`cl_finK3`, `cl_infK3_gen`, `dplace_surjK3`, `principal_descentK_core3`) uses its
  Kummer data only through three lemmas:
  - the `DPlace` per residue-field embedding, at finite and at infinite places (`dplace_of_embK3`,
    `dplace_of_embK_inf3`);
  - the coordinates (`coord_poly3`);
  - "no poles ⇒ constant" (`const_of_noPoles3`).
- `DescKP` is that text verbatim, with the three replaced by class-P versions:
  - `dplace_of_embK_P` and `dplace_of_embK_inf_P` (`DescEmbKP.lean`), P7's ℚ versions ported with `τ`;
  - P7's `coord_poly_P`;
  - the new `const_of_noPoles_P` (`ConstP.lean`). Write `t = Σ b_k(x) yᵏ` and `M = max(deg b_k + k)`. At the place
    at infinity over each root `β` of `F_n(1, Y)`, `T^M·φ(t)` has constant coefficient
    `P_M(β) = Σ_{deg b_k + k = M} lc(b_k)·βᵏ`. If `M ≥ 1`, `P_M` vanishes at the `n` distinct roots although
    `deg P_M < n`, a contradiction.
- This differs from P7's descent over ℚ, which closed with `hL` and `degP = 0`.

**Trager's span** is `trager_span_any`: M2-S9's proof for any `r`; it uses nothing about the curve.

**The torsion** (`TorsionPK.lean`, `a7e6d7be`):
- `λ = coord_k ∘ τ⁻¹ ∘ π_ρ` (M2's `lamK`);
- P8-S1;
- `res_isAlgebraic_P`: residues are integer multiples of roots of the monic `resFinP`/`resInfP`;
- P7's `res_unseen_P`;
- `principal_descent_PK`.

**Lines:** P8 is 3,972 so far. The descent and the torsion took about 1,160 lines, against the descent's 1,000–2,000
estimate.

**Next, for sign-off:**
- P8-D7 `remBlocksP`: P7's adjugate `u′/u` (`ldP`) with coefficients in `ℚ[x][z]`, reduced mod `μ_f(z)` and traced by M2's
  `trQ`/`zMat`/`zInv`, as M2's `remBlocks` (`ldTerms`) does for `yⁿ = T`.
- P8-D6 `rbFactorP`/`rbBranchP` (milestone 3's `rbFactor3`/`rbBranch3` with `resDivPK`, `primeRBP`, `precNPK`, P6's
  `ordRedP`/`prinOfP` per coordinate, and the per-coordinate degree test of §2.28.25).
- P8-D8 `integrateM4`.

#### 2.29.15 P8-D6, D7 and D8's bodies, for sign-off (2026-12-11)

**How M2/M3 treat rational (degree-1) residue factors** (the lead's question). They are absorbed; they get no block of
their own.
- When some residue factor is nonlinear, `checkPsi` forces `ψ = 0` on every linear factor (M2-S12c,
  `checkPsi_linear_zero`).
- `reconE` still recovers **every** residue, rational ones included, from the nonlinear factors' `ψ`s. This is M2-S12a
  (`checkPsi_sound`: `reconE Rs cs v = v` on the ℚ-span of the roots of all `Rᵢ`, linear ones included). The rational
  residues show up as the `Kᵢ`-divisors' rational coordinates: in §2.29.9's example, `3` at `(2, −1)` and `−7` at
  `∞₀`.
- So `rbAt3` returns an empty `ok` for a linear factor, `logBlocks3` keeps degree `≥ 2` only, and `remBlocks`
  subtracts exactly those blocks.
- The y-free `ratPart2` is the superelliptic `g = g₀ + g₁` split. It has no analogue on P: the remainder starts from
  P4's `gP`, as P7's `remP` does.

**`remBlocksP`/`logBlocksP`/`rbAtP` treat rational residues identically:**
- `rbAtP` returns the same empty `ok` for a linear factor;
- `logBlocksP` is `logBlocks3` over `resFactorsP` (degree `≥ 2` only);
- `remBlocksP` subtracts exactly `logBlocksP`'s blocks;
- `integrateM4` sends the all-rational case to P7's `ratBranchP` before `rbBranchP`, so `rbBranchP` always has a
  nonlinear factor.

**P8-D7 `remBlocksP`** (`Risch/AlgC/M4/P8/RemBlocksP.lean`) is M2's `remBlocks` verbatim except for the log-derivative.
`ldTrP` is P7's `ldP` over `ℚ[x][z]`:
- `M = mulMatZ C X` is multiplication on `powB` through P6's structure constants `m3 (mcPowP C)`; `N = det M`;
  `X̃ = adj(M)e₀`;
- `D_y·X′ = D_y·∂ₓX + ∂_yX·yDerNumP`, with `D_y = det M_{F_y}`;
- the z-norm and trace are M2's `zInv`/`zMat`/`trQ`;
- the term is `(c·S·(D_y·X′)·X̃)(ρ)/(D_y·Q)`;
- numerator rows past `n` are dropped, as P7's `truncP` does.

Check: for `μ = z² + 1`, `c = z`, `u = x − z` on `x³ + y³ = 7`, `ldTermsP` gives an A-term equal to `−2/(x² + 1)`
(sympy: `N/D = −2/(x² + 1)`, `D = 27(x² + 1)³(x³ − 7)²`), and a zero D-term. This is the expected
`Σ_{ρ²=−1} ρ·(x − ρ)′/(x − ρ)`.

**P8-D6** (`Risch/AlgC/M4/P8/RbBranchP.lean`) is milestone 3's `rbFactor3`/`rbAt3`/`rbBranch3`/`logBlocks3` on P.
`rbFactorP` takes these steps:
1. `resDivPK` at precision `0`.
2. Per coordinate, the scale `g_k` and `m_k = Δ_k/g_k`.
3. The degree test of §2.28.25 per coordinate: `degWK ≠ 0` gives `notPrin`, hence `notElementary`.
4. `primeRBP`.
5. `ordRedP` per coordinate. `none` gives `noOrder`; otherwise `N` is the lcm.
6. `supportPK` at the largest `precNPK` of `N·m_k`.
7. `prinOfP` per coordinate over `C_K` (`none` gives `notPrin`), then `aeltOfK`.

`rbBranchP` is `psiOf` over `resFactorsP`, then the outcomes, then `logBlocksP`, then
`remBlocksP`/`bReduce`/`remIn` finished by P5's `residueFreeP`, as P7's `ratTailP` does.

**P8-D8 `integrateM4`**: on class P with `den ≠ 0`, residue-free inputs go to P5, all-rational to P7's `ratBranchP`,
and the rest to `rbBranchP`. Everything else goes to `integrateM3`. On the old paths this is exactly `integrateM41`.

**Performance finding (for decision).** `integrateM4` on the kept example (`x³ + y³ = 7`,
`(y² − y + 1)/(3(x − 2))`) hit its 25-minute limit. Per step:
- `psiOf`: 5.5 s;
- `primeRBP`: 7.7 s, giving `p = 13`;
- `ordRedP` per coordinate: still running after 5 minutes.

`#E(F₁₃) = 21` for `x³ + y³ = 7`, so the order search may need up to 21 steps, and its step cost grows quickly: fuel 2
takes 14.6 s, fuel 4 takes 155 s (steps 3–4 about 70 s each). P7 already showed this (`Test/Adr62P7RunTors`: `N = 3`
took 117 s CPU). The cost is P6's `ordRedP`/`ordSearchP` (signed P6 text), not new P8 code. Options:
1. **(recommended)** Profile `ordSearchP`'s per-step cost (the step at `N` likely rebuilds the whole linear system for
   `N·D`), and bring any change to its body for sign-off.
2. Test only `N | #J(F_p)` (point counts over `F_{p^k}`, `k ≤ g`): fewer steps, but the step at large `N` stays
   expensive.
3. Keep `ordRedP`, and keep the R-B end-to-end tests to inputs with small reduced orders. The kept example may then not
   be testable within a guard.

**Requests:**
- the D6, D7 and D8 bodies above;
- a decision among options 1–3.

No P8-S4/S5 proof is built yet.

#### 2.29.16 Sign-off: P8-D6, D7, D8 (lead, 2026-12-11)

> P8-D6, D7, D8 bodies signed off as in §2.29.15. Order search: profile ordSearchP on the kept example (where does the
> time go per step: building the system for N·D, solving it, or coefficient size?) and propose a fix, preferably as a
> @[csimp] proved equal to the signed body, else an amended body for sign-off. Not option 3. Meanwhile continue with
> P8-S4/S5 and completeOn_M4.

#### 2.29.17 Order search fixed by `@[csimp]`; P8-S4, P8-S5 and T2 proved (2026-12-11)

**Order search: where the time went.** Profile on the kept example (`x³ + y³ = 7`, factor `i = 2`, `p = 13`,
coordinate `k = 0`), per step `N` of `ordSearchP`: building the linear system for `N·D` against solving it
(`kernelF`). Before the fix:

| `N` | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| build | 0.3 s | 5 s | 30 s | 109 s | 308 s |
| kernel | ≤ 2.4 s | | | | |

Almost all the time was building the system. Coefficient size is not the cause, since everything is over `F_p`. The
build recomputed shared data inside per-coefficient loops:
- `oCompX` recomputed `Xʲ` for every output coefficient;
- `oEvalF` recomputed each `F_k(X)·Yᵏ` for every output coefficient;
- `colsP` recomputed powers;
- `oMul` read its inputs with `List.getD`, which is linear.

**The fix** (ff03ed3b) is four `@[csimp]` theorems, each proved equal to the signed body. The signed definitions are
unchanged, and the compiled code uses the fast versions:
- `oMul_eq_oMulF`: inputs read through arrays (`array_getD_toArray`);
- `oCompX_eq_oCompXF`: each `Xʲ` computed once;
- `oEvalF_eq_oEvalFF`: each `F_k(X)·Yᵏ` computed once;
- `colsP_eq_colsPF`: powers built incrementally (`powsUpTo`, `powsUpTo_spec`).

After the fix the build takes 33 / 158 / 446 / 962 / 2006 ms for `N = 1..5`, and the rows' checksums are identical.
The kernel now dominates, at 3.8 s for `N = 5`, growing about as `N³`. `ordRedP` at fuel 6 takes 26 s. The reduced
order on this example is 7 or 21 (`#E(F₁₃) = 21`).

P7's tests pass unchanged after the fix, with the gate of another session running alongside: `Adr62P7PrimeP` 6.3 s,
`Adr62P7RemP` 6.3 s, `Adr62P7Run` 41 s, `Adr62P7RunExt` 45 s, `Adr62P7RunTors` 169 s (default limit 300 s); no errors.

**P8-S5 `rbBranchP_ne_refused`** (6fe17f9a, `RbBranchTotP.lean`) holds on every class P input. It needs no `den` or
residue hypothesis:
- `resFactorsP_spec`: the factors are distinct, monic and irreducible;
- `rbFactorP_ne_noOrder`: `ordRedP_complete` at `primeRBP`, with `GoodPrimeK`'s `RedHypP` on `resDivPK`'s support
  `supportPK … 0`;
- `zcertOf_complete`, `psiOf_spec`, and P5's `residueFreeP_ne_refused`.

**P8-S4 `rbBranchP_holds`** (85983b8f, `RbBranchSoundP.lean`): on class P with `den ≠ 0` and a nonlinear residue
factor, every answer holds. The pieces:
- `remBlocksP`'s value (`RemValP`, `RemBlocksValP`): `ldTrP_val` is M2's `ldTr_val_B` on P, through P6's structure
  constants (`y_mul_y`), the `y`-norm (`yNorm_mulP`, `yNorm_neP`) and `D_y·y′ = yDerNumP` (`yDN_val`, `derZ_val`).
  `gVal_remBlocksP` gives `g − Σ blockVal`.
- `supportPK_prec` (`SupportPKPrec`): only a place's `ys`/`M`/`z0` depend on the precision, and `sepFK` reads only
  `μ`, `α`, `resgen` and the ℚ-fibre's `π`/`sep`. So `supportPK N = repS (supportPK 0) r`, and C0's
  `wdivFun_repS_of`/`checkMults_repS_of` apply.
- `notPrin` (`RbOutP`, `RbNotPrinP`): `torsion_of_elementary_PK` makes `D₁ = Δₖ/gₖ` torsion. Then
  `degP_principal_redHyp` and `redDivσP_deg` give `degWK = 0`, so the degree test passes. Next, `ordRedP_sound` with
  `TorsTransferK` makes `N·D₁` principal, and `prinOfP_complete` answers.
- The remainder (`LogBlocksP`, `RbHuP`): `logBlocks_resP` is M2-S17 on P, its span step by `res_root_P'`.
  `rb_hu_coreP` reads a certificate's order through P8-S1. `rb_block_neP` gives the block conditions.
- The tail (`remTailB_integral`, `remTailB_notElem`): P7's `ratTailP_holds` over a block list.

**T2 `completeOn_M4 : CompleteOn2 S4 integrateM4`** (fcf3775d, `CompleteM4.lean`):
- soundness from P5-S2, P7-S7, P8-S4 and `completeOn_M3`;
- P8-S4's nonlinear factor from `resRatP = false` (`exists_nonlinear_of_resRatP`: a factor of degree `≠ 1` and a
  factor of `resFactorsP` share a root, so both are its minimal polynomial);
- totality on `S4` from P5, P7-S8, P8-S5 and `completeOn_M3`;
- refusals as in P7-S10.

`#print axioms` on `rbBranchP_holds`, `rbBranchP_ne_refused` and `completeOn_M4` gives `[propext, Classical.choice,
Quot.sound]`.

**Tests so far.**
- `Test/Adr62P8RemB.lean` (7.7 s, 4.8 GB): `ldTermsP` on `x³ + y³ = 7` against hand values. It checks
  `Σ_{ρ=±i} ρ/(x − ρ) = −2/(x² + 1)`, a denominator's D-term with weight `−1`, `Σ y′/y = 2x²/(x³ − 7)` and
  `Σ (y²)′/y² = 4x²/(x³ − 7)`.
- `Test/Adr62P8ResDiv.lean` (22 s, 5.7 GB): §2.29.9's hand values for `resFactorsP` and `resDivPK` (scale, both
  coordinates, degree 0, `checkMults`), `rbAtP`'s empty `ok` on the linear factors, and `primeRBP`'s `p = 13`.

Both have negative controls: perturbed coefficients, weights and expected values, and another integrand.

**Lines.** P8 is 5,984 lines (`Risch/AlgC/M4/P8/`), plus 105 for the `@[csimp]` change in M1/P6, under the 18,000
trigger. T8 has 31 new rows, all G except `degP_principal_redHyp` (σ). The scan reports 2288 theorems with a map
binder, 1706 listed, all classified.

#### 2.29.18 P8's pinned texts (S4, S5 and T2's statements for sign-off) (2026-12-11)

**Pinned texts.** The block below holds P8's signed definitions with their helpers, and its statements. It is verbatim
from the repo, with each file's context lines kept and the proofs replaced by `sorry`:
- P8-D1: `resPolyP`, `resFactorsP`, `resFieldP` (with `factResFieldP`);
- P8-D3: `resDivPK` (with `resPolyFinP`, `resPolyInfP`), and `supportPK` (§2.29.8);
- P8-D4: `precNPK`;
- P8-D5: `primeRBP` (with `primeTestsRBP`, and `primeRBA_exists`/`primeRBB_exists`, which its `Nat.find`s use);
- P8-D6: `rbFactorP`, `rbAtP`, `logBlocksP`, `rbBranchP`;
- P8-D7: `remBlocksP` (with `mulMatZ`, `ldyZ`, `derZ`, `pCoordsZ`, `ldTrP`, `ldTermsP`);
- P8-D8: `integrateM4`;
- statements: P8-S1 `resDivPK_spec`, S2 `precPP_supportPK`, S3 `primeRBP_spec` (with `TorsTransferK`, `GoodPrimeK`),
  **S4 `rbBranchP_holds`**, **S5 `rbBranchP_ne_refused`**, and **T2 `completeOn_M4`**.

S4, S5 and T2 were named in §2.29.2 but their Lean text was not yet signed. Their forms:
- S4 assumes `ClassP`, `den ≠ 0` and a nonlinear factor of `resFactorsP`, as milestone 3's `rbBranch3_notElem`
  assumes `hnl`. `completeOn_M4` derives that factor from `resRatP = false`.
- S5 needs only `ClassP`.
- T2 is milestone 3's form.

`~/scratch/adr62/p8/make_block.py` built the block from the repo once; `~/scratch/adr62/lean/gen_p8.py` checks it.

```lean
-- P8/ResDivPK.lean
section F_ResDivPK
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
  Risch.NumField
def resPolyP (inp : AlgInput) : PQ := P4.resFinP inp * P4.resInfP inp

def resFactorsP (inp : AlgInput) : List PQ :=
  (factorQ (resPolyP inp)).map fun fe => CPolynomial.C (fe.1.leadingCoeff)⁻¹ * fe.1

def resFieldP (inp : AlgInput) (i : ℕ) : CompPoly.Extension.ExtensionParams ℚ :=
  if h : 2 ≤ ((resFactorsP inp).getD i 0).natDegree then nfParams ((resFactorsP inp).getD i 0) h
  else nfParams (pX ^ 2 + 1) two_le_natDegree_sq_add_one

lemma factResFieldP (inp : AlgInput) (i : ℕ) (h2 : 2 ≤ ((resFactorsP inp).getD i 0).natDegree)
    (hc : checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true) :
    Fact (Irreducible (resFieldP inp i).poly) := by
  sorry

def resPolyFinP {W : Type} (inp : AlgInput) (w : Risch.GC.K.PlaceWK ℚ W) : PQ :=
  pC (w.e : ℚ) * (evalPtK (aListP inp) w.α (lget w.ys 0)).modByMonic w.μ

def resPolyInfP {W : Type} (inp : AlgInput) (w : Risch.GC.K.PlaceWK ℚ W) : PQ :=
  (evalPtK (rhoListP inp) w.α (lget w.ys 0)).modByMonic w.μ

def resDivPK (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (i N : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] :
    ℕ × Risch.GC.K.WSuppK (NF (resFieldP inp i)) Unit × List Mults :=
  let P := resFieldP inp i
  let Fs := F P
  let dR := ((resFactorsP inp).getD i 0).natDegree
  let s' := supportP F S₀ inp N
  let s := supportPK F P S₀ inp N
  let πI := (b2_facs Fs (mapP s'.inf.π)).headD pXK
  let avg : List (List (NF P)) := s'.fins.flatMap fun z =>
    (b2_facs Fs (mapP z.π)).map fun πj => M3.avgInfK Fs z (z.places.map (resPolyFinP inp)) πj
  let avgI : List (NF P) := M3.avgInfK Fs s'.inf (s'.inf.places.map (resPolyInfP inp)) πI
  let m := M1.denLcmL (((avg.flatten ++ avgI).flatMap fun a => (List.range dR).map (crdK P a)))
  (m, s, (List.range dR).map fun k =>
    ⟨avg.map (·.map fun a => ((m : ℚ) * crdK P a k).num), avgI.map fun a => ((m : ℚ) * crdK P a k).num⟩)

end F_ResDivPK

-- P8/SupportPK.lean
section F_SupportPK
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.NumField
open Risch.AlgC.M4.P7 (smoothProjP_curveMap baseChange_eq_curveMap)
def supportPK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (N : ℕ) :
    Risch.GC.K.WSuppK (NF P) Unit :=
  let Fs := F P
  let S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  let n := inp.C.n
  let m0 := zeroOnK (supportP F S₀ inp N)
  let mc : MaxCert (NF P) := MaxCert.bc (mcPowP inp.C)
  let mci : MaxCert (NF P) := MaxCert.bc (mcPowP inp.C.atInf)
  let πI := (b2_facs Fs (mapP (supportP F S₀ inp N).inf.π)).headD pXK
  ⟨(b2_G S Fs (sepFK Fs n mc) ((supportP F S₀ inp N).fins.zip m0.fin)).map Prod.fst,
    ⟨πI, (b2_H S Fs ((supportP F S₀ inp N).inf, m0.inf) πI).map Prod.fst, sepFK Fs n mci ((supportP F S₀ inp N).inf, m0.inf) πI⟩⟩

end F_SupportPK

-- P8/ResDivPKSpec.lean
section F_ResDivPKSpec
open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.NumField
theorem resDivPK_spec (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (N i : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)] :
    ∃ (B : OrderBasis (NF (resFieldP inp i))) (mc : MaxCert (NF (resFieldP inp i)))
      (Bi : OrderBasis (NF (resFieldP inp i))) (mci : MaxCert (NF (resFieldP inp i))),
    1 ≤ (resDivPK F S₀ inp i N).1 ∧
    Risch.GC.K.SuppFacts (F (resFieldP inp i)).toIrrCert (inp.C.baseChange (NF (resFieldP inp i))) B mc Bi mci
      (resDivPK F S₀ inp i N).2.1 ∧
    (resDivPK F S₀ inp i N).2.2.length = ((resFactorsP inp).getD i 0).natDegree ∧
    ∀ k < ((resFactorsP inp).getD i 0).natDegree,
      Risch.GC.K.checkMults (resDivPK F S₀ inp i N).2.1 ((resDivPK F S₀ inp i N).2.2.getD k default) = true ∧
      ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
        [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resFieldP inp i) →+* Ck)
        (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resFieldP inp i)))) (e : ℕ),
        DOverK (NF (resFieldP inp i)) R τ p Q e →
        ∃ a : NF (resFieldP inp i), τ a = avgOver (τ NF.gen) (p.res R.gVal) ∧
          ((resDivPK F S₀ inp i N).1 : ℚ) * crdK (resFieldP inp i) a k =
            (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i))) (resDivPK F S₀ inp i N).2.1
              ((resDivPK F S₀ inp i N).2.2.getD k default) Q : ℚ) := by
  sorry

end F_ResDivPKSpec

-- P8/PrecNPK.lean
section F_PrecNPK
open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
  Risch.NumField
def precNPK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (m : Mults) : ℕ :=
  let s0 := supportPK F P S₀ inp 0
  let finB := (((s0.fins.map fun fw => fw.places.map (·.e)).zip m.fin).map fun ld =>
    ((ld.1.zip ld.2).map fun ed => cE ld.1 ld.2 * ed.1 + ed.2.natAbs + ed.1).foldl max 0).foldl max 0
  let infB := (((s0.inf.places.map (·.e)).zip m.inf).map fun ed =>
    boundOfP (inp.C.baseChange (NF P)) s0 m + (deltaP s0 m).natDegree + ed.2.natAbs + ed.1).foldl max 0
  finB + infB + 1

section Key
variable {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀)
end Key
section SkelK
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Inhabited K] {W₀ : Type} [Inhabited W₀]
end SkelK
section Run
variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
end Run
section Gen
variable {K : Type} [Field K] [DecidableEq K] {W : Type}
end Gen
section Run2
variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
theorem precPP_supportPK [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (N : ℕ) (m : Mults)
    (hN : precNPK F P S₀ inp m ≤ N) : precPP (inp.C.baseChange (NF P)) (supportPK F P S₀ inp N) m = true := by
  sorry

end Run2
end F_PrecNPK

-- P8/PrimeRBP.lean
section F_PrimeRBP
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M2 Risch.AlgC.M4.P7
  Risch.NumField Risch.AlgC.M4.P2
variable {W : Type} [Inhabited W]
def primeTestsRBP {P : CompPoly.Extension.ExtensionParams ℚ} [Fact (Irreducible P.poly)]
    (R : DegOnePrime (NF P)) (C : Curve ℚ) (s : WSuppK (NF P) W) (Pφ : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible Pφ.poly)] (xA : ℚ) : Bool :=
  suppTestsP R (C.baseChange (NF P)) s && isDegOnePrime Pφ 1 R.p &&
    baseTestP (nfAt Pφ R.p) (curveK Pφ C) (xA : NF Pφ) NF.gen

section Exists
variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
theorem primeRBA_exists (hC : ClassP inp.C) (x₀ y₀ : ℚ) (hpt : ptTestQ inp.C x₀ y₀ = true) :
    ∃ B, primeTestsP ((degOnePrimeNF P).find B 1) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0)
      (x₀ : NF P) (y₀ : NF P) = true := by
  sorry

theorem primeRBB_exists (hC : ClassP inp.C) (h1 : ¬(baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1) :
    haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
    ∃ B, primeTestsRBP ((degOnePrimeNF P).find B 1) inp.C (supportPK F P S₀ inp 0)
      (nfParams _ (xAP_ext_cond inp.C hC h1).1) (xAPx inp.C hC) = true := by
  sorry

end Exists
def primeRBP (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) (hC : ClassP inp.C) :
    DegOnePrime (NF P) :=
  match hA : basePtP inp.C with
  | some (x₀, y₀) =>
    primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) (x₀ : NF P) (y₀ : NF P)
      (primeRBA_exists F P S₀ inp hC x₀ y₀ (basePtP_sound inp.C x₀ y₀ hA))
  | none =>
    if h1 : (baseFactorP inp.C (xAPx inp.C hC)).natDegree = 1 then
      primeP (degOnePrimeNF P) (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) (xAPx inp.C hC : NF P)
        ((-(baseFactorP inp.C (xAPx inp.C hC)).coeff 0 : ℚ) : NF P)
        (primeRBA_exists F P S₀ inp hC _ _ (nonWeier_lin inp.C _ (xAP_nonWeier inp.C hC) h1))
    else
      haveI := fact_irreducible_of_checkIrrZ _ (xAP_ext_cond inp.C hC h1).1 _ (xAP_ext_cond inp.C hC h1).2
      (degOnePrimeNF P).find (Nat.find (primeRBB_exists F P S₀ inp hC h1)) 1

end F_PrimeRBP

-- P8/PrimeRBPSpec.lean
section F_PrimeRBPSpec
open Polynomial CompPoly Risch.GC Risch.GC.K Risch.G5.K Risch.AlgC Risch.AlgC.M4 Risch.AlgC.M2 Risch.AlgC.M4.P7
  Risch.AlgC.M4.P6 Risch.NumField Risch.AlgC.M4.P2
def TorsTransferK {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (R : DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) : Prop :=
  ∀ D : Risch.GC.K.Divisor C, degP C D = 0 → ∀ N : ℕ, 1 ≤ N →
    LinEqP C.n (redBivσ σ C.toPoly) (N • redDivσP σ C D) 0 →
    ((∃ a, Risch.GC.K.PrincipalRel C (N • D) 0 a) ↔ ∃ k : ℕ, 1 ≤ k ∧ ∃ a, Risch.GC.K.PrincipalRel C (k • D) 0 a)

def GoodPrimeK (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] (R : DegOnePrime (NF P)) : Prop :=
  ∃ hp : R.p.Prime,
    letI : Fact R.p.Prime := ⟨hp⟩
    (∃ σ : NF P →+* ℚ_[R.p], R.Realizes σ) ∧
      ∀ σ : NF P →+* ℚ_[R.p], R.Realizes σ →
        RedHypP R σ (inp.C.baseChange (NF P)) (supportPK F P S₀ inp 0) ∧
          TorsTransferK (inp.C.baseChange (NF P)) R σ

section Aux
variable {K K' K'' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K'] [Field K''] [DecidableEq K''] [CharZero K'']
end Aux
section A
variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
end A
section B
variable (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
  {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput)
end B
theorem primeRBP_spec (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
    {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀) (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)]
    [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)] (hC : ClassP inp.C) :
    GoodPrimeK F P S₀ inp (primeRBP F P S₀ inp hC) := by
  sorry

end F_PrimeRBPSpec

-- P8/RemBlocksP.lean
section F_RemBlocksP
open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7
def mulMatZ (C : Curve) (X : Fin C.n → ZQ) : Matrix (Fin C.n) (Fin C.n) ZQ :=
  fun s j => ∑ i : Fin C.n, X i * CPolynomial.C (m3 (mcPowP C) i j s)

def ldyZ (n : ℕ) (X : Fin n → ZQ) : Fin n → ZQ :=
  fun k => if h : k.1 + 1 < n then CPolynomial.C (pC ((k.1 + 1 : ℕ) : ℚ)) * X ⟨k.1 + 1, h⟩ else 0

def derZ (C : Curve) (X : Fin C.n → ZQ) : Fin C.n → ZQ :=
  fun k => CPolynomial.C (invDenP C (fyP C)) * dxZ (X k) +
    (mulMatZ C (ldyZ C.n X)).mulVec (fun j => CPolynomial.C (lget (yDerNumP C) j)) k

def pCoordsZ (n : ℕ) (rows : List (List PQ)) : Fin n → ZQ := fun r => zqOf (rows.getD r.1 [])

def ldTrP (C : Curve) (μ c : PQ) (X : Fin C.n → ZQ) : BElt :=
  if hn : 0 < C.n then
    if hd : 0 < μ.natDegree then
      let M := mulMatZ C X
      let N := M.det
      let w : Fin C.n → ZQ := fun i => M.adjugate i ⟨0, hn⟩
      let P := (mulMatZ C (derZ C X)).mulVec w
      let S := zInv μ N hd
      ⟨(List.range C.n).map (fun k => if h : k < C.n then trQ μ (zLift c * S * P ⟨k, h⟩) else 0),
        invDenP C (fyP C) * (zMat μ N).det⟩
    else bZero C.n
  else bZero C.n

def ldTermsP (C : Curve) (μ : PQ) (cu : PQ × AElt) : List (BElt × ℚ) :=
  [(ldTrP C μ cu.1 (pCoordsZ C.n cu.2.num), 1), (ldTrP C μ cu.1 (yConst C.n (zqOf cu.2.den)), -1)]

def remBlocksP (inp : AlgInput) (blocks : List (PQ × List (PQ × AElt))) : BElt :=
  blocks.foldl (fun g b =>
    ((factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu).foldl
      (fun g ta => bsub inp.C.n g ta.1 ta.2) g) (P4.gP inp)

end F_RemBlocksP

-- P8/RbBranchP.lean
section F_RbBranchP
open CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField
def rbFactorP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) [Fact (Irreducible (resFieldP inp i).poly)] : RBOut :=
  let F := Risch.AlgC.F2.factorSystemNF
  let S₀ := Risch.GC.K.irrQZ
  let P := resFieldP inp i
  let CK := inp.C.baseChange (NF P)
  let r := resDivPK F S₀ inp i 0
  let ds : List (ℕ × Mults) := r.2.2.map fun Δ => (scaleOf Δ, divMults (scaleOf Δ) Δ)
  if ds.any (fun gd => degWK r.2.1 gd.2 != 0) then .notPrin
  else
    let R := primeRBP F P S₀ inp hC
    let Nks := ds.map fun gd => ordRedP R CK r.2.1 gd.2 (ordFuelP R.p CK.n)
    if Nks.all Option.isSome then
      let N := (Nks.map (·.getD 1)).foldl Nat.lcm 1
      let prec := (ds.map fun gd => precNPK F P S₀ inp (Mults.smul (N : ℤ) gd.2)).foldl max 0
      let s' := supportPK F P S₀ inp prec
      let us := ds.map fun gd =>
        (prinOfP CK s' (Mults.smul (N : ℤ) gd.2)).map fun pc => aeltOfK pc.u (piPow (s'.fins.map (·.π)) pc.aexp)
      if us.all Option.isSome then .ok r.1 N (ds.map (·.1)) (us.map (·.getD default)) else .notPrin
    else .noOrder

def rbAtP (inp : AlgInput) (hC : ClassP inp.C) (i : ℕ) : RBOut :=
  if hc : 2 ≤ ((resFactorsP inp).getD i 0).natDegree ∧
      checkIrrZ ((resFactorsP inp).getD i 0) (zcertOf ((resFactorsP inp).getD i 0)) = true then
    haveI := factResFieldP inp i hc.1 hc.2
    rbFactorP inp hC i
  else if ((resFactorsP inp).getD i 0).natDegree ≤ 1 then .ok 1 1 [] [] else .noOrder

def logBlocksP (inp : AlgInput) (cs : List (List PQ)) (ms Ns : List ℕ) (gs : List (List ℕ))
    (us : List (List AElt)) : List (PQ × List (PQ × AElt)) :=
  (List.range (resFactorsP inp).length).filterMap fun i =>
    if 2 ≤ ((resFactorsP inp).getD i 0).natDegree then
      some ((resFactorsP inp).getD i 0, logEntries ((resFactorsP inp).getD i 0).natDegree (cs.getD i [])
        (ms.getD i 1) (Ns.getD i 1) (gs.getD i []) (us.getD i []))
    else none

def rbBranchP (inp : AlgInput) (hC : ClassP inp.C) : AlgResult2 inp :=
  match psiOf Risch.AlgC.F2.factorSystemNF (resFactorsP inp) with
  | none => .refused .outOfScope
  | some cs =>
    let outs := (List.range (resFactorsP inp).length).map (rbAtP inp hC)
    if outs.any RBOut.isNoOrder then .refused .outOfScope
    else if outs.any RBOut.isNotPrin then .notElementary
    else
      let lb := logBlocksP inp cs (outs.map RBOut.mOf) (outs.map RBOut.NOf) (outs.map RBOut.gsOf)
        (outs.map RBOut.usOf)
      match P5.residueFreeP (M1.remIn inp (bReduce (remBlocksP inp lb))) with
      | .integral a => .integral ⟨a.v, a.blocks ++ lb⟩
      | .notElementary => .notElementary
      | .refused why => .refused why

def integrateM4 (inp : AlgInput) : AlgResult2 inp :=
  if classPB inp.C && inp.den != 0 && P4.resZeroP inp then P5.residueFreeP inp
  else if h : (classPB inp.C && inp.den != 0 && P4.resRatP inp) = true then
    ratBranchP Risch.AlgC.F2.factorSystemNF Risch.GC.K.irrQZ inp ((guard2_iff inp).1 h).1
  else if h : (classPB inp.C && inp.den != 0) = true then
    rbBranchP inp ((classPB_iff inp.C).1 (by simp only [Bool.and_eq_true] at h; exact h.1))
  else Risch.AlgC.M3.integrateM3 inp

end F_RbBranchP

-- P8/RbBranchTotP.lean
section F_RbBranchTotP
open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField
theorem rbBranchP_ne_refused (inp : AlgInput) (hC : ClassP inp.C) (why : AlgRefuse) : rbBranchP inp hC ≠ .refused why := by
  sorry

end F_RbBranchTotP

-- P8/RbBranchSoundP.lean
section F_RbBranchSoundP
open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6
  Risch.AlgC.M4.P7 Risch.NumField
open scoped Differential
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
  [CharZero L]
section Tail
variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)]
end Tail
section Branch
theorem rbBranchP_holds (inp : AlgInput) (hC : ClassP inp.C) (hd : inp.den ≠ 0)
    (hnl : ∃ Ri ∈ resFactorsP inp, 2 ≤ Ri.natDegree) (R : AlgReal inp Ck L) : (rbBranchP inp hC).Holds R := by
  sorry

end Branch
end F_RbBranchSoundP

-- P8/CompleteM4.lean
section F_CompleteM4
open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P7
local notation "tp" => CompPoly.CPolynomial.toPoly
theorem completeOn_M4 : CompleteOn2 S4 integrateM4 := by
  sorry

end F_CompleteM4
```

**The pin check.** `python3 ~/scratch/adr62/lean/gen_p8.py > P8Statements.lean`, compiled against the branch,
passes (rc 0, 42 checks): 24 definitions by `pin_def`, and 9 theorems by `#same_type` and `#same_binders`.

The negative control, `~/scratch/adr62/lean/test_p8_statements.py`, printed `test_p8_statements: 51 of 51 cases ok`
(exit 0):
- the honest block and a whitespace-only change pass;
- 49 perturbations fail, by an elaboration or pin error, never a parse error. They cover every pinned definition and
  statement.

One finding: a first perturbation, `GoodPrimeK`'s support at precision `1` for `0`, passed. It is genuinely
equivalent. `precP e N = max N (e + 1)` and every `e ≥ 1`, so `supportPK … 0` and `supportPK … 1` are definitionally
equal. It was replaced by dropping the realizing `σ`, which fails.

**Mutation table (checklist item 8), first part.** It covers the pieces the current tests reach: D1, D3, D7, and
`rbAtP`'s linear case.

Command: `python3 scripts/mutate_common.py ~/scratch/adr62/p8/mutants.json --root ~/scratch/wt-adr62
--memory-max 16384 --strict-listings`, exit 0. The draft is the 12 library modules from `ResDivPK` to `RbBranchP`
(rule 10), with their 57 theorems `sorry`'d. The tests are `Adr62P8RemB` and `Adr62P8ResDiv`. BASE is clean (20 s,
6.5 GB). The summary: 15 caught, 2 equivalent, no unexplained survivors.

| mutant | result |
|---|---|
| M1 `resPolyP`: `R∞` dropped | caught (4) |
| M2 `resFactorsP`: not made monic | equivalent: `factorQ`'s factors are already monic (`factorQ_spec`) |
| M3 `resPolyFinP`: `e_w` dropped | caught (2) |
| M4 `resPolyInfP`: `ys` index 1 | caught (1) |
| M5 `resDivPK`: scale `+ 1` | caught (1) |
| M6, M7 `resDivPK`: coordinate `0` at ∞ / finite | caught (1, 1) |
| M8 `mulMatZ`: `i, j` swapped | equivalent: `mcPowP`'s entry `(i, j)` is `yreduce (y^{i+j})`, symmetric |
| M9 `ldyZ`: factor `k + 1` dropped | caught (1) |
| M10, M11 `derZ`: `D_y` / `y`-part dropped | caught (4, 2) |
| M12 `pCoordsZ`: row `0` | caught (2) |
| M13–M15 `ldTrP`: adjugate transposed, `S` dropped, `D_y` dropped | caught (2, 6, 6) |
| M16 `ldTermsP`: D-term sign | caught (2) |
| M17 `rbAtP`: linear factor `notPrin` | caught (2) |

A first run had three survivors. M2 and M8 are the equivalent ones above. M3 was a real gap: no finite place of the
kept example is ramified. `Adr62P8ResDiv` now checks `resPolyFinP` on a hand place with `e = 3`.

`rbFactorP`'s, `rbBranchP`'s, `remBlocksP`'s and `integrateM4`'s own mutants need an end-to-end run of the R-B path,
which waits on the kept example's speed (§2.29.17).

#### 2.29.19 The kept example end to end: where the time goes, and a proposal (2026-12-12)

**Stage profile of `rbFactorP`** on the kept example, factor `i = 2` (the quadratic), under the gate lock. The run hit
its 50-minute limit while building `supportPK`.

| stage | result | time |
|---|---|---|
| `resFactorsP` | degrees `[1, 1, 2, 1]` | 0.1 s |
| `resDivPK … 0` | `m = 3`, 2 coordinates | 1.6 s |
| `primeRBP` | `p = 13` | 2.0 s |
| `ordRedP`, coordinate 0 | order **21** | **1,672 s** |
| `ordRedP`, coordinate 1 | order 3 | 0.03 s |
| `precNPK` | `N = 21`: precisions 360, 47, so `prec = 360` | — |
| `supportPK 360` | not finished in the remaining ~20 min | > 1,200 s |

**The order search per step** (coordinate 0, after §2.29.17's `@[csimp]`):

| `N` | system | build | kernel |
|---|---|---|---|
| 7 | 147 × 147 | 4.6 s | 6.9 s |
| 14 | 294 × 294 | 33 s | 54 s |
| 21 | 441 × 441 | 104 s | 187 s |

The order is 21, the largest possible (`#E(F₁₃) = 21`), so all 21 steps run.

**`kernelArr`: one inverse per pivot** (`@[csimp] kernelArr_eq_I`, `Risch/Linear/Arr.lean`). The signed recursion
divides by the pivot once per matrix entry (`c i = M (p.succAbove i) 0 / M p 0` inside the entry function), and once
per back-substitution. `kernelArrI` inverts the pivot once per level and computes the row factors once per row. It is
proved equal by the same recursion as `kernelArr_eq` (`div_eq_mul_inv`), and the output is identical on random
matrices over `F₁₃`: 10.2 → 4.3 s at 150 × 160, 75 → 31 s at 300 × 310, 169 → 36 s at 441 × 441. Per the lead's
overnight rule, this `@[csimp]` counts as signed off.

Built and checked on the kept example (commit 57af522e; full `lake build` green, 6081 jobs; axioms `propext`,
`Classical.choice`, `Quot.sound`). `ordRedP` on factor 2, under the gate lock
(`~/scratch/adr62/p8/prof/ordfull.lean`): coordinate 0 gives `some 21` in **857 s** (was 1,672 s), and coordinate 1
gives `some 3` in 0.03 s. These are the same answers as before. `Test/Adr62P8RemB.lean` (12 s, 4.9 GB) and
`Test/Adr62P8ResDiv.lean` (18 s, 5.9 GB) pass unchanged. The P7 tests also pass unchanged (not under the lock): `PrimeP` 4.2 s, `RemP` 4.3 s, `Run` 27 s (was 41 s), `RunExt`
29 s (was 45 s), `RunTors` 114 s (was 169 s), each at 4.9–5.9 GB.

**The remaining cost is `ZMod p` arithmetic.** All of this is evaluated by `#eval`, interpreted. Measured on 10⁷
iterations:
- a `ZMod 13` multiply-add takes 6.2 µs, against 0.33 µs for the same `Nat` arithmetic with `% 13` (19×);
- a `ZMod 13` inverse takes 7.6 µs.

`ZMod`'s ring structure is defined by a `match` on the modulus, and every operation goes through it. The order
search's rows and kernel are over `ZMod p`, so most of their remaining time is this overhead, not the algorithm.

**Proposal (amended bodies, for decision).** The order search cannot reach the kept example through `@[csimp]` on the
current bodies alone. Two changes would.

1. **A fast prime field for the order search** (P6-D: `ordRedP`/`ordSearchP`'s arithmetic). Run the rows and the
   kernel over `FP p`, a type of residues `< p` with `Nat` arithmetic and the inverse by Fermat, with a proved
   `Field` structure and a ring isomorphism to `ZMod p`. The answer (the least `N` with a solvable system) is
   transported along the isomorphism. Expected gain: about 19× on top of `kernelArrI`.

   This could be a `@[csimp]`, but its proof needs the elimination to commute with a ring isomorphism (the pivot
   search reads `≠ 0`, preserved by any isomorphism). That is a few hundred lines, so I bring it as a proposal rather
   than build it overnight. An amended body (the signed `ordSearchP` stated over `FP p`) has the same cost and a
   simpler proof.
2. **The precision.** `precNPK` (P8-D4, signed) grows with `N·|Δ|`. At `N = 21` it asks for 360 series terms over
   `Kᵢ` at every place, and `supportPK 360` alone exceeds 20 minutes. A tighter bound would need its own soundness
   proof (P8-S2), so it is a signed-text change.

**Growth with the precision** (factor 2 of the kept example, under the gate lock, a 50-minute limit;
`~/scratch/adr62/p8/prof/prec.lean`):

| call | result | time |
|---|---|---|
| `supportPK 47` | 47 terms at each of the 4 finite and 3 infinite places | 9.8 s |
| `prinOfP`, coordinate 0, `N = 3`, precision 47 | `none` (its order is 21) | 152 s |
| `prinOfP`, coordinate 1, `N = 3`, precision 47 | `some` (its order is 3) | 15 s |
| `supportPK 120` | 120 terms at each place | 105 s |
| `prinOfP`, coordinate 0, `N = 21`, precision 120 | not finished | > 40 min (stopped by the limit, rc 124) |

`supportPK` grows about as precision^2.5 (47 → 120: 10.7×), which predicts about 27 minutes at precision 360.
`prinOfP` at `N = 21` did not finish even at a third of the precision `precNPK` asks for. **So the kept example's
R-B path stays out of reach of `#eval` even with a fast order search:** after `ordRedP`, `rbFactorP` still needs
`supportPK 360` (about half an hour) and `prinOfP` at `N = 21` and precision 360 (hours, by the precision-120 run).
Point 2 is therefore the larger of the two, and neither is a `@[csimp]` on the signed bodies.

**Status of the proofs.** P8-S4, S5 and T2 do not depend on any of this: they are proved (§2.29.17).

#### 2.29.20 End-to-end tests of the R-B path, and mutation table part 2 (2026-12-12)

The kept example cannot run (§2.29.19), so the end-to-end tests (checklist item 5) use inputs found by a short search.
Each was profiled under the gate lock first (`~/scratch/adr62/p8/cand/`, `~/scratch/adr62/p8/prof/stages2.lean`).

| input | curve | path | answer | time (profile) |
|---|---|---|---|---|
| `dx/(x² − 2)` | `x³ + y³ = 7` | factor `z² − 1/8`; `p = 17`; `N = 1`; precision 8; `prinOfP` some | integral, one block | 17 s |
| the same `+ dx/y²` | `x³ + y³ = 7` | as above; P5 on the remainder | notElementary | — |
| `y dx/x` | `x³ + y³ = 8` | factor `z² + 2z + 4` (the flexes); `p = 7`; `N = 3`; precision 15 | integral, one block | 18 s |
| `y dx/(x − 1)` | `x³ + y³ = 9` | factors `z² + z + 1`, `z² + 2z + 4`; `p = 7`; `N = 1`; `prinOfP` none | notElementary | 22 s |

Rejected candidates: `y`, `x + y`, `1 + y`, `y²` and `y − 1` over `x² − 2` on `x³ + y³ = 7`. Each has a residue factor
of degree 6 (`y` at the places over `±√2`), and none finished within 10 minutes. Their quadratic factors were all
principal at `N = 3`.

The fourth input reaches `rbFactorP`'s `prinOfP = none` exit, which P7 listed as a known gap for the rational path
(the Fermat cubic has rank 0). `(1, 2)` has infinite order on `x³ + y³ = 9`, and the divisor `(1, 2ω) − (1, 2ω²)`
reduces to order 1 at `p = 7` without being principal.

**Tests** (be024ab8): `Test/Adr62P8Rb.lean` holds the first two inputs and the degree test forced on the computed
support (honest degrees `[0, 0]`; with one multiplicity at infinity raised, both nonzero). It takes 72 s at 5.6 GB.
`Test/Adr62P8RbTors.lean` holds the last two and takes 89 s at 5.6 GB. Pinned values: the factors, `rbAtP`'s
`N`, `m` and scales, `notPrin` per factor, and the blocks' factors and coefficients. Each heavy value is computed
once, inside one `#guard`; the first version recomputed them per guard and took 259 s.

**Mutation table, part 2 (checklist item 8).** It covers D4's `precNPK` and D6: `rbFactorP`, `rbBranchP` and
`logBlocksP`.

Command: `scripts/heavy_run.sh python3 scripts/mutate_common.py ~/scratch/adr62/p8/mutants2.json --root
~/scratch/wt-adr62 --memory-max 16384 --strict-listings`, exit 0. The tests are part 1's two plus
`Adr62P8Rb` and `Adr62P8RbTors`.

The draft is part 1's 12 modules plus the 14 proof modules from `ResDivPKSpec` to `RbBranchSoundP` (rule 10), 26 in
all. All 147 of their theorems are `sorry`'d. The proof modules are included so that the `required` listings can
name their statements. BASE is clean (176 s, 6.4 GB).

| mutant | result |
|---|---|
| M18 `rbFactorP`: degree test removed | required by `rbFactorP_ne_noOrder` (S5) |
| M19 `rbFactorP`: `N` the product, not the lcm | caught (2) |
| M20 `rbFactorP`: precision the min | caught (4) |
| M21 `rbFactorP`: no order gives `notPrin` | required by `rbFactorP_notPrin` (S4) |
| M22 `rbFactorP`: `prinOfP = none` gives `noOrder` | caught (2) |
| M23 `rbFactorP`: `prinOfP` without `N` | caught (2) |
| M24 `rbFactorP`: scales dropped | caught (2) |
| M25 `rbFactorP`: the `π`-power dropped from `u` | caught (2) |
| M26 `rbBranchP`: `noOrder` check removed | required by `rbBranchP_holds` (S4) |
| M27 `rbBranchP`: `notPrin` refused | caught (1) |
| M28 `rbBranchP`: log blocks dropped | caught (2) |
| M29 `rbBranchP`: remainder of no blocks | caught (2) |
| M30 `logBlocksP`: linear factors too | caught (3) |
| M31 `precNPK`: infinite bound dropped | required by `precPP_supportPK` (S2) |

Summary: 10 caught, 4 required by a statement, no unexplained survivors.

**The required listings were checked at once (rule 7's debt).** Each mutant was applied to the library and
`lake build Risch.AlgC.M4.P8.CompleteM4` was run (`~/scratch/adr62/p8/req_check.py`).
- M18 breaks `rbFactorP_ne_noOrder` (RbBranchTotP.lean:89, the step that derives `degWK = 0` for
  `ordRedP_complete`).
- M21 breaks `rbFactorP_notPrin` (RbOutP.lean:104).
- M26 breaks `rbBranchP_holds` (RbBranchSoundP.lean:232, the step that reads `isNoOrder = false` per factor).
- M31 breaks `precPP_supportPK` (PrecNPK.lean:248, `omega`).

The first versions of M18 and M26 replaced the whole `if`. They broke `rewrite`s by shape alone, so both were
redone keeping the shape (`… && false` inside the predicate); the breaks above are from the redone versions. The
first M19 (`(· * ·)`, then an unannotated `fun`) did not elaborate: `N` was inferred as `ℤ`. The final one is
`fun a b : ℕ => a * b`.

No test reaches M18, M21 or M26 on a real input. The degree is zero on any honest divisor (the forced test checks the
degree function itself). `ordRedP` always finds an order on class P (S5). And so `noOrder` never occurs.
#### 2.29.21 The class P corpus (2026-12-12)

The plan's corpus (§2.29.2 item 10): 20 inputs on the cubics `x³ + y³ = c` (c = 1, 3, 7, 8, 9) and the quartics
`x⁴ + y⁴ = 1, 2`, on every path. One `#eval` ran under the gate lock with a 50-minute limit
(`~/scratch/adr62/p8/corpus/corpus.lean`, rc 0). The curve `C1 : y³ + x³ − 1` is the Fermat cubic, and `Q1` is the
Fermat quartic. The path is the branch `integrateM4` takes.

| input | class P | path | answer | time |
|---|---|---|---|---|
| `C1 (x+y)'/(x+y)` | true | P7 | integral 1 | 2.4 s |
| `C1 (1/3)(y-1)'/(y-1)` | true | P7 | integral 1 | 7.3 s |
| `C1 g + dx/y^2` | true | P7 | notElementary | 4.1 s |
| `C1 (xy)'` | true | P5 | integral 0 | 1.1 s |
| `C1 dx/y^2` | true | P5 | notElementary | 0.3 s |
| `C1 y dx/x` | true | P8 | integral 1 | 18.0 s |
| `C1 dx/(x^2+x+1)` | true | P8 | integral 1 | 9.0 s |
| `C3 (x+y)'/(x+y)` | true | P7 | integral 1 | 2.8 s |
| `C7 dx/(x^2-2)` | true | P8 | integral 1 | 17.2 s |
| `C7 dx/(x^2-2) + dx/y^2` | true | P8 | notElementary | 23.8 s |
| `C7 dx/(x^2+1)` | true | P8 | integral 1 | 16.2 s |
| `C7 x dx/(x^2-3)` | true | P7 | integral 1 | 2.3 s |
| `C7 dx/(x^3-2)` | true | P8 | integral 1 | 441.4 s |
| `C8 y dx/x` | true | P8 | integral 1 | 18.1 s |
| `C9 y dx/(x-1)` | true | P8 | notElementary | 22.0 s |
| `Q1 (x+y)'/(x+y)` | true | P7 | integral 1 | 272.6 s |
| `Q1 y dx/x` | true | P8 | integral 1 | 425.4 s |
| `Q1 dx/(x^2-2)` | true | P8 | integral 1 | 207.6 s |
| `Q2 dx/(x^2+1)` | true | P8 | integral 1 | 41.7 s |
| `N2 dx/x on y^2 = x` | false | M3 | refused | 0.0 s |

**Reading.**
- **No class P input is refused**, as S5 and T2 require. The answers agree with what is known of these integrands:
  - integrands in `x` alone are elementary;
  - `y dx/x` is elementary on `C1`, `C8` and `Q1`: the non-rational places over `x = 0` differ by torsion (flexes on
    the cubics);
  - `y dx/(x − 1)` on `C9` is not (§2.29.20);
  - `dx/y²` is of the first kind.
- **Time.** Fifteen entries take under 45 s. The cubic residue factor (`dx/(x³ − 2)` on `C7`, 441 s) and the
  quartic `Q1` (208–425 s, including P7's path at 273 s) are slow. Both have places of larger degree over the residue
  field, so `resDivPK` and `primeRBP` work over larger extensions. Profiling them is a follow-up; it does not
  block P8.
- **Guards in `Test/`.** The four end-to-end R-B inputs are in `Adr62P8Rb` and `Adr62P8RbTors` (72 s and 89 s),
  which `run_tests.py`'s default 300 s limit bounds. No `BUDGET` entry is needed. The slow entries stay out of `Test/`.

#### 2.29.22 Sign-off of S4, S5 and T2, and the §2.17 anchor (2026-12-12)

**The lead (2026-12-12), verbatim:**

> S4, S5 and T2 signed off on one condition: T2 must be exactly the
> §2.17 text (completeOn_M4 : CompleteOn2 S4 integrateM4, S4 cumulative),
> pinned against that original text. Then preflight and gate adr62-m4.
> §2.29.19 deferred to a follow-up phase after the gate: scope both
> options (fast prime field; tighter precision bound), preferring
> @[csimp] proved-equal changes; the bound change comes with its own
> sign-off. Also profile the five slow corpus entries then.

**The condition holds, and is now pinned.** §2.29.18's pin check took T2's text from §2.29.18's block, which
`make_block.py` extracts from the library, so it did not check against §2.17. `gen_p8.py` now also reads §2.17
itself:
- It collects every backticked `completeOn_M4 : …` and `S4 inp := …` in §2.17 and requires one distinct text of
  each. §2.17 has T2 three times, all `CompleteOn2 S4 integrateM4`, and `S4` once,
  `S3 inp ∨ (ClassP inp.C ∧ inp.den ≠ 0)`.
- It emits `S4_217` from §2.17's `S4` text and pins it to the library's `Risch.AlgC.M4.S4` by `pin_def`.
- It emits `completeOn_M4_217` from §2.17's T2 text over `S4_217`, proves it by the library's `completeOn_M4`, and
  checks it by `#same_type` and `#same_binders`.
- A `#guard` checks that §2.29.18's T2 text equals §2.17's.

The check passes (rc 0, 46 checks: §2.29.18's 42 plus these 4).

Negative controls (`test_p8_statements.py`): the 51 earlier cases plus 6 on §2.17's own text. Each of the
following must fail:
- `S4` made non-cumulative;
- `S4` without `inp.den ≠ 0`;
- `S4` with `∧` for `∨`;
- one of T2's three occurrences changed to `S3`;
- all three changed to `Risch.AlgC.M3.S3`.

A whitespace-only change (rewrapping `S4`'s line) must pass. Result: **57 of 57 cases ok, exit 0** (`~/scratch/adr62/lean/test_p8_statements.log`).

**Deferred (lead):** §2.29.19's two options are scoped in a follow-up phase after the gate, preferring `@[csimp]`
changes proved equal to the signed bodies. A precision-bound change comes with its own sign-off. The five slow
corpus entries (§2.29.21) are profiled then.

#### 2.29.23 Follow-up phase: scoping §2.29.19's two options and the slow corpus entries (2026-12-12; measurements only, no code)

**The lead (2026-12-12):** "§2.29.19 deferred to a follow-up phase after the gate: scope both options (fast prime
field; tighter precision bound), preferring @[csimp] proved-equal changes; the bound change comes with its own
sign-off. Also profile the five slow corpus entries then."

Done after the P8 gate (merge `dc808c5`, record `e1cc4f2f`), on branch `adr62-fast` (main at that merge). Every timing
ran under `flock ~/scratch/ci-local/lock timeout N`, through `scripts/heavy_run.sh --light scripts/capped.sh`. The probe
files and logs are in `~/scratch/adr62/p9scope/bench/`.

**Result in one line.** Field arithmetic is not where the time goes. The time goes to five computations that repeat
work or read lists by index. Each has a `@[csimp]` replacement that can be proved equal to the signed definition. The
precision bound is a smaller, separate gain.

**1. Option 1, the fast prime field: measured, not worth doing alone.**

- `zmod.lean` times 2·10⁶ steps of `a ↦ a·3 + 5` at p = 13:
  - Nat with `%`: 0.70 s;
  - `ZMod p` through a generic `CommRing` instance: 2.2 s;
  - `ZMod p` used at its concrete type: 4.6 s (the instance is rebuilt per step);
  - a field `/`: 23.9 s (one gcd inverse per division).
- `fp.lean` times `kernelArr` (that is, `kernelArrI`, through the csimp) on full-rank n×(n+1) matrices. Its
  comparison type is a Nat-backed prime field whose proofs are `sorry` (scratch only, run with `#eval!`):

| n | `ZMod p` | Nat-backed |
|---|---|---|
| 100 | 0.91 s | 0.89 s |
| 200 | 6.6 s | 5.0 s |

  At 200 that is about 2 µs per entry update, spent on closures and rebuilding arrays.
- So a fast field speeds up the order search's kernel by at most about 25%. It does nothing for the row building or
  for `prinOfP`, where the time is (items 3 and 4).

**2. Option 2, the precision bound: measured.**

`prec2.lean` compares `precNPK` with `precPP`'s exact threshold on the kept example. The exact threshold is the
least L that satisfies every finite inequality `c·e + m < L`, `c·e + e ≤ L` and every inequality at infinity
`M − deg δ + m_w < L`, all read off the N = 0 skeleton.

| N | `precNPK` (first coordinate / second) | exact (first / second) |
|---|---|---|
| 1 | 20 / 8 | 12 / 4 |
| 3 | 54 / 11 | 34 / 7 |
| 7 | 122 / 19 | 78 / 15 |
| 21 | 360 / 47 | 232 / 43 |

The overshoot has two causes: `precNPK` adds the finite and infinite bounds instead of taking their maximum, and
its infinite term adds deg δ where `precPP` subtracts it. Measured effect:
- `supportPK` grows faster than linearly with precision: 4.2 s at 34, 12.5 s at 54, 32.4 s at 78 (earlier
  §2.29.19: 9.8 s at 47, 105 s at 120);
- `prinOfP`'s columns grow about linearly here: 105 s at 34 against 170 s at 54, at N = 3.

The proposal: P8-D4's body becomes the exact threshold above. Then P8-S2 (`precPP_supportPK`) holds almost by
construction. This changes signed text, so **it needs its own sign-off**. It saves roughly 1.5× in precision, which
is worth up to about 3× on `supportPK`. Alone, it does not bring the kept example within reach.

**3. The order search's rows (`rows.lean`, kept example, by place).**

At N = 21 the rows take about 105 s, nearly all of it at the two places at infinity:

| place | c | branch | columns |
|---|---|---|---|
| finite | 63 | 1.5 s | 3.0 s |
| infinity | 231 | 52.8 s | 23.6 s |
| infinity | 147 | 14.2 s | 9.8 s |

- (a) `hList`, the Hensel branch, re-evaluates all of `oEvalF` at every step, so it is O(c³). An incremental
  version keeps the truncated powers Z², Z³ and updates them one coefficient at a time: O(c²).
- (b) `colsP` multiplies dense series of length c, although X = α + t has two terms. Multiplying each column by X
  in turn, with a product that skips zero coefficients, is O(c) per column.

Both are `@[csimp]` replacements proved equal, like §2.29.17's `oCompX`/`oEvalF`/`colsP` ones.

**4. `prinOfP` (`prin.lean`, kept example, by stage).** The condition columns are about 98% of its time.

| N | precision | unknowns | finite columns | columns at infinity | kernel over `NF P` |
|---|---|---|---|---|---|
| 3 | 34 | 63 | 63.9 s | 40.6 s | 1.7 s |
| 3 | 54 | 63 | 104.6 s | 65.6 s | 1.7 s |
| 7 | 78 | 147 | 642 s | 387 s | 27.4 s |

At N = 7 that is 4.4 s per unknown. Extrapolated to N = 21 at precision 232, the columns take hours and the
441×441 kernel about 12 minutes. The causes, all in `Risch/GC`, which has no csimp yet:

- (c) `smul'` reads its inputs with `lget` (that is, `List.getD`) inside its double loop, so a product costs O(T³)
  instead of O(T²). Reading through arrays fixes it, as `oMulF` does for `oMul`.
- (d) `sevalQ` evaluates by Horner with x(t) = α + c·tᵉ as a dense series. A product that skips zeros fixes it.
- (e) `condVecK` calls `elemSeries` once per unknown, so the place's y-powers and the series of `denExcept` are
  rebuilt for every column. The fix is a `@[csimp]` on `prinOfP`'s column list: each place's series computed once,
  then each monomial's column. It is proved equal because `CPolynomial` is canonical, so ring identities give equal
  values.

**5. The five slow corpus entries (`prof5.lean`, `rbBranchP`/`ratBranchP` traced stage by stage).**

| entry | path | total | main stages |
|---|---|---|---|
| Q1 y dx/x | P8 | 426 s | `primeRBP` 340 s (p = 113); `bReduce` 40 s |
| C7 dx/(x³−2) | P8 | 434 s | `resDivPK` 95 s; `primeRBP` 66 s (p = 11); `supportPK` 62 s at precision 9 (cubic field) |
| Q1 (x+y)′/(x+y) | P7 | 227 s | `resDivP` 126 s; `primeRatP` 22 s |
| Q1 dx/(x²−2) | P8 | 206 s | `primeRBP` 147 s (p = 23) |
| Q2 dx/(x²+1) | P8 | 41 s | `prinOfP` 2 × 7 s; `resDivPK` 6 s |

In all five, `ordRedP` takes at most 69 ms and `prinOfP` at most 15 s per coordinate (N ≤ 4).

- (f) **The prime search.** `primeP` is `D.find (Nat.find hex) 1`, and `primeRBP`'s branch (B) has the same shape.
  So `Nat.find` runs over the bound B = 0, 1, 2, …, and tests `D.find B 1`, the least degree-one prime above B. Every B
  between two consecutive candidates tests the same prime again: reaching p = 113 takes 113 runs of the tests, for at
  most 29 distinct primes. For `degOnePrimeNF`, `find B'` equals `find B` whenever B ≤ B′ < `(find B).p`. So a
  `@[csimp]` that jumps straight to the next candidate gives the same `Nat.find` value. Expected: 340 s → about
  45–60 s on Q1 y dx/x.
- `resDivPK`/`resDivP` (95 s and 126 s) and `supportPK` over the cubic field (62 s at precision 9) have not been
  broken down further. They are probably the same `smul'`/`sevalQ` costs as (c) and (d) in the place witnesses, to be
  confirmed by re-measuring after (c) and (d).

**Proposed order (each a `@[csimp]` proved equal to the signed definition, no signed text changed; each followed by
the timing re-run).**

1. (f), the prime search: the corpus entries, small proof.
2. (c) and (d), `smul'` and `sevalQ`: affects every place computation (support, residue divisor, `prinOfP`).
3. (e), the column cache in `prinOfP`.
4. (a) and (b), the order search's rows.
5. Then re-measure the kept example. Item 2's precision change goes to the lead separately, with its own sign-off,
   if the example still needs it.

Option 1's fast field comes last, and only if the kernel is then what remains.

#### 2.29.24 Follow-up phase: the `@[csimp]` changes, built and re-measured (2026-12-12)

**The lead (2026-12-12):** "Milestone 4 complete; well done. Build the @[csimp] changes in order: (f) prime search,
(c)+(d) series code, (e) prinOfP's condition columns, (a)+(b) order-search rows; each proved equal to the signed body,
with the usual full-output comparison before merging. Then re-measure the five slow entries and the kept example.
Propose the P8-D4 precision change only after that, if still needed. Option 1 (fast prime field) dropped."

All six are on branch `adr62-fast`, one commit each. No signed text changed: each is a `@[csimp]` lemma `@f = @fF`, so it
replaces compiled code only. Every lemma depends only on `propext`, `Classical.choice` and `Quot.sound`, as do
`hList_eq_Y` and the helpers (`#print axioms`).

| item | commit | replaced | how | equality |
|---|---|---|---|---|
| (f) | `512a73ee` | `primeExtP`, `primeRatP`, `primeRBP` | `jumpFind`: from bound B, jump straight to `(D.find B 1).p` when the tests fail (`PrimeJump.lean`) | `jumpFind_eq` (`= Nat.find hex`) for every *stepwise* system: `find` constant on `B ≤ B′ < (find B).p`; `stepwise_NF`, `stepwise_Q` |
| (c)+(d) | `6e906500` | `smul'`, `sadd` (`Risch/GC/Places/Defs.lean`) | arrays instead of `lget`; zero products skipped | `smul'_eq_F`, `sadd_eq_F` |
| (e) | `7796ecbc` | `prinOfP` | `x(t)` and `y`'s powers computed once per place (`PlCacheP`), not per unknown; the denominator series, never read, dropped | `prinOfP_eq_F`, via `condAllK_eq_C`, `condInfP_eq_C`, `condVecCP_eq` |
| (b) | `6e37bdc3` | `oMulF` (M1, the compiled `oMul`) | sum over `b`'s indices only (`min(i+1, b.length)` terms, reflected), zero products skipped: `x = ᾱ + t` has two terms | `oMul_eq_oMulF` re-proved |
| (a) | `38aed1b3` | `branchP` | the y-branch (`e = 1`) by `hListY`: the powers of `Z` kept column by column, column `i` added twice (`Zᵢ = 0`, then the new `Zᵢ`): `O(c²)` per power instead of `O(c³)`; `e > 1` keeps `hList` | `branchP_eq_F` from `hList_eq_Y`, through the coefficient model `mulC`/`powC`/`compC`/`evalC` (the `i`-th coefficient depends only on coefficients `≤ i`, not on the truncation) |

**Full-output comparison.** `dump_old.lean`/`dump_new.lean` print `integrateM4`'s full answer for the 20 corpus inputs
of §2.29.21 (answer, path, complete witness). The pre-change build (main at `dc808c5`) and the branch give
byte-identical files: after (f)+(c)+(d) (`dump_new.log`) and after all six (`dump_new2.log`); `cmp` silent both times.

**Re-measured** (under `flock ~/scratch/ci-local/lock timeout N`; probes and logs in `~/scratch/adr62/p9scope/bench/`).

The five slow corpus entries (`prof5.lean`; before = §2.29.23 item 5):

| entry | total before → after | main change |
|---|---|---|
| Q1 y dx/x | 426 s → 120 s | `primeRBP` 340 s → 43 s (p = 113) |
| Q1 dx/(x²−2) | 206 s → 71 s | `primeRBP` 147 s → 25 s (p = 23) |
| Q2 dx/(x²+1) | 41 s → 36 s | — |
| Q1 (x+y)′/(x+y) | 227 s → 230 s | unchanged: `resDivP` 126 → 129 s, `primeRatP` 22 s |
| C7 dx/(x³−2) | 434 s → 437 s | unchanged: `resDivPK` 95 → 109 s, `primeRBP` 66 → 64 s, `supportPK` 62 → 63 s |

So (c)+(d) did not touch `resDivP`/`resDivPK`/`supportPK`: §2.29.23's guess that they were `smul'`/`sevalQ` costs was
wrong. Their cost is elsewhere and has not been broken down.

The kept example (x³ + y³ = 7, `inpB`, factor 2):

- the order search's rows (`rows.lean`), N = 21:

| place | c | branch before → after | columns before → after |
|---|---|---|---|
| finite | 63 | 1.5 s → 0.06 s | 3.0 s → 1.8 s |
| infinity | 231 | 52.8 s → 0.49 s | 23.6 s → 10.2 s |
| infinity | 147 | 14.2 s → 0.20 s | 9.8 s → 4.2 s |

  about 105 s → 17 s in all.
- `supportPK` (`supAB.lean`, old and new build alternating, twice each): precision 54: 12.5/12.6 s → 11.2/11.3 s;
  precision 78: 32.3/32.4 s → 52.1/28.9 s (load average 1–5 during the runs). No change beyond noise.
- `prinOfP`'s columns (`prin2.lean`, N = 3, 63 unknowns): precision 34: finite 63.9 s → 47.2 s, infinity 40.6 s →
  31.4 s; precision 54: 104.6 s → 74.2 s, 65.6 s → 50.5 s. About 1.35× faster.
  N = 7 (precision 78, 147 unknowns; `prin7old.lean`/`prin7new.lean`, old and new build back to back): finite 648 s → 521 s,
  infinity 390 s → 356 s, kernel 27 s both. About 1.2×. (A first N = 7 run of `prin2.lean` gave 2,158 s and 871 s, with
  the unchanged kernel at 45 s instead of 27 s; it ran under load and is discarded.)

**Where the kept example stands.** The order search is no longer the problem (17 s at N = 21). `prinOfP`'s columns are:
each unknown xˡyᵏ still costs a Horner evaluation of xˡ in `x(t)` (l steps of a T-term product) and one dense T×T
product with `yᵏ`, over the residue field `NF P`. At N = 21 that is 441 unknowns at precision `precNPK` = 360 (exact
threshold 232, §2.29.23 item 2).

So the six changes, as ordered, do not bring the kept example within reach. At N = 21 its columns would still take
hours, at either precision. P8-D4's exact threshold is still worth having (≈ 1.5× shorter series, ≈ 2× on these
products), but it is not enough alone.

**What would be (not built; for the lead).** (g) A further `@[csimp]` on `prinOfP`'s columns: the numerator series of
xˡ⁺¹yᵏ is that of xˡyᵏ times `x(t)` = α + c·tᵉ, a two-term series, so each column after the first costs one sparse
product, `O(n·T)`, instead of a Horner evaluation and a dense product. Proving it equal needs an identity of the
truncated arithmetic: `smul'` is associative and commutes with `sevalQ` modulo `μ` and the truncation. This is a ring
fact about `%`-reduced, truncated lists. It is a real proof, larger than (a)'s, but it changes no signed text. Then
P8-D4 (own sign-off) on top, if the measurements still call for it.

#### 2.29.25 Follow-up phase: (g) built, the profiles of `resDivP`/`resDivPK`/`supportPK`, the kept example re-measured (2026-12-12)

**The lead (2026-12-12):** "(g) approved as a @[csimp] proved equal (column for x^{l+1}y^k as the column for x^l·y^k
times x(t), sparse). Also profile resDivP, resDivPK and supportPK on Q1 (x+y)′ and C7 dx/(x³−2): measure only. Then
stop and report, whether or not the kept example finishes; if it doesn't, record it as a known slow input with its
profile. The P8-D4 precision change stays deferred unless (g) brings the kept example within its reach."

**(g), built.** Branch `adr62-g`, commit `23d6e73f`, new file `Risch/AlgC/M4/P6/PrinColP.lean` (imported from
`RunP.lean` and `Risch.lean`). No signed text changed. `@[csimp] theorem prinOfP_eq_G : @prinOfP = @prinOfPG`; it and
all its helpers depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **Design.** Per place, a table `tabP`: for each `k < n`, the list of iterates of `mulXP` starting from the series of
  `yᵏ`, where `mulXP w T S` multiplies a truncated series by `x(t) = α + c·tᵉ` (two terms, reduced by `nred μ`): `O(T)`
  per step instead of a Horner evaluation and a dense `T×T` product. Tables are built once per place (a strict `let`),
  and the column of `xˡyᵏ` reads entry `l` of row `k` (finite places) or entry `M−k−l` (infinity, `uStarP`).
- **Fallback.** CompPoly's `%` agrees with Mathlib's only for monic `μ` (`nred μ a = lc(μ)⁻¹ • (a % μ)` otherwise), so
  a place with `μ.leadingCoeff ≠ 1`, or an index outside the table, takes the old column `condVecCP`. This makes the
  equation unconditional.
- **Proof.** Both sides are `prinCoreP` with a different column map; `col_eq_G` proves the maps equal through the
  series model (`Approx μ T u S` in `AdjoinRoot μ`): `approx_mulXP`, `approx_iter`, `condOfS_tab`. The
  `Risch.GC.K` series lemmas carry an unused `[CharZero K]` (a section variable) while `prinOfP` is stated over any
  field, so the file re-proves the 27 it needs without it (the `cf…` lemmas, section `CF`).
- **Checks.** `lake build` green (6091 jobs). `Test/Adr62P6PrinOfP.lean` rc = 0. Full-output comparison: §2.29.24's
  `dump` of `integrateM4` on the 20 corpus inputs, on this branch (`~/scratch/adr62/p9scope/g/dumpG.log`), is
  identical to `bench/dump_old.log` (`cmp` silent).

**`prinOfP` at N = 7, precision 78** (the kept example's `m = [[21,0,0],[0]]`; `keptA.lean`, under the lock; before =
§2.29.24):

| step | before | after (g) |
|---|---|---|
| tables, finite (4 places, M = 49) | — | 17.3 s |
| tables, infinity (3 places) | — | 10.1 s |
| columns, finite (147 unknowns) | 521 s | 0.9 s |
| columns, infinity | 356 s | 4.9 s |
| kernel 147×147 | 27 s | 27.4 s |

So the columns go from 877 s to 33 s (tables included), about 27×; the kernel is now the largest part.

**The kept example, full R–B branch** (`kept.lean`: `⟨C37 = ⟨3,[x³−7,0,0]⟩, [1,−1,1], 3x−6⟩`, i.e.
(1−y+y²)dx/(3x−6) on x³+y³ = 7; `flock … timeout 7200`). **It did not finish: rc = 124 at 2 h.** Stage times:

| stage | time |
|---|---|
| `resFactorsP` (degrees [1,1,2,1]), `psiOf` | 0.2 s |
| `resDivPK` (m = 3, 2 coordinates) | 1.6 s |
| `primeRBP` (p = 13) | 1.1 s |
| `ordRedP`, coordinate 1 → N = 21 | 355 s |
| `ordRedP`, coordinate 2 → N = 3 | 0.02 s |
| precisions | [360, 47] |
| `supportPK` at 360 | **4,101 s** |
| `prinOfP` tables, finite (M = 147, T ≈ 361) | 342 s |
| `prinOfP` tables, infinity | 248 s |
| `prinOfP` columns, finite (441 unknowns) | 14 s |
| `prinOfP` columns, infinity | 79 s |
| `prinOfP` kernel 441×441 | not finished in the remaining ≈ 2,000 s |

Not reached: coordinate 2's `prinOfP` (N = 3), `logBlocksP` and the check. For comparison, `supportPK` took 28.7 s
at precision 78 (`keptA.lean`), and its time grows steeply with the precision (4,101 s at 360).

**Recorded as a known slow input.** The kept example (C37, (1−y+y²)dx/(3x−6)) does not finish in 2 h. After (g) its
cost is `supportPK` at precision 360 (68 min), `prinOfP`'s tables (10 min) and the 441×441 kernel over the residue
field (over 33 min, unfinished). The order search (6 min) and `prinOfP`'s columns (1.5 min) are no longer the
problem.

**P8-D4 stays deferred.** (g) does not bring the kept example within reach: `supportPK` at 360 alone is over an hour,
and the kernel does not finish. A lower precision (exact threshold 232, §2.29.23 item 2) would shorten `supportPK` and
the tables, but not the kernel's dimension (441).

**Profiles** (measure only; `~/scratch/adr62/p9scope/prof3/`, on `adr62-fast`'s code, under the lock, load 1–6 on 32
cores; each probe re-traces the function stage by stage and checks that the traced result equals the real one).

- **Q1 (x+y)′, `resDivP`: 126 s.** `hermP` (≈ 14 s a call) runs 9 times on the same input: once in `supportP`, 6
  times through `aListP`, called once per finite place by `resReadFinP` (83.6 s), and twice in `rhoListP`, whose body
  calls `hermP inp.C (gP inp)` twice (28 s). Everything else is under 1 s per fibre.
- **C7 dx/(x³−2), `resDivPK`: 96 s.** `supportPK` at N = 0 is 63.6 s of it. Every 15 s block is one factorization of
  `mapP μ` (degree 9, factors 3 + 6) over K, ≈ 14.8 s each, repeated in `b2_H` and in `sepFK` (through `plK`) for each
  of the 2 πⱼ, and again in `avgInfK`: 6 × 14.8 ≈ 89 s.
- **C7, `supportPK` at precision 9: 63 s.** The same factorization 4 times, ≈ 60 s; the precision hardly matters here.

So in all three the cost is one expensive computation repeated with identical input (`hermP` 9×; the degree-9
factorization 10× in one C7 run). Computing each once and sharing it would remove most of the cost; that would be
another proved-equal `@[csimp]`. Not proposed further here (measure only).

**Merge.** `adr62-g` has not been through the gate (preflight not run); it waits for the lead's decision or the next
milestone.

#### 2.29.26 Follow-up phase: shared work in `resDivP`, `resDivPK` and `supportPK`; performance track closed (2026-12-12)

**The lead (2026-12-12):** "Gate adr62-g. Then one last performance item: compute hermP once and share it across
supportP/aListP/rhoListP, and the factorization of mapP μ once across b2_H/sepFK/avgInfK and supportPK, as @[csimp]
proved equal, with the full-output comparison. Re-time the five slow entries, gate, and close the performance track."

**(g) gated.** `scripts/ci_local/gate_merge.sh adr62-g` passed (merge `9eda994c`, record `250124b3`, `Busy: no`,
45 min) and is on `main`.

**Built.** Branch `adr62-h`, commit `928f8690`. No signed text changed; compiled code only.
- `Risch/AlgC/M4/P7/ResDivPG.lean`: `resDivPG` computes `hermP inp.C (gP inp)` once and passes it to the ℚ support
  (`supportPV`, the body of `supportP` with the Hermite denominator given), to the residue lists `aListOf` and
  `rhoListOf` (`aCoords` and `rhoP` of the shared result). `@[csimp] theorem resDivP_eq_G : @resDivP = @resDivPG`, by
  `funext …; rfl`.
- `Risch/AlgC/M4/P8/ShareP.lean`: `supportPKCore` is `supportPK`'s body with the factor system and the ℚ support
  given. `supportPKC` computes the ℚ support once and factors every `mapP` of a fibre polynomial, of `π∞` and of each
  place's `μ` once, through `FactorSystem.cached` (looked up by `find?`; `cached_eq : Fs.cached gs = Fs`, as M3's
  `resDivNFC3`). `resDivPKC` does the same and also shares `hermP` between the support and the residue lists, and the
  cached system with `avgInfK`. `@[csimp] supportPK_eq_C`, `@[csimp] resDivPK_eq_C`, by `simp only [… ,
  FactorSystem.cached_eq]` (and `rfl`).
- A `@[csimp]` acts only on code compiled after it is imported, so the compiled callers import the new files:
  `RunP.lean` (`ratBranchP`), `PrimeRBP.lean`, `PrecNPK.lean`, `RbBranchP.lean`; and `Risch.lean`.

**Checks** (`~/scratch/adr62/p9scope/h/`).
- `lake build` green (6093 jobs). `#print axioms` of the three `@[csimp]` lemmas: `propext`, `Classical.choice`,
  `Quot.sound`.
- Tests, rc = 0 each: `Adr62P8ResDiv`, `Adr62P8Rb`, `Adr62P7Run`, `Adr62P7RunExt`, `Adr62P7RunTors`,
  `Adr62P8RbTors`, `Adr62P5Tests`, `Adr62P4Speed`, `Adr62P6PrinOfP`.
- Full-output comparison: §2.29.24's dump of `integrateM4` on the 20 corpus inputs (`dumpH.log`) is identical to
  `bench/dump_old.log` (`cmp` silent).

**The five slow entries, re-timed** (`prof5.lean`, `flock … timeout 3600`, two runs, `prof5.run1.log`,
`prof5.run2.log`; before = §2.29.24's "after" column, on `adr62-fast`'s code; seconds):

| entry | before | run 1 | run 2 |
|---|---|---|---|
| Q2 dx/(x²+1) | 35.8 | 30.2 | 39.0 |
| Q1 dx/(x²−2) | 71.1 | 53.3 | 73.8 |
| Q1 (x+y)′/(x+y) | 230.2 | 173.0 | 200.2 |
| Q1 y dx/x | 119.7 | 177.8 | 98.7 |
| C7 dx/(x³−2) | 437.2 | 211.3 | 109.6 |

The stages this change targets:

| stage | before | run 1 | run 2 |
|---|---|---|---|
| Q1 (x+y)′, `resDivP` | 128.8 | 28.9 | 26.2 |
| C7, `resDivPK` | 108.9 | 29.7 | 16.5 |
| C7, `primeRBP` | 64.5 | 31.7 | 17.5 |
| C7, `supportPK` at 9 | 63.3 | 33.5 | 16.1 |
| Q1 dx/(x²−2), `resDivPK` | 10.5 | 4.4 | 5.3 |
| Q2, `resDivPK` | 6.0 | 2.7 | 3.3 |

- The targeted stages are 4–7× faster in both runs. C7, the slowest entry, goes from 437 s to 110–211 s.
- Totals vary by up to ±30 % between the two runs, and that variation includes stages this change does not touch. In
  run 1, all of Q1 y dx/x was slower, including `remBlocksP` (72 s against 40 s in run 2). The gate lock keeps gates
  out, but not other sessions' correctness runs. So the totals are indicative only.
- **Not explained:** in both runs, Q1 (x+y)′'s `primeRatP` (38 s against 22 s) and `supportP` at 10 (27 s against
  16 s) are slower than §2.29.24's numbers. This change does not alter either function: `supportP` has no `@[csimp]`
  here, and `resDivP_eq_G` replaces only `resDivP`. The before column was measured on different code, `adr62-fast`
  before (g). The cause was not investigated, and the entry is still faster overall (173–200 s against 230 s).

**Repetition that remains (measured fact, not built).** The sharing is within one call. Across calls, `supportP F S
inp 0` is still computed in `resDivP`, `primeRatP` and `precNP`, plus `supportP` at the chosen precision in
`ratBranchP`. Likewise `supportPK … 0` is computed in `resDivPK`, `primeRBP` and `precNPK` (per coordinate), plus
`supportPK` at precision in `rbFactorP`. Sharing these would mean threading the support through the branch drivers.

**Performance track closed.** This was the last performance item. The known slow input (§2.29.25, the kept C37
example) stays recorded as such, and P8-D4 stays deferred.

### 2.20 General results that could go upstream to Mathlib (list started 2026-12-08, lead)

Results proved for milestone 4 that are not specific to this project. Each was checked absent from the pinned Mathlib
(v4.35.0) when written; none has been checked against Mathlib master yet.

1. **A Noetherian local ring whose maximal ideal is `(π)`, `π` not nilpotent, is a domain**
   (`LocalDVR.isDomain_of_maximalIdeal_eq_span`; every nonzero element is `πⁿ·unit` by Krull's intersection theorem).
   With `IsDiscreteValuationRing.TFAE` it gives a DVR without assuming `IsDomain` first
   (`isDVR_of_maximalIdeal_eq_span`). Mathlib's characterizations all assume `IsDomain`.
2. **Hensel's lemma without monicity** in an `I`-adically complete ring (`Hensel.exists_root_of_isAdicComplete`;
   also `GC/Places/Hensel.lean`): Mathlib's `IsAdicComplete.henselianRing` proof, minus the unused `Monic`.
3. **Coprime factor lifting** over an `I`-adically complete ring (`FactorLift.lift2`, `FactorLift.liftMany`; proved,
   used for Lemma 5): a monic `P ≡ ∏ ḡ_i` mod `I` with the `ḡ_i` monic and pairwise coprime is `∏ g_i` with monic lifts.
   Mathlib's `HenselianRing` covers only simple roots. Newton's iteration on one factor, coefficientwise limits by
   precompleteness, exactness by Hausdorffness (lead, 2026-12-08: on the list).
4. **Units of `R[y]/(F)`, `F` monic over a local ring:** `mk g` is a unit iff `g` is coprime to `F` mod the maximal ideal
   (`ReducedTube.isUnit_mk_iff_isCoprime`, through the resultant).
5. **A smooth projective plane curve is irreducible** (`SmoothIrr.factor_trivial_of_smooth`; proved): over an
   algebraically closed field, `F` monic in `y` with every monomial of total degree `≤ deg_y F`, smooth at its affine
   points and at its points at infinity, has no nontrivial monic factorization. Bézout-free: weights through
   `x ↦ t, y ↦ tY`, the resultant, and Bézout's identity with degree bounds (lead, 2026-12-08: on the list).
6. **`∂/∂x` on `K[x][y]` as a derivation** (`dXL_add'`, `dXL_mul`, `dXL_C`, `dXL_pow`). Mathlib has no partial
   derivative on iterated polynomial rings, only `MvPolynomial.pderiv`. A Mathlib version would more likely be a
   statement about `Polynomial.map derivative`.

### 2.21 T8: milestone 4's class rows (signed off by the lead by group, 2026-12-09: σ, G, X, A∃)

The scope change (`Risch.AlgC.M4` in the scan's `inScope`, `check_t8_scope.py`) is on `main` as b3c98f8b, and
adr62-m4 now has it (merge 33e20bb9). The scan file imports milestone 4's 50 modules, and `check_t8_scope.py` passes
(470 in-scope modules). Without rows, the scan named **139 theorems** (161 names, counting `_proof_` auxiliary
lemmas, which take their root's class). That is ten more than §2.19's draft count of 129, which predated
`classPB_iff`'s proof (`PB.fold_eval`, `PB.minor_eval`, `PB.rowAt_eq`) and missed seven older rows. Every binder was
read from the elaborated types (`~/scratch/adr62/t8/DumpBinders.lean`, output `dump.out`). The rows are in
`Test/Adr57K03Binders.lean` under "ADR 0062 milestone 4". With them, the scan reports "1623 theorems with a map
binder, 1179 listed, all classified". **After B5/C2 moved off `Risch/` (below): 137 rows (σ 96), and the scan
reports "1621 theorems with a map binder, 1177 listed, all classified".**

| class | n | the map, and why the class fits |
|---|---|---|
| **σ** (kind 1) | 96 | The only map binder is `σ : K →+* ℚ_[p]` (or `ℚ_[R.p]`, `ℚ_[(S.find B 1).p]`): the realized or reading embedding, as in milestone 2's σ rows. This includes T1's own `pkPrime` and `pkPrime_of_steps`, steps 1–6, B1/B2, the tubes, `bivσ`/`embC`/`OverPlC`, and `RationalPt` |
| **G** (generic) | 36 | Generic in the map: `FactorLift` and `Chart` (`R →+* S`); `GoodRed`/`Bridge4` (`L →+* L'`); the sheet embeddings `iota0_*`, `shPoly_*`, `sheetL_*`, `eval₂_shPoly`, `evalAt_map_fibre` (any `φ : K →+* L`); `ReducedTube`'s `ι : k →+* AlgebraicClosure k`; `InfDeg`'s `f : B →+* L`; `hom_psiD_eq` (any `g : OC C →+* T`); `recentre_ringHom` (a promised `ℤ_p⟦t⟧ →+* ℂ_p⟦t⟧`, no `K`); `isIntegral_snd` (generic `[Algebra K Ω]`); classPB_iff's `PB.fold_eval`, `PB.minor_eval`, `PB.rowAt_eq` (`ℚ[X] →+* L`, `[Algebra ℚ L]`: about `ℚ`) |
| **X** (agreement stated) | 4 | `hom_eq_of_pt` and `overPlC_of_hom` take `hK : ∀ c : K, h (mk (algebraMap K _ c)) = embC σ c` for the residue-field map `h : OC C ⧸ v →+* ℂ_p`. `lemma4_main` and `lemma4_trace` take `hι₀ : ∀ i r, ι i (algebraMap (RatFunc K) _ r) = ι₀ r` |
| **A∃** | 1 | `exists_hom_of_overPlC`: the promised `h : OC C ⧸ v →+* ℂ_p` is stated to agree with `embC σ` on `K`, as M3's `inf_val_baseChange` |

**No row fits outside the existing classes.** The per-row lists:

**σ** (96, after the move): `W_dist`, `asIdeal_eq_of_over`, `b1_main`, `b2_main`, `bivσ_C`, `bivσ_bXA`, `bivσ_map`, `bivσ_monic`, `cc_εB`, `cc_εK`, `charpolyAt_placeAt`, `charpolyAt_root`, `chart_contra`, `checkI_inDisc`, `checkI_root`, `coeff_bivσ`, `coeff_coeff_liftB`, `coeff_liftB`, `coeff_polyσ`, `coeff_redB_bivOfVec`, `coeff_redB_bivOfVec_ge`, `d_eq`, `derivX_bivσ_map`, `derivative_bivσ_map`, `embσ_eq`, `evB_eq_evK`, `evB_mk`, `evB_of_mem`, `evK_bXA`, `evK_bYA`, `evalAt_bivOfVec`, `evalAt_map_eq`, `evalSer_bivσ`, `evalSer_bivσ_eq`, `exists_over`, `exists_placeAt`, `fibre_root`, `finrank_placeAt`, `int_bConst`, `int_bXA`, `int_bivOfVec`, `int_derivative`, `int_monomial`, `irreducible_redB`, `jz_eval_bivσ`, `jz_toZp`, `liftB_map`, `liftB_unique`, `natDegree_bivσ`, `ncard_overPlC`, `normCoord_root`, `norm_embC`, `norm_embσ`, `norm_eval_coeff_le`, `orderAt_eq`, `orderAt_le`, `order_normCoord_ge`, `order_of_not_over`, `order_parAt_eq_val`, `order_tubeNorm_bXA`, `overA`, `over_unique`, `pkPrime`, `pkPrime_of_steps`, `pk_step1`, `pk_step234`, `pk_step56`, `place_facts`, `point_identity`, `polyσ_map_jz`, `polyσ_map_toZMod`, `polyσ_monic`, `pt_of_overA`, `ptsE_over`, `redB_Psi`, `redB_map_zmodK`, `redBivσ_eq`, `residue_zero`, `root_of_overPlC`, `sheet_red`, `smoothCp_of_goodRed`, `smooth_K`, `smooth_of_goodRed`, `smooth_of_goodRed'`, `step1_main`, `step234_main`, `step56_main`, `step5_main`, `sum_over_le`, `sum_ptsE`, `taylorEntry_embC`, `taylorEntry_embC'`, `toZMod_toZp`, `tubeNorm_bXA`, `tube_count`, `εB_mk`

**G** (36): `FactorLift.lift2`, `FactorLift.liftMany`, `FactorLift.mem_IX_one_iff`, `Fst_map`, `PB.fold_eval`, `PB.minor_eval`, `PB.rowAt_eq`, `dXL_map`, `dXL_map_alg`, `dXR_map`, `evR_map`, `evalAt_map`, `evalAt_map_alg`, `evalAt_map_fibre`, `evalAt_map_hom`, `eval₂_shPoly`, `hom_psiD_eq`, `iota0_algebraMap`, `iota0_comp`, `isIntegral_snd`, `map_evalSerL`, `map_inv_of_cc`, `recentre_ringHom`, `shPoly_eq_coe`, `shPoly_ne_zero`, `sheetL_algebraMap`, `sheetL_const`, `sheetL_poly`, `sheetL_toFFK`, `sheetL_xF`, `sheetL_yF`, `smoothProjP_of_map`, `subTopF_map`, `topF_map`, `val_eq_pow`, `val_pi_eq`

**X** (4): `hom_eq_of_pt`, `lemma4_main`, `lemma4_trace`, `overPlC_of_hom`

**A∃** (1): `exists_hom_of_overPlC`

**B5 and C2 moved off `Risch/` (lead, 2026-12-09).** Preflight's sorry check failed on `Top.lean`'s two unproved
statements: C2 `primeSearch_cofinite` and B5 `leftInv_of_det_unit`. T1's proof (`pkPrime`) uses neither. The lead's
answer: move them off and gate now. Their text, unchanged, is in `notes/decisions/0062-draft/TopB5C2.lean`, which
imports `Risch.AlgC.M4.Top`. It compiles with two `sorry` warnings and is neither built nor scanned. Each statement
returns to `Top.lean` with its proof, together with its σ row. `Top.lean`'s module docstring now says this. Before
the move, the T8 rows had σ = 98 and 139 in total, as listed in the group lists above.

**B5 proved and restored (2026-12-09).** `leftInv_of_det_unit` is back in `Top.lean`, its text unchanged (the diff
against the commit before the move touches only `:= by sorry`), proved by `leftInv_of_det_unit_aux` in the new module
`Risch/AlgC/M4/B5.lean` (which drops the unused `hC`). The proof: the Taylor entries are `p`-integral through the
`ℤ_p` branch at `A` (`norm_taylorEntry_le`, as step 6's `taylorEntry_embC`); `det M_g` is a `p`-unit, so the entries of
`M_g⁻¹ = det⁻¹ · adj M_g` are `p`-integral (`norm_inv_entry_le`, the adjugate taken over a `ℤ_p` lift); `L` is the
first `d` rows of `M_g⁻¹`, and `L · (taylorP d) = I_d` exactly, so `pZeroK` of each entry of `L·M − I` holds
(`pZeroK_zero`). Axioms: `propext`, `Classical.choice`, `Quot.sound`. T8: five new σ rows (`leftInv_of_det_unit`,
`leftInv_of_det_unit_aux`, `norm_inv_entry_le`, `norm_taylorEntry_le`, `pZeroK_zero`), each with `σ : K →+* ℚ_p` as
its only map binder, as the σ group; the scan: 1626 theorems with a map binder, 1182 listed, all classified.

**C2 proved and restored (2026-12-09).** `primeSearch_cofinite` is back in `Top.lean`, its text unchanged (the diff
against the commit before the move touches only `:= by sorry`), proved by `primeSearch_cofinite_aux` in the new module
`Risch/AlgC/M4/C2.lean` (which drops the unused `[NumberField K]` and `[Fact (Irreducible C.toPolyK)]`; `hC` is used for
`n ≥ 1`). The draft file `notes/decisions/0062-draft/TopB5C2.lean` is removed. The proof:
* **H4 at large primes.** The hypothesis `hsm` (smooth projective over `K̄`) gives two certificates over `K`. Affine:
  `1 ∈ (F, F_x, F_y)` in `K[x][y]` (`one_mem_affine`). Each `n × n` minor of the `2n × n` matrix over `K[x]` of the
  rows `yⁱF_x mod F`, `yⁱF_y mod F` lies in `(F, F_x, F_y)` (`C_det_mem`: the first row of `adj N · N = det N · 1`);
  at each `ξ ∈ K̄` some minor is nonzero (`exists_minor_eval_ne_zero`, `classPB_iff`'s argument over any field, reusing
  `PB.orth_zero` and `PB.exists_minor_ne_zero`); and polynomials over `K` with no common zero over `K̄` generate the
  unit ideal (`one_mem_span_of_no_common_root`, `K[x]` a PID). At infinity: `1 ∈ (F_n, F_n′, F_{n−1})` in `K[y]`
  (`one_mem_inf`, the same lemma). Where every coefficient of `F` and of the six cofactors is `σ`-integral, the
  identities lift to `𝒪[𝕂]` (`liftB`, by `liftB_unique`) and reduce to `𝓀` (`smooth_aff_red`, `smooth_inf_red`; the
  one-variable identity as bivariate polynomials constant in `x`, `redBivσ_topF`, `redBivσ_subTopF`), so the
  reduction has no singular affine point and no singular point at infinity.
* **The rest.** `p ≠ 2` from `gt` (`B ≥ 2`); H1's integrality, `x_A`, `y_A` integral and the integrality above from
  `cofinite` applied to one finite list (`cofinite_listK`; zero entries are integral under any realization);
  `F_y(A)` a unit from `cofinite`, since H6 (`fibre` separable, `y_A` a root) gives `F_y(A) ≠ 0`; `det M_g` a unit
  from `cofinite` and `hW`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`primeSearch_cofinite`, `leftInv_of_det_unit`, `pkPrime`).
T8: nine new σ rows (`primeSearch_cofinite`, `primeSearch_cofinite_aux`, `coeff_coeff_redBivσ`, `intB_of_list`,
`redBivσ_mapC`, `redBivσ_subTopF`, `redBivσ_topF`, `smooth_aff_red`, `smooth_inf_red`), each with `σ : K →+* ℚ_p` as
its only map binder, as the σ group. The scan: 1639 theorems with a map binder, 1191 listed, all classified.

### 2.22 P2: T1's checker (design draft for sign-off, 2026-12-09; no Lean)

**What P2 is.** P2 builds the computable check that the run evaluates on a class P non-torsion certificate, and the
statements that a passing check gives T1's hypotheses. It is milestone 3's `checkK5K` with milestone 3's
superelliptic tests replaced by T1's. P2 does not include the following:
- producing certificates (the prime search and the run's torsion step: P7);
- the run;
- completeness (C2 and B5 are already proved);
- the plane reduction model (Q4's open item).

**The top-level statement (proposed).** It is milestone 3's `checkK5_soundK`, with the same conclusion:

```lean
theorem checkPK_sound (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    [Fact (Irreducible inp.C.toPolyK)] (c : PKCertK K W) (h : checkPK S D inp c = true) :
    PessTorsionK inp.C inp.s inp.D
```

It needs only two new top-level definitions:
- **P2-D1 `PKCertK K W`**, the certificate;
- **P2-D2 `checkPK`**, the check.

Everything else in the statement is signed and reused unchanged. That covers `TorInput5K` (the input: the curve, its
two certified bases and maximality certificates, the support witness `s`, the divisor `D`), `PessTorsionK`,
`IrrCertSystem` and `DegOnePrimeSystem`. `[Fact (Irreducible …)]` stays a hypothesis, as in milestone 3; it is P1's
certificate.

**P2-D1, the certificate (every field is a witness, rule 9c).**

| field | what it is |
|---|---|
| `p` | the claimed service prime, read through `D.atPrime p 1` (refused if it is not one), as `KCert5K.p` |
| `m`, `ext`, `rep`, `pc` | as `KCert5K`: the multiple `m`, support extension, support representation, and the principal certificate for `m·D ~ E − d·A` |
| `A : ℕ × ℕ` | the base point, an index into the extended support, as `KCert5K.A` |
| `E : Mults` | `E`'s multiplicities on the extended support, as `KCert5K.E` |
| `sq : Poly K × Poly K` | H2: Bézout cofactors for `F_n(1, Y)` and `F_n′(1, Y)` over `K` |
| `aff : List (Poly K) × List (Poly K) × List (Poly K)` | H4, affine: `a, b, c ∈ K[x][y]` |
| `inf : Poly K × Poly K × Poly K` | H4, infinity: `u, v, w ∈ K[y]` |
| `sep : Poly K × Poly K` | H6: Bézout cofactors for `F(x_A, Y)` and its derivative |
| `L : List (List K)` | H9: the left inverse, as `KCert5K.L` |

There is no `gw` (milestone 3's `f` squarefree mod `p`): H4 replaces it.

**P2-D2, what `checkPK` computes.** Every sub-problem is computed from `inp.C` and the witnesses:
- `R := D.atPrime p 1`; `none` refuses.
- `s' := extSK (repS inp.s rep) ext`, with `checkRepOldK` and `checkMults s' E`, as in milestone 3.
- **The base point.** The place `w` at `A` must be rational and unramified (`μ` of degree 1, `e = 1`). Then
  `(x_A, y_A) := ratPtK w`.
- **Shape (H1).** Read off `inp.C.low`, as `classPB`'s first three tests (computable over `K`).
- **H2.** `sq.1·F_n + sq.2·F_n′ == 1` in `K[Y]`, where `F_n := topK C` is computed from `C`.
- **H3 and H1's integrality.** `R.p != 2`. `polyIntK` on every coefficient of `C.low`.
- **H4.** Both exact identities over `K`: `a·F + b·F_x + c·F_y == 1` (bivariate, as lists) and
  `u·F_n + v·F_n′ + w·F_{n−1} == 1`. Plus `polyIntK` at `R` on every coefficient of `a, b, c, u, v, w`.
- **H5, H10 and `A` on `C`.** `pIntK x_A`, `pIntK y_A`, `F(x_A, y_A) == 0`, `pUnitK (F_y(x_A, y_A))`.
- **H6.** `sep.1·F(x_A, Y) + sep.2·F_y(x_A, Y) == 1`, with the fibre computed from `C` and `x_A`.
- **`E` and `d`.** Every multiplicity in `E` is `≥ 0`, and every one at infinity is `0` (H7). `d := degEK s' E`, and
  `1 ≤ d`.
- **Check (i).** `u_x := normXK s' E` and `u_y := normYK s' E` are computed from the place witnesses. Each is the
  product over the listed places of the place's characteristic polynomial of `x` (resp. `y`), raised to its
  multiplicity. For a place with residue field `K[t]/μ`, where `x ↦ α(t)` and `y ↦ ys₀(t)`, that is the characteristic
  polynomial of multiplication by `α` (resp. `ys₀`) on `K[t]/μ`. The test: every coefficient is `p`-integral, and
  `resPolyK R u_x == (T − res x_A)^d`, likewise for `y`.
- **H8.** `u_x ≠ (T − x_A)^d ∨ u_y ≠ (T − y_A)^d` over `K` (see Q3).
- **The principal relation.** `checkPrinK … s' (scaleM m D) (xMults E A d) pc`, as in milestone 3.
- **H9.** `leftInvPK R L (taylorPK C x_A y_A d) d`. `taylorPK` is a computable Taylor matrix: the branch `Y(s)` with
  `Y(0) = y_A`, coefficient by coefficient (`c_k = −[s^k] F(x_A + s, Y_{<k}) / F_y(A)`). Its rows are the
  coefficients of `h(x_A + s, Y)·F_y(x_A + s, Y)^{-1}` to order `d`.

**The internal statements tying the check to T1** (proved in P2; internal, no sign-off, as §2.19):

| # | statement | gives T1's | new or reused |
|---|---|---|---|
| I1 | the shape tests `= true ↔ ClassPShape C` | `hC` | from `classPB_iff`'s `shape_iff`, over `K` |
| I2 | Bézout `⇒ Separable` (both uses) | `hsq`, `hsep` | Mathlib (`IsCoprime`) |
| I3 | the list identities `↔` the identities in `K[x][y]`, `K[y]`; then `SmoothProjP C.n (redBivσ σ C.toPoly)` | `hgood` | the list ring maps (new, small). **The reduction step is C2's `smooth_aff_red` and `smooth_inf_red`, already proved.** |
| I4 | `atPrime p 1 = some R ⇒` `R` is prime and realized by some `σ` | `R`, `σ`, `hR` | milestone 3's |
| I5 | computable evaluation `= evalAt` | `hA`, `hchart` | new, small |
| I6 | the rational unramified witness at `A` gives `IsPlaceAt C v_A x_A y_A` for its place | `hvA` | new; uses `PlaceIs` |
| I7 | `normXK s' E = normCoord C E' (xOC C)`, and likewise for `y`, where `E'` is the `Divisor` with `⇑E' = wdivFun s' E` | check (i)'s polynomial | **new, the largest piece** (Q3 of 2026-12-08). It needs each witnessed place's residue field as `K[t]/μ`, with `x ↦ α` and `y ↦ ys₀`, and `charpolyAt` computed there |
| I8 | `resPolyK R u = resPoly R u` | `hix`, `hiy` | new, small |
| I9 | the H8 test `⇒ E' ≠ d • single v_A 1` | `hDA` | via `charpolyAt_placeAt` (proved). If `E' = d·v_A`, both norms are `(T − ·)^d` |
| I10 | `taylorPK C x_A y_A d = taylorP C x_A y_A d` when `F(A) = 0` and `F_y(A) ≠ 0` | `hL` | new: the branch is unique (`branchA`'s spec), so the recurrence computes it |
| I11 | `checkPK … = true ⇒` `E' ≥ 0`, `E'` affine, `1 ≤ d`, and `m·D − (E' − d·v_A)` principal | `hE0`, `hEaff`, `hd`; the link to `D` | milestone 3's `checkPrinK` and `wdivFun` lemmas, as in `checkK5_sound_ofK` |

The assembly is milestone 3's: `m·D ~ E' − d·v_A`, and T1 says that no positive multiple of `E' − d·v_A` is
principal, so `D` is not torsion.

**Which are top-level.**
- **New, need sign-off:** P2-D1 `PKCertK`, P2-D2 `checkPK` (its body, as for milestone 3's `checkK5K`), and the
  statement `checkPK_sound`.
- **Reused unchanged:** `TorInput5K`, `PessTorsionK`, `wdivFun`, `xMults`, `checkPrinK`, `leftInvPK`.
- **Internal:** I1–I11, and the computable helpers (`topK`, the fibre, `normXK`, `normYK`, `resPolyK`, `taylorPK`). The
  helpers are not trusted: their meaning is fixed by I3–I10, and `checkPK_sound` holds for every witness that passes.

**Degenerate settings to test at build time** (checklist item 2):
- `d = 0` and `E = 0` are refused (`1 ≤ d`).
- `E = d·A` is refused (H8). `A` may also appear in `E` with other places, as Lemma 8 allows.
- `a = b = c = 0` and `sq = (0, 0)` fail the identities.
- `L = []` fails `leftInvPK`'s length test.
- `p` not a service prime: `atPrime` gives `none`.
- `n < 3` fails the shape test.
- A fibre at `x_A` with a repeated factor fails H6.
- `F_y(A) ≡ 0 (mod p)` fails H10.
- Non-canonical `Poly K` encodings (trailing zeros) must not change any test: CompPoly's representation is to be
  checked.

The adversarial forgeries (rule 9b) go into the build's mutation spec.

**Decisions for the lead.**
1. **`E`'s witness.** I recommend reusing milestone 3's place and support witnesses (`PlaceWK`, `WSuppK`, `Mults`,
   checked against `TorInput5K`'s certified bases). That needs no normality proof: the maximality certificate
   carries it. The cost is that class P inputs need those bases from a producer, the scoping report's "bases" item.
   The alternative is a P-specific closed-point witness `(μ, α, β)`. It is smaller, but needs Lemma 1 (smooth ⇒
   normal) to identify its places.
2. **H4's certificate: exact over `K`, with integrality at `R`** (recommended). C2 already proves both directions
   for this form: soundness (`smooth_aff_red`, `smooth_inf_red`) and existence at every large prime
   (`one_mem_affine`, `one_mem_inf`). The alternative is a certificate mod `p`. It is smaller per prime, but needs a
   new soundness bridge (`R.res` against `redBivσ`), and the search would have to produce it at each prime.
3. **H8 by the norms** (recommended). It is sound for any encoding of `E`. Milestone 3's syntactic `notDA` relies on
   a listed place not being listed twice.
4. **The base point as a support index** (milestone 3's `baseOKK` form), rather than coordinates plus
   `exists_placeAt`. Then `v_A` is the witnessed place, and I6 gives `IsPlaceAt`.

**Estimate.** I7 (the norms) is 1,500–3,000 lines. I10 (the Taylor recurrence) is 800–1,500. The list bridges and
I1–I6, I8, I9 are 600–1,200. The check, I11 and the assembly are 500–900. Total 3,400–6,600, inside the scoping
report's 3,000–8,000 for P2. Bases for class P inputs (decision 1) are not included.

#### 2.22a Sign-off, and the completeness condition (the lead, 2026-12-09)

**The lead's decision (verbatim):**

> P2 design signed off, with one condition: every check must be complete as well as sound, since completeOn_M4
> will need a passing certificate for every in-scope input. In particular H8 by norms: equal x-norms don't imply
> E = d·A (same x, different y), so check both coordinate norms or x + c·y for a separating c, and argue in the
> ADR that a suitable choice always exists. Witness from PlaceWK/WSuppK: fine if it covers plane-curve places;
> otherwise say what generalizing it costs.
>
> Then P2 proofs, riskiest first. Checkpoint at 2,000 lines, trigger at 7,000; report at the checkpoint without
> waiting.

The other three decisions (H4 exact over `K`, the base point as a support index, and decision 1's witnesses, subject
to the coverage answer below) are taken as recommended.

**"Complete" here.** For an in-scope input (class P, `D` not torsion, a base point `A` with H6 that is not a
Weierstrass point in characteristic 0: §2.12), there is a prime `p` the search reaches and a certificate `c` with
`checkPK S D inp c = true`. Each check below is either an `iff` with a fact that holds, or a condition on the prime
that fails at finitely many primes. **Two of the latter are new and are needed for completeness only** (marked *new*):
soundness does not use them, and `checkPK` does not test them. They go into the cofinite list that
`primeSearch_cofinite` and completeness use.

**H8 reads both coordinate norms, and that is complete.** The design's H8 already tests
`u_x ≠ (T − x_A)^d ∨ u_y ≠ (T − y_A)^d`, so it refuses `E` only when **both** norms are pure powers. No separating
`x + c·y` is needed, for the following reason.

*Claim.* For `E ≥ 0` affine of degree `d`, and a class P curve (smooth over `K̄`):
`normCoord C E x = (T − x_A)^d` and `normCoord C E y = (T − y_A)^d` imply `E = d·v_A`.

*Argument.*
1. `normCoord C E c = ∏_{v} charpolyAt v c ^ E(v)`. Every factor is monic, and `charpolyAt v c` has degree
   `[κ(v) : K]` (`natDegree_charpolyAt`).
2. A product of monic factors equals `(T − x_A)^d` only if every factor is a power of `T − x_A`.
   `charpolyAt v x = minpoly(x̄)^k`, so `minpoly(x̄) = T − x_A`, i.e. `x − x_A ∈ v`. Likewise `y − y_A ∈ v`. So
   `IsPlaceAt C v x_A y_A` for every `v` in `E`'s support.
3. **At most one place satisfies `IsPlaceAt C v x_A y_A`.** By Lemma 1 (proved: `normal_main`, used in
   `psiD_surjective`), `OC C ≅ K[x, y]/(F)`. There `(x − x_A, y − y_A)` is a maximal ideal, since the quotient is
   `K`. A height-one prime containing it equals it. So `v = v_A` for every `v` in the support.
4. `E` is supported at `v_A`, with degree `d` and `[κ(v_A) : K] = 1` (`finrank_placeAt`). So `E = d·v_A`.

So H8 refuses exactly `E = d·v_A`, which T1's `hDA` excludes. The x-norm alone would not suffice, as the lead
notes: two points with the same `x` and different `y`.

*New internal statement I9′.* This is the claim above, with step 3 as a lemma: `IsPlaceAt C v x_A y_A →
IsPlaceAt C v′ x_A y_A → v = v′`, under `hsm`. It goes beside I9.

**Decision 1: what PlaceWK/WSuppK cover.**

- **The checker side covers every place of a plane curve.** `checkPlaceK`, `checkFibreK`, `checkSuppK`,
  `checkPrinK` and their soundness lemmas (`placeOf`, `PlaceIs`, `fibre_complete_of_basis`,
  `placeIs_eq_of_check_of`) are stated for any `Curve K`. Ramified places are included: `x = α + c·tᵉ`. Nothing in
  them uses the superelliptic form.
- **The principal-certificate completeness is general.** `checkPrin_complete` (`Risch/GC/K/PrinComplete.lean`) and the
  precision raise `extRep_spec_of` (`Risch/G5/K/CompExtRep.lean`) take any checked support. Neither mentions
  `superF`.
- **What is superelliptic-only is the existence of new witnesses.** These lemmas all take `superF C = some f`:
  - `exists_resFieldK`;
  - `exists_checked_of_resMapK` (the expansion `y(t)` from `yⁿ = f(x(t))`, with `y₀ ≠ 0`);
  - `exists_placeW_of_ofK`;
  - `exists_placeW_disc_of_ofK`;
  - the assembly `witnessExt_holds_Fσ`.

  Completeness needs new witnesses only for:
  - the fibres `ext` adds over `E`'s places;
  - the fibre over `x_A`, if `A` is not already in `D`'s support.

  `D`'s own support is input (it is in `TorInput5K`), and the precision raise needs no new places.

**Which places completeness needs.** It needs only unramified places with `F_y ≠ 0`, given one new condition on the
prime.

- **(*new*, C-sep) The fibre at `x_A` is separable mod `p`.** That is, `disc_Y F(x_A, Y)` is a `p`-adic unit. This
  holds at all but finitely many primes, since H6 makes it nonzero in `K` and H1's integrality makes it `p`-integral.
- **The places of `E`.** At the prime the search reaches, `Ē = dĀ` (§2.12, step 3). So every `ℂ_p`-point over a place
  of `E` has `x ≡ x_A`. For a root `ξ` of that place's `π`, `disc_Y F(ξ, Y) ≡ disc_Y F(x_A, Y) (mod 𝔭)`, which is a
  unit. So **every** point over `ξ` has `F_y ≠ 0`, the whole fibre over `π` is unramified, and every witness is
  `e = 1` with `F_y` a unit at the residue point. This is milestone 3's `coprime_of_redAσ` argument, with
  `disc_Y F` in place of `f`.
- **The fibre over `x_A`.** H6 makes it unramified over `K` directly.

**The cost of generalizing, outside P2.** These belong to completeOn_M4, not to P2's soundness:

| piece | from | what changes | lines |
|---|---|---|---|
| residue field of a finite place, `OC → K[z]/(μ)` | `exists_resFieldK` | `superF` → class P; uses `OC ≅ K[x,y]/F` (`psiD`) | 100–250 |
| a checked unramified witness from the residue map | `exists_checked_of_resMapK` | the expansion `y(t)` by Hensel on `F(α + c·t, Y)` with `F_y(α, y₀)` a unit in `K[z]/μ`, instead of the binomial series of `f(x(t))^{1/n}` | 400–800 |
| the unramified witness at a place over `π` | `exists_placeW_of_ofK` | `π` coprime to `disc_Y F`, instead of to `f` | 100–200 |
| the fibres over `E`'s places, and the base fibre | `witnessExt_holds_Fσ`, `exists_fibreW_of` | without `inDiscK`: check (i) is the norm, so there is no disc condition and no `rep` for `V`. `exists_fibreW_of`'s `hπf` is not used in its proof | 200–400 |
| total | | | **800–1,650** |

**Bases.** This is still separate from P2. By Lemma 1, `OC C = K[x][y]`, so the power basis `1, y, …, y^{n−1}` is an
integral basis at the finite places. Whether `checkMax` has a complete certificate for it is the scoping report's
"bases" item, and is not costed here.

**Completeness of every check** (for the build's completeness stage; P2 proves only soundness):

| check | an honest certificate passes because | source |
|---|---|---|
| `atPrime p 1 = some R` | the search takes `p = (S.find B 1).p` | `DegOnePrimeSystem` |
| shape (H1) | an iff | I1 (`shape_iff`) |
| H2 Bézout | `F_n(1, Y)` is separable over `K`, so the cofactors exist | class P (`hsq`) |
| H3, H1 integrality | cofinite | `primeSearch_cofinite` |
| H4, both identities exact over `K` | the certificates exist | C2: `one_mem_affine`, `one_mem_inf` |
| H4 integrality at `R` | a fixed certificate has finitely many denominators: cofinite (**new**: a corollary of C2's `cofinite_listK` use, stated with the certificate, not only `SmoothProjP`) | C2 internals |
| H5, H10, `F(A) = 0` | cofinite | `primeSearch_cofinite` |
| H6 Bézout | `F(x_A, Y)` is separable (the base point's H6) | §2.12 (c) |
| base point rational and unramified | A's fibre is unramified (H6), so its witness has `deg μ = 1`, `e = 1` | the generalized witness lemma above |
| `E ≥ 0`, `E` at infinity `0`, `1 ≤ d` | the `E` constructed in §2.12, step 2, with `d = g ≥ 1`; affine by §2.12 (b) | §2.12 |
| `checkRepOldK`, `checkMults`, `ext` | `rep` raises precision only (`extRep_spec_of`); `ext` from the generalized witness lemma, under C-sep | above |
| check (i), both norms | `Ē = dĀ` gives `CheckI` for `x` and `y` | §2.12, step 3 |
| H8 | `E ≠ d·v_A` gives a differing norm | I9′ |
| the principal relation | `m·D ~ E − d·v_A` | `checkPrin_complete` |
| H9 | `det M_g` is a `p`-unit, so the left inverse exists | B5 (`leftInv_of_det_unit`) |

**Changes to the design.** `checkPK`'s tests are unchanged. The additions are:
- I9′ (internal);
- C-sep and the H4 integrality corollary, both on the completeness side and in the prime search's cofinite list;
- the witness generalization above, costed at 800–1,650 lines and assigned to completeOn_M4.

P2's estimate stays 3,400–6,600.

**Build order (riskiest first).**
1. I7 (the norms from witnesses);
2. I10 (the Taylor recurrence);
3. I9/I9′;
4. the list bridges and I1–I6, I8;
5. `checkPK`, I11 and the assembly.

There is a checkpoint report at 2,000 new lines and a stop at 7,000.

#### 2.22c P2's top-level texts, pinned (2026-12-09)

P2-D1, P2-D2 (with its base-point test `basePK`) and `checkPK_sound`, as in `Risch/AlgC/M4/P2/Check.lean` and
`Sound.lean` (docstrings and comments omitted). `~/scratch/adr62/lean/gen_p2.py` re-emits this block and pins it to the
repo: `#same_inductive` for the structure, `pin_def` for the definitions, `#same_type`/`#same_binders` for the theorem.
`test_p2_statements.py` is its negative control.

```lean
namespace Risch.AlgC.M4.P2

open Risch.GC.K Risch.G5.K CompPoly
open Risch.GC (Curve Mults pXK pCK PCert)
open Risch.AlgC (IrrCertSystem)

structure PKCertK (K : Type) [Zero K] (W : Type) where
  p : ℕ
  m : ℕ
  ext : List (FibreWK K W)
  rep : SRepK K W
  A : ℕ × ℕ
  E : Mults
  pc : PCert K
  sq : Poly K × Poly K
  aff : List (Poly K) × List (Poly K) × List (Poly K)
  inf : Poly K × Poly K × Poly K
  sep : Poly K × Poly K
  L : List (List K)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] in
def basePK (s : WSuppK K W) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < (s.fins.getD A.1 default).places.length &&
  (wAt s A.1 A.2).μ.natDegree == 1 && (wAt s A.1 A.2).e == 1

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W] in
def checkPK (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W) (c : PKCertK K W) : Bool :=
  match D.atPrime c.p 1 with
  | none => false
  | some R =>
    let C := inp.C
    let s' := extSK (repS inp.s c.rep) c.ext
    let w := wAt s' c.A.1 c.A.2
    let xA := (ratPtK w).1
    let yA := (ratPtK w).2
    let d := degEK s' c.E
    checkRepOldK S C inp.B inp.Bi inp.s c.rep && 1 ≤ c.m &&
    -- H1 (shape, integrality), H2, H3
    shapeK C && curveIntK R C && bezK (topK C) c.sq && R.p != 2 &&
    -- H4
    affK C c.aff && listIntK R c.aff.1 && listIntK R c.aff.2.1 && listIntK R c.aff.2.2 &&
    infK C c.inf && polyIntK R c.inf.1 && polyIntK R c.inf.2.1 && polyIntK R c.inf.2.2 &&
    -- the base point; H5, H10, `A ∈ C`, H6
    basePK s' c.A && pIntK R xA && pIntK R yA && evalK (csC C) xA yA == 0 &&
    pUnitK R (evalK (csD (csC C)) xA yA) && bezK (fibK C xA) c.sep &&
    -- `E` and `d`; H7
    checkMults s' c.E && c.E.fin.all (·.all (0 ≤ ·)) && c.E.inf.all (· == 0) && 1 ≤ d &&
    -- check (i), H8
    checkIK R (normXK s' c.E) xA d.toNat && checkIK R (normYK s' c.E) yA d.toNat &&
    (normXK s' c.E != (pXK - pCK xA) ^ d.toNat || normYK s' c.E != (pXK - pCK yA) ^ d.toNat) &&
    -- the principal relation `m·D ~ E − d·A`
    checkPrinK S C inp.B inp.mc inp.Bi inp.mci s' (Risch.G5.scaleM c.m (extDK inp.D c.ext))
      (Risch.G5.xMults c.E c.A d) c.pc &&
    -- H9
    leftInvPK R c.L (taylorPK C xA yA d.toNat) d.toNat

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

theorem checkPK_sound (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    [Fact (Irreducible inp.C.toPolyK)] (c : PKCertK K W) (h : checkPK S D inp c = true) :
    PessTorsionK inp.C inp.s inp.D := by
  sorry

end Risch.AlgC.M4.P2
```

#### 2.22b P2's build (2026-12-09): soundness proved, 1,582 lines

**`checkPK_sound` is proved** (`Risch/AlgC/M4/P2/Sound.lean`), with no `sorry`. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`. P2-D1 `PKCertK` and P2-D2 `checkPK` are in `Check.lean`, as signed off.

| # | Lean | file | lines |
|---|---|---|---|
| I7 | `toPoly_normXK`, `toPoly_normYK`; `charpoly_leftMulMatrix_eq_minpoly_pow`, `toPoly_charPolyK_eq`, `charpolyAt_of_check` | `Norm.lean` | 445 |
| I8 | `checkIK_iff` (an iff: sound and complete) | `CheckI.lean` | 132 |
| I10 | `taylorPK_eq`; `branchK_eq`, `ag_inv`, `ag_biv` | `Taylor.lean` | 336 |
| I1–I5 | `shapeK_iff`, `bivIntK_of`, `separable_of_bezK`, `smoothProjP_of` (through C2's `smooth_aff_red`, `smooth_inf_red`), `evalK_eq`, `toPoly_fibK`, `toPoly_topK` | `Bridge.lean` | 328 |
| I6, I9 | `base_facts`, `charpolyAt_rat`, `ne_dA_of_norms` | `Base.lean` | 120 |
| P2-D1, D2 | `PKCertK`, `checkPK` | `Check.lean` | 87 |
| I11, assembly | `checkPK_sound` | `Sound.lean` | 134 |

**Where the build departed from the design.**
- **I7 is 445 lines, not 1,500–3,000.** Milestone 3's witness machinery already gives the residue field of a
  witnessed place: `resW`, `eq_placeW`, `placeIs_eq_of_check_of`, `wdivFun_inl_of`. The characteristic polynomial is
  computed by interpolating `det(c·I − M_α)` at `c = 0, …, k − 1`, using CompPoly's `CLagrange.interpolate`, which is
  proved equal to Mathlib's. Mathlib's `smulTower_leftMulMatrix_algebraMap` gives
  `charpoly = minpoly^[L : K(a)]`; that lemma could go upstream (§2.20).
- **The base-point test is `deg μ = 1`, `e = 1`.** H10 replaces milestone 3's `ȳ_A` unit. `e = 1` is not used by the
  soundness proof. It is kept because the design states it and it is complete (§2.22a).
- **H4's identities are on lists of `y`-coefficients** (`affK`, with `eqL`), not CompPoly's bivariate type.

**Tests.** `Test/Adr62P2Tests.lean` runs in 3.4 s with a 4.6 GB peak. It uses the Fermat cubic at `A = (0, 1)` and
`p = 5`. Every computable piece has an honest control and negative controls (zero, perturbed and degenerate
witnesses, and an inseparable fibre). The harness control, a wrong expected value, fails. The Taylor values agree with
the hand expansion `1/(3Y²) = 1/3 + 2s³/9 + …`.

**T8 rows.** There are 15 new rows, all in the signed classes:
- σ: I8's seven and Bridge's five;
- G: `charpoly_leftMulMatrix_eq_minpoly_pow`;
- A∃: `exists_resEquiv`, modelled on K0-H13's `exists_resFieldK`.

The scan reports 1663 theorems with a map binder, 1205 listed, all classified.

**Statement pins (§2.22c).** `python3 ~/scratch/adr62/lean/gen_p2.py > P2Statements.lean` pins §2.22c's block to
the repository and passes. Its negative control, `test_p2_statements.py`, passes 21 of 21 cases: the honest block and
a whitespace-only change pass, and 19 perturbations fail (structure field types and order, each of `checkPK`'s main
tests, `basePK`, and `checkPK_sound`'s conclusion and instance).

One finding: a first case that renamed a field of `PKCertK` passed. `#same_inductive` compares constructor types and
binder kinds, not field names. That is harmless here, because `checkPK`'s pinned body reads the fields by name. The
case was replaced by a real swap of two fields, which fails.

**Mutation tables (checklist item 8).** Both come from `scripts/mutate_common.py`, run with
`--root ~/scratch/wt-adr62 --memory-max 16384`.

- **`~/scratch/adr62/p2/mutants.json`**, the computable pieces. The draft is `Norm`, `CheckI`, `Taylor`, `Bridge`,
  `Base` and `Check`; the tests are `Test/Adr62P2Tests.lean`. Exit 0: 26 caught, 1 equivalent.
  - The mutants cover: charPolyK ×4, shapeK ×2, topK, subTopK, fibK, bezK, affK ×2, infK, csD, sBivK, branchK, sInvK,
    taylorPK, xsK, checkIK ×2, normRdK, normYK, basePK ×3 and wAt.
  - N26 (`basePK`'s `A.1 <` bound dropped) is equivalent. For an out-of-range `A.1`, `getD` gives the default fibre,
    whose places list is empty, so the next test fails anyway.
  - Three guards were added for this run, because without them those mutants survived: a curve with `F_{n−1} ≠ 0`
    (`infK`'s third term), a non-integral `a` (`checkIK`'s integrality test), and `basePK`.
- **`~/scratch/adr62/p2/mutants_prop.json`**, the proofs-on mode on `checkPK`'s 29 tests. Each test is replaced by
  `true`, and a mutant is caught if `checkPK_sound`'s proof no longer compiles. Exit 0: 28 caught, 1 listed survivor.
  - P2 (`1 ≤ m`) is redundant. With `m = 0` the principal certificate makes `E − d·v_A` principal, which T1 with
    `N = 1` excludes. It is kept as designed.
  - This mode is weaker evidence than a `#guard`, as the harness's rule 8 says.

**Not done yet.**
1. **An end-to-end passing certificate.** This needs bases, maximality certificates and place witnesses for a class P
   input, which is the producer's work (P7) and §2.22a's witness generalization. Until then the honest controls cover
   each computable piece on a real curve, but not `checkPK` as a whole.
2. **The merge gate** for P2.
