# Design review: what L3/L4 need from the reduction of divisors, and the cheapest proof of it (ADR 0065 §19.23)

Reviewer: independent top-level session, 2026-12-16. Read-only. I changed no repository files.
Branch read: `adr65-c5c2` at `50fc14f2` (it includes `dc5b83cb`), in a detached worktree
`~/scratch/review-adr65-flat/wt`.

**What I read.** ADR 0065 §19.5–§19.7, §19.20–§19.23 and the addendum. `Risch/GC/C5c/Defs.lean` in full. The
statement lines of `RedIneq`, `RedLattice`, `RedBasic`, `Reduced`, `RiemannIneq`, `RiemannCost`, `RiemannRev` and
`RiemannDivOf`. `goodRedC` (`Risch/GC/C5/Defs.lean`), and `CheckI` and `normCoord` (`Risch/AlgC/M4/TopDefs.lean`).

**What I checked** (`grep` on the pinned Mathlib): `Ideal.iInf_pow_eq_bot_of_isLocalRing`,
`Ideal.exists_ideal_over_prime_of_isIntegral`, `Ideal.exists_minimalPrimes_le`, `Ideal.sInf_minimalPrimes` and
`Module.free_of_finite_type_torsion_free'` exist. On the branch, `finrank_LSub_xInf` (the exact `ℓ(m·(x)_∞)`),
`ell_cost`, `deg_divOf`, `deg_divOf_poly` and `deg_xInf` exist with the shapes I use below.

**What I did not run.** No Lean probes and no PARI. Every claim below is a paper argument, written out so that it can
be checked. Time used: about 2 of the 3 hours.

## Summary

Neither per-place flatness nor Hensel's factor lifting is on L3/L4's critical path.

- **L4's degree hypothesis is free.** It follows from L3's output and `deg_divOf` on `C̄`.
- **L3 needs no flatness.** It follows from three things:
  - the inequality `div ā ≤ redDiv(div a)` in both charts. The affine half is proved; the half at infinity is
    planned anyway.
  - a per-place **upper bound** `deg redPlace P ≤ deg P`, which I prove below **for mixed places too**, from global
    sections on `C̄`. It uses only the exact `ℓ(m·x̄_∞)` and `ell_cost`, both already in Lean.
  - `deg_divOf` on `C̄`.
- **Flatness comes as a by-product.**
- **The Riemann–Roch obstacle of §19.21 is weaker than stated.** The upper bound on `ℓ` that the argument needs
  is a "sandwich" consequence of `ell_cost` and the exact `ℓ(m·x_∞)`, not Riemann–Roch.
- **L5 needs per-place support facts that §19.7 and §19.21 do not list.** These come cheaply from lying-over.

**Recommendation: the named cheaper route, the "sections squeeze"** (§5). Estimate for C5c-3: about 2,100–3,300
lines, against route (a)'s 4,000–6,000.

## Findings

### H-1 (High). Per-place flatness is not needed for L3 or L4, and L4's `deg Ē = d` is free

Trace of L7:

1. **L2** (over `ℚ`, proved): `N·D ∼ E − d·A`, with `E ≥ 0`, `deg E = d` and `1 ≤ d ≤ g`. So `div φ = N·D − E + d·A`.
2. **L3** gives `φ̄` with `redDiv(div φ) = div φ̄`.
   - By linearity of `redDiv`, `N·D̄ − Ē + d·Ā = div φ̄`.
   - With `hred` (`N·D̄` is principal), `Ē − d·Ā` is principal on `C̄`.
3. **L4** has three hypotheses:
   - `Ē ≥ 0` holds because `redPlace` is a sum of `factorsFin`/`factorsInf` terms, each `≥ 0`.
   - `Ē ∼ d·Ā` is item 2.
   - `deg Ē = d` follows from item 2, because `deg_divOf` holds on `C̄`: `accept_red` gives `C̄` accepted over `K̄`,
     and C5c-2 proved `deg_divOf` over any perfect field. So `deg Ē = d·deg Ā = d`, provided `Ā` is a single place of
     degree 1 (see L-2).
   - **No `deg redDiv E = deg E` is needed.**
4. **L5** needs per-place support facts, not degrees (M-1).

**Minimal statements for L3–L7:**

| id | statement | used by |
|---|---|---|
| M1 | For `φ ∈ FF C`, `φ ≠ 0`: `∃ φ̄ ≠ 0, redDiv(div φ) = div φ̄`. By scaling, it suffices for `a ∈ Λ` with `ā ≠ 0`: `redDiv(div a) = div ā`. | L3 |
| M2 | `redPlace A = single w̄_A 1`, where `w̄_A` is the `K̄`-place at the reduction of `A`. So `Ā` is one place and `deg Ā = 1` (every place of `C̄` has degree 1, since `K̄` is algebraically closed). | L4, L5 |
| M3 | `deg Ē = d`: a corollary of M1, M2 and `deg_divOf` on `C̄`. | L4 |
| M4 | Support facts per place `P` (M-1). | L5 |

Per-place flatness (`deg redPlace P = deg P`) appears in none of M1–M4.

### H-2 (High). A per-place upper bound `deg redPlace P ≤ deg P` holds at every place, mixed ones included, without Hensel

Each chart alone gives `≤ deg P` (§19.22). The sum of the two charts is bounded by putting **both** charts'
conditions into **one** Riemann–Roch space on `C̄`.

**Notation.**
- `Λ_m = span_{ℤ_(p)}{x^a·wⱼ : a + δⱼ ≤ m}`. By `LSub_xInf_eq_span`, `Λ_m ⊗ ℚ = L_C(m·x_∞)`.
- Its reduction spans `L_{C̄}(m·x̄_∞)`. The same lemma holds on `C̄` with the same `δ`: `goodRedC` is `checkAccept`
  over `𝔽_p` with the same `δ`.
- `ℓ(m·x_∞) = ℓ(m·x̄_∞)` by `finrank_LSub_xInf` (both are `Σⱼ lenN`).

**Claim.** For a finite place `P` (or an infinite place `w`) of `C`, write `Ē = redPlace P = Ē_aff + Ē_inf`. Then
`deg Ē ≤ deg P`.

**Proof, for `m ≫ 0`.**

1. **`V_m := L_C(m·x_∞ − P)` has dimension `ℓ(m·x_∞) − deg P`** (sandwich, S4 below).
   - Let `μ̃` be the primitive minimal polynomial of `x(P)`, of degree `d_P`. Then
     `D₀ = m·x_∞ − Z(μ) ≤ m·x_∞ − P ≤ m·x_∞`.
   - `L(D₀) = μ·L((m − d_P)·x_∞)` has exactly known dimension, and `deg Z(μ) = n·d_P` (`deg_divOf_poly`).
   - So `ℓ(m·x_∞) − ℓ(D₀) = deg(m·x_∞) − deg D₀`.
   - `ell_cost` bounds each of the two steps by its degree, so both bounds are tight.
   - For an infinite `w`, use `(m − 1)·x_∞ ≤ m·x_∞ − w ≤ m·x_∞`.
2. **The lattice reduces to a space of the same dimension.** `V_m ∩ Λ_m` is saturated in the free `ℤ_(p)`-module
   `Λ_m`.
   - The quotient is torsion-free and finitely generated, hence free (`Module.free_of_finite_type_torsion_free'`,
     once `Zq` has its PID instance).
   - So `V_m ∩ Λ_m` is a direct summand of rank `dim V_m`.
   - Its reductions span a `K̄`-space `V̄_m ⊆ L_{C̄}(m·x̄_∞)` of the same dimension.
3. **`V̄_m ⊆ L_{C̄}(m·x̄_∞ − Ē_aff − Ē_inf)`.**
   - Take `f ∈ V_m ∩ Λ_m`. After a prime-to-`p` integer scale, `f` is a `latQ` vanishing at `P`, so `f̄ ∈ redIdeal P`.
     Hence `div f̄ ≥ Ē_aff` at the affine places.
   - If `x ∉ v`, then `t^m·f ∈ Λ_∞` and it vanishes at `P`, so `(t^m f)‾ ∈ redIdealInf P`. Hence
     `ord(f̄) ≥ −m·e(w̄) + Ē_inf(w̄)` at each place `w̄` over `t̄ = 0`.
   - The two supports are disjoint, so both conditions together define one `L`-space.
4. **On `C̄`, `ℓ(m·x̄_∞ − Ē) = ℓ(m·x̄_∞) − deg Ē`** (the same sandwich).
   - Affine part: `μ̄ ∈ redIdeal P` (`μ̃(x)` vanishes at `P`), so `Ē_aff ≤ div₀^{aff}(μ̄)`. If `μ̄` is a unit,
     `Ē_aff = 0`.
   - Part at infinity: `(μ̃^rev)(t) ∈ Λ_∞ ∩ P`, so `Ē_inf ≤ d_P·x̄_∞`.
   - For an infinite `w`, `t ∈ Λ_∞ ∩ w` gives `Ē ≤ x̄_∞`.
   - Then `D₀ = m·x̄_∞ − div₀^{aff}(μ̄) − d_P·x̄_∞ ≤ m·x̄_∞ − Ē ≤ m·x̄_∞`.
   - `L(D₀) = μ̄·L((m − d_P − k₁)·x̄_∞)`, where `k₁ = deg μ̄`. Its degree gap is `n(d_P + k₁)`, which equals the
     dimension gap, so it is tight.
5. **Conclusion.** `ℓ(m·x_∞) − deg P = dim V̄_m ≤ ℓ(m·x̄_∞) − deg Ē`, so `deg Ē ≤ deg P`. ∎

The argument never splits `μ̃`. A mixed place's integral and non-integral points are both counted in the single space
of step 3, which is exactly what each chart alone cannot do.

### H-3 (High). With H-2, L3 follows by a squeeze; flatness is a by-product

**Given:**
- (i) `div ā ≤ redDiv(div a)` at every place of `C̄`. The affine half is `div_le_redDiv_aff`; the half at infinity
  is the same proof on `Λ_∞`.
- (ii) H-2.
- (iii) `deg div ā = 0` (`deg_divOf` on `C̄`).

**Step 1: `redDiv(x_∞) = x̄_∞`, as divisors.**
- Apply (i) at infinity to `t` (`div t = x_∞ − (x)_0`). Places with `x = 0` have no part at infinity under the
  amended `redPlace`. This gives `ord_{w̄}(t̄) ≤ redDiv(x_∞)(w̄)` at every `w̄` over `t̄ = 0`.
- Summing: `n = deg x̄_∞ ≤ deg redDiv(x_∞) ≤ n`, the last step by H-2 on `x_∞`'s places.
- So equality holds at every place.

**Step 2: the squeeze.** Take `a ∈ Λ` with `ā ≠ 0`. Write `div a = Z − Π`, with `Z, Π ≥ 0` and `Π ≤ m·x_∞`.
- `deg redDiv(div a) = deg redDiv Z + deg redDiv(m·x_∞ − Π) − deg redDiv(m·x_∞) ≤ deg Z + (nm − deg Π) − nm = 0`.
  The inequality uses H-2 on the two effective divisors and Step 1.
- (i) and (iii) give `0 = deg div ā ≤ deg redDiv(div a)`.
- So `deg redDiv(div a) = 0`. A pointwise inequality between divisors of equal degree is an equality, so
  `redDiv(div a) = div ā`. This is M1.

**By-product.** Every upper bound used in Step 2 must be tight. Taking `a = μ̃(x)`, every place over `μ` has
`deg redPlace = deg`, which is per-place flatness for all places, mixed ones included.

**Hidden dependency.** (i) at `t̄ = 0`, applied to `t^M·a` for `a ∈ Λ`, needs Step 1 pointwise, not only in degree.
Step 1 provides that.

**L3 assembly.**
- Write `φ = a/b` with `b = h(x)`, where `h ∈ ℤ[x]` is primitive.
- Let `a = p^k·h·φ`, with `k` minimal such that `a ∈ Λ`. Then `ā ≠ 0` by `IntP_div_of_redK`.
- Set `φ̄ = ā/b̄`. Then `redDiv(div φ) = div ā − div b̄ = div φ̄`.

### M-1 (Medium). L5 needs per-place support statements that §19.7 and §19.21 do not list

`CheckI R (normCoord C E x) x_A d` requires `normCoord(E) = Π_P (μ_P^{f_P})^{E(P)}` to be `p`-integral and to reduce
to `(X − x̄_A)^d`.

**Why `Ē = d·Ā` with degree facts is not enough.** It does not give, per place, either of these:
- (a) `p ∤ lc(μ̃_P)`;
- (b) every root of `μ̄_P` equals `x̄_A`.

The fibre sums from M1 mix `P` with the other places over `μ_P`.

**Cheap proofs, by lying-over** (`Ideal.exists_ideal_over_prime_of_isIntegral`). `M_P = Λ/(Λ∩P)` is integral over
`ℤ_(p)[x]/(μ̃_P)` (Gauss gives `Λ∩P∩ℤ_(p)[x] = μ̃_P·ℤ_(p)[x]`). The same holds at infinity over `ℤ_(p)[t]/(μ̃_P^rev)`.

- **(a)** If `p ∣ lc(μ̃_P)`, then `(p, t)` is a prime of `ℤ_(p)[t]/(μ̃^rev)`. A prime of `M_P^∞` lies over it, so some
  prime of `Ō_∞` over `t̄ = 0` contains `redIdealInf P`, and `Ē_inf(P) ≠ 0`. That contradicts `Ē = d·Ā` with `Ā`
  affine.
- **(b)** Each irreducible factor of `μ̄_P` gives a prime `(p, π)` of `ℤ_(p)[x]/(μ̃_P)`. A prime of `M_P` lies over
  it, and that gives a place in the support of `redPlace P`, which must be `Ā`.
- **Infinite places in `E`** are excluded by H-3's by-product (`deg redPlace w = deg w ≥ 1`, at infinity).

Estimate: 150–300 lines.

### M-2 (Medium). §19.21's Riemann–Roch claim overstates what is missing; the answer to brief question 3

§19.21 says that excluding spurious factors "needs `ℓ(D̄) ≤ deg D̄ + 1 − g` for large degree", that is, Riemann–Roch's
upper bound.

**What H-2 actually needs** is narrower: `ℓ(m·x̄_∞ − Ē) = ℓ(m·x̄_∞) − deg Ē` for `m ≫ 0`, for `Ē` lying between
`m·x̄_∞` and a divisor of the form `(principal) + c·x̄_∞`.

**That follows from what is in Lean**, through the "sandwich" lemma S4:
- if `D₀ ≤ D ≤ D₂` and `ℓ(D₂) − ℓ(D₀) = deg D₂ − deg D₀`, then `ℓ(D₂) − ℓ(D) = deg D₂ − deg D`;
- this comes from `ell_cost` together with `finrank_LSub_xInf`;
- size: 80–150 lines.

**Full Riemann–Roch** (the upper bound for every `D` with `deg D ≥ 2g − 1`) needs a canonical divisor and duality,
or Weil's repartitions. None of that is in GC/K. My estimate is 2,500–4,000 lines or more, with high uncertainty. It
is not worth it for C5c, because the sandwich does what is needed.

The signed amendment to `redPlace` stays harmless and need not be revisited.

### M-3 (Medium). Route (a)'s estimate is optimistic, and its "lighter forms" have a trap

- **Factor lifting.** It is missing from Mathlib (I agree with §19.22's check). 500–900 lines is plausible.
- **The CRT split `ℤ_p[x]/(gh) = ℤ_p[x]/(g) × ℤ_p[x]/(h)`.** It is valid, since `(g, h) = 1` because `g` is monic
  with integral roots and `h̄` is a unit constant.
- **Base change and glue.** `M ⊗ ℤ_p` for a module that is not finitely generated over `ℤ_(p)`, the identification
  of `(M ⊗ ℤ_p)/p` with `M/pM` through `Zq → ℤ_p`, and the descent of `𝔽_p`-dimensions to `K̄`-counts of
  `factorsFin`. Together I put this at 1,000–1,600 lines, not 900–1,500.
- **My total for (a): about 1,800–3,000 lines, high variance.**
- **The trap: idempotent lifting in `ℤ_p[x]/(μ̃)`.** In the mixed case that ring is not finite over `ℤ_p` and not
  `p`-adically complete (`1 + p·x` is not a unit). So Mathlib's idempotent-lifting lemmas for nilpotent kernels or
  complete rings do not apply directly. Making them apply needs restricted power series, which is not lighter.
- **`PadicAlgCl` points** are D-C5c-2 (b), the residue-field identification already rejected in §19.6.

### M-4 (Medium). The inequality at infinity and the place correspondence are on every route's critical path

The addendum lists as not built: `div ā ≤ redDiv(div a)` at `t̄ = 0`, and the correspondence between finite places
with `x ≠ 0` and primes of `OC C.atInf` not over `t`.

- Route (a), the sections squeeze and the fallback route all need both.
- §19.21's table does not show them as a separate line. Budget them explicitly: 400–700 lines, mostly a generic copy
  of the affine proof.

### L-1 (Low). A degree-free fallback: local principalization

If H-2's lattice-rank step S3 proves awkward, M1 can also be had exactly, with no degrees, by this route.

- **The local generator.** Localize `Λ` at the contraction `𝔪` of a place `m̄` of `C̄`. `(Λ/p)_{𝔪}` is a DVR:
  `goodRedC` is `checkAccept` over `𝔽_p`, so `Λ/p` is Dedekind through GC/K. Choose `g ∈ 𝔭 = Λ∩P` whose image
  generates `𝔭(Λ/p)_𝔪`.
  - For `h ∈ 𝔭`: `h − gu = p·h₁`, and `h₁ ∈ 𝔭` because `p ∉ 𝔭` and `𝔭` is prime. Iterating and applying Krull's
    intersection theorem (`Ideal.iInf_pow_eq_bot_of_isLocalRing`, in `Λ_𝔪/gΛ_𝔪`) gives `𝔭Λ_𝔪 = gΛ_𝔪`.
- **The factorization.** Peel `a = Π g_P^{ord_P a}·b`.
  - `b` is a unit: otherwise some minimal prime over `b` avoids `p`. If every minimal prime contained `p`, then
    `p ∈ rad(b)`, so `p^k = bc`, and since `p` is prime and `b ∉ (p)`, `b` would be a unit. That prime would give a
    place `P` with `ord_P b > 0` (`Ideal.exists_minimalPrimes_le`, `Ideal.sInf_minimalPrimes`).
  - Reducing gives `ord_{m̄}(ā) = Σ ord_P(a)·count(m̄, redIdeal P)` exactly.
- **Cost.** It needs `Λ` as a Noetherian ring object, its localizations, and `Λ/p ≅ OC(C_{𝔽_p})`. About 700–1,100
  lines.
- **Comparison.** It is more new commutative-algebra plumbing than the squeeze, and it makes the proved affine
  inequality redundant. Keep it as the fallback.

### L-2 (Low). M2 (`Ā` is one place of degree 1) is cheap and should be listed

Assume `x_A` and the `wᵢ(A)` are `p`-integral (from ckPrime's tube hypotheses; to confirm at build).

- `redIdeal A` contains `x̄ − x̄_A` and `w̄ᵢ − w̄ᵢ(A)`. These generate a maximal ideal `m̄_A` with `Ō/m̄_A = K̄`, because
  `Ō` is spanned by the `w̄ᵢ` over `K̄[x]`.
- With `redIdeal A ≠ ⊤`, this gives `redIdeal A = m̄_A`.
- The part at infinity is 0: `(1 − x_A·t)‾` is a unit at `t̄ = 0`. If `x_A = 0`, the amended definition omits that
  part anyway.

Estimate: 80–150 lines. It is not in §19.7.

## 5. Recommendation: the "sections squeeze", a named cheaper route

**Lemma list.** All pieces are over `ℚ`, `ℤ_(p)` and `K̄`. There are no `ℤ_p` and no points.

| id | lemma | lines |
|---|---|---|
| S1 | place correspondence `C` ↔ `C.atInf` at `x ≠ 0`; φ-compatibility of the two reductions (`(t^M a)‾ = t̄^M·ā`) | in "plumbing" |
| S2 | `div_le_redDiv_inf`: the inequality at `t̄ = 0` (generic copy of `div_le_redDiv_aff`) | 400–700 (S1+S2; M-4) |
| S3 | saturated `ℤ_(p)`-sublattice of `Λ_m`: its reduction has `K̄`-dimension equal to its `ℚ`-dimension (PID instance for `Zq`, free summand, `𝔽_p → K̄`) | 250–400 |
| S4 | sandwich: tight `ℓ` along `D₀ ≤ D ≤ D₂`, from `ell_cost`, with the instances `L(D − div h) = h·L(D)` | 80–150 |
| S5 | `deg redPlace P ≤ deg P` for every place (H-2) | 300–500 |
| S6 | `redDiv x_∞ = x̄_∞` (H-3, step 1) | 50–100 |
| S7 | squeeze: `redDiv(div a) = div ā` for `a ∈ Λ`, `ā ≠ 0`; per-place flatness as a corollary | 150–250 |
| S8 | L3 assembly (`φ = a/b`, `φ̄ = ā/b̄`) | 150–300 |
| S9 | L5 support lemmas by lying-over (M-1) | 150–300 |
| S10 | M2: `redPlace A = single w̄_A 1` (L-2) | 80–150 |

**Totals.**
- S3–S10: about 1,200–2,150 lines.
- C5c-3 with §19.21's plumbing (600–900) and S1–S2: about 2,100–3,300. That is inside 2,000–4,000 and well under the
  5,200 stop rule.
- Route (a): 4,000–6,000 by §19.22, and probably more by M-3.

**Risks to check first.**
- **S3's PID instance for `Zq`.** It is a `Subring ℚ`, and I did not check whether a DVR or PID instance exists on
  the branch. It is cheap to probe.
- **S1's correspondence.** It is needed whatever route is taken.

If S3 stalls, fall back to L-1. That is still Hensel-free.

**Before committing to the build, check H-2 step 3** on the §19.22 example `p·x² + x + 1`, or on a curve with a mixed
place: whether the reductions of `V_m` really satisfy both chart conditions. It is the one step where the two charts
meet. Step 3 needs `t^m·f ∈ Λ_∞` for `f ∈ Λ_m`, which follows from `Bi = z^δ·B`, a `goodRedC` condition.

**Recommendation:** the sections squeeze (S1–S10), not route (a) and not the Riemann–Roch route.

---

**Provenance.** The report above is `~/scratch/review-adr65-flat/REPORT.md`, verbatim.
- The review session's transcript is `~/.claude-judd/projects/-home-claude-risch/520dd83b-….jsonl`. It shows exactly
  one `Write` of REPORT.md and no later edit; the only other use of the path is a `cat` to print it.
- The `Write`'s content equals REPORT.md (16,725 characters, byte-equal; `~/scratch/adr65/c5c3/prov/ops.json`).
- The review worktree `~/scratch/review-adr65-flat/wt` (detached at `50fc14f2`, clean) was removed after the review.

**Resolutions.** The lead (2026-12-16) adopted the recommendation: the "sections squeeze" (S1–S10), not route (a) and
not the Riemann–Roch route.

- **Risks checked before building:**
  - **S3's PID instance:** missing on the branch, now added. `Zq q` is the localization of `ℤ` at `(q)`
    (`isLocalization_Zq`), so it is a DVR and a PID (`Risch/GC/C5c/ZqPID.lean`, `5465ab45`).
  - **H-2 step 3 on a concrete mixed place:** passes.
    - The curve is `y² = x³ + x + 1` at `p = 5`, with the place `P` over `μ = 5x² + x + 1`. Its roots have 5-adic
      valuations 0 and −1. `P` has degree 4 (the resultant is irreducible).
    - For `m = 6, …, 9`, `V_m = L(m·x_∞ − P) ∩ Λ_m` has dimension `2m − 4` and its reduction has full rank.
    - Every reduced element vanishes at both affine points over `x̄ = −1`, and its pole at the ramified point at
      infinity has order `≤ 2m − 2`. These are both charts' conditions.
    - Controls: `x` fails only the affine condition, and `(x+1)·x^{m−1}` fails only the condition at infinity.
    - Script and output: `~/scratch/adr65/c5c3/h2/`, run under PARI with `nice -n 19` and no lock.
- **H-1, H-2, H-3:** adopted as the route (ADR 0065 §19.24).
- **M-1** (L5's per-place support facts, by lying-over): added to the plan as S9.
- **M-2:** recorded in §19.24. §19.21's "needs Riemann–Roch's upper bound" is superseded by the sandwich (S4).
- **M-3:** noted. Route (a) is retired.
- **M-4** (the inequality at infinity and the place correspondence): budgeted explicitly as S1–S2.
- **L-1** (local principalization): kept as the recorded fallback if S3 stalls.
- **L-2** (`Ā` is a single place of degree 1): added to the plan as S10.
