# Superelliptic scoping: residue-free integrands on `yⁿ = T`, `n ≥ 3` (draft, for the lead's review)

Status: **draft, for the lead's review.** Branch `superelliptic-scope`. Read-only for the library:
no Lean file changes, no merges. Follows `notes/research/v2-stage2b-scope.md` §9 (cited **2b-note**),
ADR 0011 (stage 2a, built; cited **ADR 0011**) and its build log. Everything marked *our reading* is
this session's interpretation, not a statement of a source.

The request (lead, 2026-11-10): a scoping note for residue-free superelliptic integrands, the
analogue of stage 2a for the 82 entries of 2b-note §9 (17 Rubi elementary, 65 special). It covers
the eigen-splitting under `y ↦ ζ·y` as the analogue of the odd part and the constant fields it
needs; explicit places and local parameters; the residue-free Liouville theorem and the degree
bound (H5/H6's analogues); what stage 2a's code reuses; the corpus reach; and stages with
timeboxes.

## Summary

- **The class.** `yⁿ = T` with `n ≥ 3` and `T ∈ ℚ[x]` squarefree of degree `≥ 2` (genus `≥ 1`). The
  integrand's non-rational part has **no residues**. Every one of the 82 entries is in this class
  after the front end's normalization: all 215 superelliptic entries have a squarefree normalized
  `T` (§6).
- **The analogue of the odd part.** The derivation preserves the grading by powers of `y`, so the
  integrand splits over `ℚ(x)` into components `f_k = a_k·y^k`, the eigenvectors of `σ : y ↦ ζ·y`.
  **H4′:** `f` is elementary iff every `f_k` is. It is proved with `ζ_n` in the realization's
  constants, which every realization has (`C` algebraically closed). **The run and the
  certificates use only `ℚ`;** no number field is needed (§2).
- **One uniform family of expansions replaces stage 2a's four kinds of places.** It is `x = α + tⁿ`
  at every finite `α` and `x = t^{−n}` at infinity, with `y` any `n`-th root (Hensel). They are
  not all true places, and H5's interface does not need them to be.
  - With this family, **finite residues need no case analysis:** after the Hermite check, the
    expansions have no negative powers.
  - **At infinity the residue vanishes automatically unless `n | k·deg T`** (§3).
  - **"No poles ⇒ constant" gets a shorter proof:** project to a component, raise it to the
    `n`-th power to land in `C(x)`, and use a simple root of `T` (§3.4).
- **H5′/H6′ are ADR 0011's H5/H6 with `(2, 1, P)` replaced by `(n, k, T)`.**
  - H5′ (residue-free Liouville) is H5's proof almost line for line.
  - H6′: an antiderivative's component is `b·y^k` with `b ∈ C[x]`, `n·T·b′ + k·T′·b = n·c` and
    `deg b ≤ deg c + 1 − deg T` (§4).
  - **The one genuinely new lemma is irreducibility of `Yⁿ − T` for composite `n`.** Mathlib
    covers primes and odd `n`; `n = 4` is 58 of the 82 entries. It has a short valuation proof
    at a simple root.
- **Corpus reach** (untrusted prototype, §6), of the 82:
  - **17 `integral` and 65 `notElementary`, 0 differences from Rubi.** The 65 are proved where
    Rubi's special-function answers only presume it.
  - **Independent checks agree on all of them:** a generous ansatz with no Hermite step and no
    bound (82 of 82), Chebyshev's theorem on binomials (62 of 62 that have the binomial shape),
    and Rubi's log-free elementary answers (17 of 17).
  - **With a stage-2a-style front end** (radicand a polynomial as written), the count is **80
    answers: 15 `integral` and 65 `notElementary`.** The other 2 have a radicand with a
    denominator, `(1 + 1/x²)^{1/3}`, which is branch-sensitive as ADR 0011's R6.
  - **None of the 133 entries with residues is reached**, not even by refuting one residue-free
    component: every superelliptic entry has exactly one non-rational component.
- **Two scope cuts at no corpus cost** (§9, questions 1–2):
  - **Drop the residue at infinity `ρ_k`.** It matters only for refuting a component with
    `n | k·deg T`: 0 of the 65 refutations. The 3 entries with `n | k·deg T` all answer
    `integral`, which a differentiated antiderivative proves without residues. That removes
    ADR 0011's `ResInf.lean` analogue.
  - **Make `inv` monomial only:** no entry inverts a sum involving `y`.
- **Reuse.** Most of `Risch/Hyp/` is reused as is or as a direct pattern (§5, file by file): `Laurent.lean`,
  `expand`, H5's proof, `combo_order`, `HasLF`, `hasLF_psi`, `checkLin`. **New:** `n`-th roots,
  `n` coordinates and `liftN`, `σ` of order `n`, and the irreducibility lemma.
- **Plan** (§8): S0 (the ADR and sign-off) plus S1–S4, **2,200–5,300 Lean lines** (without `ρ_k`),
  caps summing to 11 working days, calendar guess 4–7 days. ADR 0011 built 3,441 lines in about
  two days against a 5,600–15,900 estimate.

## 0. Sources

### 0.1 Read for this note

- **ADR 0011** (all of it), and its Lean: `Risch/Hyp/Places.lean`, `Liouville.lean`,
  `Units.lean`, `Explicit.lean` (declarations and the proofs named below), `Defs.lean` (E1–E3),
  `Split.lean` and `Bound.lean` (declarations). Line counts are from `wc -l` on `main`
  (`72e19cc`).
- **2b-note §9** and its triage `notes/research/v2-stage2b/sup_triage.py`, with the triage's saved
  output `~/scratch/sup/sup.json` (2026-11-10, 5,309 rows; the same script, `diff` empty).
- **Bronstein, *Symbolic Integration Tutorial*** (`~/sources-local/bronstein1998-tutorial.pdf`), §2.2
  "Simple radical extensions", pp.14–15 (printed): for `E = K(x)[y]/(yⁿ − a)` the integral basis
  (11) is `wᵢ = z^{i−1} / Π_j H_j^{⌊(i−1)j/n⌋}`, where `H = H₁H₂²⋯` is the squarefree
  factorization of the normalized radicand. "The Hermite reduction with respect to the above basis
  is always guaranteed to succeed", and the Hermite system (8) "becomes diagonal". p.17: "for
  simple radical extensions, the integral basis (11) is already normal at infinity". Read from
  the text layer, with formulas checked against the page layout.
- **Marchisotto & Zakeri, *An Invitation to Integration in Finite Terms*** (`~/sources-local/marchisotto.pdf`;
  College Math. J. 25(4), 1994), p.304 (printed; PDF page 12): **Chebyshev's theorem** (1853):
  `∫ x^p (a + b·x^r)^q dx` (rational `p, q, r`; `a, b, r ≠ 0`) is elementary iff at least one of
  `(p+1)/r`, `q`, `(p+1)/r + q` is an integer. The same page records that Chebyshev (1853) solved the
  logarithmic part of `∫ f/g · h^{−1/n} dx`, the single-radical class of this note. Text layer
  read; the theorem's statement checked against the page.
- **Trager's thesis** (`~/sources-local/trager1984-thesis.pdf`), pp.49, 54–55: cited as ADR 0011 cites it
  (residues of exact differentials vanish; the residue-free specialization of Ch. 5 §1). Re-read
  only to confirm that the argument is for an arbitrary curve: it does not use `y² = P`.
- **Mathlib** (pinned): `IsAlgClosed.exists_pow_nat_eq` (`FieldTheory/IsAlgClosed/Basic.lean:82`),
  `IsSepClosed.hasEnoughRootsOfUnity` and `HasEnoughRootsOfUnity.exists_isPrimitiveRoot`
  (`RingTheory/RootsOfUnity/AlgebraicallyClosed.lean`, `EnoughRootsOfUnity.lean:33`),
  `IsPrimitiveRoot.geom_sum_eq_zero` (`RootsOfUnity/PrimitiveRoots.lean:444`), the `Differential`
  instance on `AdjoinRoot p` for `[Fact (Irreducible p)] [Fact p.Monic]`
  (`FieldTheory/Differential/Basic.lean:96`), `HenselianRing.is_henselian` (used by ADR 0011's
  `exists_sqrt_ps`), `PowerSeries.binomialSeries` (`RingTheory/PowerSeries/Binomial.lean:47`), and
  `X_pow_sub_C_irreducible_of_prime`, `X_pow_sub_C_irreducible_iff_of_odd`
  (`FieldTheory/KummerPolynomial.lean:99`, `KummerExtension.lean:139`). Found by `grep` and their
  statements read; **not yet `#check`ed in a Lean file** (rule 1 applies at the ADR).

### 0.2 What this note adds (untrusted)

`notes/research/superelliptic-proto.py`: a producer prototype (SymPy, no Lean) run on all 215
superelliptic entries. It computes per-component Hermite parts, the residue at infinity, and the
bounded system of §4, and three independent checks (§6). Self-test: 24 cases, 0 failures.

## 1. The 82 entries

From 2b-note §9's triage (`~/scratch/sup/sup.json`) and this note's prototype
(`~/scratch/superell/proto2.json`, §6). `T` is the normalized radicand (a polynomial; a front
end takes the radicand as written, up to an `n`-th power of a rational constant).

| `N` | `T` (up to sign) | genus | entries | shape | Rubi | prototype |
|---|---|---|---|---|---|---|
| 4 | `3x² ± 2` | 1 | **56** | `x^{2j}·(±2 ± 3x²)^{−1/4 or −3/4}`, `j = −3 … 3` | special | `notElementary` |
| 3 | `27x² + 4` and its shifts `27x² ∓ 54x + 52/28` | 1 | 9 | `(2 + 3x)^{1,2,3}·(27x² + …)^{−1/3}` | special | `notElementary` |
| 3 | `x² − 3x`, `x² + 2x − 3`, `x² + 6x`, `x² − 1` | 1 | 7 | e.g. `(2x − 3)·(x² − 3x)^{2/3}` | elementary | `integral` |
| 3 | `x³ + x` (from `(1 + 1/x²)^{1/3}`) | 1 | 2 | `(1 + x^{−2})^{1/3 or 5/3}/x³` | elementary | `integral` (**branch-sensitive** radicand) |
| 3 | `x⁴ + 1`, `x⁴ − 4x` | 3 | 4 | e.g. `x⁷·(1 + x⁴)^{1/3}` | elementary | `integral` |
| 4 | `x³ + 2`, `x³ − 6x` | 3 | 2 | e.g. `(2 − x²)·(6x − x³)^{1/4}` | elementary | `integral` |
| 3 | `x⁶ − 1` | 4 | 1 | `(1 − x⁶)^{2/3}·(1 + x^{−6})` | elementary | `integral` |
| 5 | `x³ − 1` | 4 | 1 | `x⁸·(1 − x³)^{6/5}` | elementary | `integral` |

**Observations** (*our reading*):
- **Two families make up 65 of the 82,** and they are the 65 special entries:
  - **56 on `y⁴ = ±(3x² ± 2)`**, Rubi file `1.1.2.2`, lines 1179–1244, `x^{2j}` against the
    `−1/4` and `−3/4` powers. Chebyshev's theorem refutes all 56: with `p = 2j`, `r = 2` and
    `q = −1/4` or `−3/4`, `(p+1)/r = j + ½` is not an integer, nor is `j + ½ + q`.
  - **9 on `y³ = 27x² + …`**, Rubi file `1.2.1.2`. These are not binomials, so Chebyshev does not
    apply; the prototype's system refutes them.
- **The 17 elementary entries have algebraic antiderivatives** (Rubi's answers contain no log or
  inverse-trig term: 17 of 17), as H5′ predicts for residue-free integrands.
- **Several elementary entries are genus 0 in disguise.** For example, `x·(x² − 1)^{7/3}` lies in
  the subfield `ℚ(x², y)`. The method does not care: the bounded system finds the algebraic
  antiderivative.
- **All 65 refutations are genus 1.** The elementary entries have genus 1, 3 and 4. Higher genus
  costs nothing extra: the method never computes the genus.

## 2. The eigen-splitting: the analogue of the odd part

**The grading.** On `L = C(x)(y)`, `yⁿ = T`, every element is uniquely `Σ_{k=0}^{n−1} a_k·y^k`
with `a_k ∈ C(x)` (when `Yⁿ − T` is irreducible, §3.4). The derivation preserves the grading:
`(a·y^k)′ = (a′ + (k/n)(T′/T)·a)·y^k`, from `n·yⁿ⁻¹·y′ = T′`. So the decomposition of the integrand
into components `f_k = a_k·y^k` is computed over `ℚ(x)` by reducing modulo `yⁿ − T`. **No root of
unity appears in the certificate or in the run.**

**The automorphisms.** For a primitive `n`-th root of unity `ζ ∈ C`, `σ : y ↦ ζ·y` (fixing `C(x)`)
is a differential automorphism of `L` (check on `y`: `σ(y)′ = ζ·y′ = σ(y′)`), and
`σ(f_k) = ζ^k·f_k`. The projection onto component `k` is

  `π_k(f) = (1/n)·Σ_{j=0}^{n−1} ζ^{−jk}·σ^j(f)`,

by `Σ_j ζ^{jm} = 0` for `n ∤ m` (`IsPrimitiveRoot.geom_sum_eq_zero`).

**H4′ (the analogue of H4): `f` has an elementary integral iff every `f_k` does** (with or without
new constants). If `f` has a Liouville form, so does each `σ^j f` (`liouvilleForm_map`), and so
does the `C`-linear combination `π_k f`: the coefficients `ζ^{−jk}/n` are constants (stage 2a's
`HasLF.add`, `HasLF.const_mul`). The converse adds. `f₀ = a₀ ∈ C(x)` always has one (stage 2a's
`hasLF_psi`: Hermite over `C` and `rt_identity`). Two consequences:

- **`notElementary` needs only one refuted component.** If some `f_k` (`k ≥ 1`) is residue-free and
  has no algebraic antiderivative, `f` is not elementary, whatever the other components are.
  Stage 2a has one non-rational component, so it never used this. Here it widens the reach (§6).
- **`integral` needs every component.** Each `f_k` with `k ≥ 1` is integrated as `b_k·y^k`; `f₀`
  is v1's (as stage 2a's even part: run alongside, not inside the answer type).

**Which constant fields.** *Our reading:*
- **The run and the certificates need only `ℚ`.** `T ∈ ℚ[x]`, the `a_k ∈ ℚ(x)`, the Hermite
  parts, the systems and the residue numbers at infinity are all rational (§3.3).
- **The proofs need `ζ_n` in the constants of the realization.** Every realization has `C`
  algebraically closed of characteristic 0 (as ADRs 0009–0011), so `ζ_n ∈ C` exists by Mathlib's
  `HasEnoughRootsOfUnity` instance for separably closed fields. No hypothesis is added.
- **Over `ℚ` itself the splitting is not given by automorphisms.** `ℚ(x)(y)` has only `y ↦ −y`
  (`n` even) or none (`n` odd) among the `y ↦ ζ·y`. So the proof cannot stay in a model with
  constants `ℚ`. It does not need to: the headline statements quantify over realizations with
  algebraically closed constants, as stage 2a's do.
- **Number-field constants** (ADR 0012's `LvlK`, ADR 0015) are **not needed** for this stage.
  They become needed only for log parts: 12 superelliptic entries have residues in `ℚ(ζ_N)`, and
  121 have residues in larger fields (2b-note §9). Those are out of scope (§7).

**Components on smaller curves.** If `g = gcd(k, n) > 1`, then `f_k` lies in `C(x)(y^g)`, a curve
`(y^g)^{n/g} = T` of lower degree. For example, `k = 2` on `y⁴ = T` is the hyperelliptic
`√T`-component. The uniform construction below handles every `k` alike; no case split is needed.
(For `gcd(k, n) = 1`, `y^k` generates `L` and satisfies `(y^k)ⁿ = T^k`. That isomorphism is not used.)

## 3. Places, local parameters, residues

### 3.1 One construction for every place (a simplification of ADR 0011's decision 6)

Stage 2a used four kinds of places:
- over a non-root `α`: `x = α + t`;
- over a root: `x = α + t²`, `y = t·√Q`;
- over a ramified `∞`: `x = t⁻²`;
- over an unramified `∞`: `x = t⁻¹`, with `y` from the recursion.

**Here one shape serves everywhere** (*our reading*):

- **finite `α ∈ C`:** `s = α + tⁿ`, and `yp` any `n`-th root of `T(α + tⁿ)` in `C((t))`;
- **infinity:** `s = t^{−n}`, and `yp` any `n`-th root of `T(t^{−n})`.

**The roots exist** because `T(s)` has order divisible by `n`:
- at a non-root it is `0`: `yp` is a unit;
- at a simple root it is `n`: `yp = t·Q(α + tⁿ)^{1/n}`;
- at `∞` it is `−n·d`: `yp = t^{−d}·lc^{1/n}·(1 + e(tⁿ))^{1/n}`.

An `n`-th root of a power series with nonzero constant term comes by Hensel, exactly as ADR 0011's
`exists_sqrt_ps`: `Xⁿ − C G` is monic and its derivative `n·rⁿ⁻¹` is a unit in characteristic 0.

**These are not all true places.** At a point with ramification `e < n`, `t ↦ s` is a degree-`n/e`
cover of the place's own parameter. **H5's interface does not need true places** (ADR 0011
decision 6: "a family of ring homs into `LaurentSeries C` with derivative compatibility, a residue
at each, and 'no poles ⇒ constant'"). What it needs holds for every such `(s, yp)`, with no
ramification computed:
- `φ : L → C((t))` is a ring hom (`liftH`'s generalization: `yp ↦` an `n`-th root of `T(s)`);
- `(φ z)_t = φ(z′)·s_t`, and `res(φ(v′)·s_t) = 0`;
- `res(φ(w′/w)·s_t) = ord φ(w) ∈ ℤ`.

ADR 0011's `Place.ld_phi`, `Place.res_deriv` and `Place.res_logDeriv` have exactly these proofs,
with `2yy′ = P′` replaced by `n·yⁿ⁻¹·y′ = T′`.

**The family is closed under `σ`:** `φ_{(s, yp)} ∘ σ = φ_{(s, ζ·yp)}`. Both are ring homs that agree
on `C(x)` and on `y`, so by `liftH`'s uniqueness. ADR 0011 needed a separate `Place.neg`, a
special case of this.

### 3.2 Residues at finite places: none to check

After the Hermite step (§4, the check "`c = r_k·T` is a polynomial"), a component is
`f_k = (c/T)·y^k`. At `s = α + tⁿ`:
- `ord φ(c/T) ≥ −n` (only at a root, where `ord T(s) = n`);
- `ord yp^k = k` at a root and `0` elsewhere;
- `ord s_t = n − 1`.

So `ord(φ(f_k)·s_t) ≥ −n + k + n − 1 = k − 1 ≥ 0` at a root, and `≥ n − 1` elsewhere. **The residue is
`0` because the expansion has no negative powers at all.** No parity argument and no case on the
kind of point is needed. This replaces ADR 0011's `res_place1`, `res_place2` and `res_place3`
(three proofs) by one order bound.

### 3.3 Residues at infinity: a rational number when `n | k·d`, else none

Put `d = deg T` and `lc = lc(T)`, and write `x = 1/u` at the level of formal computation, with
`T(1/u) = lc·u^{−d}·(1 + e(u))`. Then

  `(c/T)·y^k dx = −ζ^{jk}·lc^{k/n−1}·c(1/u)·u^{d(1−k/n)}·(1 + e(u))^{k/n−1}·u^{−2} du`

on the `j`-th branch. The `u`-exponents that occur are `−i + d(1 − k/n) − 2 + m` (with `i ≤ deg c`
and `m ≥ 0`). One of them is `−1` only if `d·k/n` is an integer. So:

- **if `n ∤ k·d`:** the residue is `0` at every place over `∞`. Nothing is checked;
- **if `n | k·d`:** the residue at the `j`-th place is `−ζ^{jk}·lc^{k/n−1}·ρ_k`, with the rational

  `ρ_k = Σ_i c_i · g_{i + 1 − d(n−k)/n}`,   `g = (1 + e)^{k/n − 1}`.

  `g`'s coefficients are rational, by Miller's recurrence `g₀ = 1`,
  `m·g_m = Σ_{j=1}^m ((r+1)·j − m)·e_j·g_{m−j}` with `r = k/n − 1`. ADR 0011's
  `sqrtSeries`/`invSeries` is the case `n = 2`, `k = 1` (`r = −1/2`), and its
  `resInfQ = Σ_{i≥m−1} c_i τ_{i−m+1}` is this formula with `d = 2m`.
  **The check would be `ρ_k = 0`.** It covers all `gcd(n, d)` places over `∞` at once, because the
  factor `ζ^{jk}·lc^{k/n−1}` is nonzero. **Recommended: defer it** (§9, question 1). Without it, a
  component with `n | k·d` can still be answered `integral`, but not refuted.

**If `ρ_k` is built, ADR 0011's lesson carries over** (its build log, "The places over `∞` for even `deg P` use the
recursion's own series"): build `yp` at `∞` from the recursion's coefficients (`G = (1+e)^{1/n}`,
with `Gⁿ = 1 + e` proved from the recurrence), so that "the residue is `ρ_k` times a nonzero
factor" is a computation, not a uniqueness argument.

**In the 82 entries `ρ_k` is rarely needed** (§6): `N = 4`, `T` quadratic, `k ∈ {1, 3}` has
`4 ∤ 2k`, and `N = 3` with `T` quadratic has `3 ∤ 2k`. It is needed for `T` of degree 3 or 6 with
`N = 3`: 3 entries (`x³ + x` twice, `x⁶ − 1`), all `integral`, so they do not need `ρ_k` at all (§9, question 1).

### 3.4 "No poles ⇒ constant", and irreducibility (H1′)

**A shorter argument than stage 2a's degree count** (*our reading*): let `w ∈ L` with
`ord φ_p(w) ≥ 0` at every place `p` of the family.

1. **Each component has no poles either.** `φ_p(π_k w) = (1/n)·Σ_j ζ^{−jk}·φ_{σ^j p}(w)`, and
   `ord` of a sum is at least the minimum of the orders.
2. **So `g = (w_k y^k)ⁿ = w_kⁿ·T^k ∈ C(x)` has no poles at `α + tⁿ` for any `α`, nor at `t^{−n}`.**
   Hence `g` is constant: ADR 0011's `const_of_places`, whose proof already handles `s` and
   `sq2 s`. The generalization is `s ↦ s(tⁿ)`, with `order` multiplied by `n`.
3. **If `w_k ≠ 0` with `0 < k < n`, this is impossible.** Then `T^k = g·w_k^{−n}`. At a simple root
   `α` of `T`, the expansion at `α + t` gives `k = n·ord(w_k^{−1})`, which contradicts `0 < k < n`.
4. **So `w = w₀ ∈ C(x)` has no poles, and is constant.**

This needs only "no poles", not "no zeros or poles", and it **does not treat the places over `∞`
one by one.** ADR 0011's decision 6 needed both places over `∞` separately, and `halves`, because
`(w + σw)/2` was bounded place by place. Step 1 does the same for every `k` at once.

**Irreducibility of `Yⁿ − T` over `C(x)`** (needed for unique coordinates and for H10′'s field).
Mathlib's lemmas cover `n` prime and `n` odd, not `n = 4`, which is 115 of the 215 superelliptic
entries and 58 of the 82. A direct proof (*our reading*):
- suppose `Yⁿ − T = p·q` with `0 < deg p < n`;
- map the factorization to `C((t))[Y]` at `s = α + tⁿ` for a simple root `α` (so `ord T(s) = n`),
  and evaluate at `Y = yp`, an `n`-th root of `T(s)` of order 1;
- one factor, say `p`, of degree `r < n`, vanishes at `yp`. Its terms `a_i(s)·yp^i` have orders
  `n·ord_α(a_i) + i`, pairwise distinct mod `n` for `i < n`;
- so the minimum is attained once, and the sum is nonzero: a contradiction.

The same valuation argument gives **linear independence of `1, y, …, y^{n−1}`** directly.
**Scope: `T` squarefree with `deg T ≥ 2`** (§4, E3′), so a simple root exists. That is the case
for all 82 entries after normalization (§6).

## 4. The theorems: H-analogues

**The input class** (*our reading*):
- `yⁿ = T` with `n ≥ 3`, and `T ∈ ℚ[x]` squarefree of degree `d ≥ 2`. Squarefreeness is checked by
  a Bézout pair `s·T + t·T′ = 1`, as `checkCurve`.
- For `n ≥ 3` and squarefree `T` the genus is `g = 1 − n + ½((n−1)d + n − gcd(n, d))`. So
  **`g ≥ 1` iff `d ≥ 2`**; `d = 1` is genus 0, G0-Q's class.
- The integrand is given by a source in `x` and `y` (ADR 0009's `XYExpr`), reduced to components
  `a_k` modulo `yⁿ − T`.

**The run, per component `k ≥ 1` with `a_k ≠ 0`.** Witnesses only (rule 9c):
1. **Hermite.** The witness is `h_k ∈ ℚ(x)`. The run computes
   `c_k = (a_k − h_k′ − (k/n)(T′/T)·h_k)·T` and checks that it is a polynomial. By Bronstein
   §2.2, for squarefree `T` the integral basis is `{1, y, …, y^{n−1}}` and Hermite reduction
   always succeeds; it fails to give a polynomial `c_k` exactly when a finite residue is nonzero.
2. **Infinity.** If `n ∤ k·d`, there is nothing to check (§3.3). If `n | k·d`, a component whose
   system (step 3) is inconsistent is **refused** (`residueAtInfinity`), not refuted. This is
   the recommended scope (§9, question 1). With `ρ_k` built instead, the run would compute `ρ_k`
   and refute when it is `0`. An `integral` answer never needs this step: the antiderivative is
   checked by differentiation.
3. **The system.** `n·T·b′ + k·T′·b = n·c_k`, with `b ∈ ℚ[x]` and `deg b ≤ deg c_k + 1 − d`.
   - **A solution `b`** gives `f_k = ((h_k + b)·y^k)′`.
   - **An inconsistency vector `λ`** refutes component `k`. The run computes `λ`'s columns
     `Lop_k(xʲ)` and its right side, as ADR 0011's `checkLin`.

**The answer.**
- **`integral`** when every component `k ≥ 1` has a solution. The antiderivative of the
  non-rational part is `Σ_k (h_k + b_k)·y^k`.
- **`notElementary`** when some component passed steps 1–2 and has an inconsistency vector.
- **refused** otherwise (a finite residue, a residue at infinity, a producer failure).

| # | stage 2a | analogue (informal) | proof (*our reading*) and stage-2a reuse |
|---|---|---|---|
| H1′ | H1 `checkCurve_irreducible` | a checked `T`: squarefree over every field of characteristic 0, `deg ≥ 2`, `Yⁿ − T` irreducible over `K(x)` | §3.4's valuation argument; Mathlib's prime/odd lemmas do not cover `n = 4` |
| H2′ | H2 `toH_sound` | a source's value is `Σ ev(a_k)·y^k` | induction, as H2; `inv` only of a component monomial (below) |
| H3′ | H3 | `ev` intertwines `d/dx`; `y′ = (T′/(nT))·y` | as H3 |
| **H4′** | H4 | `f` elementary iff every `f_k` is (both constant variants) | **§2**: `σ`, `π_k`, ζ from `IsAlgClosed`; reuses `HasLF`, `hasLF_psi` |
| **H5′** | H5 | **residue-free Liouville on `yⁿ = T`**: for `c ∈ C[x]` and `0 < k < n` with `n ∤ k·d` (or `ρ_k(c) = 0`, if `ρ_k` is built), if `(c/T)·y^k` has an elementary integral (new constants allowed), it has an antiderivative in `L` | **ADR 0011's proof almost verbatim** (Liouville; a ℚ-basis of the coefficients; `Σ βⱼ ν_p(wⱼ) = 0`; integer orders ⇒ all zero; no poles ⇒ constant). Changes: the place family of §3.1, §3.2–3.3's residues, and §3.4's constancy |
| **H6′** | H6 | if `v′ = (c/T)·y^k` with `c ∈ C[x]`, `0 < k < n`, then `π_k v = b·y^k` with `b ∈ C[x]`, `n·T·b′ + k·T′·b = n·c`, `deg b ≤ deg c + 1 − d` | project (`π_k` commutes with `′`); a pole of order `j ≥ 1` of `b` at a non-root gives order `j + 1` on the left; at a root, leading coefficient `(k − n·j)·Q(α)·β ≠ 0` since `0 < k < n`; degree: leading coefficient `(n·deg b + k·d)·lc ≠ 0`. ADR 0011's `combo_order` (the Euler operator) is the same identity |
| H7′ | H7 | an accepted `λ` excludes every such `b` over `C` (with `hc`) | as H7 with `Lop_k(b) = n·T·b′ + k·T′·b` |
| H8′ | H8 | every answer holds in every realization, for every producer | as H8, per component, with H4′ for `notElementary` |
| H9′ | H9 | each refusal occurs exactly when the checks fail, in order | definitional |
| H10′ | H10 | realizations exist over every algebraically closed `C` of characteristic 0 | `AdjoinRoot (Yⁿ − T)` over `RatFunc C`, Mathlib's instance; constants stay `C` (ADR 0016's `sqPol_constants` with `Yⁿ`; its "`v²·a` is constant" step becomes "`v_kⁿ·T^k` is constant", §3.4 step 3) |
| H11′ | H11 | the verdict at `∞` does not depend on `h_k` | **only if `ρ_k` is built** (with question 1 answered yes, the verdict at `∞` reads only `n`, `k`, `d`): as H11, since `c` changes by `T·((Δh)·y^k)′/y^k` and a derivative's residue is `0` |
| H12′ | H12 | two checked certificates never give both answers | as H12 |

**The source language.** ADR 0009's `XYExpr` (`x`, `y`, `rat`, `add`, `neg`, `mul`, `inv`, `pow`)
reduces modulo `yⁿ − T` by convolution with wrap-around times `T`. **`inv` is the one design
choice:**
- the inverse of a monomial `a·y^k` is `a⁻¹·T⁻¹·y^{n−k}`;
- a general element needs its norm, a degree-`n` expression (for `n = 3`,
  `a³ + b³T + c³T² − 3abcT`).

*Our recommendation:* define `inv?` for monomials only and refuse other sources (`sourceMismatch`),
so the evaluator stays small. **No entry needs more:** every one of the 215 superelliptic entries' sources has `y` only in monomial denominators (a `sympy` scan of the parsed sources for a negative integer power of a sum containing a fractional power: 0 of 215). A later option is an inverse witness
(`z·w = 1` checked).

**Pre-sign-off checklist, item 2 (degenerate settings), as seen from here:**
- `k` with `n | k·m_α`: impossible for squarefree `T` and `0 < k < n`;
- the zero integrand, and `c_k = 0`: `b = 0`;
- `deg c_k + 1 − d < 0`: only `b = 0`, as in ADR 0011's `N < 0` case;
- `T` with a non-`n`-th-power content (`3x² + 2`): harmless, since `lc^{1/n}` exists in `C` and
  never enters the run;
- `deg T = 1`: genus 0, refused;
- `T` not squarefree: refused.

These become machine-checked guards in the ADR.

## 5. What stage 2a's code reuses

`Risch/Hyp/` is signed off and merged. *Our recommendation:* a **new directory**
(`Risch/Super/`) that imports `Risch/Hyp/` and does not edit it (as ADR 0016's T4).

| stage 2a file (lines) | what it has | reuse |
|---|---|---|
| `Laurent.lean` (160) | `ld`, Leibniz, `res`, `res_deriv`, `res_logDeriv` | **as is** |
| `Places.lean` (144) | `IsTransc`, `expand`, `ld_expand`, `Place`, `phi`, `ld_phi`, `res_deriv`, `res_logDeriv` | `expand`/`ld_expand` as is; `Place` restated with `ypⁿ = T(s)` (about 100 new lines, same proofs) |
| `Field.lean` (272) | `psi`, `iota`, `ratFunc_deriv_eq`, decomposition in `{1, y}`, `liftH` | `psi`, `iota`, `ratFunc_deriv_eq` as is. **The `n`-coordinate decomposition and `liftN` are new** (ADR 0016's `coord`/`liftHom` over `2^m` products is the closest model; here a power basis) |
| `Explicit.lean` (381) | Hensel square roots, `T`, `kap`, shifts, `sq2`, the four place kinds, their residues | Hensel: generalize to `n`-th roots (about 40 lines); `T`, `kap`, `aeval_shift`, `isTransc_*` as is; `sq2` generalizes to `t ↦ tⁿ`; **the per-kind residue proofs are replaced by §3.2's one bound** |
| `ResInf.lean` (306) | `sqrtSeries`/`invSeries`, `Sq`, `Tau`, `place4'`, `res_place4'` | **not needed if `ρ_k` is deferred** (question 1). The place at `∞` then needs only a Hensel root of `1 + e`, substituted at `u = tⁿ`, and "a series in `tⁿ` times `t^a` has residue 0 unless `n \| a + 1`" (the generalization of `res_sq2`). With `ρ_k`: one recurrence for `(1+e)^r` (`r = k/n − 1`) and one for `(1+e)^{1/n}`, on ADR 0011's pattern |
| `Units.lean` (286) | `order_*` lemmas, `ratFunc_const`, `const_of_places`, `const_of_orders` | `order_*`, `ratFunc_const` as is; `const_of_places` generalized (`sq2 → s(tⁿ)`); **`const_of_orders` replaced by §3.4** (shorter) |
| `Liouville.lean` (251) | `constantsAlgClosed`, `order_pow'`/`zpow'`/`prod'`, `Place.res_*`, `exists_common_den`, **H5** | helpers as is; **H5′ is H5's proof with `IsUsed` → the §3.1 family and `res_used_cy` → §3.2–3.3** |
| `Bound.lean` (342) | `euler`, `combo_order`, `order_*`, `poly_of_no_finite_poles`, H6 | `euler`, `combo_order`, `poly_of_no_finite_poles` **as is** (if their statements fit `n·T·b′ + k·T′·b`: to confirm at S3); H6′ restated |
| `Split.lean` (218) | `HasLF` and its lemmas, `hasLF_psi`, `sigma` (order 2), H4 | `HasLF`, `hasLF_psi` **as is**; `sigma` generalized to order `n` with `π_k` (H4′) |
| `Checks.lean`, `Defs.lean` (637) | E1–E7, H1–H3, H7, H9 | **patterns**: `checkCurve`, `checkLin`, `Lop`, `degBound`, `isPoly`, `pdeg`, `D0` reused **as functions**; `HElt` → an `n`-vector type |
| `Sound.lean`, `Exists.lean`, `Indep.lean` (512) | H8, H10, H11, H12 | patterns; H10′ from ADR 0016's `stage_succ` with `Yⁿ` |
| `scripts/hyp_frontend.py` (588) | front end, Hermite, `lin_witness`, Lean text | Hermite and `lin_witness` generalize directly (this note's prototype is that generalization); the rule-3 cross-check reused |

## 6. Corpus reach (untrusted prototype)

`notes/research/superelliptic-proto.py`, run on the 215 superelliptic entries of 2b-note §9
(`~/venvs/risch/bin/python -I notes/research/superelliptic-proto.py . ~/scratch/sup/sup.json --json
~/scratch/superell/proto2.json`; about 25 minutes). Self-test: 24 cases (honest inputs of every
exit, the Chebyshev and `ρ` helpers, and a corrected expectation: `∫(1 + x³)^{−1/3}` is elementary
with logs at infinity, so it must be refused, not refuted), 0 failures.

| triage class (2b-note §9) | Rubi | entries | prototype answer |
|---|---|---|---|
| residue-free | elementary | 17 | **17 `integral`** |
| residue-free | special | 65 | **65 `notElementary`** |
| residues in `ℚ(ζ_N)` | elementary | 12 | 11 refused (finite residue), 1 refused (residue at infinity) |
| residues larger than `ℚ(ζ_N)` | elementary / special | 79 / 42 | all refused (finite residue) |

- **0 differences from Rubi** (rule 14 / T3 expected quiet). **65 presumed → proved.**
- **The two residue tests agree on all 215 entries.** The triage's numerical contour residues and
  the prototype's exact Hermite and `ρ` checks answer exactly the 82 the triage called
  residue-free, and refuse the other 133.
- **Independent checks** (all in the prototype; any disagreement aborts the entry):
  - **A generous ansatz:** `b = q/den(a_k)²` with `deg q` large, no Hermite step and no H6′
    bound. It agrees on whether each component has an algebraic antiderivative, 82 of 82.
  - **Every `integral` antiderivative differentiates back exactly** (SymPy `cancel`), 17 of 17.
  - **Chebyshev's theorem** (Marchisotto–Zakeri p.304) applies to 62 of the 82 binomial-shaped
    entries and agrees on all 62: 56 not elementary, 6 elementary.
  - **Rubi's answers as a control,** as ADR 0011's:
    - Rubi's elementary answer has no log or inverse-trig term on every residue-free entry
      (17 of 17), and has one on every entry with residues (91 of 91).
    - 42 of the 65 special answers also contain a log or atan term, beside the special function.
      That is not a contradiction: the integral is still not elementary.
- **With a stage-2a-style front end, the reach is 80, not 82.** The front end takes the radicand as
  a polynomial as written (ADR 0011's rule 1, review R6). The 2 entries with radicand
  `1 + 1/x²` are branch-sensitive: `(1 + x^{−2})^{1/3} = (x³ + x)^{1/3}/x` holds on `x > 0`, but
  for `x < 0` the principal roots differ by a cube root of unity. They need a branch rule, a
  front-end matter (§9, question 2).
- **Other properties:**
  - **No refutation gain from partial components here.** Every superelliptic entry has exactly
    one non-rational component.
  - **The 215 entries' components all have `gcd(k, N) = 1` or `k = N/2`.** Only `k ∈ {1, 2, 3}`
    occur.
  - **`ρ_k` would be needed only by 3 entries** (`n | k·deg T`), all `integral`.
- **Compared with stage 2a:** 80–82 answers against stage 2a's 483. **The 65 refutations are all
  genus 1, and 56 of them are a single Rubi block.**

## 7. Out of scope (recorded for later)

- **Components with residues.** Finite or at infinity, in `ℚ(ζ_N)` or larger: 133 of the 215
  (2b-note §9). They need the superelliptic log part: 2b-1's analogue over `ℚ(ζ_N)` (12 entries),
  then larger fields, and torsion on superelliptic Jacobians for refutations.
- **`T` not squarefree after normalization.** This needs Bronstein's basis (11) with
  `D_i = Π H_j^{⌊ij/n⌋}`. No residue-free entry needs it (§6).
- **The 57 genus-0 entries of index ≥ 3** (G0-Q's class, ADR 0009) and the 31 that collapse to
  `N = 1` (2b-note §9): not this stage.
- **Routing.** ADR 0017's `routeExpr2` would need a new entry for this run: a `toXY`-like
  computation for `yⁿ`. That is a follow-up ADR, as ADR 0017 was for the earlier entry points.
- **Several radicals with `n ≥ 3`** (the "general" classes of 2b-note §9).

## 8. Stages, timeboxes, stop triggers (sketch; the ADR fixes them)

**Calibration:**
- ADR 0011 estimated 5,600–15,900 Lean lines and built 3,441 in about two days (S1–S4).
- ADR 0013: about 510 lines against 900–2,400, in about one day.
- ADR 0016 S3: about 1,580 lines.

This stage is **reuse-heavy throughout**: every component has a stage-2a counterpart, and the
places are simpler (§3).

| stage | content | Lean lines | timebox |
|---|---|---|---|
| **S0** | the ADR: definitions E1′–E7′, statements H1′–H12′ in Lean (`sorry` proofs), the checklist with machine-checked degenerate rows, an independent review, **sign-off** | ~600 (draft + tests) | 2 days |
| **S1** | E1′–E7′ in `Risch/Super/Defs.lean`; H1′ (the valuation argument of §3.4), H2′, H3′, H7′, H9′; the tests | 700–1,500 | 3 days |
| **S2** | places: `n`-th roots by Hensel, the uniform family, `ld_phi`/`res_*`, closure under `σ`, the residue bounds (§3.2; at `∞` for `n ∤ k·d`, §3.3), "no poles ⇒ constant" (§3.4). Without `ρ_k` (question 1) | 600–1,500 | 2 days; **T2 at 2,000 lines** |
| **S3** | H4′ (`σ`, `π_k`), H5′, H6′ (H11′ only with `ρ_k`) | 500–1,300 | 2 days |
| **S4** | H8′, H10′, H12′; the front end and producer (from the prototype); the corpus runner, Lean corpus tests (time and peak memory measured), README | 400–1,000 (+ Python 500–900) | 2 days |

**Total Lean: 2,200–5,300 lines (without `ρ_k`; with it, add 300–700 and a day); caps sum to 11
working days; calendar guess 4–7 days.** On
ADR 0011's actual (about 60% of its own lower estimate), expect the lower half.

**Stop triggers (proposed):**
- **T0.** No library code before sign-off.
- **T1.** Anything under `Risch/DifferentialAlgebra/`, or a `Differential` instance beyond
  Mathlib's `AdjoinRoot` one: stop and report.
- **T2 (S2).** At 2,000 lines, or if the uniform family fails to give one of §3's properties. Stop
  with options:
  1. continue, with a revised estimate;
  2. if `ρ_k` was built (question 1 answered no), **drop it**: 0 corpus answers lost;
  3. narrow to `n` prime (Mathlib's irreducibility applies; **drops all 58 `N = 4` entries**: not
     recommended);
  4. stop at S1.
- **T3 (rule 14).** Stop on any `integral` ↔ `notElementary` difference against Rubi. Record each
  presumed → proved entry.
- **T4 (scope).** Non-squarefree `T`, nonzero residues, number fields, genus 0, and edits to
  `Risch/Hyp/`: refuse or stop.
- **T5.** Each new test's time and peak memory before gating (6,144 MB per job).
- **T6.** Any statement found false: stop with the counterexample.

## 9. Questions for the lead

1. **Defer `ρ_k` (the residue at infinity when `n | k·deg T`)?** *Recommended: yes.*
   - A component with `n | k·deg T` would still get `integral` when its system has a solution: a
     differentiated antiderivative needs no residue argument. When its system is inconsistent it
     would be refused (`residueAtInfinity`), not refuted.
   - **Corpus cost: 0 answers.** The 3 such entries are all `integral`.
   - **Saved:** ADR 0011's `ResInf.lean` analogue (306 lines there), the recurrence, H11′, and
     the S2 risk ADR 0011's build log names.
   - It can be added later behind the same check.
2. **The front end's radicand rule:** polynomial as written (ADR 0011's rule 1: refuse the 2
   `(1 + 1/x²)^{1/3}` entries; reach 80), or a branch rule now (reach 82)? *Recommended: rule 1
   now*, and the branch rule as the follow-up ADR 0011's R6 already records.
3. **`inv` for monomials only** (§4)? *Recommended: yes* (0 entries lost).
4. **Code location:** a new `Risch/Super/` importing `Risch/Hyp/` and not editing it (T4),
   rather than generalizing stage 2a to `n` with `y² = P` as an instance? *Recommended: new
   directory.* Stage 2a is signed off and merged, and its statements stay as they are.
5. **Priority.** The stage buys 80 answers, 65 of them proofs of non-elementarity, in about a week.
   The same curves' log parts need `ℚ(ζ_N)` and torsion (133 entries, §7), so they are a separate
   and larger stage. Where should this one go relative to the constants session's work and
   2b-3?

## Appendix: commands run (2026-11-10)

- `~/venvs/risch/bin/python -I notes/research/superelliptic-proto.py . ~/scratch/sup/sup.json
  --selftest`: 24 ok, 0 FAIL (after fixing a sign error in `rho_inf`'s exponent and one wrong
  expectation, both found by the self-test).
- `~/venvs/risch/bin/python -I notes/research/superelliptic-proto.py . ~/scratch/sup/sup.json
  --json ~/scratch/superell/proto2.json` (the corpus run; the counts in §6). A first run
  (`proto.json`) lost 2 rows to an exception in the Chebyshev cross-check, which overwrote the
  answer. The cross-check was made non-fatal and the run repeated.
- Statistics over `proto2.json` (inline `sympy`): components per entry, `ρ` need, inverse shapes,
  Chebyshev coverage, Rubi log terms.
- `pdftotext -layout` on `sources/bronstein1998-tutorial.pdf`, `sources/marchisotto.pdf` and
  `sources/trager1984-thesis.pdf`, with the pages in §0.1 read.
- `grep` in Mathlib (pinned) for the names in §0.1, and `wc -l Risch/Hyp/*.lean` (§5).
