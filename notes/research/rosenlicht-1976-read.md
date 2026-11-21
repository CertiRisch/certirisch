# Rosenlicht 1976: research read (unreviewed)

> **Unreviewed research output.** A read-only top-level research session (2026-11-06, briefed by
> the lead) read `~/sources-local/rosenlicht-1976.pdf` against the scoping note, the descent review and
> ADR 0006. Its findings have **not** been independently reviewed. Claims marked *our reading* are
> in no source. Its corrections R-1 to R-6 are resolved in the scoping note, the descent review
> note and ADR 0006 ("Errata after sign-off").

- **Report:** `~/scratch/rosenlicht1976/REPORT.md`, written by the session itself; copied
  verbatim below the rule.
- **Provenance check (2026-11-06; rule 10, REPORT.md canonical).** The session transcript is
  `~/.claude/projects/-home-claude-risch/4d1d72e6-….jsonl`.
  - **The file is exactly what the session wrote:** its `Write` of `REPORT.md` (entry 276) with its
    one `Edit` (entry 287) applied, byte for byte; both succeeded, and nothing else wrote the file.
  - **The copy below is identical to the file** (`cmp`).
  - **The full report was also printed** (final message, entry 294): a short-answers preamble, a
    rule, then the report. With whitespace normalized, the printed report differs from the file only
    by `>` quote markers at line-wrap points inside the two quoted theorem statements.
  - `scripts/extract_subagent_report.py` does not apply (a top-level session, not a sub-agent).

---

# Research read: Rosenlicht 1976, "On Liouville's theory of elementary functions"

- **Source:** `~/sources-local/rosenlicht-1976.pdf`, *Pacific J. Math.* 65 (1976), no. 2, pp.485–492.
  - 8 pages, ABBYY FineReader scan; sha256 `4eab8f44…a7a7c`.
  - It is the complete article, references included. Bronstein's bibliography entry [81] names
    exactly this paper (OCR of PDF p.327; printed page not checked).
- **Status in git:** **untracked** in the shared checkout (`?? sources/rosenlicht-1976.pdf`). It
  is not on `origin/main`, `origin/adr0006-structure` or `origin/structure-descent`, and has no
  `SOURCES.md` row.
- **Session:** read-only top-level session, 2026-11-06. No repo file was changed. Scratch:
  `~/scratch/rosenlicht1976/`.
- **Page numbers:** all are the journal's printed pages. In the PDF, page *i* is printed page
  484 + *i*.
- **How the source was checked:**
  - I viewed every Rosenlicht page (pp.485–492) as a page image at 110 dpi. p.489 was also
    viewed at 250 dpi.
  - Every Rosenlicht formula quoted below was checked against the image. The OCR is unusable for
    formulas: it renders `ν₀` as "y<»" and `u_i^{ν₀}/t^{ν_i}` as "uvτ°/tH".
  - For Bronstein, I viewed page images of p.280 (Thm 9.2.1) and p.283 (Thm 9.3.1), at PDF page =
    printed page + 8, confirmed from the images' running heads. pp.274, 276–285 and Def. 5.1.3/5.1.4
    (p.133) were read in OCR only.
- **Unverified:** anything marked *our reading* is not in any source.

## 1. What the paper proves

The paper has two sections:
- **§1 (pp.485–488)** is a self-contained account of the parts of Ax 1971 that are needed: Kähler
  differentials, and a derivation `D` acting on them.
- **§2 (pp.488–492)** applies it to differential fields.

Throughout, "differential field" means a field with an **indexed family** `{Dᵢ}` of derivations.
They need not commute, and the constants are `⋂ ker Dᵢ`.

| Rosenlicht | page | content | Bronstein counterpart |
|---|---|---|---|
| Prop. 1 | 485 | universal `k`-derivation `d : K → Ω_{K/k}` | §9.1 (p.270 ff.) |
| Prop. 2 | 486 | `D` induces `D¹` on `Ω_{K/k}`: `D¹(fω) = (Df)ω + fD¹ω`, `D¹(df) = d(Df)` | Lemma 9.1.3 |
| Lemma | 486 | a derivation extends uniquely to a separable algebraic extension (cites [2, §3]) | — |
| Prop. 3 | 486 | `{dx_α}` is a basis of `Ω_{K/k}` if `{x_α}` is a separating transcendence basis | Thm 9.1.2 (p.274) |
| Cor. | 486–487 | in characteristic 0, `Ω_{K/k} → Ω_{L/k}` is injective | Cor. 9.1.1 (*page not checked*) |
| **Prop. 4** | 487 | char 0, `cᵢ ∈ k` ℚ-independent: `c₁du₁/u₁ + ⋯ + cₙduₙ/uₙ + dv = 0` in `Ω_{K/k}` **iff** every `uᵢ` and `v` is algebraic over `k` | **Lemma 9.2.2** (p.277) |
| Prop. 5 | 487–488 | `u`, `t` algebraically dependent over `C` ⇒ `D¹(u dt) = d(u Dt)` | Lemma 9.2.3 (p.278) |
| Prop. 6 | 488 | forms killed by every `D¹` that are dependent over `K` are dependent over `C` | Lemma 9.2.5 (p.280) |
| **Thm 1** | 488–489 | the transcendence-degree theorem (below) | **Thm 9.2.1** (p.280) |
| Cor. | 489 | "a slight generalization of the main result Theorem 4 of [1]" (Ax): either trdeg ≥ n, or some constant combination of the `vᵢ` and some power product of the `uᵢ` are algebraic over `k` | Cor. 9.2.1 (p.281) |
| Lemma | 489–490 | if `deg.tr. K/k = 1`, any two `k`-differentials `Σcᵢduᵢ/uᵢ + dv` with `ΣcᵢDuᵢ/uᵢ + Dv ∈ k` for every `D` are linearly dependent over the constants | — |
| **Thm 2** | 490 | **the one-step structure theorem** (§2 below) | none: Bronstein does not state it |
| **Thm 3** | 490–492 | Liouville's theorem, both directions, in an elementary extension that may contain **algebraic** steps, for several derivations, proved by **induction on the tower using Thm 2 per step** | Thm 5.5.2 (strong Liouville; *not checked*) |

Two of Prop. 4's details:
- It says "linearly independent over the natural numbers **Q**" (*sic*, p.487).
- Its proof uses no differential trace. It reduces to `K` normal over `k(u₁)`, sums the equation
  over `Aut(K/k(u₁))`, and concludes with partial fractions over `k[u₁]`, which leave a
  "non-cancelling partial fraction term `du₁/u₁`". Bronstein's Lemma 9.2.2 uses `Tr*` (Lemma
  9.2.1) and residues (`residue_{u₁}`, p.278) instead.

**Misprint (p.489, checked at 250 dpi).** The Lemma's statement reads
"`c₁, …, cₙ, u₁, …, uₙ, v ∈ k`". This must be `K`: with `uᵢ, v ∈ k` every such `k`-differential
is 0. Thm 2 applies the Lemma with `uᵢ, v ∈ K`. *Our reading.*

### Which result Bronstein credits, and whether it matches

Bronstein credits Rosenlicht [81] for **Thm 9.2.1 (p.280)**, in §9.2, titled "Rosenlicht's
Theorem". That theorem is **Rosenlicht's Theorem 1 (pp.488–489)**. Rosenlicht's version:

> Let `k` be a differential field of characteristic zero, `K` a differential extension field of
> `k` with the same constants `C`. For each `i = 1,…,n` and `j = 1,…,ν` let `c_ij ∈ C` and let
> `vᵢ` be an element of `K`, `u_j` a nonzero element of `K`. Suppose that for each `i` and each
> given derivation `D` of `K` we have `Σ_{j=1}^{ν} c_ij Du_j/u_j + Dvᵢ ∈ k`. Then either
> `deg. tr. k(u₁,…,u_ν, v₁,…,vₙ)/k ≥ n`, or the `n` elements `Σ_j c_ij du_j/u_j + dvᵢ` of
> `Ω_{K/k}` are linearly dependent over `C`.

**It matches Bronstein's statement**, with these differences, none of substance:
- **Derivations:** Rosenlicht allows a family of derivations; Bronstein has one `D`.
- **Characteristic:** Rosenlicht states characteristic 0. Bronstein's statement on p.280 does not,
  but §9.2 opens with "From now on, let all fields in this chapter have characteristic 0" (p.276;
  OCR, prose).
- **Notation:** Bronstein writes `m` and `Const_D(k)` where Rosenlicht writes `ν` and `C`. The
  constants are the same field by hypothesis.
- **The proofs are the same:**
  - `D¹` kills each form (Props. 2 and 5 = Lemmas 9.1.3, 9.2.3; Bronstein packages this as Lemma
    9.2.4);
  - forms independent over `C` are independent over `K` (Prop. 6 = Lemma 9.2.5);
  - the dimension count (Prop. 3 = Thm 9.1.2).

**What Rosenlicht does not prove:**
- Bronstein's Cor. 9.2.2 (base `C(x)`, p.281);
- Lemma 9.3.1;
- Thm 9.3.1, which Bronstein credits to Risch [77].

## 2. Descent: Thm 2 and Thm 3 against Appendix C

### What Rosenlicht has

**Thm 2 (p.490), checked against the image:**

> Let `k` be a differential field of characteristic zero, `K` a differential extension field of
> `k` with the same constants, with `K` algebraic over `k(t)` for some given `t ∈ K`. Suppose that
> `c₁,…,cₙ` are constants of `k` that are linearly independent over **Q**, that `u₁,…,uₙ, v` are
> elements of `K`, with `u₁,…,uₙ` nonzero, and that for each given derivation `D` of `K` we have
> `Σ cᵢDuᵢ/uᵢ + Dv ∈ k`.
> - If for each `D` we have `Dt ∈ k`, then `u₁,…,uₙ` are algebraic over `k` and there exists a
>   constant `c` of `k` such that `v − ct` is algebraic over `k`.
> - If for each `D` we have `Dt/t ∈ k`, then `v` is algebraic over `k` and there are integers
>   `ν₀, ν₁,…,νₙ`, with `ν₀ ≠ 0`, such that each `uᵢ^{ν₀}/t^{νᵢ}` is algebraic over `k`.

Its proof:
1. By the Lemma (pp.489–490; trdeg 1, from Thm 1), `Σcᵢduᵢ/uᵢ + dv` equals `c·dt` or `c·dt/t`
   for a constant `c`.
2. Prop. 4 then gives the log case directly.
3. In the exp case, Prop. 4 first forces `c ∈ Σℚcᵢ`, so `c = (Σνᵢcᵢ)/ν₀`. The equation is
   rewritten as `Σ cᵢ d(uᵢ^{ν₀}/t^{νᵢ})/(uᵢ^{ν₀}/t^{νᵢ}) + d(ν₀v) = 0`, and Prop. 4 is applied
   again.

**Thm 3's proof (pp.491–492)** is a per-step descent, by induction on the number `N` of steps:
- **Order:** it applies the `N − 1` case over the base `k(t₁)` and then descends the single step
  `k(t₁)/k`. The project inducts on the top step instead. Since Thm 2 is a one-step statement over
  an arbitrary base, either order works.
- **Algebraic step:** pass to a normal closure, sum over `Aut(k(t)/k)`, and replace the `uᵢ` and
  `v` by `Π_σ σuᵢ` and `Σ_σ σv` (p.491).
- **Normalization:** "we may assume `c₁,…,cₙ` linearly independent over **Q**", by absorbing a
  dependent `cₙ` into the other `uᵢ` (p.491).
- **Log step `Dt = Da/a`:** by Thm 2, `uᵢ ∈ k` and `v = ct + w` with `w ∈ k`, so
  `α = Σ cᵢDuᵢ/uᵢ + c·Da/a + Dw` (p.491).
- **Exp step `Dt/t = Db`:** by Thm 2, `v ∈ k` and `uᵢ^{ν₀}/t^{νᵢ} ∈ k`. Then (p.492)

  `Duᵢ/uᵢ = (1/ν₀)·D(uᵢ^{ν₀}/t^{νᵢ})/(uᵢ^{ν₀}/t^{νᵢ}) + (νᵢ/ν₀)·Dt/t`,

  and `Dt/t = Db` moves the `t`-part into the `D(·)` term.
- **Converse:** adjoin `log a` and show that no new constant appears (p.492).

Thm 2 itself says "algebraic over `k`". Thm 3 writes "`∈ k`" because there `t` is transcendental
and `k` is algebraically closed in `k(t)` (implicit in the paper).

### Does this prove the structure theorem or Thm 9.3.1?

**No.** Rosenlicht states neither the structure theorem nor Thm 9.3.1, in either form. Thm 3 is
Liouville's theorem, and its conclusion is existential: *some* `cᵢ, uᵢ, v ∈ k`.

But the **per-step statement Thm 2 is the stage statement**, in the parametric form. Its
log-step and exp-step bookkeeping inside Thm 3's proof is the same as the descent sketch's:
- log: `v = ct + w`;
- exp: `v ∈ k`, with a rational multiple of `b` moved to the `v` side (the descent review's M-1).

What the structure theorem needs and Thm 3 lacks is to **keep the given `v`**: S1's induction
tracks it, while Thm 3 only needs some `v`.

### Mapping to Appendix C

Put S1's hypothesis `N·Dv = Du/u` (with `u ≠ 0`) into Thm 2's shape:
- `n = 1`, `c₁ = 1` (ℚ-independent), `u₁ = u`, `v_R = −N·v`;
- then `Du/u + D(−Nv) = 0 ∈ k`;
- `K = k(t) = Lvl (n+1)`, with `t` transcendental;
- "same constants" is part of `hreg`.

| Appendix C | Rosenlicht | match |
|---|---|---|
| `exp_step_descent`: `v = up v₀` | Thm 2, exp case: `v_R` algebraic over `k`, so `v ∈ k` (`k` algebraically closed in `k(t)`) | **yes** |
| `exp_step_descent`: `u = up w · tᵉ`, `e ∈ ℤ` | `u^{ν₀}/t^{ν₁} ∈ k`. Unique factorization in `k[t]` then gives `u = w·tᵉ` with `ν₁ = ν₀e`. One extra step that Rosenlicht does not need (*our reading*) | **yes**, given that step |
| `exp_step_descent`: `N·D(v₀ − (e/N)·b) = Dw/w`, same `N` | the display on p.492 with `n = 1`: `Du/u = Dw/w + e·Db` | **yes** |
| `log_step_descent`: `v = c·t + up v₀` | Thm 2, log case: `v_R − c_R·t ∈ k` with `c_R` **a constant of `k`**, so `v = −(c_R/N)·t + v₀` | **yes** |
| `log_step_descent`: `c ∈ ℚ` | **not from Thm 2**: Rosenlicht's `c` is in `C`. It is `ℚ` only because `Const = ℚ` (`hreg`). This is the descent review's L-1 | yes, under `hreg` |
| `log_step_descent`: `u = up u₁` | Thm 2, log case: `u` algebraic over `k`, so `u ∈ k` | **yes** |
| `log_step_descent`: `M = c.den·N`, `u₀ = u₁^{c.den}·u0^{−N·c.num}` | Thm 3's log line `α = ΣcᵢDuᵢ/uᵢ + c·Da/a + Dw`, with denominators cleared | **yes**: an algebraic consequence |
| base case `ℚ(x)` (L-2) | Thm 2 with `k = ℚ`, `t = x`, `Dx = 1 ∈ k`: the log case needs only `Dt ∈ k`, not `Dt = Da/a`. So the base is "a primitive step with `η = 1`", as L-2 says | **yes**: supports L-2 |
| `u = 0` branch | outside Thm 2 (`uᵢ` nonzero) | handled separately, as in Appendix C |
| `combQ_snoc_theta` | pure bookkeeping, nothing in Rosenlicht | — |

**No conflict.** Both stage statements are special cases (`n = 1`) of Rosenlicht's Thm 2,
specialized to a transcendental step with constants `ℚ`. The only extra step is the
unique-factorization step for `u = w·tᵉ`. The hypotheses Thm 2 needs are weaker than `hreg`:
only `Const(k(t)) = Const(k)` and `Dt ∈ k` or `Dt/t ∈ k`. Neither regularity of the levels
below nor the logand is needed, except to make `c ∈ ℚ`.

### Mechanism: close in structure, different in proof

- **Structure:** close. The induction is per step, each stage does the same bookkeeping, and the
  base is a primitive step.
- **Mechanism:** different. Rosenlicht's per-step proof uses no valuations of `D` and no
  normal/special classification (Bronstein Thms 4.4.2 / 5.1.1–5.1.2). It uses:
  - the `k`-differential `d`, with `D¹` acting on it;
  - Prop. 6 (constants) for "`ω` is a constant multiple of `dt` or `dt/t`";
  - partial fractions with respect to `d` (Prop. 4), not with respect to `D`.
- So Appendix C's valuation route is **Rosenlicht 1972's** per-step mechanism (pp.966–967,
  969–970, as the descent review says), with the stage **statements** of Rosenlicht 1976 Thm 2.

**Candidate alternative proof of T0/T1 without Kähler differentials** (*our reading, unverified;
hand-checked on two examples, not in Lean*). For a single transcendental step, `Ω_{k(t)/k}` is
`k(t)·dt`, so Rosenlicht's argument can be written with `∂ = d/dt`, the `k`-linear derivation of
`k(t)` with `∂t = 1`:
1. **Commutator.** `∂(Dg) = D(∂g) + ∂(Dt)·∂g` on `k(t)`, and the same for log-derivatives. This
   is Prop. 2 at trdeg 1: `D¹(f dt) = (Df + f·∂(Dt)) dt`.
2. **`ω` is constant.** Take `α = ΣcᵢDuᵢ/uᵢ + Dv ∈ k` and `ω = Σcᵢ∂uᵢ/uᵢ + ∂v`. Then
   `0 = ∂α = Dω + ∂(Dt)·ω`.
   - log (`Dt ∈ k`): `Dω = 0`, so `ω = c ∈ C`;
   - exp (`Dt = ηt`): `D(tω) = 0`, so `ω = c/t`.
   - Only `Const(k(t)) = Const(k)` is used here.
3. **Partial fractions in `k[t]` with respect to `∂`.** Every `p` is `∂`-normal in characteristic
   0, and `∂w` has no simple poles.
   - At each irreducible `p` (`p ≠ t` in the exp case), `Σcᵢ·ord_p(uᵢ) = 0`, so every
     `ord_p(uᵢ) = 0` by ℚ-independence, and `v` has no pole there.
   - At `t` (exp case): `c = Σcᵢ·ord_t(uᵢ)`.
   - Then `∂(v − ct) = 0` (log) or `∂v = 0` (exp), so `v − ct ∈ k` or `v ∈ k`.
4. **Hand checks:**
   - `eˣ`, `N = 2`, `v = x/2`, `u = t`: `ω = 1/t`, `c = 1 = ord_t u`;
   - `log x`, `N = 2`, `v = t/2`, `u = x`: `ω = −1`, `v_R − ct = 0`.

What this would change:
- It needs neither `not_dvd_implicitDeriv_of_*` nor the "no normal poles/factors" arguments with
  respect to `D`.
- It needs instead:
  - a second derivation `∂` on `RatFunc (Lvl n)`;
  - the constants of `(k(t), ∂)` being `k`;
  - the commutator identity.
- Since `Differential` is an instance, `∂` would need a type synonym or an explicit `Derivation`,
  not a second instance (CLAUDE.md: instances need sign-off). *Lean cost not assessed.*
- It is a candidate fallback for the timebox's T0 stop trigger, which asks whether "the route via
  `Model.lean` or the general Rosenlicht route" avoids an obstruction. **This is a third, middle
  option: Rosenlicht's argument at trdeg 1, with no Kähler differentials.**

### Effect on the descent review's I-4

I-4 says: "No source contains a descent proof of Thm 9.3.1." That is **still literally true**:
Rosenlicht 1976 has no Thm 9.3.1. But it should be **refined**:
- **Published per-step statements.** The descent's stage statements are in a source:
  Rosenlicht 1976 Thm 2 (p.490), parametric form; Appendix C is its `n = 1` case.
- **Published per-step induction.** Thm 3's proof (pp.490–492) uses the same per-step bookkeeping
  as the sketch. It is a per-step induction for Liouville's theorem, not for Thm 9.3.1.
- **What is still in no source:**
  - the induction for 9.3.1 that tracks the given `v`;
  - the valuation-based proof of the per-step statements. Rosenlicht 1972 has the valuation
    mechanism for Liouville, and Rosenlicht 1976 proves Thm 2 by differentials.
- **Consequences:**
  - The **statement risk** of `exp_step_descent` / `log_step_descent` is lower: they are
    special cases of a published theorem.
  - The **proof risk** is unchanged: T0 is the valuation route, and nothing published does it.
  - ADR 0006 A1's "No source has this proof" can stay, with a pointer to Thm 2/Thm 3 added.
- The descent review §6 listed Rosenlicht 1976 as "not local, unverified". That item is now
  resolved, against the scan.

## 3. Constants and algebraic steps

**What Rosenlicht assumes:**
- **Constant field:** an arbitrary field of characteristic 0, the same for `K` and `k`. It is
  **not** assumed algebraically closed, and **not** ℚ. Nothing is effective; the paper is not
  algorithmic.
- **Characteristic 0:** used for Prop. 3's separability, the Corollary's injectivity, and Prop. 4.
- **Derivations:** several are allowed.

**Algebraic steps are allowed:**
- The definition of an elementary extension (p.490) lets `tᵢ` be "algebraic over
  `k(t₁,…,t_{i−1})`".
- Thm 2 allows `K` algebraic over `k(t)`.
- Thm 3 handles an algebraic step by normal closure and a sum over `Aut` (p.491), using the
  unique extension of `D` (the Lemma, p.486).
- Bronstein's Def. 5.1.3/5.1.4 (p.133, OCR) also counts algebraic steps as elementary. His Thm 9.3.1
  allows them in `K`, and only `E` and `L` (transcendental steps) carry `θ`s.

### For extending S1 beyond constants ℚ (*our reading*)

1. **Rosenlicht's Thm 2 makes the per-step statements hold verbatim** over any constant field. The
   log step gives `v = c·t + v₀` with `c ∈ C`.
2. **S1's radical shape does not survive.** After the log step, the descended equation contains
   `c·Da/a` with `c ∈ C \ ℚ`, which is not `Du₀/u₀` for any `M`.
   - The induction hypothesis must take **Rosenlicht's parametric shape**: `Σ cᵢDuᵢ/uᵢ + Dv = 0`
     with `cᵢ ∈ C` ℚ-independent.
   - The ℚ-independence normalization must be **redone after every step**, because each log step
     adds a new `cᵢ`. Rosenlicht does this on p.491.
   - This confirms the descent review's I-2 ("a parametric induction hypothesis and a ℚ-basis
     split") and gives it a source.
3. **The descent then gives `v + Σ γᵢθᵢ ∈ C` with `γᵢ ∈ C`**, not `rᵢ ∈ ℚ`. Thm 9.3.1 claims
   `rᵢ ∈ ℚ` even over general `C`.
   - Showing that the `γᵢ` are rational is **not in Rosenlicht**.
   - In Bronstein the rationality comes from `e ≠ 0`, via **Lemma 9.3.1** (p.283).
   - A plausible descent route: split the final base-level relation along a ℚ-basis of `C`,
     apply Prop. 4 over `C(x)`, then use Lemma 9.3.1-type independence of the tower's `wᵢ`.
   - So **Lemma 9.3.1, now "Out" in ADR 0006 Scope, would come back** for constants beyond ℚ.
     *Unverified.*
4. **The check would have to decide ℚ-linear relations among constants.** That is Bronstein's
   p.285 footnote; Rosenlicht is silent on it.

### For algebraic steps (v2) (*our reading*)

1. **Thm 3's algebraic-step argument does not transfer to S1.** It replaces `v` by `Σ_σ σv`. That
   is enough for Liouville (some `v`), but S1 is about the **given** `v`: an averaged `v` says
   nothing about `v − Tr(v)/m`.
   - Mathlib's `isLiouville_of_finiteDimensional` (`#check`ed on the pinned Mathlib, below) is the
     same kind of argument: a descent for Liouville, with no tracking.
2. **A descent through algebraic steps would follow Thm 2's own form.** Its conclusions are
   "algebraic over `k`", so S1 would be restated for elements **algebraic over** each level.
   - The base case then becomes Thm 9.3.1 over an algebraic extension of `C(x)`, a function field
     of a curve.
   - That needs Prop. 4's full argument (normal closure, sums over `Aut`, partial fractions after
     the reduction) or Bronstein's trace and residues.
   - The `∂ = d/dt` shortcut of §2 no longer suffices: `∂` extends to `K` (the Lemma, p.486), but
     the partial fractions become residues on the curve.
   - This is the scoping note's component 9 territory (Mathlib-contribution scale).
3. **The project's `Lvl` has no algebraic steps at all**, so this is v2 work together with the
   Bronstein 1990 scoping. The general route (Thm 1 plus Prop. 4), which handles algebraic steps
   uniformly through transcendence degree, may then be cheaper than extending the descent.

## 4. Contradictions and corrections

**No contradiction** with the descent sketch or with the stage statements of Appendix C (§2
mapping). The following are inaccuracies or outdated statements:

| # | where | what | severity |
|---|---|---|---|
| R-1 | scoping note §3 ("Rosenlicht 1976 … not in `sources/`"), §4 ("Rosenlicht 1976 (not local)"; "The agent read neither Rosenlicht 1976…"), §7 ("not local"); descent review §6; raw report line 180 | **outdated:** the paper is now in `sources/`, but untracked and without a `SOURCES.md` row. It needs committing with a row (sha256 above; scan, OCR unreliable for formulas) | Low |
| R-2 | ADR 0006 Scope, Out (line 91): "Rosenlicht 1976 via Kähler differentials, traces and residues"; scoping note §3: Bronstein's route needs "the trace on differentials (Lemma 9.2.1); a residue argument (Lemma 9.2.2)" | **imprecise attribution.** The trace on differentials and the residue argument are **Bronstein's** proof of Lemma 9.2.2. Rosenlicht's Prop. 4 instead uses a normal closure, a sum over `Aut`, and partial fractions. The Galois machinery is still needed, so the scale estimate (component 9) stands | Info |
| R-3 | scoping note §3 Scope ("does not cover algebraic steps or constants larger than ℚ: those would need a parametric induction hypothesis and a ℚ-basis split (I-2)") | **understates algebraic steps.** The parametric induction hypothesis with a ℚ-basis split is the right repair for constants (Rosenlicht p.491), though rationality of the coefficients needs more (§3 item 3). For algebraic steps it is **not** enough: Thm 3's averaging loses the given `v`, and a descent needs S1 for elements algebraic over each level, with curve-level residues at the base (§3) | Low |
| R-4 | descent review I-4; ADR 0006 A1 ("No source has this proof") | **refine:** the stage statements are Rosenlicht 1976 Thm 2 (p.490) with `n = 1`; the per-step induction for Liouville is Thm 3 (pp.490–492). Still no source for Thm 9.3.1 by descent, nor for the valuation proof (§2) | Info |
| R-5 | ADR 0006 Scope, Out: "Lemma 9.3.1, which this route does not need" | true for constants ℚ. If constants beyond ℚ are ever in scope, Lemma 9.3.1 (or an equivalent) appears to be needed to make the `γᵢ` rational (§3 item 3, *unverified*) | Info |
| R-6 | Rosenlicht p.489, Lemma | misprint "`v ∈ k`" for `K`. Relevant only if someone formalizes from the paper | Info |

Bronstein's §9.2 cites Rosenlicht only for Thm 9.2.1. Thm 2, the one-step theorem, is not cited
in Ch. 9. This is consistent with the scoping note, which does not mention it.

## Commands run

```
pdfinfo sources/rosenlicht-1976.pdf                          # 8 pages, ABBYY FineReader
sha256sum sources/rosenlicht-1976.pdf
pdftotext -layout sources/rosenlicht-1976.pdf ocr.txt
pdftoppm -r 110 -png …/rosenlicht-1976.pdf pg                # viewed pg-1 … pg-8 (pp.485–492)
pdftoppm -f 5 -l 5 -r 250 -png …/rosenlicht-1976.pdf hi5     # p.489 Lemma misprint, cropped and viewed
pdftotext -layout -f 285 -l 293 bronstein…pdf; pdftoppm -f 286 -l 292 -r 110
                                                             # viewed p.280 (PDF 288), p.283 (PDF 291)
pdftotext -layout bronstein…pdf                              # grep: [81] (PDF 327), §9.2 intro p.276, Thm 9.1.2 p.274, Def 5.1.3–5.1.4
git show origin/adr0006-structure:{notes/research/structure-theorems-scope.md,
  notes/reviews/2026-11-05-structure-descent.md, notes/decisions/0006-structure-theorems.md}
git ls-tree -r origin/{main,adr0006-structure,structure-descent} | grep rosenlicht-1976   # 0, 0, 0
lake env lean ~/scratch/rosenlicht1976/Check.lean
```

`Check.lean` output:
- `isLiouville_of_finiteDimensional` exists:
  `[CharZero F] [FiniteDimensional F K] → IsLiouville F K`.
- `IsLiouville` exists.
- `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` is **unknown** with
  `import Mathlib.RingTheory.Kaehler.Basic` alone. The scoping note says it was `#check`ed with
  `import Mathlib`, so it presumably lives in another file. **Not re-checked; not used above.**

**Not done:**
- No Lean prototype of the `∂ = d/dt` alternative.
- Thm 3's converse (pp.491–492) read but not compared with the project's adjoin-log lemmas.
- Cor. 9.1.1's page was not checked.
- Bronstein Thm 5.5.2's correspondence with Thm 3 was not checked.
- Caviness–Rothstein 1975, cited "added in proof" (p.492), is not local.
