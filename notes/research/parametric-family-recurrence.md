# Parametric families by recurrence: design note (positive direction)

Status: **for the lead's decision, after the display work.** No build. Owner: the analytic-model session.
Context: the lead's research question of 2026-12-19 (could the run detect, for `x^n·e^x`, that elementarity holds
exactly on an arithmetic family of `n`?) and the follow-up (verbatim): "write the recurrence route (positive direction)
as a short design note with the size, the checker's exact identity, and how it would print ("for n = 1, 3, 5, …: …
proved in Lean"), for me to decide after the display work. Verify the unverified references before citing them."
The guardrail for negative answers is ADR 0073 §18.

## 1. What it would give

For an integrand family `f_n = A(n)·w^n`, with `n` an integer parameter, the tool would print a proved claim:
"elementary for `n = n₀, n₀ + s, n₀ + 2s, …`". It would give the base antiderivative and the reduction step. Other `n`
are **not covered by this proof**, in ADR 0073's wording.

It claims no negative answer and no maximality. Showing that the family is exact (`x^n·e^x` is not elementary for
`n ∉ ℕ`) is the "only if" direction, which is out of scope (§7).

## 2. The setting

- `T` is a tower over `ℚ(n)` (ADR 0073's `FQ k`, with `n` as one of the parameters). Its generators' data are free of
  `n`: `n` occurs only in coefficients.
- `w` is a nonzero element of `T`, computed from the input (for `x^n`, `w = x`; for `e^(n·x)`, `w = e^x`).
- `A(n)` is in `T`, computed from the input by dividing the integrand by `w^n`.
- **The shift** `σ_s : n ↦ n − s` is the `ℚ`-algebra map on coefficients. It commutes with `D`, because `D n = 0` and
  the generators do not involve `n`.

For an integer `m`, `w^m` is an ordinary element of the specialized tower. So each `f_m` lies in an existing,
non-parametric tower, and no new generator is needed.

## 3. The witness and the checker's exact identity

**The witness:** a step `s ≥ 1`, a start `n₀`, `r ∈ ℚ(n)`, and `G ∈ T` given as `(1/q(n))·Σ p_i(n)·G_i` with
`p_i, q ∈ ℤ[n]`. Under rule 9c these are all witnesses; `A`, `w` and `T` are problem data computed from `f`.

**The identity.** Write `g_n = G(n)·w^n`. Then `f_n = g_n′ + r(n)·f_{n−s}` holds if and only if (dividing by `w^n`) the
following identity holds in `T`:

```
(★)   A(n)  =  D G  +  n · (D w / w) · G  +  r(n) · w^(−s) · σ_s(A)(n)
```

Here `σ_s(A)(n)` is `A(n − s)`. `chkFam` checks (★) by cross-multiplying in `FQ` and comparing (no gcds, as ADR 0003 §6
requires).

**Family regularity.** Every denominator of `A`, `G`, `r` (as an element of `ℤ[n]`, including `q`), and ADR 0073's
exclusion list `D` must be nonzero at every `m ∈ n₀ + s + sℕ`. The checker verifies this for each polynomial `d ∈ ℤ[n]`:

- it computes a Cauchy bound `B` (only multiplications and comparisons);
- it evaluates `d(m)` at the finitely many family members `m < B`;
- it uses the bound for `m ≥ B`.

**The base case** is the existing route's certificate for `f_{n₀}`, which the run computes by specializing the input
at `n₀`. The producer does not supply it.

**Soundness (the statement to be signed off; sketch).** If `chkFam` accepts and the base certificate is accepted, then
for every `j ∈ ℕ`, `F_{n₀+js}` is an antiderivative of `f_{n₀+js}` in the base answer's elementary extension, where:

- `F_{n₀} :=` the base antiderivative;
- `F_m := g_m + r(m)·F_{m−s}`.

The proof is by induction on `j`. Each step specializes (★) at `n = m`, through ADR 0073's partial hom (`specT`, at
`a₀ = m`, regular by the family check).

The real reading comes for each `m` from the existing non-parametric semantics (ADR 0072 F1) after specializing. So no
new analytic layer is needed. Whether to route it through ADR 0073's `loc_real` instead is an open decision (§8).

### Degenerate witnesses (pre-sign-off checklist item 2, to become forgeries)

| Witness | Why it must be refused |
|---|---|
| `s = 0` | circular: `F_n = g_n + r·F_n` |
| `r` or `G` with a pole at a family member (e.g. `r = 1/(n − 3)`, `n₀ = 1`, `s = 2`) | the step is undefined at `n = 3` |
| shift in the wrong direction (`n + s`) | the induction runs away from the base |
| base certificate for another `n` | the base is computed from `f` by specialization, never supplied |
| `G = 0`, `r = 1` | (★) then says `A(n) = w^(−s)·A(n−s)`. It is sound if it holds (`f_n = f_{n−s}`), and a test should show it is refused when it does not hold |

## 4. Examples (each identity checked symbolically with sympy, 2026-12-19)

| Family | `w` | `s`, base | `G` | `r(n)` | Elementary for |
|---|---|---|---|---|---|
| `x^n·e^x` | `x` | 1, `n₀ = 0` (`e^x`) | `e^x` | `−n` | `n = 0, 1, 2, …` |
| `x^n·e^(x²)` | `x` | 2, `n₀ = 1` (`e^(x²)/2`) | `e^(x²)/(2x)` | `−(n−1)/2` | `n = 1, 3, 5, …` |
| `x^n·e^(x^k)` (fixed `k`) | `x` | `k`, `n₀ = k−1` | `e^(x^k)/(k·x^(k−1))` | `−(n−k+1)/k` | `n ≡ k−1 (mod k)`, `n ≥ k−1` |
| `sin^n x` | `sin x` | 2, `n₀ = 0, 1` | `−cos x/(n·sin x)` | `(n−1)/n` | `n = 0, 1, 2, …` (two chains; needs the trig encoding in the tower, `q = n`) |

## 5. How it would print

```
∫ x^n·e^(x²) dx   (n an integer parameter)

For n = 1, 3, 5, …: elementary (proved in Lean).
  n = 1:  e^(x²)/2
  step:   ∫ x^n·e^(x²) dx = x^(n−1)·e^(x²)/2 − (n−1)/2 · ∫ x^(n−2)·e^(x²) dx
  e.g. n = 3:  e^(x²)·(x² − 1)/2
Other n: not covered by this proof.
```

- The "e.g." lines unroll the step. Each is also an ordinary answer that the existing route re-checks.
- The list `1, 3, 5, …` prints the first three family members and "…". When the family needs a start after the last
  root of a denominator, the printed start moves accordingly (e.g. "for n = 5, 7, 9, …").

## 6. Size (estimate; not measured)

| Part | Lines |
|---|---|
| S1 shift `σ_s` on coefficients, commuting with `D` | 150–300 |
| S2 `chkFam` (★) and its soundness (in `FQ`) | 250–500 |
| S3 family regularity: integer roots on `n₀ + sℕ`, Cauchy bound | 200–400 |
| S4 specialization at integer `n` (reusing ADR 0073 L/C) | 200–400 |
| S5 induction headline, composed with the base certificate | 150–300 |
| S6 printer (family text, step, unrolled examples) | 150–300 |
| Producer (untrusted: an ansatz for `G` over `ℚ[n]` with bounded degrees, linear algebra over `ℚ(n)`) | 300–600 |
| Tests, statement check, mutation spec | 400–700 |
| **Total** | **1,800–3,500** (1,150–2,200 without the producer and tests) |

This revises the 1,000–2,000 I gave in conversation upward, after counting the regularity check and the printer.

Suggested stop rule: 2,500 lines in `Risch/` (tests excluded).

Corpus reach is **not measured**. Before any sign-off it must be measured through the Lean entry points (checklist
item 9).

## 7. Not covered

- **The "only if" direction:** proving that the family is exact (e.g. `x^n·e^x` is not elementary for `n ∉ ℕ`). It
  needs condition atoms such as "`n ∉ ℕ`" and Bronstein §6.1's bounds stated uniformly in `n`. It is guarded by
  ADR 0073 §18.
- **Families whose reduction needs two earlier integrals** (a recurrence of order 2).
- **Families with no proof for any `n`.** These produce no output.
- **The algebraic case**, e.g. Chebyshev's integral `x^p·(1 − x)^q` (§9).
- **Several family parameters at once.** One parameter to start with.

## 8. Decisions for the lead

1. Whether to build at all, and when (after the display work).
2. The real reading: per `m`, through the non-parametric semantics (proposed), or through ADR 0073's `loc_real`.
3. Trig families (`sin^n`, `cos^n`) in the first build, or `x^n`-type families only (proposed: `x^n`-type first).
4. How the tool learns that `n` is an integer parameter: declared in the input (proposed), or tried on any symbolic
   exponent.

## 9. References (checked 2026-12-19)

- **Bronstein, *Symbolic Integration I*, 2nd ed.** §6.1, Definition 6.1.1, Lemma 6.1.1 and Theorem 6.1.1, pp. 181–183
  (local PDF, read). Weak normalization asks for the positive integer roots of a resultant; for `x^n·e^x` this is the
  question "`n ∈ ℤ>0`?".
- **Ritt, *Integration in Finite Terms* (1948), §14 "Chebyshev's integral", p. 37.** Reprinted in Raab & Singer (eds.),
  *Integration in Finite Terms: Fundamental Sources* (Springer, 2022), printed p. 73 (local copy, read). For rational,
  nonzero `p, q`, `∫ x^p (1 − x)^q dx` is elementary if and only if one of `p`, `q`, `p + q` is an integer.
  - Correction to what I wrote in conversation: I stated the general binomial-differential form `x^m (a + b x^n)^p`;
    the source I checked states this special case.
- **Almkvist & Zeilberger, "The method of differentiating under the integral sign", *J. Symbolic Comput.* 10 (1990)
  571–591, doi:10.1016/S0747-7171(08)80159-9.** Creative telescoping for hyperexponential integrands, the model for the
  producer's ansatz. Bibliographic data verified online (the author's page, MaRDI); content not checked against the
  PDF.
- **Abramov, "Rational solutions of linear differential and difference equations with polynomial coefficients",
  *Zh. Vychisl. Mat. Mat. Fiz.* 29(11) (1989) 1611–1620; English: *USSR Comput. Math. Math. Phys.* 29(6) 7–12.**
  Universal denominators and polynomial solutions. Relevant to the comprehensive alternative (symbolic degree), not to
  this route. Bibliographic data verified online (math-net.ru); content not checked against the PDF.
- **Petkovšek, "Hypergeometric solutions of linear recurrences with polynomial coefficients", *J. Symbolic Comput.*
  14(2–3) (1992) 243–264, doi:10.1016/0747-7171(92)90038-6.** For unrolling recurrences into closed forms.
  Bibliographic data verified online; content not checked against the PDF.
- **Corless & Jeffrey, "Well… it isn't quite that simple", *ACM SIGSAM Bulletin* 26(3) (1992) 2–6,
  doi:10.1145/141897.141901.** Answers that depend on parameter values. Bibliographic data and abstract verified
  online; full text not read.

Dropped from my conversation reply as not verified or not needed: Petkovšek–Wilf–Zeilberger *A = B*, and Raab (2013).
