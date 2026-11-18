# ADR 0008 amendment B: D2's docstring names `cS` as the complex model

- **Status:** signed off by the lead (2026-11-18), as ADR 0040's decision L4, with the text of
  ADR 0040 "ADR 0008 amendment B (v2 text, L-2)" and v3's anchor (re-review L-2: "real-analytic on
  `[0, r]`"). Docstring only: no definition, statement or proof changes. `Test/Adr8Statements.lean`
  does not compare docstrings.
- **Where:** the docstring of `ExpLog` (ADR 0008 D2), `Risch/Build/Expr.lean`.
- **Why:** the old complex model is still a valid model (`f(z₀) ∈ ℝ` gives `A ∩ 2πiℤ = 0`), but on
  the real axis it hosts `e^{ix}` only at `z₀ = 0` (at `z₀ = r ≠ 0`, `i·r ∉ ℝ`), and it is prose
  only. `Risch.Analytic.cS` (ADR 0040, `Risch/Analytic/Complex.lean`) is a library definition with
  its laws proved, and it hosts `e^{iqx}` at every real point (`iqx_mem`).
- **Kept:** the docstring's final sentence ("The functional equations are what pin the constants:
  `Lg (2 * X) = Lg X` forces `E 0 = 2` (`E_zero`, `Lg_mul`).").
- Amendment A's deferral ("the docstring's complex-model sentence … A3's first task … will
  probably change it") is discharged by this amendment.

Old text (the replaced span):

> **A complex model** also exists (review M-2): meromorphic functions on a simply connected
> domain `D ∋ z₀`, `A` the holomorphic `f` with `f z₀ ∈ ℝ`, `P` the zero-free holomorphic `g`
> with `g z₀ > 0`, `Lg` the branch normalized at `z₀`.

New text:

> **A complex model** (ADR 0040, `Risch.Analytic.cS`): at a real point `r`, the field of complex
> meromorphic germs at `r`; `A` the germs analytic at `r` whose imaginary part on the real axis
> near `r` is the restriction of a `u : ℝ → ℝ`, real-analytic on `[0, r]`, with `u 0 ∈ ℚ`;
> `E = Complex.exp ∘ ·`, `P = E(A)`, `Lg = E⁻¹` on `P`. It hosts `e^{iqx}` at every real point.
> `iπ ∉ A`, as `neg_one_not_mem_P` requires of every structure.

The claims are tested: `iqx_mem` and `exp_ix_defined_at_pi` (`e^{ix}` at `r = π`), `piI_not_mem`
(`iπ ∉ A`), in `Risch/Analytic/Complex.lean` and `Test/Adr40.lean`.
