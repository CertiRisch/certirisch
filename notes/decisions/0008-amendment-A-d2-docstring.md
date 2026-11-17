# ADR 0008 amendment A: D2's docstring names the germ model as the intended real model

- **Status:** signed off by the lead (2026-11-17), as ADR 0037's decision D4 with the review's L-3.
  Docstring only: no definition, statement or proof changes. `Test/Adr8Statements.lean` does not
  compare docstrings.
- **Where:** the docstring of `ExpLog` (ADR 0008 D2), `Risch/Build/Expr.lean`.
- **Why:** ADR 0037 (decision D1) builds the real model per point, as the field of meromorphic
  germs at `r` (`Risch.Analytic.M r`, `Risch.Analytic.realS r`), not as the fraction field of the
  real-analytic functions on an interval. A statement at every point of an interval is a
  statement on the interval (ADR 0037's A2-H, `integrateC_hasDerivAt`). The old text pointed to
  "stage S7, a separate ADR", i.e. ADR 0026's follow-up F1, which A2-H discharges in pointwise
  form (F1 is closed; ADR 0026, Follow-ups).
- **Not changed (deferred to ADR 0037 stage A3, review L-3):** the docstring's complex-model
  sentence. A3's first task (the exponential's domain for `e^{ix}`) will probably change it.

Old text (the replaced span):

> **The intended real model** (stage S7, a separate ADR): on an open interval `I`, `L` is the
> fraction field of the real-analytic functions on `I`, `A` the functions analytic on `I` (no
> pole there), `P` the positive ones among them, `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·`. So
> `A ≠ L`: `exp(1/x)` is undefined on an `I ∋ 0` (`conditions`).

New text:

> **The intended real model** (ADR 0037, `Risch.Analytic.realS`): the field of meromorphic germs
> at a point `r`, `A` the germs analytic at `r`, `P` those positive at `r`, `E = Real.exp ∘ ·`,
> `Lg = Real.log ∘ ·`; a statement at every point of an interval is a statement on the interval.
> So `A ≠ L`: `exp(1/x)` is undefined at `r = 0` (`conditions`).

The claim `A ≠ L` is tested: `Risch.Analytic.Tests.inv_X_not_mem_A` (`Test/Adr37.lean`) proves
`(X 0)⁻¹ ∉ (realS 0).A` (ADR 0037 review L-5).
