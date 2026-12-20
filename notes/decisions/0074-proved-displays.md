# ADR 0074: proved displays (the display checker for trig and algebraic answers)

**Status:** draft v0 (2026-12-19), for the lead's sign-off; the analytic-model session reviews the reading theorem's
statement before sign-off (through the lead). Approved in principle: the trig part and the algebraic part (the lead,
2026-12-19). One ADR, built and gated in two parts: trig first, then algebraic.
**Branch:** `adr74-display` (`~/scratch/wt-adr74`). **Owner:** the main session. **Module:** a new `Risch/Display`
(or `Risch/Printed` if the analytic session prefers; its decision).

## 1. The problem and the decisions

A printed answer often says "An antiderivative is proved to exist …; this formula is checked numerically": the library
proves an antiderivative exists (the routed readings, A6d-C for trig), but the formula shown is a display rewrite that
only a numerical self-check covers. For textbook answers (`∫ tan x dx = −log|cos x|`, Chebyshev's integral) that undersells
them. F1 (ADR 0072) gives a reading of every printed form, `DForm.AntiderivOn env d f I`, but nothing yet proves it for a
printed form.

**Decided (the lead, 2026-12-19):**
1. A display checker proves the displayed form itself on intervals, for trig answers (approved in principle) and for
   algebraic answers with logs of `A(x) + B(x)·y`, `yⁿ = p(x)` (approved in principle).
2. `defCond` covers every denominator the exact encoding introduces, not only the display's own; with a forged case in
   which only the encoding's denominator vanishes.
3. The main session builds it in `Risch/Display` (or `Risch/Printed` if the analytic session agrees); the analytic
   session reviews the reading theorem's statement before sign-off, via the lead.
4. `--proved` is the flag (with `:proved` in the REPL) that shows the proved form where the display is not covered.
5. Odd roots: the input `x^(1/3)` means the root for `x > 0` (the `rpow` reading, F1-E2), so the algebraic status says
   "where p(x) > 0" explicitly; a real odd-root constructor is a later item (after this ADR).
6. The exact fallback sentences come with this draft (§5).

## 2. Baseline (2026-12-19; untrusted measurements, `~/scratch/trigdisp/`, `~/scratch/c7a/`)

**Trig** (the textbook benchmark's T-t and T-m rows, 19): 6 printed and proved on the whole line (`trig_floor_checked`),
1 proved in compact form (display rewritten, checked), **10 with "an antiderivative is proved to exist on each interval;
this formula is checked numerically"** (`tan`, `sec²`, `1/sin`, `1/(1 + sin)`, `cot`, `csc²`, `sec`, `tan²`, `1/(1 + cos)`,
`sin/(1 + cos)`), 2 refused (`x·sin x`, `eˣ·sin x`: mixed, outside U4). The Rubi trig corpora: `trig26` (26) all "proved
to exist, not printed" (no display to check yet); `route_trig` (107) 99 refused (radicals of trig functions), 8
`notElementary`.

**Radicals** (the corpus entries with one polynomial radicand, 2,299): 1,181 `integral` answers, **all 1,181** "proved
to exist near each point; this formula is checked numerically". By display shape: rational in `x, y` 309; logs 714;
arctangents 35; logs and arctangents 28; with `arcsin` 95. A sympy prototype of the exact check §3 runs (the displayed
formula differentiated, compared with the integrand in `ℚ(x)[y]/(yⁿ − p)`) passes **1,141 of 1,181**: every rational,
arctangent and log-and-arctangent display, 712 of 714 log displays (2 timed out), and 57 of 95 `arcsin` displays. The 38
`arcsin` failures need an algebraic constant (e.g. `(√2/4)·arcsin((x − 3)/(x + 1))` for `√(x − 1)/(x + 1)²`, whose
derivative brings `√2`): constants in `ℚ(√d)`, a later extension. The count that matters is measured through the Lean
checker at the build (checklist item 9).

## 3. The design

**The checker, shared by both parts.**
1. `derivD : DExpr → DExpr`, the symbolic derivative (sum, product, quotient, chain rule; `log a ↦ a′/a`,
   `abs a ↦ (a/|a|)·a′`, `arctan a ↦ a′/(1 + a²)`, `arcsin a ↦ a′/√(1 − a²)`, `rpow a q ↦ q·a^(q−1)·a′`, the trig and
   hyperbolic rules, `floor a ↦ 0`).
2. `defCond : DExpr → List Cond`: where the display and every denominator the encoding introduces is defined (`≠ 0`; `> 0`
   for `log` and `rpow` arguments, as `DefinedAt`; `floor` only off its jumps).
3. An exact encoding `enc`, partial (none outside its language). `checkDisplay d f := enc (derivD d.main) = enc f`, for
   `d.sums = []`. The display is the witness (rule 9c); an inverse the encoding needs comes as a witness, checked by
   multiplying.
4. **The reading theorem:** `checkDisplay d f = true → ∀ I` open and convex on which every `defCond` holds
   `→ DForm.AntiderivOn env d f I`. Proof: `HasDerivAt` constructor by constructor (`derivD`'s rules), and the encoding's
   soundness (`val` of an encoded value equals the real value where `defCond` holds).

**Part 1, trig.** `enc` into `ℚ(i)(E)`, `E = e^{iqx}` (the encoding U4's input already uses: `sin a = (E − E⁻¹)/(2i)`,
`cos a = (E + E⁻¹)/2`). `defCond` adds `cos(qx) ≠ 0` for `tan`, `sec`; `sin(qx) ≠ 0` for `cot`, `csc`; the denominators of
the `ℚ(i)(E)` normal form (decision 2: a forged display whose only vanishing denominator is the encoding's must be
refused). Floor terms: between their jumps only; whole-line answers keep `trig_floor_checked`.

**Part 2, algebraic.** `enc` into `ℚ(x)[y]/(yⁿ − p)` with `y′ = p′·y/(n·p)`, `y` the display's radical `p^(1/n)` read as
`rpow` (so `defCond` has `p > 0`); an inverse of a log argument modulo `yⁿ − p` is a witness (multiply and compare; no gcd
in the trusted part). `arcsin u` with `1 − u² = r²·p` (`r ∈ ℚ(x)`) carries the witness `r` (checked by squaring).

## 4. Statements (draft; Lean texts in `~/scratch/adr74/draft/` before sign-off)

- **D-S1 `derivD_hasDerivAt`:** where `DefinedAt` holds for `a` and every `defCond a`, `HasDerivAt (val · a) (val (derivD a))`.
- **D-S2 `enc_sound`** (each part): if `enc a = some v` and every `defCond a` holds at `t`, then `val t a = ⟦v⟧(t)` (the
  real value of the encoded element at `t`).
- **D-S3 `checkDisplay_antiderivOn`** (the reading): `checkDisplay d f = true` and every `defCond d.main` on an open convex
  `I` give `DForm.AntiderivOn env d f I`.
- **D-S4 (non-vacuity):** for each accepted display in the tests, an interval on which every `defCond` holds exists
  (machine-checked on `tan`, Chebyshev's integral).

## 5. Status lines (exact sentences)

- **Display covered** (trig): "Proved in Lean on each interval where cos(x) ≠ 0 (--details for the theorem)." (the
  conditions are `defCond`'s, in the tool's notation).
- **Display covered** (algebraic): "Proved in Lean on each interval where x⁴ + 10x² − 96x − 71 > 0 (--details for the
  theorem)."
- **Fallback, trig** (the display not covered): "An antiderivative is proved in Lean to exist on each interval; the
  formula shown is checked numerically (--proved shows the proved form)."
- **Fallback, algebraic:** the routed line as today: "An antiderivative is proved in Lean to exist near each point where
  the integrand is defined (--details for the theorem); this formula is checked numerically."
- `--proved` (and `:proved`) prints the certified form the theorem covers, in place of the display.

## 6. Pre-sign-off checklist (plan; run on the Lean draft)

Rule 9c table (the display and the inverse/root witnesses are witnesses; the integrand is problem data). Degenerate
rows: `f = 0`, a constant display, the zero multiplier at every coefficient of `derivD`'s rules, `p` constant, `n = 1`.
Forgeries, each refused: a wrong constant, a missing `abs`, a log of a negative argument on the claimed interval, a moved
floor, a dropped `defCond`, only the encoding's denominator vanishing (decision 2), a forged inverse witness, `p ≤ 0` on
the claimed interval, the wrong sign of `y`. Honest controls: `tan`, `sec`, Chebyshev's integral, `√(1 − x²)`'s answer.
Mutation table from the shared harness (item 8); failure-site table (item 7); corpus reach through the Lean checker
(item 9); non-vacuity (item 10).

## 7. The family theorem of the parametric-headline plan (part (2))

In the same module: `∀ n : ℕ, DForm.AntiderivOn env (xnExpForm n) (fun t => t ^ n * Real.exp t) Set.univ`, `xnExpForm n`
= `exp(x)·Σₖ (−1)^(n−k)·(n!/k!)·xᵏ`, by induction on `n`; and its reading on `(0, ∞)` for the tool's `exp(n·log x)`
(the two agree there). The tool prints "For n = 0, 1, 2, …: ∫ x^n·exp(x) dx = n!·exp(x)·Σ_{k=0}^{n} (−1)^(n−k)·x^k/k!
(proved in Lean)" beside the qualified headline.

## 8. Size and stop

Part 1 (trig): 1,200–1,800 lines; part 2 (algebraic): 600–1,000; the family theorem: 150–300. Stop at 3,200 for parts 1
and 2 together.

## 9. Questions for the lead

1. `Risch/Display` or `Risch/Printed` (the analytic session's preference)?
2. The trig fallback sentence (§5): fine as drafted?
3. The 38 `arcsin` answers that need `√d` constants: a part 3 (constants `ℚ(√d)`), or leave them on the fallback line?
