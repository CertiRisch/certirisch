# ADR 0040: the analytic model, stage A3 (the exponential's domain at real points; complex exp/log structure on germs; `integrateExpr`'s and the trig route's `notElementary` as "no elementary germ antiderivative")

- **Status:** draft v1 (2026-11-18); the lead's answers to the five decisions recorded
  (2026-11-18, "The lead's decisions"); under independent review. Not signed off.
- **Number:** reserved in `RESERVED.md` on `main` (`9f483034`, rule 14b).
- **From:** ADR 0037 (stages A0–A2 signed off and built; A3 is its Scope's "first task", §3.1(d)
  of spike S8-A's report), and the lead's A3 brief (2026-11-18).
- **Session:** the analytic-model session; branch `adr40-a3`, worktree `~/scratch/wt-adr40`.
- **Lean draft:** `~/scratch/adr40/lean/DraftA3.lean`, `TestsA3.lean`, `KernelA3.lean`
  (Appendix A, verbatim). Compiled against A1's build (`~/scratch/wt-adr37-a1b`, `Risch.Analytic`
  as merged in `e14b13f7`; `Risch/Trig` and `Risch/Build` unchanged on `main` since).

## Why a new ADR, not a section of ADR 0037 (recommendation)

- ADR 0037 is closed: A1 and A2 are signed off, built and merged, and D-A1 to D-A3 are in effect.
  It is about 2,100 lines already.
- A3 brings **new definitions for sign-off** (D-C1 to D-C3) and needs its own review and re-review
  cycle. A separate number keeps that cycle's record separate from 0037's.
- A3 also closes debt recorded in other ADRs: ADR 0022's deferred non-vacuity (R4; "the complex
  model is unavailable for much of the class") and ADR 0008 D4's deferred complex-model sentence
  (ADR 0037, "The lead's decisions", D4). One ADR whose title names those items is easier to cite.

## Summary

ADR 0037 made `risch`'s `notElementary` into a statement about germs (T7). A3 does the same for
the **expression** entry points, and makes the meaning concrete at **real points**:

1. **The exponential's domain (D-C1; the lead's first task).** At a real `r`, the domain `Aᶜ r`
   (Lean: `Ac`) is the set of germs `a` analytic at `r` whose imaginary part on the real axis near `r`
   is `q·t + β`, with `q` and `β` rational. It is an additive subgroup, and it contains:
   - every analytic germ real on the real axis (`real_mem`), so the real model is embedded;
   - `i(qX + β)` (`iqx_mem`), so **`e^{iqx}` is defined at every real point**, including
     `r = π`, where ADR 0008's documented complex model fails (`exp_ix_defined_at_pi`).

   `E = Complex.exp` is **injective** on `Aᶜ r` (`Ec_injOn`, proved). If `e^a = e^b`, then `a − b`
   is locally constant with value in `2πiℤ`. Its imaginary part `(q − q′)t + (β − β′)` is then
   constant, so `q = q′`, and `2πn = β − β′ ∈ ℚ` forces `n = 0` (`irrational_pi`). The
   condition is **function-level**, not pointwise. That is the report's §3.1(d) reading,
   simplified: one fixed domain per point, with no dependence on the expression.
2. **The structure (D-C2).** `cS r : ExpLog (M r)`:
   - `E = Complex.exp ∘ ·` on `Aᶜ r`;
   - `P = E(Aᶜ r)`;
   - `Lg = E⁻¹` (unique by injectivity).

   All seven of ADR 0008 D2's laws are **proved**. `iπ ∉ Aᶜ` and `2πi ∉ Aᶜ`, so `log(−1)` stays
   undefined, as `neg_one_not_mem_P` requires (negative controls 1 and 2). D-C3 is `σI r`, the
   map `ℚ(i) → M r` with `i ↦ I`.
3. **A3-T1 (`integrateExpr`, proved).** If `integrateExpr e` answers `notElementary` (or `risch`
   does on the tower of any checked certificate, rule 9c), then on every germ field `M z₀`, in
   **every** exp/log structure in which `e` is defined, no elementary germ is an antiderivative
   of `e`'s value.
   - **Via T7, the hom form:** `repOf_sound` gives the differential hom `Lvl → M z₀` directly in
     the germ field, so no `hgen` and no values field are needed. The proof is 4 lines.
4. **A3-T2 (the trig route).** The same holds for `routeTrig3` (ADR 0024 W10c), with constants
   read by any `σ`.
   - Its proof needs the values field of an `ExprK` expression in the germ field. That is an
     `ExprK` copy of `Risch/Trig/Model.lean`'s `valField_model`, because W10c assumes `hgen`.
   - Status: `sorry` with a plan.
5. **A3-H, the real-point headline (proved from A3-B).** If `integrateExpr e` answers
   `notElementary`, then at every real `r` where ADR 0026's real readings of `e`'s conditions
   hold:
   - `t ↦ realValAt t e` near `r` is the restriction of a function `F` analytic at `r`;
   - **no elementary germ at `r` is an antiderivative of `F`**.

   A3-B (`cbridge`, a complex `bridge`) is `sorry` with a plan.
6. **Non-vacuity.**
   - **NV-E:** `integrateExpr exp(−x²)` answers `notElementary` in the **kernel**
     (`gauss_isNE`: the file takes 18.96 s and 6.56 GB, including the draft's elaboration).
     So A3-H has content at **every** real point (`gauss_real_not_elementary`; through
     `cbridge`'s `sorry` for now).
   - **NV-T, on a trig integrand:** `e = (1 + cos²x)^{−1/2}` (Rubi 4.2.7:205, an elliptic
     integrand) is defined in `cS r` at every real `r`. Its value is the germ of
     `exp(−½·log(1 + cos² z))` (`eEll_defined_eval`, `sorry` with a plan).
   - With `routeTrig3`'s `notElementary` on it as hypothesis `hv`, **at every real `r` no
     elementary germ is an antiderivative** (`ell_germ_not_elementary`, proved from A3-T2 and
     `eEll_defined_eval`).
   - `hv` is `#guard`-checked (`Test/RouteNorm03.lean`, entry 205).
   - Its kernel proof does not fit `Test/`'s budgets. The probe was killed at 101 s with a peak of
     19.9 GB.
   - This also discharges ADR 0022's deferred R4 for that entry, through germs rather than a
     formal model. ADR 0022 recorded that "the complex model is unavailable for much of the
     class".

No answer changes (rule 14): A3 adds meanings and does not touch `integrateExpr`, `routeTrig3` or
any producer.

| part | content | in the draft |
|---|---|---|
| D-C1 | `Cset`, `Ac` (domain) | definitions; `iqx_mem`, `real_mem`, `const_mem_im`, `piI_not_mem`, `twoPiI_not_mem` proved |
| D-C2 | `Ec`, `Pc`, `Lgc`, `cS` | definitions; `Ec_mk`, `Ec_injOn`, `Lgc_E`, all seven laws **proved** |
| D-C3 | `σI` | definition; `σI_ι` (tests) proved |
| A3-T1 | `ran_notElementary_germ`, `integrateExpr_notElementary_germ` | **proved** (via T7) |
| A3-T2 | `routeTrig3_notElementary_germ` | `sorry`, plan |
| A3-B | `cbridge` | `sorry`, plan |
| A3-H | `integrateExpr_notElementary_real` | **proved** from A3-B, A3-T1 |
| NV-E | `gauss_isNE` (kernel), `gauss_real_not_elementary` | kernel run proved; corollary through A3-B |
| NV-T | `ellF_analytic` (proved), `eEll_defined_eval` (`sorry`, plan), `ell_germ_not_elementary` (proved from these and A3-T2; `hv` a hypothesis) | as listed |

Axioms (`#print axioms`, Commands run): `cS`, `Ec_injOn`, `ran_notElementary_germ`,
`integrateExpr_notElementary_germ`, `exp_ix_defined_at_pi` and `gauss_isNE` use only the standard
three; `gauss_real_not_elementary` adds `sorryAx` (through `cbridge`).

## Decisions for the lead

1. **A new ADR (0040)**, as recommended above. The number is already reserved (`9f483034`).
2. **The domain D-C1, fixed per point with `q, β ∈ ℚ`.** It hosts every `ℚ(i)`-linear exponent
   `iqx + β` and every real-on-ℝ argument, at every real point. The alternative is the report's
   family `R + span_ℤ(the expression's imaginary parts)`, which depends on the expression. It is
   more general (for example `log(1 + ix)`, with `Im = arctan x`), but `E`'s injectivity then
   becomes a per-expression obligation. We recommend the fixed domain now; the family can come
   later as A4 if needed. Out of the fixed domain: logarithms with non-real, non-`ℚ`-linear
   imaginary parts. The trig class as `toTrig` accepts it does not need them: its radicands are
   real trig polynomials.
3. **NV-T keeps `hv` as a hypothesis**, as A1's NV1 kept `hg` until `gaussian_risch` was proved
   in the kernel:
   - the kernel probe is infeasible (19.9 GB at 101 s);
   - `native_decide` is outside the axiom policy;
   - the evidence is `Test/RouteNorm03.lean`'s `#guard` (interpreted) together with its two
     forgeries, which return the report.

   The alternative is a different trig witness whose route is cheap in the kernel. No corpus trig
   entry is answered `notElementary` by `routeTrig` (ADR 0022) without ADR 0024's normalization,
   and the 8 that `routeTrig3` answers are all Hyp elliptic entries of this size.
4. **ADR 0008 amendment B (docstring only).** ADR 0037's D4 deferred the complex-model sentence of
   `ExpLog`'s docstring to A3. We propose to replace it with `cS` (D-C1, D-C2), through the gate
   at A3's build merge, recorded as `0008-amendment-B-complex-docstring.md`. The new text:

   > **A complex model** (ADR 0040, `Risch.Analytic.cS`): at a real point `r`, the field of
   > complex meromorphic germs at `r`; `A` the germs analytic at `r` whose imaginary part on the
   > real axis is `q·t + β` (`q, β ∈ ℚ`), `E = Complex.exp ∘ ·`, `P = E(A)`, `Lg = E⁻¹` on `P`.
   > It hosts `e^{iqx}` at every real point; `iπ ∉ A`, so `log(−1)` is undefined.
5. **A3-B covers `Expr` only.** The library has no real reading of `ExprK` (no `realValAt` for
   `ExprK`). So for trig integrands, the "function" side is per example (NV-T). A general `ExprK`
   bridge (each node's complex germ as a function, branch-consistent) is A4's expression
   corollary.

## The lead's decisions (2026-11-18)

The lead's answers to "Decisions for the lead", as given:

- **L1 (decision 1):** yes, a new ADR, 0040.
- **L2 (decision 2):** the fixed domain per point (D-C1, `q, β ∈ ℚ`), **pending the review's check
  that it covers every exponent the routes produce**. That check is open: the review must
  confirm that every argument of `exp` (and every `log` argument's imaginary part) that the routes
  in A3's scope produce lies in D-C1. If it finds one that does not, decision 2 reopens (the
  report's expression-dependent family is the recorded alternative).
- **L3 (decision 3):** NV-T keeps the verdict as a hypothesis (`hv`), backed by
  `Test/RouteNorm03.lean`'s `#guard`. Stand-in S-1 stays recorded.
- **L4 (decision 4):** yes, ADR 0008 amendment B (the complex-model docstring sentence replaced by
  `cS`), through the gate at A3's build merge.
- **L5 (decision 5):** yes, A3-B covers `Expr` only; the `ExprK` bridge moves to A4.

## Context

- ADR 0037 (built): `M z₀`, `X`, `mk`, `constants` (`Risch/Analytic/Germ.lean`);
  `realS`, `bridge`, `RealLocal`, `realLocal_of_conditions` (`Real.lean`); `IsElementaryGerm`, T4
  `not_elemOver_of_formal`, T5 `elemOver_mono`, T6 `ratZ_le_of_deriv_one`, **T7
  `risch_notElementary_germ`**, C1 `exists_primitive_germ` (`Elementary.lean`).
- ADR 0008: `ExpLog` (`Risch/Build/Expr.lean`), `integrateExpr`, `ExprResult`
  (`Integrate.lean`), `integrateExpr_ran` (body equation), `repOf_sound` (`Rep.lean`: a
  differential hom `Lvl o.n →+* L` with `φ o.top = e.eval S X` in **any** `L` and `S` where `e`
  is defined, **no `hgen`**).
- ADR 0018: `ExprK`, `ExprK.eval σ S X`, `ExprK.Defined` (`Risch/BuildK/Expr.lean`).
- ADR 0022 and ADR 0024: `QI = ℚ(i)`, `ι`, `toTrig`, `routeTrig3`, W10c
  `routeTrig3_notElementary` (with `hgen` on `L`); `valField`, `valField_stable`,
  `restrictExpLog`, `valField_model` for `Expr` (`Risch/Trig/Model.lean`, 295 lines).
- ADR 0026: `realValAt`, `Cond.RealHoldsAt` (`exp` arguments always allowed, `log` arguments
  positive, inverses nonzero).
- Mathlib (all `#check`ed on the pin, Commands run): `QuadraticAlgebra.lift`,
  `QuadraticAlgebra.lift_apply_apply`, `Complex.exp_eq_one_iff`, `irrational_pi`
  (`Mathlib.Analysis.Real.Pi.Irrational`), `AnalyticAt.cexp`, `AnalyticAt.clog`,
  `Complex.analyticAt_cos`, `Complex.ofReal_mem_slitPlane`, `Complex.ofReal_log`,
  `Complex.ofReal_exp`, `Complex.norm_intCast`, `Complex.norm_I`.

## Scope

- **In:**
  - D-C1 to D-C3;
  - A3-T1, A3-T2, A3-B, A3-H;
  - NV-E and NV-T;
  - ADR 0008 amendment B (decision 4);
  - the statement check `Test/Adr40Statements.lean`.
- **Out:**
  - A4: the expression corollary over an extended language, the `ExprK` bridge, and the
    report's per-expression domain family;
  - A5: `integral` through risch's certificate;
  - A6: domain and interval integrals;
  - A7: algebraic steps;
  - a kernel proof of NV-T's `hv`.

## Definitions for sign-off (Lean text: Appendix A)

In `Risch.Analytic`, at build in `Risch/Analytic/Complex.lean`. `r : ℝ`; the germ field is
`M (r : ℂ)` (ADR 0037's D-G at `𝕜 = ℂ`).

- **D-C1** `Cset r : Set (M r)`. The germs `a = mk f` with `f` analytic at `r` and
  `∃ q β : ℚ, ∀ᶠ t : ℝ in 𝓝 r, (f t).im = q·t + β`. `Ac r : AddSubgroup (M r)` is the same set,
  as an additive subgroup.
- **D-C2** `Ec r` (`Complex.exp ∘` a representative on `Cset`, `0` off it); `Pc r := Ec r '' Cset r`
  (as a set comprehension); `Lgc r` (the chosen preimage in `Cset` on `Pc`, `0` off it);
  **`cS r : ExpLog (M r)`**.
- **D-C3** `σI r : QI →+* M r`, `QuadraticAlgebra.lift` at `I`.

There is **no new `instance`**: `cS` is a definition, like `realS`.

Sanity tests (Appendix A, proved; CLAUDE.md "Definitions need human sign-off"):

| test | what it shows | fails if |
|---|---|---|
| `iqx_mem`, `exp_ix_defined_at_pi` | `e^{ix}` defined at `r = π` | the domain were ADR 0008's (real value at the point) |
| `real_mem`, `cos_mem` | real germs are in the domain | the domain missed the real model |
| `piI_not_mem` (neg. 1) | `iπ ∉ A`: `log(−1)` undefined | the imaginary constant were unrestricted |
| `twoPiI_not_mem` (neg. 2) | `2πi ∉ A` | `E` failed to be injective |
| `Ec_injOn` | `E` injective on `A` | β were real (mutant C3) or the condition dropped (C1) |
| `σI_ι` | `σI i = I` | `σI` were not the intended embedding |
| C1 at `ellF` (neg. 3) | over the whole germ field `ellF` has a primitive | the transfer did not need `IsElementaryGerm` |

## Statements for sign-off (Appendix A)

| id | name | statement (short) | status |
|---|---|---|---|
| A3-T1 | `ran_notElementary_germ` | `repOf e c = .ok o`, `risch o.T o.top = .notElementary` → `∀ z₀ (S : ExpLog (M z₀))`, `e.Defined S (X z₀)` → `¬ ∃ g, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀)` | proved |
| A3-T1′ | `integrateExpr_notElementary_germ` | the same from `integrateExpr e = .ran c o h .notElementary` | proved |
| A3-T2 | `routeTrig3_notElementary_germ` | `(routeTrig3 pr pr2 e).verdict = some false` → `∀ z₀ σ (hσ : σ constant) S`, `e.Defined σ S (X z₀)` → no elementary germ antiderivative of `e.eval σ S (X z₀)` | `sorry` |
| A3-B | `cbridge` | `∀ s ∈ e.subterms, RealLocal r s` → `e.Defined (cS r) (X r)` ∧ `∃ F` analytic at `r`, `e.eval (cS r) (X r) = mk F`, `F t = realValAt t e` near `r` | `sorry` |
| A3-H | `integrateExpr_notElementary_real` | `integrateExpr e = .ran … .notElementary`, `∀ c ∈ e.conditions, c.RealHoldsAt r` → `∃ F` analytic at `r` agreeing with `realValAt · e` on `ℝ` near `r`, and no elementary germ antiderivative of `F` at `r` | proved from A3-B |
| NV-E | `gauss_real_not_elementary` | A3-H's conclusion for `exp(−x²)` at every real `r` | proved from kernel `gauss_isNE` and A3-H |
| NV-T | `ell_germ_not_elementary` | `hv` → `∀ r : ℝ`, no elementary germ `g` with `g′ = mk ellF`, `ellF z = exp(−½ log(1 + cos² z))` | proved from A3-T2, `eEll_defined_eval` |

What T1's quantifier over `S` means: A3-T1 holds for **every** `S`, including structures whose `E`
is not `exp` (the trivial one, formal ones). There it is a formal statement about germs. It is
about **functions** in `cS r` (with `Ec_mk`, `cbridge`). A3-H and NV-T are the function-level
readings.

## Stages, estimates, stop triggers

Estimates are in Lean lines, including tests, and are this session's guesses. **Calibration:**
composition proofs (one theorem assembled from library statements over a constructed object) cost
about 2× a first guess. Examples are A1's T7 assembly and ADR 0034's pilot (2.2×). The 2× is
applied to the rows marked "comp."

| stage | content | done in the draft | first guess | calibrated |
|---|---|---|---|---|
| A3a | D-C1–D-C3 port, `cS`, sanity tests, A3-T1, statement check (`Test/Adr40Statements.lean`, script, negative-control rows), ADR 0008 amendment B | **all proved** (draft: ~330 lines incl. tests) | 150–250 (port, statement check) | 150–250 (no comp.) |
| A3b | A3-T2: `ExprK` values-field model (copy of `Model.lean`'s `valField_stable`/`valField_model`, 295 lines for `Expr`) and the W10c + T4/T5/T6 assembly | statement, plan | 200–350 (comp.) | **400–700** |
| A3c | A3-B `cbridge` (induction as `bridge`, 75 lines, with complex exp/log and `real_mem`) and A3-H | A3-H assembly proved | 150–250 | 150–250 (induction, not comp.); ×2 if branch lemmas are missing: 300–500 |
| A3d | NV-T `eEll_defined_eval` (unfold, `Ec_mk` on `±iX`, `Lgc` of `1 + cos²` via `Lgc_E` and `real_mem`), NV-E in `Test/Kernel/` | `ellF_analytic`, `ell_germ_not_elementary`, kernel `gauss_isNE` | 100–200 (comp.) | **200–400** |

The total remaining is 900–1,600 calibrated, or 1,050–1,850 if A3c needs the ×2. The spike's
A3 estimate was 1,500–3,000. It was lower here because A3-T1 needed no values field (T7's hom
form) and the domain is one fixed definition.

Order: A3a, then A3c (the real-point headline; it uses only A3a), then A3b and A3d (the trig
route). A3b's branch is merged at the end of the milestone through the gate (rule 12), and A3a
carries amendment B's `.lean` docstring change.

Timebox: 3 days for A3a–A3d. Past it, stop and report.

Stop triggers (stop and report to the lead):

- **A3-S1:** A3b's `ExprK` values-field model passes 700 lines, or needs a change to a signed-off
  statement (ADR 0022/0024's W10c, ADR 0018's `ExprK`).
- **A3-S2:** `cbridge` needs a hypothesis beyond ADR 0026's `RealHoldsAt` conditions. That would
  mean the real reading and `cS` disagree somewhere they should not (a branch issue).
- **A3-S3:** NV-E's `Test/Kernel/` file exceeds its budget (300 s default) or the parallel cap
  under the gate lock. The draft's probe took 18.96 s and 6.56 GB for the whole file
  (correctness run, nice 19, no lock); the L-5-style measurement under the lock is at build.
- **A3-S4:** any signed-off definition must change (`ExpLog`, `ExprK.Defined`, `IsElementaryGerm`,
  `Realization`), or `cS`'s injectivity argument fails for an exponent `toTrig` produces.
- **Kernel-cost facts (recorded, not a trigger).** Correctness runs, nice 19, no lock.
  - `decide +kernel` on `(routeTrig3 pr pr2 eEll).verdict = some false` was killed by this
    session (by PID) at 101.01 s with a peak of 19.9 GB (`~/scratch/adr40/probe/K205.out`; the
    16 GB scope cap was not enforced without `MemorySwapMax=0`).
  - `decide +kernel` on `integrateExpr exp(−x²)`'s tag took 16.73 s and 6.99 GB
    (`KGauss.out`).
  - ADR 0037's A2-S3 facts (constant runs over 16 GB) agree. Path tests stay constant-free in the
    kernel, and NV-T's verdict stays a hypothesis.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

There is no new checker or stage. The new statements are meanings and transfers.

| statement | input | kind |
|---|---|---|
| A3-T1 | `e` | problem data (the integrand) |
| A3-T1 | `c`, `o`, `h` | **any** checked certificate (as `ran_sound`); A3-T1′ fixes them to `integrateExpr`'s own (`integrateExpr_ran`) |
| A3-T1, A3-T2 | `z₀`, `S`, `σ` | quantified |
| A3-T2, NV-T | `pr`, `pr2` | untrusted producers; W10c holds for any producers (signed off in ADR 0024) |
| A3-H, NV-E, NV-T | `r` | quantified (every real point where the conditions hold) |
| D-C1 | `q`, `β`, the representative `f` | existential inside the definition; not supplied by a producer |

Nothing a producer supplies is cited as a sub-problem.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p` | not applicable (`M z₀` is char 0, ADR 0037) | instance |
| zero derivation | impossible on `M z₀` | ADR 0037 `X_deriv` |
| `z₀` not real | A3-T1/T2 hold at every `z₀ ∈ ℂ` and every `S`; `cS` is defined only at real `r` | statements |
| `r = π` (where ADR 0008's pointwise model fails for `e^{ix}`) | defined | `exp_ix_defined_at_pi` (proved) |
| constant exponent `e^{i}` (`β = 1`) | defined (`Im = 1 ∈ ℚ`) | `iqx_mem 0 1` |
| constant exponent `iπ` / `2πi` | undefined (negative controls 1, 2) | `piI_not_mem`, `twoPiI_not_mem` |
| `S` with `E ≠ exp` (trivial, formal) | A3-T1 still holds (a formal statement); function-level only in `cS` | statement's quantifier |
| `e` undefined in `S` | A3-T1 claims nothing (hypothesis `hdef`) | statement |
| `e = 0` | `integrateExpr 0` answers `integral`, so `hr` is false | argued, not tested |
| base = whole germ field | every analytic germ has a primitive, so the conclusion needs `IsElementaryGerm` | negative control 3 (`exists_primitive_germ` at `ellF`) |
| a log of a negative real (`√(−1 − cos²x)`, Rubi 4.2.7:192) | undefined in `cS` (`Im = π ∉ ℚ`) and in every `ExpLog` with `−1` (κ rule) | `piI_not_mem`; not a separate test |
| inputs beyond the call site | A3-T1 is stated for any checked certificate, any `z₀`, any `S` | statement |

### 3. Honest-input controls

There is no reject exit. Positive controls: `exp_ix_defined_at_pi`, `cos_mem`, `real_mem`,
`gauss_isNE` (a real run answering `notElementary`).

### 4. No unstated signatures

Every statement is in Appendix A, with a plan where it is `sorry`.

### 5. Path coverage

- **`integrateExpr`:** `integrateExpr e = .ran c o h .notElementary` → `integrateExpr_ran` →
  `repOf_sound` in `M z₀` (hom `φ`, `φ o.top = e.eval S X`) → T7 → A3-T1. A3-B then gives
  A3-H.
  - The other answers: `integral`, `unknown`, `invalidTower`, `report` and `failed` are not
    claimed (out of scope: A5 for `integral`).
  - End to end on a real run: **NV-E**, a kernel run of `integrateExpr exp(−x²)` → A3-H at every
    real `r`. It is constant-free (kernel-cost facts).
- **Trig:** `routeTrig3` verdict `false` → W10c on the values field `K ⊆ M z₀` → T4, T5, T6 →
  A3-T2 → NV-T. The end-to-end run is `#guard`-only (stand-in S-1).

### 6. Stand-ins

- **S-1:** NV-T's `hv` is a hypothesis, not a computed run (decision 3). The run is
  `Test/RouteNorm03.lean`'s `#guard` (entry 205, `norm hyp notElementary`), with its two forgeries
  returning the report. Re-run when a kernel-feasible route exists. Until then the trig path's
  completeness is not signed off.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| `e^{ix}` undefined at real points (ADR 0008's documented complex model) | `iqx_mem`, `real_mem` |
| `E` not injective on the domain (`2πi ∈ A`) | `Ec_injOn`, `twoPiI_not_mem`, `const_mem_im` |
| `log(−1)` defined | `piI_not_mem` |
| an `ExpLog` law fails in the complex structure | `Ec_mk`, `Lgc_E`, `cS` |
| the transfer needs `hgen`, which fails in the germ field | `ran_notElementary_germ` |
| `integrateExpr`'s answer is not `risch` on its own tower | `integrateExpr_notElementary_germ`, `integrateExpr_ran` |
| the base is the whole germ field (every germ has a primitive) | `ran_notElementary_germ`, `exists_primitive_germ` |
| the trig route's meaning is stated only on a generated field | `routeTrig3_notElementary_germ` |
| the formal value is not the real function | `cbridge`, `integrateExpr_notElementary_real` |
| no run answers `notElementary` at real points (item 10) | `integrateExpr_notElementary_real`, `exists_primitive_germ` |
| no structure in which a trig integrand is defined (ADR 0022 R4) | `eEll_defined_eval`, `ellF_analytic` |
| the constants map `σ` is not constant | `ell_germ_not_elementary` |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness, `--strict-listings`)

The spec is `~/scratch/adr40/lean/mutants-a3.json` (draft, tests, kernel test; 7 `prop_mutants`,
no listings). It uses the harness from branch `mutate-stale-listings` (`7f788a77`, signed off by
the lead 2026-11-18), copied to `~/scratch/adr40/mutate_common_strict.py`. It has since been merged: the copy is byte-identical to `main`'s `scripts/mutate_common.py` at `3f1cabdc` (`cmp`). The
draft has no `#guard`s, so the proofs-on table is the evidence.

Command (from `~/scratch/adr40/lean`): `nice -n 19 python3 ~/scratch/adr40/mutate_common_strict.py mutants-a3.json --root ~/scratch/wt-adr37-a1b --strict-listings`. Output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
C1 domain: no condition on the imaginary part: 0 #guard failures, 17 other errors -> caught (proofs on)
C2 domain: imaginary part constant only (ADR 0008's complex model, q = 0): 0 #guard failures, 5 other errors -> caught (proofs on)
C3 domain: real (not rational) constant imaginary part: 0 #guard failures, 15 other errors -> caught (proofs on)
C4 E is exp(2a): 0 #guard failures, 1 other errors -> caught (proofs on)
C5 Lg is 0: 0 #guard failures, 3 other errors -> caught (proofs on)
T1 A3-T1: an antiderivative over the whole germ field: 0 #guard failures, 2 other errors -> caught (proofs on)
T2 A3-T1: g = e (not g′ = e): 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 7 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

Per mutant (errors are compile failures; which proof breaks is not separated by the harness):
- C1 (no imaginary-part condition; `2πi ∈ A`) breaks `Ec_injOn`, `const_mem_im` and what depends on them (17 errors): caught by meaning (injectivity).
- C2 (ADR 0008's model, `q = 0`) breaks `iqx_mem` and `exp_ix_defined_at_pi` (5): caught by meaning (the lead's first task).
- C3 (`β` real) breaks `Ec_injOn`'s irrationality step (15): caught by meaning.
- C4 (`exp(2a)`) breaks `deriv_E`; C5 (`Lg = 0`) breaks `E_Lg`/`Lg_mem`.
- T1, T2 (statement mutants of A3-T1) break its proof and A3-T1′/A3-H.
- The proofs-on caveat of ADR 0037 applies: a compile failure is weaker evidence than a `#guard`.

### 9. Corpus reach

There is no reach claim: no answer changes.

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| A3-T1/A3-H | runs answering `notElementary`, structures where `e` is defined | NV-E (kernel run; `cbridge` `sorry`) |
| A3-T2 | trig runs answering `notElementary`, structures | NV-T (`hv` hypothesis, S-1; `eEll_defined_eval` `sorry`) |
| `cS` | — | constructed (proved) |
| D-C1 hosting `e^{ix}` | — | `exp_ix_defined_at_pi` (proved) |

Each has a failure-site row.

### 11. Routing conservativity

Not applicable: there is no routing change.

### 12. Negative controls are non-vacuous

- **Control 1 (`iπ ∉ A`):** `iπ` is the exponent closest to the domain. It is a constant,
  analytic and linear (`q = 0`), and only its rationality fails. It is false that it belongs,
  since `π` is irrational.
- **Control 2 (`2πi ∉ A`):** the exact element that would break `Lg_E`.
- **Control 3:** the degenerate base, at the NV-T integrand itself, so it is near the honest
  statement.

### 13. Implementations of a level's questions

Not applicable: there are no new implementations.

### 14. Statement check in ci.yml

`Test/Adr40Statements.lean` (verbatim copies, `type_of%` by `rfl`, `#same_binders`, body pins for
D-C1–D-C3 by `Iff.rfl`/`rfl`, with negative-control rows in `scripts/test_adr40_statements.py`)
joins `ci.yml`'s statement step in the merge that adds it to `fullsuite.sh` (A3a).

## Commands run (2026-11-18)

All correctness runs: `nice -n 19`, no gate lock (rule 12); compiled from `~/scratch/wt-adr37-a1b`
(A1's built worktree) with `lake env lean`.

- `git worktree add ~/scratch/wt-adr40 -b adr40-a3 origin/main`; reservation commit `0a347259`,
  merged docs-only under `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr40/reserve_merge.sh`:
  `docs_only: docs-only`, `2962ee67..9f483034  HEAD -> main`, exit 0.
- `lake env lean ~/scratch/adr40/lean/Names.lean`: the Mathlib names above (`irrational_pi` needed
  `Mathlib.Analysis.Real.Pi.Irrational`; `analyticAt_ccos` does not exist, `Complex.analyticAt_cos`
  does).
- Kernel probe 1, `~/scratch/adr40/probe/K205.lean` (`decide +kernel` on `routeTrig3`'s verdict for
  entry 205): `systemd-run --user --scope -p MemoryMax=16G --nice=19 /usr/bin/time … lake env lean`;
  killed by this session by PID at `101.01 s 19904876 KB`, `exit 143`.
- Kernel probe 2, `~/scratch/adr40/probe/KGauss.lean` (`integrateExpr exp(−x²)`):
  `systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 nice -n 19 /usr/bin/time … timeout 600 lake env lean`:
  `'kG' depends on axioms: [propext, Classical.choice, Quot.sound]`, `16.73 s 6988104 KB`, exit 0.
- `cat DraftA3.lean TestsA3.lean KernelA3.lean > AllA3.lean; /usr/bin/time lake env lean AllA3.lean`:
  three `declaration uses 'sorry'` warnings (A3-T2, A3-B, `eEll_defined_eval`), no errors,
  `18.96 s 6559224 KB`; axioms: `cS`, `Ec_injOn`, `ran_notElementary_germ`,
  `integrateExpr_notElementary_germ`, `exp_ix_defined_at_pi`, `gauss_isNE`: `[propext,
  Classical.choice, Quot.sound]`; `gauss_real_not_elementary`: `[propext, sorryAx, Classical.choice,
  Quot.sound]`.
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr40/lean/DraftA3.lean --root ~/scratch/wt-adr40`: 12 rows `ok`, `failure-site check
  passed (12 rows, …)`, exit 0.
- The mutation run (item 8), exit 0.

## Appendix A: the Lean draft (`~/scratch/adr40/lean/DraftA3.lean`, `TestsA3.lean`, `KernelA3.lean`, verbatim; compiled in that order)

### `DraftA3.lean`

```lean
import Risch.Analytic.Elementary
import Risch.Trig.Run3
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ADR 0040 (the analytic model, stage A3), draft v1

* **D-C1** `Cset r`, `Ac r`: the exponential's domain at a real point `r`: germs at `r` (complex
  germ field `M (r : ℂ)`) analytic at `r` whose imaginary part on the real axis near `r` is
  `q·t + β` with `q, β ∈ ℚ`. It contains every real-on-ℝ analytic germ and `i(qX + β)`, so
  `e^{iqx}` is in the domain **at every real point** (`iqx_mem`, `exp_ix_defined_at_pi`).
* **D-C2** `Ec`, `Pc`, `Lgc`, `cS r : ExpLog (M r)`: `E = Complex.exp ∘ ·` on `Ac`, `P = E(Ac)`,
  `Lg` its inverse. `E` is injective on `Ac` (`Ec_injOn`: a constant in `Ac` has rational
  imaginary part, and `2πk ∉ ℚ` for `k ≠ 0`).
* **D-C3** `σI r : ℚ(i) →+* M r`, `i ↦ I`.
* **A3-T1** `ran_notElementary_germ`, `integrateExpr_notElementary_germ`: `integrateExpr`'s
  `notElementary` gives, in **every** exp/log structure on **every** germ field `M z₀` where `e`
  is defined, no elementary germ antiderivative of `e`'s value (via T7, the hom form).
* **A3-T2** `routeTrig3_notElementary_germ`: the trig route's (ADR 0024 W10c) analogue, through
  the values field of `e` (`hgen`), T4, T5, T6.
* **A3-B** `cbridge`, **A3-H** `integrateExpr_notElementary_real`: at a real `r` where ADR 0026's
  real readings of `e`'s conditions hold, `e` is defined in `cS r`, its value is the germ of a
  holomorphic `F` with `F t = realValAt t e` for real `t` near `r`, and no elementary germ is an
  antiderivative of `F` at `r`.
* **NV-T** `ell_germ_not_elementary`: for `e = (1 + cos²x)^{−1/2}` (Rubi 4.2.7:205, an elliptic
  integrand) with `routeTrig3`'s `notElementary` (hypothesis `hv`), at **every** real `r` no
  elementary germ is an antiderivative of `F z = exp(−½·log(1 + cos² z))`.
* **NV-E** `gauss_real_not_elementary` (instantiated in `Test/Kernel/`): `integrateExpr exp(−x²)`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build

/-! ## D-C1: the exponential's domain at a real point -/

section Domain

variable (r : ℝ)

/-- **D-C1.** Germs at `r` analytic at `r` whose imaginary part on the real axis near `r` is
`q·t + β`, `q, β ∈ ℚ`. -/
def Cset : Set (M (r : ℂ)) :=
  {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ q β : ℚ,
    (∀ᶠ t : ℝ in 𝓝 r, (f t).im = q * t + β) ∧ a = mk (r : ℂ) f hf.meromorphicAt}

/-- **D-C1.** `Cset r` as an additive subgroup. -/
def Ac : AddSubgroup (M (r : ℂ)) where
  carrier := Cset r
  add_mem' := by
    rintro _ _ ⟨f, hf, q, β, hq, rfl⟩ ⟨g, hg, q', β', hq', rfl⟩
    refine ⟨f + g, hf.add hg, q + q', β + β', ?_, rfl⟩
    filter_upwards [hq, hq'] with t h1 h2
    simp only [Pi.add_apply, Complex.add_im, h1, h2]; push_cast; ring
  zero_mem' := ⟨fun _ => 0, analyticAt_const, 0, 0, Eventually.of_forall fun _ => by simp, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, q, β, hq, rfl⟩
    refine ⟨-f, hf.neg, -q, -β, ?_, rfl⟩
    filter_upwards [hq] with t h1
    simp only [Pi.neg_apply, Complex.neg_im, h1]; push_cast; ring

open Classical in
/-- **D-C2.** `E = Complex.exp ∘ ·` on the domain (`0` off it). -/
def Ec (a : M (r : ℂ)) : M (r : ℂ) :=
  if h : a ∈ Cset r then
    mk (r : ℂ) (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt
  else 0

/-- **D-C2.** `P = E(A)`. -/
def Pc : Set (M (r : ℂ)) := {p | ∃ a ∈ Cset r, Ec r a = p}

open Classical in
/-- **D-C2.** `Lg`: the logarithm in the domain (unique, `Ec_injOn`). -/
def Lgc (p : M (r : ℂ)) : M (r : ℂ) :=
  if h : p ∈ Pc r then h.choose else 0

variable {r}

theorem Ec_mk {f : ℂ → ℂ} (hf : AnalyticAt ℂ f r) (hm : mk (r : ℂ) f hf.meromorphicAt ∈ Cset r) :
    Ec r (mk (r : ℂ) f hf.meromorphicAt) = mk (r : ℂ) (Complex.exp ∘ f) hf.cexp.meromorphicAt := by
  rw [Ec, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk (r : ℂ) _ _).1 hm.choose_spec.choose_spec.choose_spec.choose_spec.2.symm
  filter_upwards [this] with z hz
  exact congrArg Complex.exp hz

/-- Real points `r + t`, `t > 0` small, inside a punctured complex neighbourhood and a real one. -/
theorem exists_real_pt {P : ℂ → Prop} {Q : ℝ → Prop} (hP : ∀ᶠ z in 𝓝[≠] (r : ℂ), P z)
    (hQ : ∀ᶠ t : ℝ in 𝓝 r, Q t) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ P ((r + t : ℝ) : ℂ) ∧ Q (r + t) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, P ((r : ℂ) + (t : ℂ)) := (tendsto_seg (r : ℂ)).eventually hP
  have h2 : Tendsto (fun t : ℝ => r + t) (𝓝[>] 0) (𝓝 r) := by
    have : Tendsto (fun t : ℝ => r + t) (𝓝 0) (𝓝 (r + 0)) := tendsto_const_nhds.add tendsto_id
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1, h2.eventually hQ, self_mem_nhdsWithin] with t ht1 ht2 ht3
  exact ⟨ht3, by push_cast; exact ht1, ht2⟩

/-- An affine function `q·t + β` constant near `r` (at `r` and at points `r + t`, `t > 0`) has
`q = 0`. -/
theorem slope_zero {q : ℚ} {c : ℝ} (h : ∀ᶠ t : ℝ in 𝓝[>] 0, (q : ℝ) * t = c) (h0 : c = 0) :
    q = 0 := by
  obtain ⟨t, ht, hpos⟩ := (h.and self_mem_nhdsWithin).exists
  rw [h0] at ht
  exact_mod_cast (mul_eq_zero.mp ht).resolve_right (ne_of_gt hpos)

/-- The key lemma: two domain germs with the same exponential are equal. -/
theorem Ec_injOn {a b : M (r : ℂ)} (ha : a ∈ Cset r) (hb : b ∈ Cset r)
    (h : Ec r a = Ec r b) : a = b := by
  obtain ⟨f, hf, q, β, hq, rfl⟩ := ha
  obtain ⟨g, hg, q', β', hq', rfl⟩ := hb
  rw [Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩, Ec_mk hg ⟨g, hg, q', β', hq', rfl⟩, mk_eq_mk] at h
  rw [mk_eq_mk]
  set k : ℂ → ℂ := fun z => f z - g z with hkdef
  have hk : AnalyticAt ℂ k r := hf.sub hg
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = 1 := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply] at hz
    simp [hkdef, Complex.exp_sub, hz]
  have hr1 : Complex.exp (k r) = 1 :=
    eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const hexp
  -- `k` is constant near `r`: its values lie in `2πiℤ`, and it is continuous
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : Tendsto (fun z => k z - k r) (𝓝 (r : ℂ)) (𝓝 0) := by
    simpa using hk.continuousAt.tendsto.sub_const (k r)
  have hnear : ∀ᶠ z in 𝓝 (r : ℂ), ‖k z - k r‖ < 2 * Real.pi := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hpi)] with z hz
    simpa using hz
  have hconst : ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r := by
    filter_upwards [hexp, nhdsWithin_le_nhds hnear] with z hz hn
    have : Complex.exp (k z - k r) = 1 := by rw [Complex.exp_sub, hz, hr1, div_one]
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.mp this
    rw [hn'] at hn
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [this] at hn
      nlinarith
    rw [hn0] at hn'
    simpa [sub_eq_zero] using hn'
  -- on the real axis: `Im (k r) = (q − q')(r + t) + (β − β')` and `= (q − q')r + (β − β')`
  have hkr_im : (k r).im = (q - q' : ℚ) * r + (β - β' : ℚ) := by
    simp only [hkdef, Complex.sub_im, hq.self_of_nhds, hq'.self_of_nhds]; push_cast; ring
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, ((q - q' : ℚ) : ℝ) * t = 0 := by
    filter_upwards [exists_real_pt hconst (hq.and hq')] with t ht
    obtain ⟨-, h1, h2, h3⟩ := ht
    have := congrArg Complex.im h1
    simp only [hkdef, Complex.sub_im, h2, h3] at this
    rw [hkdef] at hkr_im
    simp only [Complex.sub_im] at hkr_im
    rw [hkr_im] at this
    push_cast at this ⊢; linarith
  have hqq : q - q' = 0 := slope_zero hslope rfl
  -- `k r = 2πin` with `2πn = β − β' ∈ ℚ`, so `n = 0`
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
  have him : (2 * Real.pi) * n = ((β - β' : ℚ) : ℝ) := by
    have := congrArg Complex.im hn
    rw [hkr_im, hqq] at this
    simp at this
    push_cast at this ⊢; linarith
  have hn0 : n = 0 := by
    by_contra hne
    apply irrational_pi
    refine ⟨(β - β') / (2 * n), ?_⟩
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast at him ⊢
    field_simp
    linarith
  have hk0 : k r = 0 := by rw [hn, hn0]; simp
  filter_upwards [hconst] with z hz
  have : f z - g z = 0 := by rw [← hk0]; exact hz
  exact sub_eq_zero.mp this

theorem mem_Pc {a : M (r : ℂ)} (ha : a ∈ Cset r) : Ec r a ∈ Pc r := ⟨a, ha, rfl⟩

theorem Lgc_E {a : M (r : ℂ)} (ha : a ∈ Cset r) : Lgc r (Ec r a) = a := by
  have hp := mem_Pc ha
  rw [Lgc, dif_pos hp]
  exact Ec_injOn hp.choose_spec.1 ha hp.choose_spec.2

variable (r)

/-- **D-C2. The complex exp/log structure at a real point** (ADR 0008 D2's seven laws). -/
def cS : ExpLog (M (r : ℂ)) where
  A := Ac r
  P := Pc r
  E := Ec r
  Lg := Lgc r
  P_ne_zero := by
    rintro _ ⟨_, ⟨f, hf, q, β, hq, rfl⟩, rfl⟩
    rw [Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩]
    exact mk_ne_zero _ hf.cexp (Complex.exp_ne_zero _)
  E_mem := fun a ha => mem_Pc ha
  Lg_mem := by
    rintro p hp
    change Lgc r p ∈ Cset r
    rw [Lgc, dif_pos hp]
    exact hp.choose_spec.1
  E_add := by
    rintro _ ⟨f, hf, q, β, hq, rfl⟩ _ ⟨g, hg, q', β', hq', rfl⟩
    have hfg : mk (r : ℂ) (f + g) (hf.add hg).meromorphicAt ∈ Cset r :=
      (Ac r).add_mem ⟨f, hf, q, β, hq, rfl⟩ ⟨g, hg, q', β', hq', rfl⟩
    rw [mk_add, Ec_mk (hf.add hg) hfg, Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩,
      Ec_mk hg ⟨g, hg, q', β', hq', rfl⟩, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Complex.exp_add]
  E_Lg := by
    rintro p hp
    change Ec r (Lgc r p) = p
    rw [Lgc, dif_pos hp]
    exact hp.choose_spec.2
  Lg_E := fun a ha => Lgc_E ha
  deriv_E := by
    rintro _ ⟨f, hf, q, β, hq, rfl⟩
    rw [Ec_mk hf ⟨f, hf, q, β, hq, rfl⟩, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.cexp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-- **D-C3.** `ℚ(i) →+* M r`, `i ↦ I`. -/
def σI : Risch.Trig.QI →+* M (r : ℂ) :=
  (QuadraticAlgebra.lift ⟨algebraMap ℂ (M (r : ℂ)) Complex.I, by
    rw [← map_mul, Complex.I_mul_I]; simp⟩).toRingHom

end Domain

/-! ## Sanity tests of D-C1/D-C2 (proved) -/

section Tests

variable {r : ℝ}

/-- Every analytic germ that is real on the real axis near `r` is in the domain. -/
theorem real_mem {f : ℂ → ℂ} (hf : AnalyticAt ℂ f r) (hre : ∀ᶠ t : ℝ in 𝓝 r, (f t).im = 0) :
    mk (r : ℂ) f hf.meromorphicAt ∈ Cset r :=
  ⟨f, hf, 0, 0, by simpa using hre, rfl⟩

/-- **The lead's first task (§3.1(d)).** `i(qX + β)` is in the domain at every real point. -/
theorem iqx_mem (q β : ℚ) :
    mk (r : ℂ) (fun z => Complex.I * (q * z + β))
      ((analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const))).meromorphicAt
      ∈ Cset r := by
  refine ⟨_, (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const)),
    q, β, Eventually.of_forall fun t => ?_, rfl⟩
  simp

/-- A constant in the domain has rational imaginary part. Negative control: `iπ` (so `log(−1)`)
and `2πi` are not in the domain. -/
theorem const_mem_im {c : ℂ} (h : algebraMap ℂ (M (r : ℂ)) c ∈ Cset r) : ∃ β : ℚ, c.im = β := by
  obtain ⟨f, hf, q, β, hq, hfe⟩ := h
  have hfe' : (fun _ => c) =ᶠ[𝓝[≠] (r : ℂ)] f := (mk_eq_mk (r : ℂ) _ _).1 hfe
  have hfr : c = f r := eq_of_punctured (r : ℂ) continuousAt_const hf.continuousAt hfe'
  have hcr : c.im = q * r + β := by rw [hfr]; exact hq.self_of_nhds
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0, (q : ℝ) * t = 0 := by
    filter_upwards [exists_real_pt hfe' hq] with t ht
    obtain ⟨-, h1, h2⟩ := ht
    rw [← h1] at h2
    rw [hcr] at h2
    linarith
  have hq0 : q = 0 := slope_zero hslope rfl
  exact ⟨β, by rw [hcr, hq0]; simp⟩

theorem piI_not_mem : algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) ∉ Cset r := by
  intro h
  obtain ⟨β, hβ⟩ := const_mem_im h
  simp at hβ
  exact irrational_pi ⟨β, hβ.symm⟩

theorem twoPiI_not_mem : algebraMap ℂ (M (r : ℂ)) (2 * Real.pi * Complex.I) ∉ Cset r := by
  intro h
  obtain ⟨β, hβ⟩ := const_mem_im h
  simp at hβ
  exact irrational_pi ⟨β / 2, by push_cast; linarith⟩

end Tests

/-! ## A3-T1: `integrateExpr`'s `notElementary` in every germ structure (via T7) -/

section TransferExpr

/-- **A3-T1 (any checked certificate, rule 9c).** If `risch` answers `notElementary` on the tower and
value that a checked certificate computes from `e`, then in every exp/log structure on every germ
field `M z₀` in which `e` is defined at `X z₀`, no elementary germ is an antiderivative of `e`'s
value. Proved: `repOf_sound` gives the differential hom, T7 does the rest. -/
theorem ran_notElementary_germ (e : Expr) (c : RepCert) (o : RepOut) (h : repOf e c = .ok o)
    (hr : risch o.T o.top = .notElementary) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) := by
  obtain ⟨-, -, hrep⟩ := repOf_sound (L := M z₀) e c o h
  obtain ⟨φ, ⟨hD, -, -⟩, htop⟩ := hrep S (X z₀) (X_deriv z₀) hdef
  rw [← htop]
  exact risch_notElementary_germ o.T o.top hr φ hD

/-- **A3-T1 (`integrateExpr`).** -/
theorem integrateExpr_notElementary_germ (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀) :=
  ran_notElementary_germ e c o h (integrateExpr_ran e c o h _ hr).symm z₀ S hdef

end TransferExpr

/-! ## A3-T2: the trig route's `notElementary` in every germ structure -/

section TransferTrig

open Risch.M2I Risch.Trig Risch.Route

/-- **A3-T2.** If `routeTrig3` answers `notElementary` on `e`, then in every exp/log structure on
every germ field `M z₀` in which `e` is defined at `X z₀` (constants read by any `σ` into the
constants), no elementary germ is an antiderivative of `e`'s value. *Plan:* `K` := the values
field `ℂ(X, values of e's subterms)` (an `ExprK` copy of `Risch/Trig/Model.lean`'s
`valField_stable`/`valField_model`, with `restrictExpLog` reused as it is); W10c
(`routeTrig3_notElementary`) on `K` gives `¬ HasElementaryIntegralAnyConstants K`; then T4
(`not_elemOver_of_formal`), T5 (`elemOver_mono`) and T6 (`ratZ_le_of_deriv_one`, `X ∈ K`). -/
theorem routeTrig3_notElementary_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (z₀ : ℂ) (σ : QI →+* M z₀)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog (M z₀)) (hdef : e.Defined σ S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval σ S (X z₀) := by
  sorry

end TransferTrig

/-! ## A3-B, A3-H: real readings at real points -/

section Real

open Risch.Interval

/-- **A3-B (the complex bridge).** If every subterm's own condition of `e` holds in ADR 0026's
real reading at `r`, then `e` is defined in `cS r` at `X r`, and its value is the germ of a
function `F` analytic at `r`, real on the real axis near `r`, with `F t = realValAt t e` there.
*Plan:* induction on `e` as `bridge` (`Risch/Analytic/Real.lean`), with `Complex.exp ∘ F` and
`Complex.log ∘ F` (`AnalyticAt.clog`: `F r = realValAt r a > 0` is in the slit plane);
`real_mem` for `exp`'s argument and for `log`'s value (`Complex.ofReal_log`), `Ec_mk`. -/
theorem cbridge (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    e.Defined (cS r) (X (r : ℂ)) ∧ ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r,
      e.eval (cS r) (X (r : ℂ)) = mk (r : ℂ) F hF.meromorphicAt ∧
      ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ) := by
  sorry

/-- **A3-H (the real-point headline).** If `integrateExpr e` answers `notElementary`, then at
every real `r` where ADR 0026's real readings of `e`'s conditions hold, the real function
`t ↦ realValAt t e` near `r` is the restriction of a function `F` analytic at `r`, and **no
elementary germ at `r` is an antiderivative of `F`**. Proved from A3-B and A3-T1. -/
theorem integrateExpr_notElementary_real (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (r : ℝ)
    (hcond : ∀ c ∈ e.conditions, c.RealHoldsAt r) :
    ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r, (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨hdef, F, hF, hev, hre⟩ :=
    cbridge r e (fun s hs => (realLocal_of_conditions r hcond) s hs)
  exact ⟨F, hF, hre, hev ▸ integrateExpr_notElementary_germ e c o h hr r (cS r) hdef⟩

end Real

/-! ## NV-T: a trig integrand at every real point -/

section NVT

open Risch.M2I Risch.Trig Risch.Route

/-- `(1 + cos²x)^{−1/2}` as ADR 0024's corpus writes it (Rubi 4.2.7:205). -/
def eEll : ExprK QI :=
  .exp (.mul (.cst ((-1/2 : ℚ) : QI)) (.log (.add (.cst ((1 : ℚ) : QI))
    (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2))))

/-- Its honest function: `exp(−½·log(1 + cos² z))`. -/
def ellF (z : ℂ) : ℂ := Complex.exp (-(1/2) * Complex.log (1 + Complex.cos z ^ 2))

theorem ellF_analytic (r : ℝ) : AnalyticAt ℂ ellF r := by
  have h1 : AnalyticAt ℂ (fun z => 1 + Complex.cos z ^ 2) r :=
    analyticAt_const.add (Complex.analyticAt_cos.pow 2)
  have h2 : (1 + Complex.cos r ^ 2) ∈ Complex.slitPlane := by
    have : (1 + Complex.cos r ^ 2) = ((1 + Real.cos r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  exact (analyticAt_const.mul (h1.clog h2)).cexp

/-- **NV-T, definedness and value.** At every real `r`, `eEll` is defined in `cS r` (its
`e^{±ix}` through `iqx_mem`; `1 + cos²` real and `≥ 1` on the reals, so in `Pc` with a real
logarithm) and its value is the germ of `ellF`. *Plan:* unfold `Defined`/`eval`; `Ec_mk` on
`±iX`; `cos z = (e^{iz} + e^{−iz})/2`; `Lgc (mk (1 + cos²)) = mk (log ∘ (1 + cos²))` by
`Lgc_E` and `real_mem` (`Complex.ofReal_log`, `Complex.ofReal_cos`). -/
theorem eEll_defined_eval (r : ℝ) :
    eEll.Defined (σI r) (cS r) (X (r : ℂ)) ∧
      eEll.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  sorry

/-- **NV-T.** If `routeTrig3` answers `notElementary` on `(1 + cos²x)^{−1/2}`, then at **every**
real `r` no elementary germ is an antiderivative of `exp(−½·log(1 + cos² z))`. The verdict is
`#guard`-checked in `Test/NonVacS7d.lean`'s family (`Test/RouteNorm03.lean`, entry 205); its
kernel proof does not fit `Test/`'s budgets (probe: killed at 101 s, 19.9 GB), so `hv` stays a
hypothesis (as A1's NV1 kept `hg` until `gaussian_risch`). -/
theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)
    (hv : (routeTrig3 pr pr2 eEll).verdict = some false) (r : ℝ) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  obtain ⟨hdef, hval⟩ := eEll_defined_eval r
  rw [← hval]
  refine routeTrig3_notElementary_germ pr pr2 eEll hv r (σI r) (fun c => ?_) (cS r) hdef
  exact Risch.deriv_eq_zero_of_isAlgebraic
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom _)

end NVT

end Risch.Analytic
```

### `TestsA3.lean`

```lean

/-! # ADR 0040 draft v1: tests (compiled appended to `DraftA3.lean`) -/

namespace Risch.Analytic.TestsA3

open Risch.Analytic Risch.Build Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Sanity: the domain hosts `e^{ix}` at every real point, including `r = π` -/

theorem σI_ι (r : ℝ) : σI r ι = algebraMap ℂ (M (r : ℂ)) Complex.I := by
  simp [σI, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]

/-- `i·X` in the domain at `r`, as a germ. -/
theorem iX_mem (r : ℝ) : algebraMap ℂ (M (r : ℂ)) Complex.I * X (r : ℂ) ∈ Cset r := by
  have h := iqx_mem (r := r) 1 0
  have e : algebraMap ℂ (M (r : ℂ)) Complex.I * X (r : ℂ) =
      mk (r : ℂ) (fun z => Complex.I * z) (analyticAt_const.mul analyticAt_id).meromorphicAt := rfl
  rw [e]
  convert h using 1
  rw [mk_eq_mk]; exact Eventually.of_forall fun z => by simp

/-- **Honest control (the lead's first task):** `e^{ix}` is defined in `cS π` at `X π`. In ADR
0008's documented complex model (`A` = germs with a real value at the point) it is not: `iπ` is
not real. -/
theorem exp_ix_defined_at_pi :
    (ExprK.exp (.mul (.cst ι) .x) : ExprK QI).Defined (σI Real.pi) (cS Real.pi) (X (Real.pi : ℂ)) := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  change σI Real.pi ι * X (Real.pi : ℂ) ∈ Cset Real.pi
  rw [σI_ι]
  exact iX_mem Real.pi

/-- **Honest control:** a real germ is in the domain (the real structure embeds). -/
theorem cos_mem (r : ℝ) : mk (r : ℂ) Complex.cos Complex.analyticAt_cos.meromorphicAt ∈ Cset r :=
  real_mem Complex.analyticAt_cos (Eventually.of_forall fun t => by
    rw [← Complex.ofReal_cos]; exact Complex.ofReal_im _)

/-! ## Negative controls -/

/-- **Negative control 1:** `iπ` is not in the domain (so `log(−1)` stays undefined, as ADR 0008's
`neg_one_not_mem_P` requires). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) ∉ Cset r := piI_not_mem

/-- **Negative control 2:** `2πi` is not in the domain (else `E 0 = E(2πi)` and `Lg_E` fails). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (2 * Real.pi * Complex.I) ∉ Cset r := twoPiI_not_mem

/-- **Negative control 3 (degenerate base, as A1):** T7's conclusion is false over the whole germ
field: every analytic germ, `ellF`'s included, has an antiderivative there (C1). -/
example (r : ℝ) : ∃ g : M (r : ℂ), g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
  exists_primitive_germ _ (ellF_analytic r)

end Risch.Analytic.TestsA3

#print axioms Risch.Analytic.cS
#print axioms Risch.Analytic.Ec_injOn
#print axioms Risch.Analytic.ran_notElementary_germ
#print axioms Risch.Analytic.integrateExpr_notElementary_germ
#print axioms Risch.Analytic.TestsA3.exp_ix_defined_at_pi
```

### `KernelA3.lean`

```lean

/-! # ADR 0040 draft v1: NV-E, the kernel path test (compiled appended to `DraftA3.lean`;
at build, a section of `Test/Kernel/`) -/

namespace Risch.Analytic.KernelA3

open Risch.Analytic Risch.Build
open scoped Differential
open Filter Topology

/-- `exp(−x²)`. -/
def eG : Expr := .exp (.neg (.zpow .x 2))

def isNE {e : Expr} : ExprResult e → Bool
  | .ran _ _ _ .notElementary => true
  | _ => false

theorem exists_of_isNE {e : Expr} (h : isNE (integrateExpr e) = true) :
    ∃ c o h, integrateExpr e = .ran c o h .notElementary := by
  revert h
  generalize integrateExpr e = r
  rcases r with ⟨c, o, h, r⟩ | _ | _ <;> simp [isNE]
  cases r <;> simp_all

/-- `integrateExpr` answers `notElementary` on `exp(−x²)` (kernel). -/
theorem gauss_isNE : isNE (integrateExpr eG) = true := by decide +kernel

/-- **NV-E.** At **every** real `r`, `t ↦ e^{−t²}` near `r` is the restriction of a function `F`
analytic at `r`, and no elementary germ at `r` is an antiderivative of `F`: A3-H on a run. -/
theorem gauss_real_not_elementary (r : ℝ) :
    ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r,
      (∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) ∧
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨c, o, h, hr⟩ := exists_of_isNE gauss_isNE
  refine integrateExpr_notElementary_real eG c o h hr r ?_
  intro c hc
  simp [eG, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
  subst hc
  trivial

end Risch.Analytic.KernelA3

#print axioms Risch.Analytic.KernelA3.gauss_isNE
#print axioms Risch.Analytic.KernelA3.gauss_real_not_elementary
```

