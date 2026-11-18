# ADR 0040: the analytic model, stage A3 (the exponential's domain at real points; complex exp/log structure on germs; `integrateExpr`'s and the trig route's `notElementary` as "no elementary germ antiderivative")

- **Status:** **signed off by the lead (2026-11-18)**, as draft v3. The lead's re-review brief
  ("Draft v3" below) made sign-off conditional: the only definition changes in v3 are D-C1's
  anchor, and D-C4 is unchanged. Both hold (Commands run, v3: a comparison of every `def` body
  between v2 and v3 shows only `ImAdm`, and `Cset` through `ImAdm r`, changed). Reviews:
  `notes/reviews/2026-11-18-adr40.md` (v1) and `notes/reviews/2026-11-18-adr40-v2.md` (the
  targeted re-review of v2). v1 is `c0360250` (its Lean: `notes/research/analytic-model/adr40/`); v2
  is `98d0660f` (`…/adr40/v2/`).
- **Number:** reserved in `RESERVED.md` on `main` (`9f483034`, rule 14b).
- **From:** ADR 0037 (stages A0–A2 signed off and built; A3 is its Scope's "first task", §3.1(d)
  of spike S8-A's report), and the lead's A3 brief (2026-11-18).
- **Session:** the analytic-model session; branch `adr40-a3`, worktree `~/scratch/wt-adr40`.
- **Lean draft (v3):** `~/scratch/adr40/lean/v3/DraftA3.lean`, `TestsA3.lean`, `KernelA3.lean`
  (Appendix A, verbatim; in the repo at `notes/research/analytic-model/adr40/v3/`). Compiled against A1's build (`~/scratch/wt-adr37-a1b`, `Risch.Analytic`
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

1. **The exponential's domain (D-C1; the lead's first task; widened in v2, M-3; anchored on
   `[0, r]` in v3, re-review L-2).** At a real `r`, the domain `Aᶜ r` (Lean: `Ac`) is the set of
   germs `a` analytic at `r` whose imaginary part on the real axis near `r` is the restriction of
   an **admissible** `u` (`ImAdm r u`: real-analytic at every point of `[0, r]`, with
   `u 0 ∈ ℚ`). The class is per point but canonical: it does not depend on the expression, and
   for a given germ `u` is fixed near `r`, hence on `[0, r]` (identity theorem), so `u 0 ∈ ℚ` is a
   property of the germ. `Aᶜ r` is an additive subgroup, and it contains:
   - every analytic germ real on the real axis (`real_mem`), so the real model is embedded;
   - `i(qX + β)` for `q ∈ ℝ`, `β ∈ ℚ` (`iqx_mem`), so **`e^{iqx}` is defined at every real
     point**, including `r = π` (`exp_ix_defined_at_pi`), where ADR 0008's documented complex model
     does not host it (that model hosts `e^{ix}` only at `z₀ = 0`). Real slopes (`e^{iπx}`,
     `iPiX_mem`) and non-affine imaginary parts (`e^{ix²}`, `iX2_mem`) are in too;
   - imaginary parts singular away from `[0, r]` (v3): `i/(x − 5)` at every `r < 5`
     (`iInv5_mem`; v2's anchor on all of `ℝ` excluded it). What no anchor at `0` can host is an
     imaginary part singular at `0` itself (`x^i = e^{i·log x}`); anchoring at `r` instead would
     drop `e^{ix}` at `r = π`. No exponent in A3's scope is affected either way.

   `E = Complex.exp` is **injective** on `Aᶜ r` (`Ec_injOn`, proved). If `e^a = e^b`, then `a − b`
   is locally constant with value `2πin` (`const_of_exp_const`). Its imaginary part `u − u′` is
   then constant near `r`, so by the identity theorem on `[0, r]` it is that constant there, and
   `2πn = u(0) − u′(0) ∈ ℚ` forces `n = 0` (`irrational_pi`). The condition is **function-level**,
   not pointwise.
2. **The structure (D-C2).** `cS r : ExpLog (M r)`:
   - `E = Complex.exp ∘ ·` on `Aᶜ r`;
   - `P = E(Aᶜ r)`;
   - `Lg = E⁻¹` (unique by injectivity).

   All seven of ADR 0008 D2's laws are **proved**. `iπ ∉ Aᶜ` and `2πi ∉ Aᶜ` (negative controls 1
   and 2): that is what makes `cS` consistent with `neg_one_not_mem_P`, which every structure
   satisfies. D-C3 is `σI r`, the map `ℚ(i) → M r` with `i ↦ I`.
   - **What D-C1 cannot host (review H-1; proved in v2).** The logarithm of a germ that is real on
     the real axis and negative at `r` (`neg_not_mem_Pc`). No fixed domain containing the real
     model can host it: it would contain `log|A|` and `log|A| + iπ`, hence `iπ`. So the trig
     route's four negative-radicand entries (192, 197, 206, 211: `A = −1 − cos² x < 0` on all of
     `ℝ`) are undefined in `cS r` at every real `r` (`negRad_not_mem_Pc` for 192's radicand).
     Their function-level reading is A4's, in the per-expression family (the reviewer's
     `A = ℤ·iX + ℤ·ℓ/2`, `ℓ = log(1 + cos² z) + iπ`). A3's claims are unaffected (A3-T2 quantifies
     over every `S`), and non-vacuity uses entry 205 (`A = 1 + cos² > 0`).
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
   - **A3-D (v2, M-2; goal):** every `toTrig`-accepted `e` is defined in `(σI r, cS r)` wherever
     its `log` arguments are real near `r` and positive at `r` and its inverted subterms are
     nonzero, with value the germ of `cval e` (`toTrig_defined`, `sorry` with an argument). This
     states the coverage that L2's check asked for: every exponent and logarithm the trig route
     produces on a real-valued integrand lies in D-C1. It is sharp (`neg_not_mem_Pc`).
     **The reality hypothesis excludes no accepted input** (v3, re-review L-1): for
     `toTrig e ≠ none`, `realQ ∘ toT` makes `A(u(t)) ∈ ℚ(t)` with `|u| = 1` on `ℝ`, so the
     radicand is real on `ℝ`. It stays a hypothesis only to keep A3e free of the Möbius change (a
     lemma for it is A4's); the one condition that limits coverage is positivity at `r` (H-1).
     Sanity tests of `σC`, `cval` (v3, re-review M-1(a)): `σC_ι`, `cval_eEll`, and `eEll_hlog`,
     `eEll_hnz` (`eEll` meets A3-D's hypotheses at every real `r`).
   - **A3-T2 at real points (v3, re-review L-1; proved from A3-D and A3-T2):**
     `routeTrig3_notElementary_real`. If `routeTrig3` answers `notElementary` on `e`, then at every
     real `r` meeting A3-D's hypotheses, `cval e` is analytic at `r` and no elementary germ at `r`
     is an antiderivative of it. The trig route's analogue of A3-H; NV-T is its instance.
5. **A3-H, the real-point headline (proved from A3-B).** If `integrateExpr e` answers
   `notElementary`, then at every real `r` where ADR 0026's real readings of `e`'s conditions
   hold:
   - `t ↦ realValAt t e` near `r` is the restriction of a function analytic at `r`;
   - for **every** such function `F` (its germ is unique, `mk_eq_of_real`), **no elementary
     germ at `r` is an antiderivative of `F`**.

   A3-B (`cbridge`, a complex `bridge`) is `sorry` with a plan.
6. **Non-vacuity.**
   - **NV-E:** `integrateExpr exp(−x²)` answers `notElementary` in the **kernel** (`gauss_isNE`).
     So A3-H has content at **every** real point (`gauss_real_not_elementary`; through `cbridge`'s
     `sorry` for now). At build both go in a new section of `Test/Kernel/ExitExamples.lean`
     (`TIMED` 600 s, `RSS_MB` 20 GB; it already holds ADR 0037's NV1 instantiation of the same
     Gaussian). `Test/Kernel/` is gated by **local CI only** (it is outside GitHub CI's loop).
   - **NV-T, on a trig integrand:** `e = (1 + cos²x)^{−1/2}` (Rubi 4.2.7:205, an elliptic
     integrand; `eEll`, which is `Test/RouteNorm03.lean`'s entry-205 `eK` by `rfl`,
     `eEll_eq_eK205`) is defined in `cS r` at every real `r`. Its value is the germ of
     `exp(−½·log(1 + cos² z))` (`eEll_defined_eval`; v3, re-review M-1(b): **derived from A3-D**
     with `eEll_toTrig` (`toTrig eEll ≠ none`, `decide +kernel`), `eEll_hlog`, `eEll_hnz` and
     `cval_eEll`, so it is A3-D's non-vacuity instance and no longer a separate `sorry`).
   - With `routeTrig3`'s `notElementary` on it as hypothesis `hv`, **at every real `r` no
     elementary germ is an antiderivative** (`ell_germ_not_elementary`, v3: the instance of
     `routeTrig3_notElementary_real` at `eEll`).
   - `hv` is `#guard`-checked (`Test/RouteNorm03.lean`, entry 205). Its kernel proof does not fit
     `Test/`'s budgets: the probe was killed at 101 s with a peak of 19.9 GB (L3).
   - **ADR 0022's R4 (v2 wording, L-3).** R4 asks for `routeTrig_no_flip`'s `hmod`: a model with
     `hgen`. `eEll_defined_eval` gives a germ structure hosting entry 205, in `M r`, where `hgen`
     fails; it does not by itself close R4. A3b states entry 205's `hmod` as a goal
     (`eEll_hmod`: `L` := the values field of `eEll` in `M r`, `C := ℂ`), and R4 for 205 follows
     (`eEll_no_flip`, proved from that goal).

No answer changes (rule 14): A3 adds meanings and does not touch `integrateExpr`, `routeTrig3` or
any producer.

| part | content | in the draft (v3) |
|---|---|---|
| D-C1 | `ImAdm`, `Cset`, `Ac` (domain) | definitions; `iqx_mem`, `real_mem`, `const_mem_im`, `piI_not_mem`, `twoPiI_not_mem`, `neg_not_mem_Pc` proved; tests `iPiX_mem`, `iX2_mem`, `iInv5_mem` (v3), `negRad_not_mem_Pc` proved |
| D-C2 | `Ec`, `Pc`, `Lgc`, `cS` | definitions; `Ec_mk`, `const_of_exp_const`, `Ec_injOn`, `Lgc_E`, all seven laws **proved** |
| D-C3 | `σI` | definition; `σI_ι` (tests) proved |
| A3-T1 | `ran_notElementary_germ`, `integrateExpr_notElementary_germ` | **proved** (via T7) |
| A3-T2 | `routeTrig3_notElementary_germ` | `sorry`, plan |
| A3-D | `σC`, `cval` (definitions), `toTrig_defined` | `sorry`, argument (goal); sanity `σC_ι`, `cval_eEll`, `eEll_hlog`, `eEll_hnz`, `eEll_toTrig` proved (v3) |
| A3-T2r | `routeTrig3_notElementary_real` (with `toTrig_ne_none_of_verdict`, `σI_const`, proved) | **proved** from A3-D, A3-T2 (v3) |
| A3-B | `cbridge` | `sorry`, plan |
| A3-H | `integrateExpr_notElementary_real` (with `mk_eq_of_real`, proved) | **proved** from A3-B, A3-T1 |
| NV-E | `gauss_isNE` (kernel), `gauss_real_not_elementary` | kernel run proved; corollary through A3-B |
| NV-T | `ellF_analytic` (proved), `eEll_defined_eval` (v3: proved from A3-D), `ell_germ_not_elementary` (v3: proved as the instance of A3-T2r; `hv` a hypothesis), `eEll_eq_eK205` (proved) | as listed |
| R4 (205) | `eEll_hmod` (`sorry`, A3b goal), `eEll_no_flip` (proved from it) | as listed |

Axioms (`#print axioms`, Commands run, v3): `cS`, `Ec_injOn`, `ran_notElementary_germ`,
`integrateExpr_notElementary_germ`, `exp_ix_defined_at_pi`, `neg_not_mem_Pc`,
`negRad_not_mem_Pc`, `iX2_mem`, `mk_eq_of_real`, `iInv5_mem`, `σC_ι`, `cval_eEll`, `eEll_toTrig`,
`eEll_hlog`, `eEll_hnz` and `gauss_isNE` use only the standard three; `eEll_defined_eval`,
`routeTrig3_notElementary_real` and `ell_germ_not_elementary` add `sorryAx` (through
`toTrig_defined` and `routeTrig3_notElementary_germ`), `gauss_real_not_elementary` (through
`cbridge`). Four `sorry`s remain, each a goal with a plan: `routeTrig3_notElementary_germ`,
`toTrig_defined`, `cbridge`, `eEll_hmod`.

## Decisions for the lead

*(v1's questions, kept as asked. Answered as L1–L5 below. In v2, decision 2's `q, β ∈ ℚ` is
widened (M-3, "Draft v2"), and decision 4's text is replaced by "ADR 0008 amendment B (v2 text)"
(L-2).)*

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

**L2's check (the review, H-1).** Every `exp` argument the routes produce is in D-C1; the
logarithms of the four negative-radicand trig entries (192, 197, 206, 211) are not, and no fixed
domain containing the real model can host them. The lead's v2 brief keeps D-C1 for A3 and records
the exclusion (below), so L2 stands with that exclusion.

## Draft v2 (2026-11-18): the review and the lead's v2 brief

The review (`notes/reviews/2026-11-18-adr40.md`, verbatim with its provenance check) found one
High, three Medium and five Low findings. The lead's v2 brief, as given:

> ADR 0040 review: copy ~/scratch/review-adr40/REPORT.md verbatim into
> notes/reviews/ with the provenance check. Then v2:
> - H-1: keep D-C1 for A3; record that the four negative-radicand
>   entries (192, 197, 206, 211) are complex-valued on all of ℝ and get
>   their function-level reading in A4's per-expression family (the
>   reviewer's A = ℤ·iX + ℤ·ℓ/2 construction); correct item 2's row for
>   192; add a failure-site row for this exclusion.
> - M-3: widen D-C1 before sign-off: preferably the general form (Im on
>   ℝ near r extends to a real-analytic h on ℝ with h(0) ∈ ℚ, via the
>   identity theorem); if its injectivity proof would exceed ~150 lines,
>   use q ∈ ℝ, β ∈ ℚ instead. Update the controls and list the real-slope
>   mutant accordingly.
> - M-1: gauss_isNE and gauss_real_not_elementary in
>   Test/Kernel/ExitExamples.lean (TIMED 600 s, 20 GB); state that
>   Test/Kernel/ is gated by local CI only.
> - M-2: state trig-class definedness for real-valued integrands as a
>   lemma (goal), with a failure-site row "a route's exponent or
>   logarithm lies outside D-C1"; mark rows citing sorry'd lemmas as
>   "plan, not yet excluded"; fix the item-10 row's citations.
> - L-1 (eEll = <eK> by rfl), L-2 (amendment B's five text points), L-3
>   (reword the R4 claim; state entry 205's hmod as an A3b goal), L-4,
>   L-5.
> Re-run the checklist; push; stop for a targeted re-review.

| finding | v2 change |
|---|---|
| **H-1** (negative radicands) | D-C1 kept for A3. **Proved** that the exclusion is real: `neg_not_mem_Pc` (a germ real on `ℝ` near `r` and negative at `r` is not in `Pc r`; 56 lines, statement and proof) and its instance `negRad_not_mem_Pc` (entry 192's radicand `−1 − cos² z`, every real `r`; negative control 4). Recorded (Summary 2, Scope): entries 192, 197, 206, 211 are complex-valued on all of `ℝ` and get their function-level reading in A4's per-expression family (`A = ℤ·iX + ℤ·ℓ/2`, `ℓ = log(1 + cos² z) + iπ`). Item 2's row for 192 corrected (it is **not** undefined in every structure); failure-site row added. |
| **M-3** (widen D-C1) | The general form, as preferred: `ImAdm u := AnalyticOnNhd ℝ u univ ∧ ∃ β : ℚ, u 0 = β`, and `Cset` asks `Im f = u` on `ℝ` near `r`. Injectivity via `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` (`ImAdm.eq_at_zero`, 4 lines); the local-constancy step is factored out (`const_of_exp_const`). `Ec_injOn` is 43 lines (statement and proof, without docstring) with the helpers `real_near` (9) and `const_of_exp_const` (24): well under the ~150-line limit, so `q ∈ ℝ, β ∈ ℚ` was not needed. Controls: `iqx_mem` now takes `q : ℝ`; new `iPiX_mem` (`e^{iπx}`, a real slope) and `iX2_mem` (`e^{ix²}`, non-affine). Mutants: C7 (v1's `ℚ`-affine form) and **C8 (the real-slope affine form, `q ∈ ℝ, β ∈ ℚ`)** are narrowing mutants. C7 is caught by meaning at `ImAdm.affine` (a real slope, which `iPiX_mem` uses) and at `iX2_mem`; C8 by meaning at `iX2_mem`. C6 (analytic only at `0`, not on all of `ℝ`) is caught at the identity-theorem step (`const_mem_im`, `Ec_injOn`). Per-mutant breakage: item 8. |
| **M-1** (NV-E placement) | At build, `gauss_isNE` and `gauss_real_not_elementary` go in a new section of `Test/Kernel/ExitExamples.lean` (`TIMED` 600 s, `RSS_MB` 20 GB; no change to `run_tests.py`). Stated: `Test/Kernel/` is gated by local CI only. A3-S3 rewritten accordingly. |
| **M-2** (coverage, rows) | **A3-D** `toTrig_defined` stated (goal, `sorry`, with the argument from `toTrig`'s definition), with the definitions `σC` and `cval` (A3-D's hypotheses and value; definitions for sign-off). Failure-site row "a route's exponent or logarithm lies outside D-C1" added. Rows citing `sorry`'d lemmas are marked "plan, not yet excluded". The item-10 row cites `gauss_isNE` and `gauss_real_not_elementary` (the checker is run on the concatenated file, so it sees `KernelA3.lean`). |
| **L-1** | `eEll_eq_eK205 : eEll = eK205 := rfl` (tests), with `RouteNorm03.lean`'s helpers and line 213 copied verbatim (Commands run: a `grep -F` shows the text matches). NV-T's docstring cites `Test/RouteNorm03.lean`. |
| **L-2** | Amendment B's text rewritten on all five points ("ADR 0008 amendment B (v2 text)"): "near `r`"; the `iπ ∉ A` attribution; exact old and new spans, with the last sentence kept; why the old model is replaced; failure-site row 1 corrected. |
| **L-3** | The R4 claim reworded (Summary 6). `eEll_hmod` (A3b goal: `hmod` for entry 205 with `L` := the values field, `C := ℂ`) and `eEll_no_flip` (proved from it through `routeTrig3_no_flip`). |
| **L-4** | A3-H now states existence of `F` **and** the conclusion for every `F` analytic at `r` agreeing with `realValAt · e` near `r` (`mk_eq_of_real`, germ uniqueness by the identity theorem, proved). The certificate-shadowing binder is renamed (`cd`). |
| **L-5** | `e = 0`: `#guard isNE (integrateExpr (.rat 0)) == false` (in `KernelA3.lean`). Measurements: recorded which form goes into `Test/Kernel/` (A3-S3, kernel-cost facts). Lint: `dif_pos` replaced by `dite_eq_left` (4 uses), the no-op `change` removed; v2 compiles with no warning other than the `sorry`s. |

### ADR 0008 amendment B (v2 text, L-2)

- **File and span.** `Risch/Build/Expr.lean`, `ExpLog`'s docstring (lines 83–86 on `main`). The
  old text, from "**A complex" to "normalized at `z₀`.":

  > **A complex model** also exists (review M-2): meromorphic functions on a simply connected
  > domain `D ∋ z₀`, `A` the holomorphic `f` with `f z₀ ∈ ℝ`, `P` the zero-free holomorphic `g`
  > with `g z₀ > 0`, `Lg` the branch normalized at `z₀`.

- **The new text:**

  > **A complex model** (ADR 0040, `Risch.Analytic.cS`): at a real point `r`, the field of complex
  > meromorphic germs at `r`; `A` the germs analytic at `r` whose imaginary part on the real axis
  > **near `r`** is the restriction of a real-analytic `u : ℝ → ℝ` with `u 0 ∈ ℚ`;
  > `E = Complex.exp ∘ ·`, `P = E(A)`, `Lg = E⁻¹` on `P`. It hosts `e^{iqx}` at every real point.
  > `iπ ∉ A`, as `neg_one_not_mem_P` requires of every structure.

- **Kept:** the final sentence ("The functional equations are what pin the constants:
  `Lg (2 * X) = Lg X` forces `E 0 = 2` (`E_zero`, `Lg_mul`).") is unchanged.
- **Why the old model is replaced.** It is still a valid model (`f(z₀) ∈ ℝ` gives
  `A ∩ 2πiℤ = 0`). But on the real axis it hosts `e^{ix}` only at `z₀ = 0` (at `z₀ = r ≠ 0`,
  `i·r ∉ ℝ`), and it is prose only. `cS` is a library definition with its laws proved, and it hosts
  `e^{iqx}` at every real point.
- Recorded at the build as `notes/decisions/0008-amendment-B-complex-docstring.md`, merged
  through the gate with A3a (L4). Amendment B's text is about the domain as v2 stated it ("a
  real-analytic `u : ℝ → ℝ`"); at the build it says "real-analytic on `[0, r]`" (v3, L-2), the
  only change.

## Draft v3 (2026-11-18): the targeted re-review and the lead's brief

The targeted re-review of v2 (`notes/reviews/2026-11-18-adr40-v2.md`, verbatim with its
provenance check) found one Medium and three Low findings, and confirmed H-1, M-1 to M-3 and
L-1 to L-5 of the first review resolved. The lead's brief, as given:

> ADR 0040 re-review: copy ~/scratch/review-adr40v2/REPORT.md verbatim
> into notes/reviews/ with the provenance check. Then:
> - M-1: (a) prove σC ι = Complex.I, cval eEll = ellF, and that eEll
>   meets A3-D's hypotheses at every real r; (b) a #guard that
>   toTrig eEll ≠ none, and at build derive eEll_defined_eval from
>   toTrig_defined; (c) add D4a–D4c to mutants-a3.json, listing any
>   survivors at sign-off with reasons.
> - L-2: widen D-C1's anchor to AnalyticOnNhd ℝ u (Set.uIcc 0 r)
>   (isPreconnected_uIcc in ImAdm.eq_at_zero), with a control such as
>   i/(x − 5) at r = 0; re-run the mutants.
> - L-1: say that the reality hypothesis excludes no accepted input;
>   add the trig real-point headline as an A3b corollary (A3-D plus
>   A3-T2), with ell_germ_not_elementary as its instance.
> - L-3: the grep -xF link check run at build; the ExitExamples cost
>   comment updated in the build merge (reported); the item-10 row's
>   wording until M-1(b).
> Re-run the checklist (--strict-listings). If the only definition
> changes are D-C1's anchor and D-C4 unchanged, record ADR 0040 as
> signed off by the lead, merge it (docs-only, under the lock), and
> build A3 under its stop triggers, with ADR 0008 amendment B through
> the gate at the build merge.

| finding | v3 change |
|---|---|
| **M-1(a)** (D-C4 sanity) | Proved: `σC_ι : σC ι = Complex.I`; `cval_eEll : cval eEll = ellF` (through `cos_σC`, `cos z` in `cval`'s reading of ADR 0018's spelling); `eEll_hlog r` (the one `log` argument of `eEll` is `1 + cos²`: real on `ℝ`, `cval … r = 1 + cos² r > 0`) and `eEll_hnz r` (the one `nonzero` condition is `cst 2`, `cval = 2 ≠ 0`), at every real `r`. They are in the draft (not the tests), because `eEll_defined_eval` and NV-T use them. |
| **M-1(b)** | `#guard (toTrig eEll).isSome` (tests, interpreted), and the kernel proof `eEll_toTrig : toTrig eEll ≠ none` (`decide +kernel`; probe 12.6 s, 4.96 GB). With it, **`eEll_defined_eval` is derived from `toTrig_defined` now**, not only at build: A3-D has a proved non-vacuity instance, and the parallel `sorry` is gone (five `sorry`s to four). |
| **M-1(c)** | D4a, D4b, D4c added to `mutants-a3.json` (the reviewer's patterns; D4c's widened to three lines so that it matches only A3-D, since the v3 corollary repeats the hypothesis). All three are caught; none is listed. D4a by meaning at `cval_eEll` (`ellF` has a `log`), D4b by meaning at `σC_ι`. **D4c is caught by proof shape, not by meaning:** the corollary and `eEll_defined_eval` pass a conjunction where the mutant asks for one conjunct. By meaning, D4c makes A3-D false (entry 192 meets the weakened hypotheses; `negRad_not_mem_Pc`), which only A3e's proof can show (item 8). |
| **L-2** (anchor) | `ImAdm r u := AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β`; `ImAdm.eq_at_zero` uses `isPreconnected_uIcc` (with `Set.right_mem_uIcc`, `Set.left_mem_uIcc`). Control `iInv5_mem`: `i/(x − 5)` is in the domain at every `r < 5`, with the brief's `r = 0` as an `example`. New mutant C10 (v2's anchor on all of `ℝ`), caught at `iInv5_mem` by meaning. Mutants C2, C3, C6–C8 re-targeted to the new text; C6 is now "analytic only at `0`, not on `[0, r]`". |
| **L-1** | The reality hypothesis: A3-D's docstring and Summary 4 say it excludes no accepted input, and why. The corollary `routeTrig3_notElementary_real` (A3b; proved from A3-D and A3-T2, with `toTrig_ne_none_of_verdict` and `σI_const`); `ell_germ_not_elementary` is its instance at `eEll`. |
| **L-3** | At build: the `grep -xF` link check (`Test/RouteNorm03.lean` lines 116–119 and 213 against the copy) runs in the statement check's script (A3a); `run_tests.py`'s cost comment for `Test/Kernel/ExitExamples.lean` (line 75, "~85 s, 13 GB peak") is updated in the build merge from the measurement under the lock, and the merge reports it (A3-S3). The item-10 row now says "the case of A3-D at entry 205", which is true since M-1(b) is done in the draft. |

**Definitions changed in v3** (the brief's condition for sign-off): only `ImAdm`'s anchor (and
`Cset`, through `ImAdm r`). `σC`, `cval` (D-C4) and every other definition are unchanged: a
comparison of each `def`'s text between the v2 and v3 drafts (Commands run, v3) lists `ImAdm` and
`Cset` only. No `def` was added or removed.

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
  `Complex.ofReal_exp`, `Complex.norm_intCast`, `Complex.norm_I`. v2 adds (`#check`ed, Commands
  run): `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`, `isPreconnected_univ`,
  `AnalyticAt.frequently_eq_iff_eventually_eq`, `Complex.exp_pi_mul_I`, `Complex.exp_log`,
  `Complex.mem_slitPlane_iff`, `ContinuousAt.eventually_ne`, `Filter.Tendsto.frequently`,
  `dite_eq_left`, `analyticOnNhd_id`.
- ADR 0022/0024: `routeTrig3_no_flip` (`Risch/Trig/Run3.lean`; its `hmod`, R4).

## Scope

- **In:**
  - D-C1 to D-C4;
  - A3-T1, A3-T2, A3-D, the A3-T2 real-point corollary (v3), A3-B, A3-H;
  - NV-E and NV-T;
  - ADR 0008 amendment B (decision 4);
  - the statement check `Test/Adr40Statements.lean`.
- **Out:**
  - A4: the expression corollary over an extended language, the `ExprK` bridge, and the
    report's per-expression domain family, which gives the negative-radicand trig entries (192,
    197, 206, 211; complex-valued on all of `ℝ`) their function-level reading (H-1);
  - A5: `integral` through risch's certificate;
  - A6: domain and interval integrals;
  - A7: algebraic steps;
  - a kernel proof of NV-T's `hv`.

## Definitions for sign-off (Lean text: Appendix A)

In `Risch.Analytic`, at build in `Risch/Analytic/Complex.lean`. `r : ℝ`; the germ field is
`M (r : ℂ)` (ADR 0037's D-G at `𝕜 = ℂ`).

- **D-C1 (v3)** `ImAdm r u := AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β` (the
  admissible imaginary parts at `r`; independent of the expression). `Cset r : Set (M r)`: the
  germs `a = mk f` with `f` analytic at `r` and `∃ u, ImAdm r u ∧ ∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t`.
  `Ac r : AddSubgroup (M r)` is the same set, as an additive subgroup. (v1: `∃ q β : ℚ`,
  `(f t).im = q·t + β`; widened by M-3 to v2's `AnalyticOnNhd ℝ u Set.univ`; anchored on `[0, r]`
  by re-review L-2.)
- **D-C2** `Ec r` (`Complex.exp ∘` a representative on `Cset`, `0` off it); `Pc r := Ec r '' Cset r`
  (as a set comprehension); `Lgc r` (the chosen preimage in `Cset` on `Pc`, `0` off it);
  **`cS r : ExpLog (M r)`**.
- **D-C3** `σI r : QI →+* M r`, `QuadraticAlgebra.lift` at `I`.
- **D-C4 (v2, A3-D's statement only)** `σC : QI →+* ℂ` (`i ↦ I`) and `cval : ExprK QI → ℂ → ℂ`,
  the pointwise complex reading (principal `Complex.log`). Not a semantics of `ExprK` (L5 leaves a
  branch-consistent reading to A4): it only states A3-D's hypotheses and value.

There is **no new `instance`**: `cS` is a definition, like `realS`.

Sanity tests (Appendix A, proved; CLAUDE.md "Definitions need human sign-off"):

| test | what it shows | fails if |
|---|---|---|
| `iqx_mem`, `exp_ix_defined_at_pi` | `e^{ix}` defined at `r = π` | the domain were ADR 0008's (real value at the point), or constant imaginary parts only (C2) |
| `iPiX_mem` (v2), via `ImAdm.affine` | `e^{iπx}` (real slope) defined | the slope were rational (C7, v1's form; breaks at `ImAdm.affine`) |
| `iX2_mem` (v2) | `e^{ix²}` (non-affine) defined | `Im` were affine (C8, the real-slope form) |
| `real_mem`, `cos_mem` | real germs are in the domain | the domain missed the real model |
| `iInv5_mem` (v3) | `i/(x − 5)` (imaginary part singular off `[0, r]`) defined at every `r < 5` | the anchor were all of `ℝ` (C10, v2's form) |
| `piI_not_mem` (neg. 1) | `iπ ∉ A`: `log(−1)` undefined | `u 0` were unrestricted (C3) or `u` analytic only near `0` (C6) |
| `twoPiI_not_mem` (neg. 2) | `2πi ∉ A` | `E` failed to be injective |
| `Ec_injOn` | `E` injective on `A` | `u 0` were real (mutant C3), `u` analytic only near `0` (C6), or the condition dropped (C1) |
| `negRad_not_mem_Pc` (neg. 4, v2) | `−1 − cos² z ∉ Pc r` at every real `r` (H-1) | `P` contained logarithms of negative real germs |
| `σI_ι` | `σI i = I` | `σI` were not the intended embedding |
| `σC_ι` (v3) | `σC i = I` | `σC` sent `i` to `−I` (D4b) |
| `cval_eEll` (v3) | `cval eEll = ellF` | `cval` misread `log` (D4a) or another node |
| `eEll_hlog`, `eEll_hnz` (v3) | `eEll` meets A3-D's hypotheses at every real `r` | `cval` misread `eEll`'s radicand or its inverse |
| C1 at `ellF` (neg. 3) | over the whole germ field `ellF` has a primitive | the transfer did not need `IsElementaryGerm` |

## Statements for sign-off (Appendix A)

| id | name | statement (short) | status |
|---|---|---|---|
| A3-T1 | `ran_notElementary_germ` | `repOf e c = .ok o`, `risch o.T o.top = .notElementary` → `∀ z₀ (S : ExpLog (M z₀))`, `e.Defined S (X z₀)` → `¬ ∃ g, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀)` | proved |
| A3-T1′ | `integrateExpr_notElementary_germ` | the same from `integrateExpr e = .ran c o h .notElementary` | proved |
| A3-T2 | `routeTrig3_notElementary_germ` | `(routeTrig3 pr pr2 e).verdict = some false` → `∀ z₀ σ (hσ : σ constant) S`, `e.Defined σ S (X z₀)` → no elementary germ antiderivative of `e.eval σ S (X z₀)` | `sorry` |
| A3-B | `cbridge` | `∀ s ∈ e.subterms, RealLocal r s` → `e.Defined (cS r) (X r)` ∧ `∃ F` analytic at `r`, `e.eval (cS r) (X r) = mk F`, `F t = realValAt t e` near `r` | `sorry` |
| A3-D | `toTrig_defined` | `toTrig e ≠ none`; each `log a ∈ e.subterms` has `cval a` real on `ℝ` near `r` and `0 < (cval a r).re`; each `nonzero a` condition has `cval a r ≠ 0` → `e.Defined (σI r) (cS r) (X r)` ∧ `∃ hF`, `e.eval … = mk (cval e)` | `sorry` (goal, argument); instance `eEll_defined_eval` proved from it (v3) |
| A3-T2r (v3) | `routeTrig3_notElementary_real` | `(routeTrig3 pr pr2 e).verdict = some false`, `r : ℝ`, A3-D's `hlog`, `hnz` → `∃ hF : AnalyticAt ℂ (cval e) r`, `¬ ∃ g, IsElementaryGerm r g ∧ g′ = mk (cval e)` | proved from A3-D, A3-T2 |
| A3-H | `integrateExpr_notElementary_real` | `integrateExpr e = .ran … .notElementary`, `∀ cd ∈ e.conditions, cd.RealHoldsAt r` → (`∃ F` analytic at `r` agreeing with `realValAt · e` on `ℝ` near `r`) ∧ (`∀ F` analytic at `r` so agreeing, no elementary germ antiderivative of `F` at `r`) | proved from A3-B |
| NV-E | `gauss_real_not_elementary` | A3-H's conclusion for `exp(−x²)` at every real `r` | proved from kernel `gauss_isNE` and A3-H |
| R4 (205) | `eEll_hmod`, `eEll_no_flip` | `routeTrig3_no_flip`'s `hmod` for `eEll` (`C := ℂ`); hence no flip on entry 205 | goal (`sorry`, A3b); `eEll_no_flip` proved from it |
| NV-T | `ell_germ_not_elementary` | `hv` → `∀ r : ℝ`, no elementary germ `g` with `g′ = mk ellF`, `ellF z = exp(−½ log(1 + cos² z))` | proved: the instance of A3-T2r (`cval_eEll`, `eEll_hlog`, `eEll_hnz`) |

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
| A3a | D-C1–D-C4 port, `cS`, sanity tests (v3: with `σC_ι`, `cval_eEll`, `eEll_hlog`, `eEll_hnz`, `eEll_toTrig`, `iInv5_mem`), `neg_not_mem_Pc`, `mk_eq_of_real`, A3-T1, statement check (`Test/Adr40Statements.lean`, script with the `grep -xF` link check (L-3), negative-control rows), ADR 0008 amendment B | **all proved** (v2 draft: ~480 lines incl. tests: the draft's D-C1 to A3-T1 sections, lines 46–421, and `TestsA3.lean`, 101) | 150–250 (port, statement check) | 150–250 (no comp.) |
| A3b | A3-T2: `ExprK` values-field model (copy of `Model.lean`'s `valField_stable`/`valField_model`, 295 lines for `Expr`) and the W10c + T4/T5/T6 assembly; `eEll_hmod` from the same model (L-3); A3-T2r (v3: proved in the draft, port only) | statement, plan | 200–350 (comp.) + 30–60 (`eEll_hmod`) | **460–820** |
| A3e (v2) | A3-D `toTrig_defined`: induction on `e` as `cbridge`, with `linK`'s soundness for `cval` and `nf`'s exclusions | statement, argument | 200–350 (induction, not comp.) | 200–350 |
| A3c | A3-B `cbridge` (induction as `bridge`, 75 lines, with complex exp/log and `real_mem`) and A3-H | A3-H assembly proved | 150–250 | 150–250 (induction, not comp.); ×2 if branch lemmas are missing: 300–500 |
| A3d | NV-T (v3: `eEll_defined_eval` derived from A3-D, `ell_germ_not_elementary` from A3-T2r; port only), NV-E in `Test/Kernel/` with the cost comment (L-3) | all of NV-T's assembly, kernel `gauss_isNE` | 30–60 (port, placement) | 30–60 |

The total remaining (v3) is 990–1,730 calibrated (v2's 1,160–2,070, less A3d's 200–400, which
v3's derivation removes, plus its 30–60 port), or 1,140–1,980 if A3c needs the ×2. The spike's
A3 estimate was 1,500–3,000. It was lower here because A3-T1 needed no values field (T7's hom
form) and the domain is one fixed definition.

Order: A3a, then A3c (the real-point headline; it uses only A3a), then A3b and A3d (the trig
route). A3b's branch is merged at the end of the milestone through the gate (rule 12), and A3a
carries amendment B's `.lean` docstring change.

Timebox: 3 days for A3a–A3d. Past it, stop and report.

Stop triggers (stop and report to the lead):

- **A3-S1:** A3b's `ExprK` values-field model passes 820 lines (v2: with `eEll_hmod`), or needs a change to a signed-off
  statement (ADR 0022/0024's W10c, ADR 0018's `ExprK`).
- **A3-S2:** `cbridge` needs a hypothesis beyond ADR 0026's `RealHoldsAt` conditions. That would
  mean the real reading and `cS` disagree somewhere they should not (a branch issue).
- **A3-S3 (v2, M-1):** `Test/Kernel/ExitExamples.lean`, with NV-E's new section, exceeds its
  `TIMED` 600 s or its `RSS_MB` 20 GB under the gate lock. **What goes in:** `isNE`,
  `exists_of_isNE`, `gauss_isNE` (`decide +kernel`) and `gauss_real_not_elementary` (the library
  carries A3-H). The draft's numbers are not that form's: the standalone probe `KGauss.lean` (only
  the kernel `decide`) took 16.73 s and 6.99 GB; the v2 concatenated draft (draft, tests and
  kernel test, elaboration included) 17.53 s and 6.58 GB; both are correctness runs (nice 19, no
  lock), not measurements. The file's time and peak are measured under the lock at build, as A1's
  L-5 was. `Test/Kernel/` is gated by local CI only (outside GitHub CI's loop). **v3 (L-3):**
  the build merge updates `run_tests.py`'s cost comment for the file (line 75, "~85 s, 13 GB
  peak") from that measurement, and reports the change (the file is in the trust base; a comment
  change needs no sign-off).
- **A3-S4:** any signed-off definition must change (`ExpLog`, `ExprK.Defined`, `IsElementaryGerm`,
  `Realization`), or `cS`'s injectivity argument fails for an exponent `toTrig` produces, or
  A3-D needs a hypothesis beyond real, positive `log` arguments and nonzero inverses.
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
| D-C1 | `u`, `β`, the representative `f` | existential inside the definition; not supplied by a producer |
| A3-D | `e`, `r` | problem data, quantified; `hlog`, `hnz` are hypotheses on `e` at `r` (computed by `cval` from `e`) |
| `eEll_hmod`, `eEll_no_flip` | `pr`, `pr'`, `pr2`, `pr2'` | untrusted producers (any) |

Nothing a producer supplies is cited as a sub-problem.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p` | not applicable (`M z₀` is char 0, ADR 0037) | instance |
| zero derivation | impossible on `M z₀` | ADR 0037 `X_deriv` |
| `z₀` not real | A3-T1/T2 hold at every `z₀ ∈ ℂ` and every `S`; `cS` is defined only at real `r` | statements |
| `r = π` (where ADR 0008's pointwise model fails for `e^{ix}`) | defined | `exp_ix_defined_at_pi` (proved) |
| constant exponent `e^{i}` (`β = 1`) | defined (`Im = 1 ∈ ℚ`) | `iqx_mem 0 1` |
| real slope `e^{iπx}` (v2) | defined | `iPiX_mem` (proved) |
| non-affine `e^{ix²}` (v2) | defined | `iX2_mem` (proved) |
| `u` admissible near `r` but not on `[0, r]` | excluded by definition (else `iπ` enters through `u = π` near `r`) | mutant C6 |
| `u` singular off `[0, r]` (`i/(x − 5)`, v3) | defined at every `r < 5` | `iInv5_mem` (proved); mutant C10 |
| `u` singular at `0` (`x^i = e^{i·log x}`) | undefined at every `r` (no anchor at `0` hosts it; outside A3's scope: every `Expr` exponent is real, every trig node is `iqX`) | recorded (re-review L-2) |
| `r = 0` (`[0, r] = {0}`) | the anchor is the point itself; `iInv5_mem` covers it (the brief's `example`) | `iInv5_mem` |
| constant exponent `iπ` / `2πi` | undefined (negative controls 1, 2) | `piI_not_mem`, `twoPiI_not_mem` |
| `S` with `E ≠ exp` (trivial, formal) | A3-T1 still holds (a formal statement); function-level only in `cS` | statement's quantifier |
| `e` undefined in `S` | A3-T1 claims nothing (hypothesis `hdef`) | statement |
| `e = 0` | `integrateExpr 0` does not answer `notElementary`, so `hr` is false | `#guard isNE (integrateExpr (.rat 0)) == false` (`KernelA3.lean`, v2, L-5) |
| base = whole germ field | every analytic germ has a primitive, so the conclusion needs `IsElementaryGerm` | negative control 3 (`exists_primitive_germ` at `ellF`) |
| a log of a negative real (`√(−1 − cos²x)`, Rubi 4.2.7:192; also 197, 206, 211) | undefined in `cS r` at every real `r` (no domain germ has imaginary part in `π(2ℤ + 1)`). **Corrected in v2 (H-1):** v1 said "and in every `ExpLog` with `−1` (κ rule)"; that is false as a claim about germ structures: the per-expression structure `A = ℤ·iX + ℤ·ℓ/2` (`ℓ = log(1 + cos² z) + iπ`) has `−1 ∉ P` and hosts 192. These entries are complex-valued on all of `ℝ`; their function-level reading is A4's | `neg_not_mem_Pc`, `negRad_not_mem_Pc` (v2, proved) |
| inputs beyond the call site | A3-T1 is stated for any checked certificate, any `z₀`, any `S` | statement |

### 3. Honest-input controls

There is no reject exit. Positive controls: `exp_ix_defined_at_pi`, `cos_mem`, `real_mem`,
`iPiX_mem`, `iX2_mem` (v2), `iInv5_mem` (v3), `gauss_isNE` (a real run answering `notElementary`),
and A3-D's hypotheses holding for `eEll` at every real `r` (`eEll_hlog`, `eEll_hnz`, v3). Beside negative
control 4 (`−1 − cos²`), its honest neighbour `1 + cos²` has a logarithm in `cS r` (the step
`eEll_defined_eval`'s plan uses; `ellF_analytic` proves `1 + cos² r` is in the slit plane).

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
  - Where A3-T2's hypothesis `hdef` comes from in `cS r`: A3-D (`toTrig_defined`) for a
    `toTrig`-accepted `e` with a positive radicand; NV-T's `eEll_defined_eval` is that case for
    entry 205 (v3: derived from `toTrig_defined`). A negative radicand lands in the recorded
    exclusion (H-1; A4). The real-point corollary A3-T2r composes the two (v3).

### 6. Stand-ins

- **S-1:** NV-T's `hv` is a hypothesis, not a computed run (decision 3). The run is
  `Test/RouteNorm03.lean`'s `#guard` (entry 205, `norm hyp notElementary`), with its two forgeries
  returning the report. Re-run when a kernel-feasible route exists. Until then the trig path's
  completeness is not signed off.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| `e^{ix}` undefined at real points other than `0` (ADR 0008's documented complex model hosts it only at `z₀ = 0`) | `iqx_mem`, `real_mem` |
| `E` not injective on the domain (`2πi ∈ A`) | `Ec_injOn`, `const_of_exp_const`, `twoPiI_not_mem`, `const_mem_im` |
| `log(−1)` defined | `piI_not_mem` |
| an `ExpLog` law fails in the complex structure | `Ec_mk`, `Lgc_E`, `cS` |
| the transfer needs `hgen`, which fails in the germ field | `ran_notElementary_germ` |
| `integrateExpr`'s answer is not `risch` on its own tower | `integrateExpr_notElementary_germ`, `integrateExpr_ran` |
| the base is the whole germ field (every germ has a primitive) | `ran_notElementary_germ`, `exists_primitive_germ` |
| the trig route's meaning is stated only on a generated field | **plan, not yet excluded:** `routeTrig3_notElementary_germ` (sorry'd) |
| the formal value is not the real function | **plan, not yet excluded:** `cbridge` (sorry'd); proved part: `integrateExpr_notElementary_real`, `mk_eq_of_real` |
| A3-H's `F` is one choice among several (the conclusion depends on it) | `mk_eq_of_real`, `integrateExpr_notElementary_real` |
| no run answers `notElementary` at real points (item 10) | `gauss_isNE` (kernel, proved), `gauss_real_not_elementary` (through sorry'd `cbridge`) |
| no structure in which a trig integrand is defined (ADR 0022 R4) | **plan, not yet excluded:** `toTrig_defined` (sorry'd); proved part: `eEll_defined_eval` (from it), `eEll_toTrig`, `eEll_hlog`, `eEll_hnz`, `cval_eEll`, `ellF_analytic` |
| R4's `hmod` (a model with `hgen`) for a trig entry | **plan, not yet excluded:** `eEll_hmod` (sorry'd, A3b); `eEll_no_flip` proved from it |
| a route's exponent or logarithm lies outside D-C1, so the function-level reading is vacuous (M-2) | **plan, not yet excluded:** `toTrig_defined` (sorry'd); proved part: `iqx_mem`, `real_mem`, `Lgc_E` |
| the negative-radicand trig entries (192, 197, 206, 211) are read as functions in `cS` (H-1; they are complex-valued on all of `ℝ`) | `neg_not_mem_Pc`, `negRad_not_mem_Pc` (proved: excluded from A3's function-level reading; A4's per-expression family reads them) |
| the constants map `σ` is not constant | `ell_germ_not_elementary` |
| NV-T's `eEll` is not the `#guard`ed entry | `eEll_eq_eK205` |
| D-C4 misreads the constants or an operation, so A3-D's hypotheses or value are not `e`'s (re-review M-1) | `σC_ι`, `cval_eEll`, `eEll_hlog`, `eEll_hnz` |
| the domain's anchor drops admissible imaginary parts singular away from `r` (re-review L-2) | `ImAdm.eq_at_zero`, `iInv5_mem` |
| the trig route's real-point reading is assembled per example, not stated (re-review L-1) | `routeTrig3_notElementary_real`, `toTrig_ne_none_of_verdict`, `ell_germ_not_elementary` |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness, `--strict-listings`)

The v3 spec is `~/scratch/adr40/lean/v3/mutants-a3.json` (in the repo beside the v3 draft): draft,
tests, kernel test; 16 `prop_mutants`, no listings. The harness is `origin/main`'s
`scripts/mutate_common.py` as of v3 (`589f8398`, with rule 10's library drafts; copied by
`git show origin/main:scripts/mutate_common.py` to `~/scratch/adr40/lean/v3/mutate_common_main.py`).
The test files have no `import` line (rule 10). The only `#guard`s are item 2's `e = 0` check and
M-1(b)'s `toTrig eEll` check, so the proofs-on table is the evidence. v2's 12-mutant table is in
`98d0660f`.

Command (from `~/scratch/adr40/lean/v3`): `nice -n 19 python3 mutate_common_main.py mutants-a3.json --root ~/scratch/wt-adr37-a1b --strict-listings`. Output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
C1 domain: no condition on the imaginary part: 0 #guard failures, 23 other errors -> caught (proofs on)
C2 domain: imaginary part constant only (ADR 0008's complex model at r): 0 #guard failures, 14 other errors -> caught (proofs on)
C3 domain: u 0 any real (drop rationality): 0 #guard failures, 14 other errors -> caught (proofs on)
C6 domain: u analytic only at 0 (not on [0, r]): 0 #guard failures, 3 other errors -> caught (proofs on)
C7 domain narrowed to v1's q t + b, q b rational: 0 #guard failures, 13 other errors -> caught (proofs on)
C8 domain narrowed to real-slope affine q t + b (q real, b rational): 0 #guard failures, 15 other errors -> caught (proofs on)
C10 anchor on all of R (v2's D-C1): 0 #guard failures, 3 other errors -> caught (proofs on)
C4 E is exp(2a): 0 #guard failures, 1 other errors -> caught (proofs on)
C5 Lg is 0: 0 #guard failures, 3 other errors -> caught (proofs on)
C9 sigma sends i to -I: 0 #guard failures, 1 other errors -> caught (proofs on)
H1 exclusion: F(r) nonzero instead of negative: 0 #guard failures, 2 other errors -> caught (proofs on)
T1 A3-T1: an antiderivative over the whole germ field: 0 #guard failures, 2 other errors -> caught (proofs on)
T2 A3-T1: g = e (not g′ = e): 0 #guard failures, 2 other errors -> caught (proofs on)
D4a cval reads log as 0: 0 #guard failures, 1 other errors -> caught (proofs on)
D4b sigmaC sends i to -I: 0 #guard failures, 1 other errors -> caught (proofs on)
D4c A3-D hlog: drop positivity: 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 16 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

Changes from v2's spec: C2, C3, C6, C7, C8 re-targeted to v3's `ImAdm r` text (same mutations);
new C10 (L-2) and D4a, D4b, D4c (re-review M-1(c); the reviewer's patterns, D4c's widened to three
lines so that it matches A3-D only). **No survivor, so none is listed.**

Where the new mutants break (each compiled separately from the same text by
`~/scratch/adr40/lean/v3/mutsites/run.py`; errors mapped to their declarations):
- **C10** (v2's anchor on all of `ℝ`): `iInv5_mem` (by meaning: `1/(t − 5)` is not analytic at
  `5`); `const_mem_im` and `Ec_injOn` by proof shape only (`ImAdm.eq_at_zero` still asks for
  `[0, r]`).
- **D4a** (`cval` reads `log` as `0`): `cval_eEll` (by meaning: `ellF` has a `log`).
- **D4b** (`σC i = −I`): `σC_ι` (by meaning). `cval_eEll` still holds under it (`cos` is even), so
  `σC_ι` is the test that catches it.
- **D4c** (A3-D's `hlog` without positivity at `r`): `routeTrig3_notElementary_real` and
  `eEll_defined_eval`, **by proof shape only**: they pass the conjunction A3-D asks for, and the
  mutant asks for one conjunct. By meaning, D4c makes A3-D **false** (entry 192's radicand
  `−1 − cos²` meets the weakened hypotheses, and `negRad_not_mem_Pc` shows it undefined); nothing
  proved in the draft can show that while A3-D is `sorry`. It is caught by meaning when A3e proves
  `toTrig_defined` (the `Lgc` step needs `A(r) > 0`). Recorded for the build: A3e's proof must use
  the positivity (the statement check pins the hypothesis text).
- v2's per-mutant notes for C1–C9, H1, T1, T2 stand (the v3 counts differ by the new
  declarations that use the domain: C1 23, C2 14, C3 14, C6 3, C7 13, C8 15).
- The proofs-on caveat of ADR 0037 applies: a compile failure is weaker evidence than a `#guard`.

### 9. Corpus reach

There is no reach claim: no answer changes.

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| A3-T1/A3-H | runs answering `notElementary`, structures where `e` is defined | NV-E (`gauss_isNE`, kernel run, proved; `gauss_real_not_elementary` through `cbridge`'s `sorry`) |
| A3-T2, A3-T2r | trig runs answering `notElementary`, structures / real points | NV-T (`hv` hypothesis, S-1; `eEll_defined_eval` from A3-D, v3) |
| `cS` | — | constructed (proved) |
| D-C1 hosting `e^{ix}` | — | `exp_ix_defined_at_pi` (proved) |
| A3-D | `toTrig`-accepted `e`, `r` with positive radicand | NV-T's `eEll` at every `r`: `eEll_defined_eval`, the case of A3-D at entry 205 (v3: derived from `toTrig_defined` with `eEll_toTrig`, `eEll_hlog`, `eEll_hnz`; L-3's wording holds since M-1(b) is done) |
| `eEll_no_flip` | producers | `eEll_hmod` (goal) |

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
- **Control 4 (v2, `−1 − cos² ∉ Pc r`):** a sign flip of NV-T's radicand `1 + cos²`, which has a
  logarithm in `cS r`. The germ is analytic and real on `ℝ`; only the sign at `r` changes. That it
  has no logarithm is a true statement, proved (`neg_not_mem_Pc`); mutant H1 (asking only
  `F r ≠ 0`) breaks the proof, since a positive germ does have one.
- **v3 controls are honest, not negative:** `iInv5_mem` is a positive control for the anchor (the
  negative side of the anchor is `piI_not_mem`/`twoPiI_not_mem`, unchanged and still proved through
  `ImAdm.eq_at_zero`). `σC_ι` and `cval_eEll` are equalities that a wrong `σC` (D4b) or a wrong
  `log` reading (D4a) make false; that is what the mutants show (item 8).

### 13. Implementations of a level's questions

Not applicable: there are no new implementations.

### 14. Statement check in ci.yml

`Test/Adr40Statements.lean` (verbatim copies, `type_of%` by `rfl`, `#same_binders`, body pins for
D-C1–D-C4 (including `ImAdm`, `σC`, `cval`) by `Iff.rfl`/`rfl`, with negative-control rows in `scripts/test_adr40_statements.py`; v3: that script also runs L-3's `grep -xF` link check of `TestsA3`'s copy against `Test/RouteNorm03.lean`, and the statements include A3-T2r)
joins `ci.yml`'s statement step in the merge that adds it to `fullsuite.sh` (A3a).

## Commands run (2026-11-18)

### v3 (2026-11-18)

All correctness runs: `nice -n 19`, no gate lock; compiled from `~/scratch/wt-adr37-a1b` as in v2.

- Review copy and provenance: `python3 -I ~/scratch/adr40/prov2/prov40v2.py <reviewer transcript>`
  (output in `notes/reviews/2026-11-18-adr40-v2.md`), and `awk` of the note's copy against
  `~/scratch/review-adr40v2/REPORT.md` with `diff`: no output, `IDENTICAL`.
- Probe `~/scratch/adr40/lean/v3/Probe.lean` (`#guard (toTrig eEll).isSome` and
  `decide +kernel` on `toTrig eEll ≠ none`): `'hp' depends on axioms: [propext, Classical.choice,
  Quot.sound]`, `12.64 s 4956764 KB`, exit 0.
- `cat DraftA3.lean TestsA3.lean KernelA3.lean > AllA3.lean; /usr/bin/time -f "%e s %M KB" nice -n 19
  systemd-run --user --scope -q -p MemoryMax=14G -p MemorySwapMax=0 lake env lean AllA3.lean`:
  exit 0, `33.00 s 6597536 KB` (v2: 17.53 s; the kernel `decide` of `eEll_toTrig` is most of the
  difference); four `declaration uses 'sorry'` warnings (`routeTrig3_notElementary_germ`,
  `toTrig_defined`, `cbridge`, `eEll_hmod`), no other warning; both `#guard`s pass; axioms as in
  the Summary's paragraph.
- Definitions changed (the brief's sign-off condition): a Python comparison of each top-level
  `def`'s text in `v2/DraftA3.lean` and `v3/DraftA3.lean` printed `True` (same set of names:
  `Ac, Cset, Ec, ImAdm, Lgc, Pc, cS, cval, eEll, ellF, σC, σI`) and `CHANGED: ImAdm`,
  `CHANGED: Cset` (the latter only `ImAdm u` → `ImAdm r u`).
- `python3 check_failure_sites_main.py notes/decisions/0040-analytic-a3.md --section "7.
  Failure-site table" --draft ~/scratch/adr40/lean/v3/AllA3.lean --root ~/scratch/wt-adr40`
  (`origin/main`'s script, `cmp`-identical to v2's copy): `failure-site check passed (20 rows, …)`,
  exit 0.
- L-1's copy, against `origin/main`'s `Test/RouteNorm03.lean`: lines 116–119 each `match`
  (`grep -qxFf`), line 213 with `def eK205` found once (`grep -cxFf`: `1`).
- The mutation run (item 8), exit 0; the per-mutant compiles in `mutsites/` (`sites.out`).
- A first v3 mutation run was stopped by this session (`TaskStop`) a minute after it started,
  because a helper `def` (`eEllA`) was then inlined (so that v3 adds no definition); `ps` showed
  none of its processes left (the `mutate_common.py` runs listed belonged to other sessions).

### v2 (2026-11-18)

All correctness runs: `nice -n 19`, no gate lock; compiled from `~/scratch/wt-adr37-a1b`
(`git diff --stat e14b13f7 origin/main -- Risch/Trig Risch/Build Risch/BuildK Risch/Analytic
Risch/Interval` prints nothing, so its `Risch` matches `main` for these paths).

- Review copy and provenance: `python3 ~/scratch/adr40/prov/prov40.py <reviewer transcript>`
  (output in `notes/reviews/2026-11-18-adr40.md`), and `awk` of the note's copy against
  `~/scratch/review-adr40/REPORT.md` with `diff`: no output, `IDENTICAL`.
- `lake env lean ~/scratch/adr40/lean/v2/Chk.lean`: the v2 Mathlib names (Context) all `#check`;
  `dif_pos` is deprecated in favour of `dite_eq_left`.
- `cat DraftA3.lean TestsA3.lean KernelA3.lean > AllA3.lean; /usr/bin/time -f "%e s %M KB" nice -n 19
  systemd-run --user --scope -q -p MemoryMax=14G -p MemorySwapMax=0 lake env lean AllA3.lean`:
  exit 0, `17.53 s 6582216 KB`; five `declaration uses 'sorry'` warnings
  (`routeTrig3_notElementary_germ`, `toTrig_defined`, `cbridge`, `eEll_defined_eval`, `eEll_hmod`),
  no other warning; axioms: `cS`, `Ec_injOn`, `ran_notElementary_germ`,
  `integrateExpr_notElementary_germ`, `exp_ix_defined_at_pi`, `neg_not_mem_Pc`,
  `negRad_not_mem_Pc`, `iX2_mem`, `mk_eq_of_real`, `gauss_isNE`: `[propext, Classical.choice,
  Quot.sound]`; `gauss_real_not_elementary`: `[propext, sorryAx, Classical.choice, Quot.sound]`.
  The `#guard` (`e = 0`) passes.
- `python3 check_failure_sites_main.py notes/decisions/0040-analytic-a3.md --section "7.
  Failure-site table" --draft ~/scratch/adr40/lean/v2/AllA3.lean --root ~/scratch/wt-adr40`
  (`origin/main`'s script; `--draft` is the concatenation, so `KernelA3.lean`'s names count):
  17 rows `ok`, `failure-site check passed (17 rows, …)`, exit 0. (A first run failed six rows on
  a backticked `sorry` read as a name; the cells now say "sorry'd".)
- L-1: each of `Test/RouteNorm03.lean`'s lines 116–119 is found verbatim in `TestsA3.lean`
  (`grep -qxF`, four `match`), and line 213 with `def eK` renamed `def eK205` once (`grep -cxFf`:
  `1`).
- The mutation run (item 8), exit 0; the per-mutant compiles in `mutsites/`.
- A first v2 mutation run was stopped by this session (`TaskStop`) before it finished, because the
  draft was still changing; its harness and Lean children were gone afterwards (`ps`; the
  remaining `mutate_common.py` runs belonged to other sessions and were left alone).

### v1 (2026-11-18)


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

## Build log (2026-11-18)

Branch `adr40-a3-build` (worktree `~/scratch/wt-adr40b`), from `origin/main` `9bfb9380`, with
`origin/main` merged in at `1ca686af` (for this ADR's signed-off text). Every `sorry` of the draft
is proved; nothing on the branch uses `sorry`, and every new declaration depends only on
`propext`, `Classical.choice` and `Quot.sound` (`Test/Adr40.lean`'s axiom audit: 24 declarations).

### Files and stages

| stage | commit | files | content | lines (estimate, calibrated) |
|---|---|---|---|---|
| A3a | `cb829591` | `Risch/Analytic/Complex.lean`, `Test/Adr40.lean` | D-C1 to D-C4 (`ImAdm` on `[0, r]`, `Cset`, `Ac`, `Ec`, `Pc`, `Lgc`, `cS`, `σI`, `σC`, `cval`), the seven laws, `Ec_injOn`, `neg_not_mem_Pc`, `mk_eq_of_real`, A3-T1, D-C4's sanity lemmas, `eEll_toTrig`; the draft's tests | 531 + 163, a port of the draft (150–250 estimated for the port and statement check) |
| A3c | `0185419a` | `Risch/Analytic/ComplexReal.lean`, `Test/Kernel/ExitExamples.lean` | **A3-B `cbridge` proved** (induction on `e` as `bridge`, with `mk_zpow`, `real_mem_of_eq`), A3-H; NV-E's section (`gauss_isNE`, `gauss_real_not_elementary`, the `e = 0` `#guard`) | 187 (150–250) |
| A3e | `df4f7840` | `Risch/Analytic/TrigGerm.lean` | **A3-D `toTrig_defined` proved**: `linK_good` (linear forms), `good_of_nf` (strong induction on size: trig nodes through `iqx_mem`, radical nodes through `log_good`, which uses `A(r) > 0`, and `exp_good`); `eEll_defined_eval` from it | 386 (200–350; over by about 10 %, the `linK` lemma being 90 lines) |
| A3b | `edfad14c` | `Risch/Analytic/TrigTransfer.lean` | **A3-T2 `routeTrig3_notElementary_germ` proved**: the `ExprK` values-field model (`valFieldK_stable`, `restrict_evalK`, `valFieldK_model`; `σ` restricted to the values field because the constants of `M z₀` are `ℂ`, `σ_mem`), W10c on it, T4, T5, T6; A3-T2r; NV-T as its instance; **`eEll_hmod` proved**, so `eEll_no_flip` (ADR 0022's R4 for entry 205) holds | 359 (460–820) |
| A3d | `df4f7840`, `edfad14c`, `0185419a` | as above | NV-T's port (`eEll_defined_eval` from A3-D, `ell_germ_not_elementary` from A3-T2r), NV-E in `Test/Kernel/` | in the rows above (30–60) |
| check | `e98e44c3` | `Test/Adr40Statements.lean`, `scripts/test_adr40_statements.py`, `scripts/fullsuite.sh`, `.github/workflows/ci.yml` | 13 statement copies (`type_of%`, `#same_binders`), body pins of D-C1 to D-C4, `eEll`, `ellF`; the script's 15 negative and 2 positive controls, and L-3's `grep -xF` link check of `Test/Adr40.lean`'s copy against `Test/RouteNorm03.lean` (entry 205), with 2 negative controls; joined to `fullsuite.sh` and `ci.yml`'s statement step in this merge (item 14) | 220 + 193 |
| spec | `7eaeb62a` | `notes/decisions/0040-mutants.json`, `notes/decisions/0040-tests.lean` | the mutation spec re-targeted at the library (harness rule 10) | — |
| amendment B | (this merge) | `Risch/Build/Expr.lean` (docstring), `notes/decisions/0008-amendment-B-complex-docstring.md` | ADR 0008 amendment B (L4), with v3's `[0, r]` anchor | 5 + 3 lines of docstring |

The remaining estimate was 990–1,730 lines; the new proofs (A3c, A3e, A3b) are 932 lines with
their docstrings, so the build came in at the low end.

### Statements as signed off

A Python comparison of each statement's text (from `theorem name` to `:=`) and each definition's
text in the four library files against `~/scratch/adr40/lean/v3/DraftA3.lean` (Appendix A) printed
`True` for all 26 statements and 12 definitions compared (A3-T1, A3-T1′, A3-T2, A3-D, A3-T2r, A3-B,
A3-H, NV-T, `eEll_defined_eval`, `eEll_hmod`, `eEll_no_flip`, the sanity lemmas; `ImAdm`, `Cset`,
`Ac`, `Ec`, `Pc`, `Lgc`, `cS`, `σI`, `σC`, `cval`, `eEll`, `ellF`). `Test/Adr40Statements.lean`
now pins them.

### Stop triggers

- **A3-S1** (A3b's model passes 820 lines, or a signed-off statement must change): not fired (359
  lines; W10c, `ExprK`, `restrictExpLog` used as they are).
- **A3-S2** (`cbridge` needs a hypothesis beyond `RealHoldsAt`): not fired.
- **A3-S3** (`Test/Kernel/ExitExamples.lean` over 600 s or 20 GB under the lock): not fired.
  Measured with NV-E's section, under the gate lock with a limit inside it (a timing measurement,
  rule 12): `flock ~/scratch/ci-local/lock timeout 900 /usr/bin/time -f 'ExitExamples %e s %M KB'
  lake env lean Test/Kernel/ExitExamples.lean`: `ExitExamples 84.40 s 11812620 KB`, exit 0 (load
  average about 3 on this shared machine). Against `TIMED` 600 s and `RSS_MB` 20,000: well inside.
  **Reported (L-3):** `scripts/run_tests.py`'s cost comment for the file (a trust-base script;
  comment only, no logic change) now adds "with ADR 0040's NV-E 84.4 s, 11.8 GB peak under the
  gate lock, 2026-11-18".
- **A3-S4** (a signed-off definition must change, or A3-D needs a hypothesis beyond real, positive
  `log` arguments and nonzero inverses): not fired.

### Checks run on the branch (correctness runs, `nice -n 19`, no lock unless stated)

- `lake build`: `Build completed successfully (4712 jobs)`, `240.73 s 5689912 KB`, exit 0 (after
  amendment B's docstring, which rebuilds everything downstream of `Risch.Build.Expr`).
- `scripts/check_axioms.sh`: `axiom audit passed (21728 declarations, 25 CompPoly bridge
  declarations)`, exit 0.
- `scripts/ci_local/preflight.sh`: `preflight: passed`, exit 0 (a first run failed
  `check_lemma_map.py --text-only`: the 14 statements of `Test/Adr40Statements.lean` had no
  `proved` row; rows RISCH-0040-1 to -6 added).
- `python3 scripts/check_lemma_map.py`: `lemma-map check passed (268 proved rows, … 538
  signed-off statements checked (2 exempt), 0 warnings, …)`.
- `python3 scripts/check_imports.py`: `import check passed (759 files under Risch/, all imported)`.
- `python3 scripts/test_adr40_statements.py`: `Adr40Statements negative control passed (2
  positive, 15 negative controls; RouteNorm03 link check passed, 2 negative controls)`, `43.22 s`,
  exit 0.
- `Test/Adr40.lean`: `2.54 s 3945744 KB`, exit 0, 24 `#print axioms` lines, all
  `[propext, Classical.choice, Quot.sound]`; `Test/Adr40Statements.lean`: `2.42 s 3925692 KB`,
  exit 0. Both are in `run_tests.py`'s parallel phase (default 300 s; under the 6,144 MB cap).

### Mutation table (re-targeted at the library, item 8 and harness rule 10)

Command (from `~/scratch/wt-adr40b`, `scripts/mutate_common.py` `cmp`-identical to
`origin/main`'s): `nice -n 19 python3 scripts/mutate_common.py notes/decisions/0040-mutants.json
--root ~/scratch/wt-adr40b --strict-listings`. Output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
C1 domain: no condition on the imaginary part: 0 #guard failures, 23 other errors -> caught (proofs on)
C2 domain: imaginary part constant only (ADR 0008's complex model at r): 0 #guard failures, 14 other errors -> caught (proofs on)
C3 domain: u 0 any real (drop rationality): 0 #guard failures, 14 other errors -> caught (proofs on)
C6 domain: u analytic only at 0 (not on [0, r]): 0 #guard failures, 3 other errors -> caught (proofs on)
C7 domain narrowed to v1's q t + b, q b rational: 0 #guard failures, 13 other errors -> caught (proofs on)
C8 domain narrowed to real-slope affine q t + b (q real, b rational): 0 #guard failures, 15 other errors -> caught (proofs on)
C10 anchor on all of R (v2's D-C1): 0 #guard failures, 3 other errors -> caught (proofs on)
C4 E is exp(2a): 0 #guard failures, 1 other errors -> caught (proofs on)
C5 Lg is 0: 0 #guard failures, 3 other errors -> caught (proofs on)
C9 sigma sends i to -I: 0 #guard failures, 2 other errors -> caught (proofs on)
H1 exclusion: F(r) nonzero instead of negative: 0 #guard failures, 2 other errors -> caught (proofs on)
T1 A3-T1: an antiderivative over the whole germ field: 0 #guard failures, 2 other errors -> caught (proofs on)
T2 A3-T1: g = e (not g′ = e): 0 #guard failures, 2 other errors -> caught (proofs on)
D4a cval reads log as 0: 0 #guard failures, 2 other errors -> caught (proofs on)
D4b sigmaC sends i to -I: 0 #guard failures, 3 other errors -> caught (proofs on)
D4c A3-D hlog: drop positivity: 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 16 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

The same 16 mutants as v3's table, with the same patterns, each found once in the library text.
With the goals proved, D4c (A3-D without positivity at `r`) is now caught at `toTrig_defined`
itself (a separate compile of the mutated library text, `~/scratch/adr40/mutlib/D4c.lean`: errors
in `toTrig_defined`, `eEll_defined_eval`, `routeTrig3_notElementary_real`). In `toTrig_defined`
the error is where `hlog` is passed to `good_of_nf`, whose radical case needs the positivity
(`log_good`); the mutated statement is false (entry 192), so no proof of it exists. The other two
are argument shape, as in v3.

## Appendix A: the Lean draft v3 (`~/scratch/adr40/lean/v3/DraftA3.lean`, `TestsA3.lean`, `KernelA3.lean`, verbatim; compiled in that order)

v1's text is in `c0360250`, v2's in `98d0660f` (this file's Appendix A there, and
`notes/research/analytic-model/adr40/` and `…/adr40/v2/`).

### `DraftA3.lean`

```lean
import Risch.Analytic.Elementary
import Risch.Trig.Run3
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# ADR 0040 (the analytic model, stage A3), draft v3

* **D-C1** `ImAdm`, `Cset r`, `Ac r`: the exponential's domain at a real point `r`: germs at `r`
  (complex germ field `M (r : ℂ)`) analytic at `r` whose imaginary part on the real axis near `r`
  is the restriction of a `u : ℝ → ℝ`, real-analytic on a neighbourhood of `[0, r]`, with
  `u 0 ∈ ℚ` (v3, re-review L-2; v2 asked for `u` analytic on all of `ℝ`; v1 had `q·t + β`,
  `q, β ∈ ℚ`). It contains every real-on-ℝ analytic germ, `i(qX + β)` (`q ∈ ℝ`,
  `β ∈ ℚ`) and `iX²`, so `e^{iqx}` is in the domain **at every real point** (`iqx_mem`,
  `exp_ix_defined_at_pi`). It cannot contain the logarithm of a negative real germ
  (`neg_not_mem_Pc`, review H-1).
* **D-C2** `Ec`, `Pc`, `Lgc`, `cS r : ExpLog (M r)`: `E = Complex.exp ∘ ·` on `Ac`, `P = E(Ac)`,
  `Lg` its inverse. `E` is injective on `Ac` (`Ec_injOn`: by the identity theorem on `[0, r]` a
  constant in `Ac` has rational imaginary part, and `2πk ∉ ℚ` for `k ≠ 0`).
* **D-C3** `σI r : ℚ(i) →+* M r`, `i ↦ I`.
* **A3-T1** `ran_notElementary_germ`, `integrateExpr_notElementary_germ`: `integrateExpr`'s
  `notElementary` gives, in **every** exp/log structure on **every** germ field `M z₀` where `e`
  is defined, no elementary germ antiderivative of `e`'s value (via T7, the hom form).
* **A3-T2** `routeTrig3_notElementary_germ`: the trig route's (ADR 0024 W10c) analogue, through
  the values field of `e` (`hgen`), T4, T5, T6.
* **A3-D** `toTrig_defined` (goal, M-2): every `toTrig`-accepted `e` is defined in `cS r` where
  its radicand is positive, with value the germ of `cval e`. Instance (proved from the goal):
  `eEll_defined_eval` (re-review M-1).
* **A3-T2 at real points** `routeTrig3_notElementary_real` (re-review L-1; proved from A3-D and
  A3-T2): the trig route's real-point headline, the analogue of A3-H. Instance: NV-T.
* **A3-B** `cbridge`, **A3-H** `integrateExpr_notElementary_real`: at a real `r` where ADR 0026's
  real readings of `e`'s conditions hold, `e` is defined in `cS r`, its value is the germ of a
  holomorphic `F` with `F t = realValAt t e` for real `t` near `r`, and for every such `F` no
  elementary germ is an antiderivative of `F` at `r`.
* **NV-T** `ell_germ_not_elementary`: for `e = (1 + cos²x)^{−1/2}` (Rubi 4.2.7:205, an elliptic
  integrand) with `routeTrig3`'s `notElementary` (hypothesis `hv`), at **every** real `r` no
  elementary germ is an antiderivative of `F z = exp(−½·log(1 + cos² z))`: an instance of
  `routeTrig3_notElementary_real` (`cval eEll = ellF`, `eEll_hlog`, `eEll_hnz`).
* **NV-E** `gauss_real_not_elementary` (at build, in `Test/Kernel/ExitExamples.lean`): `integrateExpr exp(−x²)`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build

/-! ## D-C1: the exponential's domain at a real point -/

section Domain

/-- **D-C1 (the admissible imaginary parts at `r`; v3, re-review L-2).** `u : ℝ → ℝ`
real-analytic at every point of `[0, r]` (`Set.uIcc 0 r`) with `u 0 ∈ ℚ`. Per point, but canonical
(independent of the expression; for a germ, `u` is fixed near `r`, hence on `[0, r]` by the identity
theorem, so `u 0 ∈ ℚ` is a property of the germ). It contains every affine `q·t + β` with `q ∈ ℝ`,
`β ∈ ℚ`, and `t²`, `cos t`, `arctan t`, and `1/(t − 5)` for `r < 5` (v2's anchor on all of `ℝ`
did not); by the identity theorem on `[0, r]` a constant in it is rational (`ImAdm.eq_at_zero`),
which is what excludes `iπ` and `2πi`. -/
def ImAdm (r : ℝ) (u : ℝ → ℝ) : Prop := AnalyticOnNhd ℝ u (Set.uIcc 0 r) ∧ ∃ β : ℚ, u 0 = β

theorem ImAdm.add {r : ℝ} {u v : ℝ → ℝ} (hu : ImAdm r u) (hv : ImAdm r v) : ImAdm r (u + v) := by
  obtain ⟨hu, β, hβ⟩ := hu; obtain ⟨hv, β', hβ'⟩ := hv
  exact ⟨hu.add hv, β + β', by simp [hβ, hβ']⟩

theorem ImAdm.neg {r : ℝ} {u : ℝ → ℝ} (hu : ImAdm r u) : ImAdm r (-u) := by
  obtain ⟨hu, β, hβ⟩ := hu
  exact ⟨hu.neg, -β, by simp [hβ]⟩

theorem ImAdm.sub {r : ℝ} {u v : ℝ → ℝ} (hu : ImAdm r u) (hv : ImAdm r v) : ImAdm r (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem ImAdm.const {r : ℝ} (β : ℚ) : ImAdm r (fun _ => (β : ℝ)) := ⟨analyticOnNhd_const, β, rfl⟩

theorem ImAdm.affine {r : ℝ} (q : ℝ) (β : ℚ) : ImAdm r (fun t => q * t + β) :=
  ⟨(analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const, β, by simp⟩

/-- The identity theorem on `[0, r]` (connected): an admissible `u` equal to `c` near `r` is `c`
at `0`. -/
theorem ImAdm.eq_at_zero {r : ℝ} {u : ℝ → ℝ} (hu : AnalyticOnNhd ℝ u (Set.uIcc 0 r)) {c : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 r, u t = c) : u 0 = c :=
  hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_uIcc
    Set.right_mem_uIcc h Set.left_mem_uIcc

variable (r : ℝ)

/-- **D-C1.** Germs at `r` analytic at `r` whose imaginary part on the real axis near `r` is an
admissible `u` (`ImAdm r`). -/
def Cset : Set (M (r : ℂ)) :=
  {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ u : ℝ → ℝ, ImAdm r u ∧
    (∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t) ∧ a = mk (r : ℂ) f hf.meromorphicAt}

/-- **D-C1.** `Cset r` as an additive subgroup. -/
def Ac : AddSubgroup (M (r : ℂ)) where
  carrier := Cset r
  add_mem' := by
    rintro _ _ ⟨f, hf, u, hu, hfu, rfl⟩ ⟨g, hg, v, hv, hgv, rfl⟩
    refine ⟨f + g, hf.add hg, u + v, hu.add hv, ?_, rfl⟩
    filter_upwards [hfu, hgv] with t h1 h2
    simp only [Pi.add_apply, Complex.add_im, h1, h2]
  zero_mem' := ⟨fun _ => 0, analyticAt_const, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0,
    Eventually.of_forall fun _ => by simp, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
    refine ⟨-f, hf.neg, -u, hu.neg, ?_, rfl⟩
    filter_upwards [hfu] with t h1
    simp only [Pi.neg_apply, Complex.neg_im, h1]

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
  rw [Ec, dite_eq_left hm, mk_eq_mk]
  have := (mk_eq_mk (r : ℂ) _ _).1 hm.choose_spec.choose_spec.choose_spec.2.2.symm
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

/-- A property on a punctured complex neighbourhood of `r` that also holds at `r` holds at the
real points near `r`. -/
theorem real_near {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (r : ℂ), P z) (h0 : P r) :
    ∀ᶠ t : ℝ in 𝓝 r, P t := by
  have h' : ∀ᶠ z in 𝓝 (r : ℂ), P z := by
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with z hz
    by_cases hzr : z = r
    · rw [hzr]; exact h0
    · exact hz (Set.mem_compl_singleton_iff.mpr hzr)
  exact (Complex.continuous_ofReal.tendsto r).eventually h'

/-- An analytic `k` whose exponential is constant on a punctured neighbourhood of `r` is constant
there (its values lie in `k r + 2πiℤ`, and it is continuous). -/
theorem const_of_exp_const {k : ℂ → ℂ} (hk : AnalyticAt ℂ k r)
    (hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = Complex.exp (k r)) :
    ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : Tendsto (fun z => k z - k r) (𝓝 (r : ℂ)) (𝓝 0) := by
    simpa using hk.continuousAt.tendsto.sub_const (k r)
  have hnear : ∀ᶠ z in 𝓝 (r : ℂ), ‖k z - k r‖ < 2 * Real.pi := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hpi)] with z hz
    simpa using hz
  filter_upwards [hexp, nhdsWithin_le_nhds hnear] with z hz hn
  have : Complex.exp (k z - k r) = 1 := by
    rw [Complex.exp_sub, hz, div_self (Complex.exp_ne_zero _)]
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

/-- A constant in the domain has rational imaginary part (identity theorem on `[0, r]`). Negative
control: `iπ` (so `log(−1)`) and `2πi` are not in the domain. -/
theorem const_mem_im {c : ℂ} (h : algebraMap ℂ (M (r : ℂ)) c ∈ Cset r) : ∃ β : ℚ, c.im = β := by
  obtain ⟨f, hf, u, hu, hfu, hfe⟩ := h
  have hfe' : (fun _ => c) =ᶠ[𝓝[≠] (r : ℂ)] f := (mk_eq_mk (r : ℂ) _ _).1 hfe
  have hfr : c = f r := eq_of_punctured (r : ℂ) continuousAt_const hf.continuousAt hfe'
  have hreal : ∀ᶠ t : ℝ in 𝓝 r, u t = c.im := by
    filter_upwards [real_near (P := fun z => c = f z) hfe' hfr, hfu] with t h1 h2
    rw [← h2, ← h1]
  obtain ⟨β, hβ⟩ := hu.2
  exact ⟨β, by rw [← ImAdm.eq_at_zero hu.1 hreal, hβ]⟩

/-- The key lemma: two domain germs with the same exponential are equal. -/
theorem Ec_injOn {a b : M (r : ℂ)} (ha : a ∈ Cset r) (hb : b ∈ Cset r)
    (h : Ec r a = Ec r b) : a = b := by
  obtain ⟨f, hf, u, hu, hfu, rfl⟩ := ha
  obtain ⟨g, hg, v, hv, hgv, rfl⟩ := hb
  rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, Ec_mk hg ⟨g, hg, v, hv, hgv, rfl⟩, mk_eq_mk] at h
  rw [mk_eq_mk]
  set k : ℂ → ℂ := fun z => f z - g z with hkdef
  have hk : AnalyticAt ℂ k r := hf.sub hg
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = 1 := by
    filter_upwards [h] with z hz
    simp only [Function.comp_apply] at hz
    simp [hkdef, Complex.exp_sub, hz]
  have hr1 : Complex.exp (k r) = 1 :=
    eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const hexp
  have hconst : ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r :=
    const_of_exp_const hk (by rw [hr1]; exact hexp)
  -- on the real axis near `r`: `u − v = Im k = Im (k r)`; so `(u − v) 0 = Im (k r)`
  have hreal : ∀ᶠ t : ℝ in 𝓝 r, (u - v) t = (k r).im := by
    filter_upwards [real_near (P := fun z => k z = k r) hconst rfl, hfu, hgv] with t h1 h2 h3
    have e1 : (k t).im = u t - v t := by simp only [hkdef, Complex.sub_im, h2, h3]
    rw [Pi.sub_apply, ← e1, h1]
  have h0 := ImAdm.eq_at_zero (hu.1.sub hv.1) hreal
  -- `k r = 2πin` with `2πn = β − β' ∈ ℚ`, so `n = 0`
  obtain ⟨β, hβ⟩ := hu.2
  obtain ⟨β', hβ'⟩ := hv.2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
  have him : (2 * Real.pi) * n = ((β - β' : ℚ) : ℝ) := by
    have := congrArg Complex.im hn
    simp at this
    rw [Pi.sub_apply, hβ, hβ'] at h0
    push_cast at h0 ⊢; linarith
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
  rw [Lgc, dite_eq_left hp]
  exact Ec_injOn hp.choose_spec.1 ha hp.choose_spec.2

variable (r)

/-- **D-C2. The complex exp/log structure at a real point** (ADR 0008 D2's seven laws). -/
def cS : ExpLog (M (r : ℂ)) where
  A := Ac r
  P := Pc r
  E := Ec r
  Lg := Lgc r
  P_ne_zero := by
    rintro _ ⟨_, ⟨f, hf, u, hu, hfu, rfl⟩, rfl⟩
    rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩]
    exact mk_ne_zero _ hf.cexp (Complex.exp_ne_zero _)
  E_mem := fun a ha => mem_Pc ha
  Lg_mem := by
    rintro p hp
    change Lgc r p ∈ Cset r
    rw [Lgc, dite_eq_left hp]
    exact hp.choose_spec.1
  E_add := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩ _ ⟨g, hg, v, hv, hgv, rfl⟩
    have hfg : mk (r : ℂ) (f + g) (hf.add hg).meromorphicAt ∈ Cset r :=
      (Ac r).add_mem ⟨f, hf, u, hu, hfu, rfl⟩ ⟨g, hg, v, hv, hgv, rfl⟩
    rw [mk_add, Ec_mk (hf.add hg) hfg, Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩,
      Ec_mk hg ⟨g, hg, v, hv, hgv, rfl⟩, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Complex.exp_add]
  E_Lg := by
    rintro p hp
    rw [Lgc, dite_eq_left hp]
    exact hp.choose_spec.2
  Lg_E := fun a ha => Lgc_E ha
  deriv_E := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
    rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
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
  ⟨f, hf, fun _ => ((0 : ℚ) : ℝ), ImAdm.const 0, by simpa using hre, rfl⟩

/-- **The lead's first task (§3.1(d)).** `i(qX + β)` (`q ∈ ℝ`, `β ∈ ℚ`) is in the domain at every
real point. -/
theorem iqx_mem (q : ℝ) (β : ℚ) :
    mk (r : ℂ) (fun z => Complex.I * (q * z + β))
      ((analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const))).meromorphicAt
      ∈ Cset r := by
  refine ⟨_, (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const)),
    _, ImAdm.affine q β, Eventually.of_forall fun t => ?_, rfl⟩
  simp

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

/-- **H-1's exclusion (proved).** A germ real on the real axis near `r` and negative at `r` has no
logarithm in `cS r`: `exp g = F` with `g` in the domain would make `g − log(−F)` a domain germ with
constant value in `iπ(2ℤ + 1)`, whose imaginary part is not rational. So the trig route's
negative-radicand entries (192, 197, 206, 211: `A = −1 − cos²`) are undefined in `cS r` at every
real `r`; their function-level reading is A4's (the per-expression family). -/
theorem neg_not_mem_Pc {F : ℂ → ℂ} (hF : AnalyticAt ℂ F r)
    (hre : ∀ᶠ t : ℝ in 𝓝 r, (F t).im = 0) (hneg : (F r).re < 0) :
    mk (r : ℂ) F hF.meromorphicAt ∉ Pc r := by
  rintro ⟨a, ha, hEa⟩
  obtain ⟨g, hg, u, hu, hgu, rfl⟩ := ha
  rw [Ec_mk hg ⟨g, hg, u, hu, hgu, rfl⟩, mk_eq_mk] at hEa
  have hFr : (F r).im = 0 := hre.self_of_nhds
  have hslit : -F r ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith
  have hg0 : AnalyticAt ℂ (fun z => Complex.log (-F z)) r := hF.neg.clog hslit
  have hpos : ∀ᶠ t : ℝ in 𝓝 r, 0 < (-F t).re := by
    have hc : ContinuousAt (fun t : ℝ => (-F t).re) r :=
      Complex.continuous_re.continuousAt.comp
        (hF.neg.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    exact hc.eventually (lt_mem_nhds (by simp; linarith))
  have hg0re : ∀ᶠ t : ℝ in 𝓝 r, (Complex.log (-F t)).im = 0 := by
    filter_upwards [hpos, hre] with t h1 h2
    have : -F t = (((-F t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [this, ← Complex.ofReal_log h1.le]; exact Complex.ofReal_im _
  set k : ℂ → ℂ := fun z => g z - Complex.log (-F z) with hkdef
  have hk : AnalyticAt ℂ k r := hg.sub hg0
  have hkmem : mk (r : ℂ) k hk.meromorphicAt ∈ Cset r := by
    refine ⟨k, hk, u, hu, ?_, rfl⟩
    filter_upwards [hgu, hg0re] with t h1 h2
    simp only [hkdef, Complex.sub_im, h1, h2, sub_zero]
  have hFne : ∀ᶠ z in 𝓝 (r : ℂ), F z ≠ 0 := hF.continuousAt.eventually_ne (fun h0 => by
    rw [h0] at hneg; simp at hneg)
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = -1 := by
    filter_upwards [hEa, nhdsWithin_le_nhds hFne] with z hz hne
    simp only [Function.comp_apply] at hz
    simp only [hkdef, Complex.exp_sub, hz, Complex.exp_log (neg_ne_zero.mpr hne)]
    field_simp
  have hr1 : Complex.exp (k r) = -1 :=
    eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const hexp
  have hconst : ∀ᶠ z in 𝓝[≠] (r : ℂ), k z = k r :=
    const_of_exp_const hk (by rw [hr1]; exact hexp)
  have hc : algebraMap ℂ (M (r : ℂ)) (k r) ∈ Cset r := by
    have : algebraMap ℂ (M (r : ℂ)) (k r) = mk (r : ℂ) k hk.meromorphicAt :=
      (mk_eq_mk (r : ℂ) _ _).2 (by filter_upwards [hconst] with z hz; exact hz.symm)
    rw [this]; exact hkmem
  obtain ⟨β, hβ⟩ := const_mem_im hc
  have h1 : Complex.exp (k r - Real.pi * Complex.I) = 1 := by
    rw [Complex.exp_sub, hr1, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have him : Real.pi * (2 * n + 1) = β := by
    have := congrArg Complex.im hn
    simp at this
    rw [← hβ]; linarith
  apply irrational_pi
  refine ⟨β / (2 * n + 1), ?_⟩
  have : (2 * (n : ℝ) + 1) ≠ 0 := by
    have : (2 * n + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  push_cast
  field_simp
  linarith

/-- Germ uniqueness: two functions analytic at `r` that agree at the real points near `r` have
the same germ (identity theorem; the real points accumulate at `r`). -/
theorem mk_eq_of_real {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F r) (hG : AnalyticAt ℂ G r)
    (h : ∀ᶠ t : ℝ in 𝓝 r, F t = G t) :
    mk (r : ℂ) F hF.meromorphicAt = mk (r : ℂ) G hG.meromorphicAt := by
  rw [mk_eq_mk]
  have hfr : ∃ᶠ z in 𝓝[≠] (r : ℂ), F z = G z := by
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, F ((r : ℂ) + (t : ℂ)) = G ((r : ℂ) + (t : ℂ)) := by
      filter_upwards [exists_real_pt (P := fun _ => True) (Eventually.of_forall fun _ => trivial) h]
        with t ht
      obtain ⟨-, -, h3⟩ := ht
      push_cast at h3; exact h3
    exact (tendsto_seg (r : ℂ)).frequently h2.frequently
  exact nhdsWithin_le_nhds ((hF.frequently_eq_iff_eventually_eq hG).1 hfr)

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

/-! ## A3-D: the trig class is defined in `cS r` where its radicand is positive (M-2) -/

section TrigDefined

open Risch.M2I Risch.Trig Risch.Route

/-- `ℚ(i) →+* ℂ`, `i ↦ I` (the constants' complex values). -/
def σC : QI →+* ℂ :=
  (QuadraticAlgebra.lift ⟨Complex.I, by rw [Complex.I_mul_I]; simp⟩).toRingHom

/-- **The complex reading of an `ExprK ℚ(i)`** (principal `Complex.log`; used only to state A3-D's
hypotheses and value, not a semantics of `ExprK`: L5 leaves a branch-consistent `ExprK` reading to
A4). -/
def cval : ExprK QI → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => σC c
  | .add a b => fun z => cval a z + cval b z
  | .mul a b => fun z => cval a z * cval b z
  | .neg a => fun z => -cval a z
  | .inv a => fun z => (cval a z)⁻¹
  | .zpow a k => fun z => cval a z ^ k
  | .exp a => fun z => Complex.exp (cval a z)
  | .log a => fun z => Complex.log (cval a z)

/-- **D-C4 sanity (re-review M-1(a)).** `σC` sends `i` to `I`. -/
theorem σC_ι : σC ι = Complex.I := by
  simp [σC, ι, QF.ω, QuadraticAlgebra.lift_apply_apply]

/-- `cos z` in the shape `cval` reads it from ADR 0018's spelling. -/
theorem cos_σC (z : ℂ) (c : ℚ) (hc : c = 2) :
    (Complex.exp (σC ι * z) + Complex.exp (-(σC ι * z))) * (σC (c : QI))⁻¹ = Complex.cos z := by
  subst hc
  rw [σC_ι, map_ratCast, Complex.cos]
  push_cast
  ring_nf

/-- **A3-D (goal; M-2).** Every `toTrig`-accepted `e` is defined in `(σI r, cS r)` at `X r` at
every real `r` where each `log` node's argument is real on the real axis near `r` and positive at
`r` (a real-valued integrand) and each inverted subterm is nonzero at `r` (in `cval`), and its
value is the germ of `cval e`. So every exponent and logarithm the
trig route produces lies in D-C1 there. *Argument (from `toTrig`'s definition):* `nf` admits only
trig nodes `exp(linK a)` with `linK a = (c, 0)`, `c.re = 0`, `c.im ∈ ℚ` (value `i·c.im·X`, in
D-C1 by `iqx_mem`) and radical nodes `exp(γ·log A)` (`γ ∈ ℚ`) with one radicand `A`, a trig
polynomial, real on `ℝ` near `r` by hypothesis; with `A(r) > 0` it is positive near `r`, so
`log ∘ A` is real there (`real_mem`) and `Lgc_E` gives its logarithm; `γ·log A` is real. `nf`
rejects every other `exp`, every other `log`, and `x` outside a trig node. *Sharp:* with
`A(r) < 0` (entries 192, 197, 206, 211) the conclusion fails (`neg_not_mem_Pc`).

*The reality hypothesis excludes no accepted input* (re-review L-1): for `toTrig e ≠ none`,
`realQ ∘ toT` makes `A(u(t)) ∈ ℚ(t)` with `|u| = 1` on `ℝ`, so `A` is real on `ℝ`. It is kept as a
hypothesis only to keep A3e free of the Möbius change (a lemma for it is A4's); the sharp
condition on coverage is the positivity at `r`. -/
theorem toTrig_defined (e : ExprK QI) (hp : toTrig e ≠ none) (r : ℝ)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    e.Defined (σI r) (cS r) (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (cval e) r,
      e.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) (cval e) hF.meromorphicAt := by
  sorry

/-- `routeTrig3` gives a verdict only through `toTrig`. -/
theorem toTrig_ne_none_of_verdict {pr : Producers} {pr2 : Producers2} {e : ExprK QI} {b : Bool}
    (hv : (routeTrig3 pr pr2 e).verdict = some b) : toTrig e ≠ none := by
  intro h
  unfold routeTrig3 at hv
  split at hv
  · simp [TrigRouted3.verdict] at hv
  · simp_all

/-- `σI r`'s constants are constants (they are algebraic over `ℚ`). -/
theorem σI_const (r : ℝ) (c : QI) : (σI r c)′ = 0 :=
  Risch.deriv_eq_zero_of_isAlgebraic ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom _)

/-- **A3-T2 at real points (A3b corollary; re-review L-1).** If `routeTrig3` answers
`notElementary` on `e`, then at every real `r` where each `log` node's argument is real on the real
axis near `r` and positive at `r` and each inverted subterm is nonzero at `r` (A3-D's hypotheses,
computed by `cval` from `e`), `cval e` is analytic at `r` and **no elementary germ at `r` is an
antiderivative of it**. The trig route's analogue of A3-H; proved from A3-D and A3-T2. -/
theorem routeTrig3_notElementary_real (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (r : ℝ)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    ∃ hF : AnalyticAt ℂ (cval e) r, ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) (cval e) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := toTrig_defined e (toTrig_ne_none_of_verdict hv) r hlog hnz
  refine ⟨hF, ?_⟩
  rw [← hev]
  exact routeTrig3_notElementary_germ pr pr2 e hv r (σI r) (σI_const r) (cS r) hdef

end TrigDefined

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
`t ↦ realValAt t e` near `r` is the restriction of a function analytic at `r`, and for **every**
such function `F` (its germ is unique: `mk_eq_of_real`), **no elementary germ at `r` is an
antiderivative of `F`**. Proved from A3-B and A3-T1. -/
theorem integrateExpr_notElementary_real (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ :=
    cbridge r e (fun s hs => (realLocal_of_conditions r hcond) s hs)
  refine ⟨⟨F₀, hF₀, hre⟩, fun F hF hF' => ?_⟩
  have hFF : mk (r : ℂ) F hF.meromorphicAt = mk (r : ℂ) F₀ hF₀.meromorphicAt :=
    mk_eq_of_real hF hF₀ (by filter_upwards [hF', hre] with t h1 h2; rw [h1, h2])
  rw [hFF, ← hev]
  exact integrateExpr_notElementary_germ e c o h hr r (cS r) hdef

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

/-- **D-C4 sanity (re-review M-1(a)).** `cval eEll = ellF`. -/
theorem cval_eEll : cval eEll = ellF := by
  funext z
  simp only [eEll, cval]
  rw [cos_σC z 2 rfl, ellF, map_ratCast, map_ratCast]
  push_cast
  ring_nf
  norm_num

/-- **M-1(a).** `eEll` meets A3-D's `log` hypothesis at every real `r`: its one `log` argument is
`1 + cos²`, real on `ℝ` and `≥ 1`. -/
theorem eEll_hlog (r : ℝ) : ∀ a, ExprK.log a ∈ eEll.subterms →
    (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re := by
  intro a ha
  rw [ExprK.mem_subterms] at ha
  have key : ∀ s ∈ eEll.allSub, ∀ b, s = ExprK.log b → b = (.add (.cst ((1 : ℚ) : QI))
      (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
        (.inv (.cst ((2 : ℚ) : QI)))) 2)) := by
    simp [eEll, ExprK.allSub]
  obtain rfl := key _ ha a rfl
  have hc : ∀ t : ℝ, cval (.add (.cst ((1 : ℚ) : QI))
      (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
        (.inv (.cst ((2 : ℚ) : QI)))) 2)) t = ((1 + Real.cos t ^ 2 : ℝ) : ℂ) := by
    intro t
    simp only [cval]
    rw [cos_σC (t : ℂ) 2 rfl, map_ratCast]
    push_cast
    simp
  refine ⟨Eventually.of_forall fun t => by rw [hc]; exact Complex.ofReal_im _, ?_⟩
  rw [hc, Complex.ofReal_re]
  positivity

/-- **M-1(a).** `eEll`'s one `nonzero` condition is `cval (cst 2) = 2 ≠ 0`. -/
theorem eEll_hnz (r : ℝ) : ∀ a, ExprK.Cond.nonzero a ∈ eEll.conditions → cval a r ≠ 0 := by
  intro a ha
  rw [ExprK.conditions, List.mem_filterMap] at ha
  obtain ⟨s, hs, hf⟩ := ha
  rw [ExprK.mem_subterms] at hs
  revert s
  simp only [eEll, ExprK.allSub]
  simp
  rintro rfl
  simp [cval]

/-- **M-1(b).** `toTrig` accepts `eEll` (kernel). -/
theorem eEll_toTrig : toTrig eEll ≠ none := by decide +kernel

/-- **NV-T, definedness and value (the case of A3-D at entry 205; re-review M-1(b)).** At every
real `r`, `eEll` is defined in `cS r` and its value is the germ of `ellF`: `toTrig_defined` with
`eEll_toTrig`, `eEll_hlog`, `eEll_hnz`, and `cval_eEll`. -/
theorem eEll_defined_eval (r : ℝ) :
    eEll.Defined (σI r) (cS r) (X (r : ℂ)) ∧
      eEll.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := toTrig_defined eEll eEll_toTrig r (eEll_hlog r) (eEll_hnz r)
  refine ⟨hdef, hev.trans ?_⟩
  rw [mk_eq_mk]
  exact Eventually.of_forall fun z => by rw [cval_eEll]

/-- **NV-T.** If `routeTrig3` answers `notElementary` on `(1 + cos²x)^{−1/2}`, then at **every**
real `r` no elementary germ is an antiderivative of `exp(−½·log(1 + cos² z))`: the instance of
`routeTrig3_notElementary_real` at `eEll` (re-review L-1). The verdict is
`#guard`-checked in `Test/RouteNorm03.lean` (entry 205; `eEll` is that entry's `eK`,
`TestsA3.eEll_eq_eK205`); its
kernel proof does not fit `Test/`'s budgets (probe: killed at 101 s, 19.9 GB), so `hv` stays a
hypothesis (as A1's NV1 kept `hg` until `gaussian_risch`). -/
theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)
    (hv : (routeTrig3 pr pr2 eEll).verdict = some false) (r : ℝ) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  obtain ⟨hF, h⟩ := routeTrig3_notElementary_real pr pr2 eEll hv r (eEll_hlog r) (eEll_hnz r)
  have e : mk (r : ℂ) (cval eEll) hF.meromorphicAt =
      mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
    (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by rw [cval_eEll])
  rwa [e] at h

/-- **L-3 (A3b goal): ADR 0022's `hmod` for entry 205.** A model in the shape that
`routeTrig3_no_flip` asks for: `L` := the values field of `eEll` in `M r` (the `ExprK` copy of
`Risch/Trig/Model.lean`'s `valField_model`, A3b), `C := ℂ`, `σ := σI r`, `S :=` `cS r` restricted.
This, not `eEll_defined_eval` (definedness in `M r`, where `hgen` fails), is what closes ADR 0022's
R4 for entry 205. -/
theorem eEll_hmod (r : ℝ) : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L)
    (σ : QI →+* L) (S : ExpLog L) (X : L),
    (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) ∧
    (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ eEll.subterms, y = s.eval σ S X}) = ⊤ ∧
    eEll.Defined σ S X := by
  sorry

/-- **R4 for entry 205 (from the goal):** no two producer choices make `routeTrig3` answer
`integral` and `notElementary` on `(1 + cos²x)^{−1/2}`. -/
theorem eEll_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeTrig3 pr pr2 eEll).verdict = some true ∧ (routeTrig3 pr' pr2' eEll).verdict = some false) :=
  routeTrig3_no_flip (C := ℂ) pr pr' pr2 pr2' eEll (eEll_hmod 0)

end NVT

end Risch.Analytic
```

### `TestsA3.lean`

```lean

/-! # ADR 0040 draft v3: tests (compiled appended to `DraftA3.lean`) -/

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

/-- **Honest control (M-3, real slope):** `e^{iπx}` is in the domain at every real point
(`q = π ∉ ℚ`; v1's D-C1 excluded it). -/
theorem iPiX_mem (r : ℝ) :
    mk (r : ℂ) (fun z => Complex.I * (Real.pi * z))
      (analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).meromorphicAt ∈ Cset r :=
  ⟨_, analyticAt_const.mul (analyticAt_const.mul analyticAt_id), fun t => Real.pi * t + ((0 : ℚ) : ℝ),
    ImAdm.affine Real.pi 0, Eventually.of_forall fun t => by simp, rfl⟩

/-- **Honest control (M-3, non-affine):** `e^{ix²}` (Fresnel) is in the domain at every real point
(`Im = t²`, real-analytic on `ℝ`, `0` at `0`). -/
theorem iX2_mem (r : ℝ) :
    mk (r : ℂ) (fun z => Complex.I * z ^ 2)
      (analyticAt_const.mul (analyticAt_id.pow 2)).meromorphicAt ∈ Cset r :=
  ⟨_, analyticAt_const.mul (analyticAt_id.pow 2), fun t => t ^ 2,
    ⟨analyticOnNhd_id.pow 2, 0, by simp⟩, Eventually.of_forall fun t => by simp; norm_cast, rfl⟩

/-- **Honest control (re-review L-2, the anchor on `[0, r]`):** `i/(x − 5)` is in the domain at
every real `r < 5` (its imaginary part `1/(t − 5)` is analytic on `[0, r]`, rational at `0`; v2's
anchor on all of `ℝ` excluded it at every `r`). -/
theorem iInv5_ne {r : ℝ} (hr : r < 5) : (r : ℂ) - 5 ≠ 0 :=
  sub_ne_zero.mpr fun h => by have := congrArg Complex.re h; simp at this; linarith

theorem iInv5_mem {r : ℝ} (hr : r < 5) :
    mk (r : ℂ) (fun z => Complex.I / (z - 5))
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (iInv5_ne hr)).meromorphicAt
      ∈ Cset r := by
  have hu : ImAdm r (fun t => (t - 5)⁻¹) := by
    refine ⟨fun t ht => ?_, (-1/5 : ℚ), by norm_num⟩
    have : t - 5 ≠ 0 := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨-, h⟩ | ⟨-, h⟩ <;> intro h' <;> linarith
    exact (analyticAt_id.sub analyticAt_const).inv this
  refine ⟨fun z => Complex.I / (z - 5),
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (iInv5_ne hr),
    fun t => (t - 5)⁻¹, hu, Eventually.of_forall fun t => ?_, rfl⟩
  show (Complex.I / ((t : ℂ) - 5)).im = (t - 5)⁻¹
  have : (t : ℂ) - 5 = ((t - 5 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.div_ofReal_im]
  simp [div_eq_mul_inv]

/-- The brief's instance: `i/(x − 5)` at `r = 0`. -/
example : mk ((0 : ℝ) : ℂ) (fun z => Complex.I / (z - 5))
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (iInv5_ne (by norm_num : (0 : ℝ) < 5))).meromorphicAt ∈ Cset 0 :=
  iInv5_mem (by norm_num)

/-! ## D-C4 sanity (re-review M-1(a)) -/

/-- The sanity tests of `σC` and `cval` are in the draft, where `eEll_defined_eval` and NV-T use
them: `σC_ι` (`σC ι = I`), `cval_eEll` (`cval eEll = ellF`), and `eEll_hlog`, `eEll_hnz`
(`eEll` meets A3-D's hypotheses at every real `r`). -/
example : σC ι = Complex.I := σC_ι

-- **M-1(b).** `toTrig` accepts `eEll` (interpreted; `eEll_toTrig` is the kernel proof).
#guard (toTrig eEll).isSome

/-! ## Negative controls -/

/-- **Negative control 4 (H-1):** entry 192's radicand `−1 − cos² z` has no logarithm in `cS r`
at any real `r`. -/
theorem negRad_not_mem_Pc (r : ℝ) :
    mk (r : ℂ) (fun z => -1 - Complex.cos z ^ 2)
      (analyticAt_const.sub (Complex.analyticAt_cos.pow 2)).meromorphicAt ∉ Pc r := by
  refine neg_not_mem_Pc (analyticAt_const.sub (Complex.analyticAt_cos.pow 2)) (Eventually.of_forall fun t => ?_) ?_
  · simp only [Pi.sub_apply, Pi.pow_apply]; rw [← Complex.ofReal_cos]; norm_cast
  · simp only [Pi.sub_apply, Pi.pow_apply]; rw [← Complex.ofReal_cos]; norm_cast
    have : ((Int.negSucc 0 : ℤ) : ℝ) = -1 := by norm_num
    nlinarith [sq_nonneg (Real.cos r)]

/-- **Negative control 1:** `iπ` is not in the domain (so `log(−1)` stays undefined, as ADR 0008's
`neg_one_not_mem_P` requires). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) ∉ Cset r := piI_not_mem

/-- **Negative control 2:** `2πi` is not in the domain (else `E 0 = E(2πi)` and `Lg_E` fails). -/
example (r : ℝ) : algebraMap ℂ (M (r : ℂ)) (2 * Real.pi * Complex.I) ∉ Cset r := twoPiI_not_mem

/-- **Negative control 3 (degenerate base, as A1):** T7's conclusion is false over the whole germ
field: every analytic germ, `ellF`'s included, has an antiderivative there (C1). -/
example (r : ℝ) : ∃ g : M (r : ℂ), g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
  exists_primitive_germ _ (ellF_analytic r)

/-! ## L-1: `eEll` is `Test/RouteNorm03.lean`'s entry-205 `eK` (helpers and text copied verbatim
from that file, lines 116–119 and 213) -/

abbrev EK := Risch.M2I.ExprK Risch.Trig.QI
def xK : EK := .x
def iK : EK := .cst Risch.Trig.ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : Risch.Trig.QI)
def eK205 : EK := (.exp (.mul (qK (-1/2)) (.log (.add (qK (1)) (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2))))))

theorem eEll_eq_eK205 : eEll = eK205 := rfl

end Risch.Analytic.TestsA3

#print axioms Risch.Analytic.cS
#print axioms Risch.Analytic.Ec_injOn
#print axioms Risch.Analytic.ran_notElementary_germ
#print axioms Risch.Analytic.integrateExpr_notElementary_germ
#print axioms Risch.Analytic.TestsA3.exp_ix_defined_at_pi
#print axioms Risch.Analytic.neg_not_mem_Pc
#print axioms Risch.Analytic.TestsA3.negRad_not_mem_Pc
#print axioms Risch.Analytic.TestsA3.iX2_mem
#print axioms Risch.Analytic.mk_eq_of_real
#print axioms Risch.Analytic.TestsA3.iInv5_mem
#print axioms Risch.Analytic.σC_ι
#print axioms Risch.Analytic.cval_eEll
#print axioms Risch.Analytic.eEll_toTrig
#print axioms Risch.Analytic.eEll_hlog
#print axioms Risch.Analytic.eEll_hnz
#print axioms Risch.Analytic.eEll_defined_eval
#print axioms Risch.Analytic.routeTrig3_notElementary_real
#print axioms Risch.Analytic.ell_germ_not_elementary
```

### `KernelA3.lean`

```lean

/-! # ADR 0040 draft v2: NV-E, the kernel path test (compiled appended to `DraftA3.lean`;
at build, a new section of `Test/Kernel/ExitExamples.lean`, M-1) -/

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

-- **Item 2 (L-5), `e = 0`:** `integrateExpr` does not answer `notElementary` on `0`.
#guard isNE (integrateExpr (.rat 0)) == false

/-- `integrateExpr` answers `notElementary` on `exp(−x²)` (kernel). -/
theorem gauss_isNE : isNE (integrateExpr eG) = true := by decide +kernel

/-- **NV-E.** At **every** real `r`, `t ↦ e^{−t²}` near `r` is the restriction of a function `F`
analytic at `r`, and no elementary germ at `r` is an antiderivative of `F`: A3-H on a run. -/
theorem gauss_real_not_elementary (r : ℝ) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r),
      (∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) →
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
