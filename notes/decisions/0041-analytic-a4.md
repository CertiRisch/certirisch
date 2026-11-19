# ADR 0041: the analytic model, stage A4 (per-expression exp/log structures on germs; the `ExprK` bridge with chosen log branches; the trig route's negative-radicand entries; scope of the `integral` answers' analytic meaning)

- **Status:** **signed off by the lead (2026-11-18), as v2.** The review of v1 (`08318b0b`;
  `notes/reviews/2026-11-18-adr41.md`) found A4's definitions and statements (D-F, D-K, A4-K,
  A4-N) sound, and the lead signed them off, with the review's fixes directed by the brief
  (section "Draft v2"): Part III's roadmap corrected (H-1), the negative-radicand domain lemma
  stated as an A5b prerequisite and Summary 4 corrected (M-1), and L-1 to L-4, including D-F3
  `ExpDomain.ofClosure` (adopted, L-4). The lead's answers to D1–D6 are under "The lead's answers";
  the v1.1 addendum (after the review started) is in its own section and Appendix B; v2's Lean is
  in Appendix C. A4a built (build log), for the gate merge.
- **Number:** reserved in `RESERVED.md` on `main` (rule 14b; commit `0e4cfe87`, merged docs-only).
- **From:** ADR 0040 (A3, signed off as v3, built and merged `14f4a914`), which left three items to
  A4: the four negative-radicand trig entries (its review's H-1), the `ExprK` bridge (its decision
  L5), and the per-expression family. The lead's A4 brief (2026-11-18), quoted under "Brief".
- **Session:** the analytic-model session; branch `adr41-a4`, worktree `~/scratch/wt-adr41`.
- **Lean draft (v1):** `~/scratch/adr41/lean/DraftA4.lean` and `TestsA4.lean` (Appendix A,
  verbatim; in the repo at `notes/research/analytic-model/adr41/`). Compiled against ADR 0040's
  build (`~/scratch/wt-adr40b` at `f1ff365c`, whose `Risch` is `main`'s `14f4a914`). **The draft has
  no `sorry`:** every A4 statement is proved.

## Brief

> Excellent: A3 complete. For A4, draft its ADR (or a section; your
> recommendation) covering: (1) the four negative-radicand trig entries
> (192, 197, 206, 211) through the per-expression family; (2) the
> ExprK bridge; and (3) scope, at least, the analytic meaning of the
> main router's integral answers (integrateExpr/routeExpr*/routeTrig3):
> pointwise, every choice of local log branches gives an explicit
> antiderivative on the certified conditions, as the spike recommended;
> whole-interval statements with real forms (log|u|, arctan) as a later
> stage. Estimates with the 2× calibration; full checklist with
> --strict-listings; stop for my review brief.

## Why a new ADR, not a section of ADR 0040 (recommendation)

- ADR 0040 is closed: signed off, built, merged, with two review cycles of its own. A section would
  reopen a signed-off record.
- A4 brings **new definitions for sign-off** (D-F1, D-F2, D-K1, D-K2) and needs its own review.
- Item (3) is a roadmap decision for A5–A7 (ADR 0037's stage names). Recording it in its own ADR
  keeps it citable.

## Summary

The three items have one answer: **an exp/log structure on the germ field is fixed by a domain for
the exponential, and a choice of local log branches is what picks the domain.**

1. **D-F: domains (proved).** An `ExpDomain z₀` is an additive subgroup `A` of analytic germs at
   any `z₀ ∈ ℂ` on which `exp` is injective (`expAn a = 1 → a = 0`). Every domain gives an exp/log
   structure `D.toExpLog` (`E = exp` on `A`, `P = E(A)`, `Lg = E⁻¹`), with all seven of ADR 0008
   D2's laws proved. ADR 0040's `cS r` is one domain (`cSDom r`, with the same `E`: `cSDom_E`).
   - The obstruction is exactly the κ rule: no domain contains `iπ` (`no_domain_iPi`), since
     `2πi` would follow (`not_inj_twoPiI`).
2. **D-K and A4-K: the `ExprK` bridge with chosen branches (proved).** `cvalL L` reads an
   `ExprK ℚ(i)` as a complex function, with the chosen function `L a` at each node `log a`.
   ADR 0040's `cval` is the principal choice (`cvalL_principal`).
   - **`kbridge`.** Fix any `z₀ ∈ ℂ`, any `e` and any branches `L` such that:
     - each chosen `L a` is analytic at `z₀` and a logarithm of `a`'s reading near `z₀`
       (`exp (L a) = cvalL L a`);
     - each inverted subterm is nonzero at `z₀`;
     - the domain `D` contains the germ of every `exp` argument's reading and of every chosen
       logarithm.

     Then `e` is defined in `(σZ z₀, D.toExpLog)` at `X z₀`, and its value is the germ of
     `cvalL L e`.
   - **What this adds to ADR 0040.** A3-D covered `toTrig`'s class at real points with principal
     branches and positive radicands. `kbridge` covers every `ExprK`, every point and every branch
     choice. Domain membership is the only obligation left, and it is where the κ rule lives.
3. **A4-N: the four negative-radicand entries (proved, `hv` a hypothesis as ADR 0040's L3).**
   - Entries 192, 197, 206 and 211 are `(−1 − cos²x)^γ` with `γ = 1/2, 3/2, −1/2, −3/2`
     (`eNeg γ`; `eNeg_192` and the others are `rfl` against `Test/RouteNorm0{2,3}.lean`'s copied
     text).
   - Take the branch `ℓ = log(1 + cos² z) + iπ` and the per-expression domain
     `negDom r = ℤ·iX + ℤ·ℓ/2` (the review's construction). It is a domain at every real `r`
     (`negDom_inj`, proved: a constant `m·it + n·ℓ(t)/2` has imaginary part `m·t + nπ/2`, so
     `m = 0`, and real part `n·log(1 + cos² t)/2`, so `n = 0`, since `cos²` is not locally
     constant by the identity theorem on `ℝ`).
   - For every `γ ∈ ½ℤ`, `eNeg γ` is defined there, with value the germ of
     `negF γ z = exp(γ·(log(1 + cos² z) + iπ))` (`eNeg_defined_eval`, via `kbridge`). This is the
     honest branch: `(negF (1/2) t)² = −1 − cos² t` (`negF_half_sq`).
   - **`negRad_not_elementary`:** with `routeTrig3`'s `notElementary` on `eNeg γ` (`hv`), at
     every real `r`, no elementary germ is an antiderivative of `negF γ`. This closes ADR 0040's
     recorded exclusion (H-1). It also confirms the review's point that no fixed domain containing
     the real model works (`negDom_not_real`: adding `log(1 + cos²)` forces `iπ`).
4. **(3) The analytic meaning of the `integral` answers: scope, with a staged plan (Part III).**
   - **Pointwise:** at a point where the run's conditions hold, every choice of local log
     branches **for which a domain exists** gives an explicit antiderivative germ (v2, review
     M-1(b); a domain need not exist: `log(−x) + log x` puts `iπ(2k + 1)` in every candidate, and
     `exists_domain_iff` says exactly when one does). That is, every such branch choice makes `e`
     defined in that domain (`kbridge`), and then the certificate's `v + Σ cᵢ·log uᵢ + root sums`,
     read through the run's hom into germs with the chosen branches of the `log uᵢ`, has
     derivative `e`'s value.
   - **Stages (v2, review H-1):** A5a for `integrateExpr`, A7 for the algebraic routes (G0, Hyp,
     HypB and HypK first), A5b for `routeTrig3` (and `routeTrig`) as a composition layer on top of
     A5a and A7, and A6 for whole-interval statements with real forms. Order: A5a → A7 (those
     families) → A5b → A6.
   - Estimates are in "Stages". No Lean is drafted for Part III; its statement shapes are in prose
     (decision 3).

No answer changes (rule 14): A4 adds meanings only.

| part | content | in the draft (v1) |
|---|---|---|
| D-F1 | `AnG`, `anSub`, `expAn` (`expAn_mk`, `expAn_add`, `expAn_ne_zero`) | definitions; lemmas proved |
| D-F2 | `ExpDomain`, `ExpDomain.P`, `ExpDomain.Lg`, `ExpDomain.toExpLog` (`injOn`, `Lg_E`, `Lg_mk`) | definitions; all seven laws **proved** |
| D-K1, D-K2 | `σZ`, `cvalL` (`σZ_const`, `mk_zpowC`; `GoodL` a proof helper) | definitions; lemmas proved |
| A4-K | `kbridge` | **proved** |
| A4-N | `ellNeg`, `negGens`, `negDom`, `eNeg`, `LNeg`, `negF` (definitions); `negDom_inj`, `eNeg_defined_eval`, `negRad_not_elementary` | **proved** (`hv` a hypothesis) |
| tests | `cSDom` (draft), `cSDom_E`, `cvalL_principal`, `not_inj_twoPiI` (draft), `no_domain_iPi`, `negDom_not_real`, `negF_half_sq`, `eNeg_192`/`_197`/`_206`/`_211`, the `toTrig` `#guard` | **proved** |
| Part III | A5a, A5b, A6, A7 | scope (prose statement shapes, estimates) |

Axioms (`#print axioms`, Commands run): `ExpDomain.toExpLog`, `kbridge`, `negDom_inj`,
`eNeg_defined_eval`, `negRad_not_elementary`, `cvalL_principal`, `no_domain_iPi`, `negDom_not_real`,
`eNeg_192` and `negF_half_sq` all use only `[propext, Classical.choice, Quot.sound]`.

## Decisions for the lead

1. **A new ADR (0041)**, rather than a section of ADR 0040 (recommended; reasons above).
2. **The domain as data, the branch choice as a hypothesis.** `kbridge` takes any `ExpDomain`
   containing the needed germs. It does not build the minimal one. The alternative, a canonical
   "family" `closure {exp arguments, chosen logs}` with injectivity as a hypothesis, is the same
   statement with `D` fixed.
   - Recommended: keep `D` free. Every instance (`cSDom`, `negDom`) then proves membership and
     injectivity once.
   - Injectivity failing for a branch choice is exactly the κ rule. For example, `log(−x) + log x`
     forces `iπ`, which no domain contains (`no_domain_iPi`). So the family can be empty for
     honest reasons.
3. **Part III stays scope in this ADR (recommended).**
   - A5a, A5b, A6 and A7 each get their own ADR, or a later amendment, with Lean statements and the
     full checklist.
   - The alternative is to draft A5a's statement now as a goal in this ADR. It is the smallest
     (logs and root sums of `integrateExpr`'s certificate, through `checkTowerIntegral_sound_gen`;
     the proof plan is in Part III), but it widens this ADR's review.
4. **NV for A4-N keeps `routeTrig3`'s verdict as the hypothesis `hv`**, as ADR 0040's L3. All
   four are `#guard`-checked in `Test/RouteNorm0{2,3}.lean`. Their kernel proofs are expected to
   exceed `Test/`'s budgets: entry 205's probe was killed at 101 s and 19.9 GB.
5. **ADR 0037's "expression corollary over an extended language" (its A4 item)** is not in the A4
   brief. Recommended: record it as open, to be scheduled after A5a, which gives the explicit
   antiderivatives it would compare against.
6. **`Expr` coverage.** `kbridge` is stated for `ExprK ℚ(i)`. `integrateExpr`'s `Expr` inputs reach
   it only through an embedding `Expr → ExprK ℚ(i)` that preserves `eval` and `Defined`. That
   embedding is not in this draft. Recommended: add it in A5a, which needs it for `log` arguments
   that are negative or complex at the point.

## The lead's answers (2026-11-18, while the review started)

Recorded as L1–L6, verbatim content of the lead's two messages:

- **L1 (D1):** as recommended, pending the review (a new ADR, 0041).
- **L2 (D2):** the domain is an input of `kbridge`. The existence requirement is **"a domain exists
  for each case the ADR claims to cover"**, not for every expression: the four entries already
  have one (`negDom`), and the κ rule rightly excludes `log(−1)`. If cheap, state the condition
  under which a domain exists (the needed germs' `ℤ`-span meets `2πiℤ` trivially), so A5a knows
  what `kbridge` can host. **Done in the v1.1 addendum** (`exists_domain_iff`, proved).
- **L3 (D3):** Part III stays scope only; A5a drafts its own statement.
- **L4 (D4):** as recommended (`hv` a hypothesis), pending the review.
- **L5 (D5):** ADR 0037's expression corollary is recorded as open, after A5a.
- **L6 (D6):** the `Expr → ExprK` embedding is added in A5a.

## Addendum v1.1: when a domain exists (L2)

Added after the review of `08318b0b` started, so it is **not** in the reviewed draft. Lean text in
Appendix B (appended to `DraftA4.lean` and `TestsA4.lean`). No definition is added or changed.

- `expAn_eq_one_iff` (**the kernel of `expAn`**): for an analytic germ `a`,
  `expAn z₀ a = 1 ↔ ∃ n : ℤ, a = (n·2πi : ℂ)` as a constant germ. Helper:
  `const_of_exp_const'`, ADR 0040's `const_of_exp_const` at any complex point.
- `exists_domain_iff` (**the condition**): for any set `S` of analytic germs at `z₀`,
  `(∃ D : ExpDomain z₀, S ⊆ D.A) ↔ ∀ n : ℤ, (n·2πi) ∈ AddSubgroup.closure S → n = 0`. The span
  `AddSubgroup.closure S` is then the least such domain.
- **What A5a gets from it:** `kbridge` hosts an expression with chosen branches `L` at `z₀` iff
  the set `S` of its `exp` arguments' germs and chosen logarithms' germs (exactly the germs
  `hexp`/`hlogA` require in `D.A`) has a `ℤ`-span containing no nonzero multiple of `2πi`. The
  check is per case, as L2 says: A5a states it for the cases it claims.
- **Tests** (`TestsA4.lean`): `negGens_cond` (positive: the four entries' generators meet the
  condition, from `negDom`), `iPi_cond_fails` (negative: `{iπ}` fails it at `n = 1`, so no domain
  contains `iπ`; the κ rule through the iff), `expAn_kernel_controls` (`2πi` is in the kernel,
  `iπ` is not).

## Draft v2 (2026-11-18): the review's fixes (the lead's brief)

The review of v1 (`08318b0b`): `notes/reviews/2026-11-18-adr41.md` (REPORT.md copied verbatim, with
its provenance check). The lead signed off A4's definitions and statements (D-F, D-K, A4-K, A4-N),
and directed:

| finding | resolution (v2) |
|---|---|
| **H-1** (Part III: A5b depends on A7) | Part III corrected: A5b depends on A5a **and** A7's G0, Hyp, HypB and HypK statements; order A5a → A7 (those families) → A5b → A6; A5b re-estimated as the composition layer only (300–600 calibrated); every entry point with `integral` answers named (`integrateExpr`, `routeExpr` via `.base`, `routeExpr2`–`routeExpr5`, `routeTrig`, `routeTrig3`); the `tan(qz/2)` pullback's excluded points `cos(qz₀/2) = 0` recorded, with the second chart (`u = e^{iqz}`) or A6 to cover them. |
| **M-1** (domain existence beyond `eNeg γ`) | (a) The general negative-radicand domain lemma stated as **A4-NG, an A5b prerequisite** (Part III, A5b): `closure {iqX, ℓ/d}`, the `A ≡ −1` exclusion. What `toTrig`/`routeTrig3` do on `A ≡ −1` inputs is recorded and `#guard`ed: `toTrig` accepts `(−1)^{1/2}·cos x` with `aT = −1`, and `routeTrig3`'s verdict is `none` for every producer (a non-routable report). (b) Summary 4 corrected ("for which a domain exists"). (c) `cSDom` via `cbridge` recorded as A5a's non-vacuity source (Part III, A5a (iv); item 10). |
| **L-1** (equivalent mutants) | X1–X7 added to the spec; X4 (and X3, X6) recorded as argued-equivalent, caught by shape (item 8). The other-branch corollary proved for **every** branch: `negRad_not_elementary_branch` (`ℓ + 2πik`), from `IsElementaryGerm.const_mul` (closure under constant multiples, which covers negation; no such lemma existed, so it is new). |
| **L-2** (A5a notes) | Part III, A5a: (i) excluded points, (ii) branches per argument, (iii) two layers of branch choice, (iv) the `Expr → ExprK` embedding's own estimate (A5a′, 160–300 calibrated). |
| **L-3** (small points) | Failure-site rows: branch dependence (`negRad_not_elementary_branch`), `γ ∈ ℤ`. The `γ ∈ ℤ` row tested: `eNeg_one_toTrig` (kernel), `eNeg_one_verdict` (every producer), and a `#guard` for `γ = 1, −1, 2`. X1–X7 carried to the A4a library spec. |
| **L-4** (`ofClosure`) | Adopted: **D-F3** `ExpDomain.ofClosure` (with the exact condition of `exists_domain_iff`), `ofClosure_cond_of_const` (the instances' "no nonzero constant" form), `negDom_ofClosure` (`negDom`'s domain is `ofClosure`'s, by `rfl`). `negDom`'s text is unchanged. |

**Definition changes in v2:** one new definition, D-F3 (`ExpDomain.ofClosure`), adopted by the
brief (L-4). None of v1's definitions changes: `diff` v1.1 → v2 is additions only (Appendix C). The
test file's v2 helpers `cosK`, `eMinusOne`, `pr0`, `pr20` are test data.

## Context

- **ADR 0040 (built):**
  - `cS`, `Ac`, `Ec_injOn`, `const_of_exp_const`, `real_near`, `σC`, `cval`, `cos_σC`
    (`Risch/Analytic/Complex.lean`);
  - `routeTrig3_notElementary_germ` (A3-T2) and the `ExprK` values-field model
    (`Risch/Analytic/TrigTransfer.lean`);
  - the `ExprK` subterm helpers `selfK`, `subK_*`, `subK_trans` (same file).
- **ADR 0037:** `M z₀`, `mk`, `mk_eq_mk`, `mk_add`, `mk_mul`, `mk_neg`, `mk_pow`, `mk_inv`,
  `mk_ne_zero`, `mk_one`, `eq_of_punctured`, `deriv_mk`, `const_deriv`, `IsElementaryGerm`.
- **ADR 0008:** `ExpLog` (D2), `neg_one_not_mem_P`. **ADR 0018/0024:** `ExprK`, `toTrig`,
  `routeTrig3`.
- **Mathlib names used** (all compile in the draft):
  - `AddSubgroup.mem_closure_pair`, `AddSubgroup.closure_le`, `AddSubgroup.subset_closure`;
  - `Real.analyticOnNhd_cos`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`,
    `isPreconnected_univ`;
  - `Real.log_injOn_pos`, `Complex.exp_log`, `Complex.exp_pi_mul_I`, `Complex.ofReal_log`,
    `Complex.slitPlane_ne_zero`, `AnalyticAt.clog`, `AnalyticAt.cexp`, `AnalyticAt.fun_pow`;
  - `Metric.eventually_nhds_iff`.

## Scope

- **In:**
  - D-F1, D-F2, D-K1 and D-K2;
  - A4-K and A4-N, with their tests;
  - the statement check `Test/Adr41Statements.lean`, whose script carries the link check for the
    four entries;
  - Part III (scope only).
- **Out:**
  - Part III's Lean (A5a, A5b, A6, A7);
  - the `Expr → ExprK` embedding (decision 6);
  - ADR 0037's expression corollary (decision 5);
  - kernel proofs of the four `hv`.

## Definitions for sign-off (Lean text: Appendix A)

In `Risch.Analytic`; at build in `Risch/Analytic/Branch.lean`.

- **D-F1** `AnG z₀ : Set (M z₀)`: the germs `mk f` with `f` analytic at `z₀`. `anSub z₀` is the
  same set as an additive subgroup. `expAn z₀ a`: `mk (exp ∘ f)` for a chosen analytic
  representative `f`, and `0` off `AnG`. It is well defined (`expAn_mk`).
- **D-F2** `ExpDomain z₀`: a structure with three fields:
  - `A : AddSubgroup (M z₀)`;
  - `an : ∀ a ∈ A, a ∈ AnG z₀`;
  - `inj : ∀ a ∈ A, expAn z₀ a = 1 → a = 0`.

  From it: `P = {expAn a | a ∈ A}`, `Lg` the chosen preimage in `A` on `P` and `0` off it, and
  `toExpLog : ExpLog (M z₀)`.
- **D-K1** `σZ z₀ : QI →+* M z₀ := (algebraMap ℂ (M z₀)).comp σC` (constants as constant germs).
  At real `r` it agrees with `σI r` (`σI_apply`, ADR 0040).
- **D-K2** `cvalL (L : ExprK QI → ℂ → ℂ) : ExprK QI → ℂ → ℂ`: as `cval`, except that
  `.log a ↦ L a`.
- **A4-N's data** (definitions that the statements of A4-N use):
  - `ellNeg z = Complex.log (1 + cos² z) + π·I`;
  - `negGens r = {iX, ℓ/2}` as germs, and `negDom r` (its closure, with `negDom_inj`);
  - `eNeg γ`, the corpus expression;
  - `LNeg` (every `log` node read as `ellNeg`);
  - `negF γ z = exp(γ·ellNeg z)`.
- **D-F3 (v2, review L-4, adopted by the lead's brief)** `ExpDomain.ofClosure z₀ S hS h`: the
  domain `AddSubgroup.closure S` for a set `S` of analytic germs (`hS`) whose span meets `2πiℤ` only
  in `0` (`h`, the condition of `exists_domain_iff`). `ofClosure_cond_of_const` reduces `h` to "the
  span contains no nonzero constant germ", the argument every instance makes. `negDom r`'s domain
  is `ofClosure` of `negGens r` (`negDom_ofClosure`, by `rfl`); `negDom` itself is unchanged.
- `GoodL` is a proof helper only, as A3e's `GoodAt`. There is **no new `instance`**.

Sanity tests (Appendix A, proved):

| test | what it shows | fails if |
|---|---|---|
| `cSDom`, `cSDom_E` | ADR 0040's `cS r` is a domain, with the same `E` | the definition excluded A3's structure |
| `cvalL_principal` | `cval` is `cvalL` with principal branches | `cvalL` misread a node (K4 makes `log` principal, which the A4-N value refutes) |
| `not_inj_twoPiI`, `no_domain_iPi` (neg. 1) | no domain contains `2πi` or `iπ`, so `log(−1)` is undefined under any branch choice | `ExpDomain` dropped injectivity (K2) |
| `negDom_not_real` (neg. 2) | no domain contains both `ℓ/2` and `log(1 + cos²)` | a fixed domain containing the real model could host the entries |
| `negDom_inj` | `ℤ·iX + ℤ·ℓ/2` is a domain at every real `r` | the domain contained `iπ` (N3) |
| `negF_half_sq` | the value at 192 squares to the radicand `−1 − cos² t` | the branch were not a square root of the radicand |
| `eNeg_192`…`eNeg_211`, `#guard` on `toTrig` | the four definitions are the guarded corpus entries, accepted by `toTrig` | `eNeg` drifted from the corpus |

## Statements for sign-off (Appendix A)

| id | name | statement (short) | status |
|---|---|---|---|
| D-F2 | `ExpDomain.toExpLog` | a domain gives an `ExpLog` | proved (definition with proofs) |
| D-F2′ | `ExpDomain.injOn`, `ExpDomain.Lg_E`, `ExpDomain.Lg_mk` | `E` injective on `A`; `Lg ∘ E = id` on `A`; `exp ∘ ℓ ∈ P` with `Lg = ℓ` when `mk ℓ ∈ A` | proved |
| A4-K | `kbridge` | for `z₀`, `L`, `D`, `e`: given `hL` (each `log a` node: `L a` analytic at `z₀` and `exp (L a) = cvalL L a` near `z₀`), `hnz` (each `nonzero a` condition: `cvalL L a z₀ ≠ 0`), `hexp` (each `exp a` node: the germ of `cvalL L a` is in `D.A`) and `hlogA` (each `log a` node: the germ of `L a` is in `D.A`) → `e.Defined (σZ z₀) D.toExpLog (X z₀)` ∧ `∃ hF`, `e.eval … = mk (cvalL L e)` | proved |
| A4-N0 | `negDom_inj` | `exp` injective on `closure (negGens r)` at every real `r` | proved |
| A4-N1 | `eNeg_defined_eval` | `2γ ∈ ℤ` → `eNeg γ` is defined in `(σZ r, (negDom r).toExpLog)` at `X r`, value the germ of `negF γ` | proved |
| A4-N | `negRad_not_elementary` | `2γ ∈ ℤ`, `(routeTrig3 pr pr2 (eNeg γ)).verdict = some false` → `∀ r : ℝ`, `∃ hF`, no elementary germ `g` with `g′ = mk (negF γ)` | proved (from A4-N1 and A3-T2) |
| A4-Nb (v2, L-1) | `negRad_not_elementary_branch` | as A4-N, for every branch `ℓ + 2πik` (`k ∈ ℤ`): no elementary germ antiderivative of `exp(γ·(ℓ + 2πik))` | proved (from A4-N; `IsElementaryGerm.const_mul`) |
| D-F3′ (v2, L-4) | `exists_domain_iff` (v1.1), `ofClosure_cond_of_const` | a set of analytic germs lies in a domain iff its span meets `2πiℤ` only in `0`; no nonzero constant in the span suffices | proved |

## Part III: the analytic meaning of the routers' `integral` answers (scope)

**What the answers say today.** Each is formal:

- `integrateExpr`'s `integral` reads `HasElementaryIntegral L (e.eval S X)` in every structure in
  which `e` is defined (`ExprResult.Holds`, ADR 0008). It is existential.
- `routeExpr2`–`routeExpr5`'s readings (`g0Reads`, `subReads`, `hypReads`, `hypBReads`, the
  `HypK`, `G0X` and `G0F` readings) assert the existence of a model of the route's curve, with an
  explicit antiderivative in the curve's function field.
- `routeTrig3`'s reading (`trueReads3`) is in the scaled structure at `t = tan(qx/2)`.

None of them names a function.

**The pointwise meaning (the spike's recommendation).** At a point `z₀` where the run's
conditions hold, every choice of local branches gives an explicit antiderivative germ. Branches are
logarithms here, and also roots of the curve's equation for the algebraic routes.

- **A5a (`integrateExpr`, the transcendental case).**
  - *Ingredients, all in the library:*
    - `repOf_sound` gives the differential hom `φ : Lvl → M z₀` in any structure where `e` is
      defined (as A3-T1 uses).
    - `checkTowerIntegral_sound_gen` gives `φ f = (φ v)′ + Σ cᵢ·(φ uᵢ)′/(φ uᵢ) + Σ_{rs} Σ_{α}
      α·(S_rs(α))′/S_rs(α)` for any differential hom.
    - `kbridge` with a branch choice supplies the structure.
  - *Statement shape.* For every branch choice `L` making `e` defined (A4-K's hypotheses), and
    every choice of analytic logarithms `ℓᵢ` of `φ uᵢ` and `λ_{rs,α}` of `S_rs(α)` at `z₀` (where
    those germs are analytic and nonzero at `z₀`), the germ
    `g = φ v + Σ cᵢ·ℓᵢ + Σ α·λ_{rs,α}` satisfies `g′ = mk (cvalL L e)`.
  - *The certified conditions.* They are A4-K's (for `e`) plus the nonvanishing at `z₀` of the
    certificate's log arguments. The certificate can make the latter computable: its `uᵢ` are
    tower elements whose values are rational in the generators' readings. Whether to check them
    by intervals (ADR 0026's layer) or state them as hypotheses is A5a's decision.
  - *Needs:* the `Expr → ExprK` embedding (decision 6), and `logDeriv (mk (exp ∘ ℓ)) = (mk ℓ)′`
    (short).
  - *To state explicitly in A5a's ADR (v2, review L-2):*
    - **(i) Excluded points.** The meaning is silent where some `φ uᵢ` or `S_rs(α)` has a zero or
      pole at `z₀` while `e` is analytic there: a discrete set, which A6 must cross.
    - **(ii) Branches are per argument, not per node.** `L` is keyed by the `log` argument, so
      equal subterms get equal branches (forced by `eval`). "Every choice of local log branches"
      means every choice per argument.
    - **(iii) Two independent layers of branch choice:** `L` for the integrand, and the `ℓᵢ`, `λ`
      for the antiderivative.
    - **(iv) Non-vacuity source (review M-1(c)).** A5a's meaning quantifies over branch choices
      that make `e` defined, so it needs one. At real points where ADR 0026's conditions hold,
      ADR 0040's `cbridge` gives one: `e` is defined in `cS r`, which is the domain `cSDom r`
      (`cSDom_E`), with principal branches (`cvalL_principal`).
  - First guess 150–250 lines (composition), **calibrated 300–500**. **Plus the `Expr → ExprK`
    embedding (decision 6; review L-2(iv)), its own line:** `eval`/`Defined` preservation over
    `Expr`'s constructors, first guess 80–150, calibrated 160–300.
- **A5b (`routeTrig3`, and `routeTrig`): a composition layer on top of A5a and A7 (v2, review
  H-1).**
  - **Dependency.** `routeTrig3` sends `e_t` through `routeExpr3`. Every one of the 83 guarded
    trig `integral` answers comes from an algebraic route (the review's command 7: G0 through
    `routeExpr`'s `g0` 5, Hyp 30, HypB 11, HypK 37), none from a direct `integrateExpr` answer.
    So A5b needs **A5a and A7's G0, Hyp, HypB and HypK statements**; on A5a alone it would cover
    0 of 83.
  - **Entry points with `integral` answers** (every one named, v2, H-1(c)):
    - `integrateExpr` (ADR 0008): A5a;
    - `routeExpr` (the v1 router; `Route/Run.lean` cites ADR 0014, R2, where the review wrote
      ADR 0017), reached through `routeExpr2`'s `.base`: its `g0`, `sub` and `hyp` answers are
      A7's (G0/Sub, Hyp), its `direct` answers A5a's;
    - `routeExpr2` (ADR 0017), `routeExpr3` (ADR 0024), `routeExpr4` (ADR 0028) and `routeExpr5`
      (ADR 0031): A7, one statement per family (G0/Sub, Hyp/HypB/HypK, G0X, G0F), each falling
      back to the earlier router's case;
    - `routeTrig` (ADR 0022, `routeExpr2` on `e_t`) and `routeTrig3` (ADR 0024, `routeExpr3` on
      `e_t`): A5b, composing the above with the pullback.
  - The answer is about `e_t` in `t`. At `z₀` where `cos(qz₀/2) ≠ 0`, `t(z) = tan(q z/2)` is
    analytic. The pullback of the scaled structure along `t` is a germ structure at `z₀` (the
    scaling `w` becomes `t′`).
  - **Excluded points (v2, H-1(d)).** The `tan(qz/2)` chart excludes the points with
    `cos(qz₀/2) = 0`. These are real points where the integrand is often analytic (e.g. `x = π`
    for `1/(2 + cos x)`). A5b either reads there in a second chart (`u = e^{iqz}`, which never
    vanishes, or `cot(qz/2)`), or leaves them to A6; A5b's ADR decides, and states the excluded
    set either way.
  - Statement shape: every branch choice (for which a domain exists) for `e_t`'s logs and curve
    branches at `t(z₀)` gives, composed with `t`, an antiderivative germ of `e`'s value at `z₀`.
  - **Prerequisite (v2, review M-1(a)): the general negative-radicand domain lemma.** Stated here
    as a goal for A5b (not in A4a, which is a port of the signed-off draft):

    > *Goal (A4-NG).* For `e` with `toTrig e ≠ none`, radicand `A` (`radicandK e = some A`), and
    > real `r` with `A` real near `r`, `A(r) < 0`, **and `A` not identically `−1` near `r`**, let
    > `q` be `chooseQ`'s and `d` the lcm of the denominators of `e`'s radical exponents, and
    > `ℓ = log(−A) + iπ` near `r`. Then `S = {iqX, ℓ/d}` satisfies `exists_domain_iff`'s
    > condition, and `e` is defined in `ExpDomain.ofClosure r S`, with value the germ of
    > `cvalL (fun _ => ℓ) e` (by `kbridge`).

    *Argument (the review's sketch):* every trig node `i·r_j·X` lies in `ℤ·iqX` (`r_j/q ∈ ℤ`), every
    `γℓ` in `ℤ·ℓ/d`. A constant `m·iqX + n·ℓ/d` has imaginary part `mqt + nπ/d` on ℝ, so `m = 0`;
    its real part `n·log|A(t)|/d` forces `n = 0` when `A` is not locally constant, or is a
    constant with `|A| ≠ 1`. **The exception is exactly `A ≡ −1`, the κ rule.** `eNeg γ` is the
    instance `q = 1`, `d = 2`, `A = −1 − cos²` (`negDom`).

    **What `toTrig` and `routeTrig3` do on `A ≡ −1` inputs (recorded, v2):** `toTrig` rejects a
    pure constant power (`(−1)^{1/2}`: `toTrig` gives `none`, so `noRoute`), but accepts one with a
    trig factor: `(−1)^{1/2}·cos x` (and `(−cos² − 1 + cos²)^{1/2}`, and `(−1)^{3/2}·cos² x`) with
    radicand `aT = −1`. Then `e_t` contains `log(−1)`; `integrateExpr`'s answer on `e_t` is a
    report that does not route, so `routeExpr`, `routeExpr2` and `routeExpr3` each return it
    without consulting a producer (each tests `routable` first: `Route/Run.lean` `routeExpr`,
    `Run2.lean:148`, `Run3.lean:40`), and **`routeTrig3`'s verdict is `none` for every producer**.
    So no answer needs the excluded case. Machine-checked for `(−1)^{1/2}·cos x`: the `#guard`s in
    `TestsA4.lean` (v2: `aT = −1` and not routable; verdict `none`). The probe for the other two is
    in "Commands run" (v2).
  - First guess for the composition layer only (the pullback lemma `M (t z₀) → M z₀`, a
    differential hom up to `t′`; applying A5a's and A7's statements to `e_t`; the excluded set):
    150–300, **calibrated 300–600**. A4-NG separately: first guess 150–250 (an A3-D analogue
    through `nf`), **calibrated 300–500**. The second chart, if A5b takes it: first guess 100–200,
    calibrated 200–400.
- **A7 (`routeExpr2`–`routeExpr5`'s algebraic routes).**
  - Each reading lives in a curve's function field. A local branch of the curve at `z₀` (an
    analytic `y` with `F(z, y(z)) = 0` near `z₀`, away from branch points and poles) gives a
    differential hom from the function field into `M z₀`. With log branches as in A5a, the route's
    explicit antiderivative becomes a germ.
  - One statement per route family: G0/Sub, Hyp/HypB/HypK, G0X, G0F. **G0, Hyp, HypB and HypK
    first** (A5b needs them, v2, H-1).
  - First guess 400–800 (four route families, composition), **calibrated 800–1,600**. This is
    ADR 0037's A7 ("algebraic steps").
- **A6 (whole intervals, real forms; later, as the brief says).** On a real interval where the
  conditions hold throughout, the pointwise antiderivatives glue only up to the branches' jumps.
  The real forms that remove the jumps (`log|u|`, `arctan` for conjugate pairs of root-sum terms)
  need a certificate of their own. Not estimated here.

**Order (v2, review H-1, the lead's brief):** A5a → A7 (G0, Hyp, HypB, HypK first) → A5b → A6.

## Stages, estimates, stop triggers

Estimates are in Lean lines including tests, and are this session's guesses. **Calibration (as
ADR 0040):** composition proofs cost about 2× a first guess. The 2× is applied to the rows marked
"comp." ADR 0040's A3 came in at the low end of its calibrated estimates (932 lines against
990–1,730).

| stage | content | done in the draft | first guess | calibrated |
|---|---|---|---|---|
| A4a | port D-F, D-K, A4-K and A4-N, with v1.1's `exists_domain_iff` and v2's D-F3 and `negRad_not_elementary_branch`, to `Risch/Analytic/Branch.lean` (703 draft lines with v1.1 and v2, all proved); tests `Test/Adr41.lean`; statement check `Test/Adr41Statements.lean` and `scripts/test_adr41_statements.py` (negative controls, plus the link check of the four copied corpus lines); lemma-map rows; mutation spec re-targeted at the library (harness rule 10) | everything but the statement check and its script | 300–450 new (statement check, script) | 300–450 (no comp.) |
| A5a | Part III (scope; its own ADR) | — | 150–250 (comp.) | 300–500 |
| A5a′ | the `Expr → ExprK` embedding (decision 6; v2, L-2(iv)) | — | 80–150 (comp.) | 160–300 |
| A7 | Part III (scope; G0, Hyp, HypB, HypK first) | — | 400–800 (comp.) | 800–1,600 |
| A5b | Part III (scope): the composition layer only, on A5a and A7 (v2, H-1(b)) | — | 150–300 (comp.) | 300–600 |
| A4-NG | the general negative-radicand domain lemma, A5b's prerequisite (v2, M-1(a)) | — | 150–250 (comp.) | 300–500 |
| A5b′ | the second chart at `cos(qz₀/2) = 0`, if A5b takes it (else A6) | — | 100–200 (comp.) | 200–400 |
| A6 | Part III (scope) | — | not estimated | — |

Timebox for A4a: 1 day. Past it, stop and report.

Stop triggers (stop and report to the lead):

- **A4-S1:** the port needs a change to a signed-off definition (ADR 0040's D-C1 to D-C4,
  `ExpLog`, `ExprK.Defined`) or statement (A3-T2).
- **A4-S2:** a definition here must change at build (D-F1, D-F2, D-K1, D-K2, or A4-N's data).
- **A4-S3:** `Test/Adr41.lean` or `Test/Adr41Statements.lean` exceeds `run_tests.py`'s default
  300 s or the 6,144 MB parallel cap. The draft and tests together took 3.82 s and 4.0 GB.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

There is no new checker or stage; the statements are meanings.

| statement | input | kind |
|---|---|---|
| `kbridge` | `e` | problem data |
| `kbridge` | `z₀`, `L`, `D` | **quantified**: the statement holds for every point, every branch choice and every domain meeting the hypotheses; none is supplied by a producer |
| `negRad_not_elementary` | `γ`, `r` | quantified (`2γ ∈ ℤ`; every real point) |
| `negRad_not_elementary` | `pr`, `pr2` | untrusted producers; A3-T2 holds for any producers (ADR 0040) |
| D-F1, D-F2 | the representative `f` (`expAn`), the preimage (`Lg`) | chosen inside the definitions; unique by `expAn_mk` and `injOn` |

Nothing a producer supplies is cited as a sub-problem.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p`, zero derivation | not applicable (`M z₀`, ADR 0037) | — |
| `z₀` not real | `kbridge` holds at every `z₀ ∈ ℂ`; `negDom` is stated at real `r` | statements |
| `D.A = ⊥` (the trivial domain) | `kbridge` applies exactly when every `exp` argument's germ and every chosen log is `0`; true for rational `e` | `kbridge`'s hypotheses |
| a domain containing `2πi` or `iπ` | impossible | `not_inj_twoPiI`, `no_domain_iPi` (proved) |
| a branch that is not a logarithm (`exp (L a) ≠ cvalL L a`) | `kbridge` does not apply (hypothesis `hL`); mutant K5 drops it | mutant K5 |
| the principal branch at a negative radicand | `Complex.log` of `−1 − cos² t` is not analytic at real `t` (the slit), so the principal choice fails `hL`; `ℓ` is the branch that works | `eNeg_defined_eval` uses `ellNeg`; mutant K4 |
| a fixed domain containing the real model | cannot host the entries | `negDom_not_real` (proved) |
| `γ ∉ ½ℤ` (e.g. `1/3`) | `γ·ℓ ∉ ℤ·ℓ/2`, so `kbridge`'s `hexp` fails in `negDom`; `negRad_not_elementary` asks `2γ ∈ ℤ` | mutant N4 |
| `γ ∈ ℤ` | `eNeg γ` is defined (`2γ ∈ ℤ`), but `radNodeK?` rejects integer exponents, so `routeTrig3` gives no verdict and `hv` is false | v2 (L-3): `eNeg_one_toTrig` (kernel), `eNeg_one_verdict` (`none` for every producer), `#guard` for `γ = 1, −1, 2` |
| `A ≡ −1` (the κ rule; M-1) | `toTrig` accepts `(−1)^{1/2}·cos x` with `aT = −1`; `routeTrig3` answers a non-routable report, verdict `none` for every producer | v2: `#guard`s on `eMinusOne` |
| another branch `ℓ + 2πik` | the same conclusion (`exp(2πikγ)·negF γ`) | v2 (L-1): `negRad_not_elementary_branch` |
| `cos r = 0` (`r = π/2`) | `negDom_inj` and `eNeg_defined_eval` hold at every real `r`; `1 + cos² r = 1` | statements (every `r`) |
| `e` undefined in `D` | `kbridge`'s hypotheses fail; nothing is claimed | statement |
| inputs beyond the call site | `kbridge`: any `ExprK ℚ(i)`, not only `toTrig`'s class | statement |

### 3. Honest-input controls

There is no reject exit. Positive controls:

- `cSDom` and `negDom` are domains;
- `eNeg_defined_eval` holds at every real `r`;
- `negF_half_sq` holds;
- `toTrig` accepts the four entries (`#guard`);
- `cvalL_principal` holds.

Beside negative control 2 (`log(1 + cos²)` together with `ℓ/2`), its honest neighbour, `ℓ/2`
alone, is in a domain (`negDom_inj`).

### 4. No unstated signatures

Every A4 statement is in Appendix A, proved. Part III is scope: its statement shapes are in prose
and are not for sign-off here (decision 3).

### 5. Path coverage

- **Trig, negative radicand:**
  1. `routeTrig3` answers `notElementary` (`hv`).
  2. A3-T2 (`routeTrig3_notElementary_germ`) applies in `(σZ r, (negDom r).toExpLog)`.
  3. `hdef` comes from `eNeg_defined_eval` (`kbridge`).
  4. The conclusion is A4-N.

  The end-to-end run is `#guard`-only (stand-in S-1, as ADR 0040).
- **General `ExprK`:** a `toTrig`-accepted `e` with positive radicands goes through ADR 0040's
  A3-D. Any `e` with a branch choice and a domain goes through `kbridge`. Where no domain contains
  the needed germs (the κ rule), the integrand is undefined under that choice
  (`no_domain_iPi`'s case).

### 6. Stand-ins

- **S-1 (as ADR 0040):** A4-N's `hv` is a hypothesis. The runs are `Test/RouteNorm03.lean`'s
  `#guard`s (192, 206, 211) and `Test/RouteNorm02.lean`'s (197), each with two forgeries returning
  the report. Re-run when a kernel-feasible route exists.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the negative-radicand entries have no function-level reading (ADR 0040 H-1) | `negDom_inj`, `eNeg_defined_eval`, `negRad_not_elementary` |
| the per-expression structure is not an exp/log structure (a law fails) | `ExpDomain.toExpLog`, `ExpDomain.injOn`, `ExpDomain.Lg_E` |
| `E` is not injective on the per-expression group (`2πi` enters) | `negDom_inj`, `not_inj_twoPiI` |
| `log(−1)` is defined under some branch choice (the κ rule) | `no_domain_iPi` |
| a fixed domain containing the real model hosts the entries (contradicting ADR 0040 H-1) | `negDom_not_real` |
| a chosen branch is not a logarithm, so the value is not the honest function | `kbridge`, `ExpDomain.Lg_mk` |
| the value is not a branch of the radicand's power | `negF_half_sq`, `eNeg_defined_eval` |
| the trig transfer needs `hgen` in the germ field | `negRad_not_elementary` (through ADR 0040's `routeTrig3_notElementary_germ`) |
| the constants are misread (`σZ`) | `σZ_const`, `kbridge` |
| `cval` is not the principal case of `cvalL` | `cvalL_principal` |
| A4-N's `eNeg` is not the guarded entries | `eNeg_192`, `eNeg_197`, `eNeg_206`, `eNeg_211` |
| no structure hosts the entries (item 10) | `negDom_inj`, `eNeg_defined_eval` |
| no domain exists for a case the ADR claims to cover, or the existence condition is wrong (L2, v1.1) | `exists_domain_iff`, `expAn_eq_one_iff`, `negGens_cond`, `iPi_cond_fails` |
| the meaning depends on the branch choice (v2, review L-3) | `negRad_not_elementary_branch`, `IsElementaryGerm.const_mul` |
| `hv` holds for `γ ∈ ℤ`, where no domain argument was given (v2, L-3) | `eNeg_one_toTrig`, `eNeg_one_verdict` |
| a domain instance's injectivity argument is repeated and drifts (v2, L-4) | `ExpDomain.ofClosure`, `ofClosure_cond_of_const`, `negDom_ofClosure` |
| ADR 0040's `cS` is not covered by the new definition | `cSDom`, `cSDom_E` |
| the `integral` answers have no function-level meaning (Part III) | **plan, not yet excluded:** A5a, A5b, A7 (scope); the structures they will use: `kbridge`, `ExpDomain.toExpLog` |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness, `--strict-listings`)

The spec is `~/scratch/adr41/lean/mutants-a4.json` (in the repo beside the draft): the draft and
the tests, with 10 `prop_mutants` and no listings. The harness is `origin/main`'s
`scripts/mutate_common.py` (`589f8398`, rule 10 included), copied to
`~/scratch/adr41/lean/mutate_common_main.py`. The test file has no `import` line. The only `#guard`
is the `toTrig` acceptance check, so the proofs-on table is the evidence.

Command (from `~/scratch/adr41/lean`): `nice -n 19 python3 mutate_common_main.py mutants-a4.json --root ~/scratch/wt-adr40b --strict-listings`. Output:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
K1 expAn is exp(2a): 0 #guard failures, 1 other errors -> caught (proofs on)
K2 ExpDomain without injectivity: 0 #guard failures, 4 other errors -> caught (proofs on)
K3 ExpDomain without analyticity: 0 #guard failures, 11 other errors -> caught (proofs on)
K4 cvalL reads log by the principal branch: 0 #guard failures, 4 other errors -> caught (proofs on)
K5 kbridge: branch analytic only (not a logarithm): 0 #guard failures, 6 other errors -> caught (proofs on)
K6 sigmaZ reads i as -I: 0 #guard failures, 1 other errors -> caught (proofs on)
N1 ell without i pi (a real log of 1 + cos^2): 0 #guard failures, 5 other errors -> caught (proofs on)
N2 domain generated by ell, not ell/2: 0 #guard failures, 3 other errors -> caught (proofs on)
N3 domain also contains i pi: 0 #guard failures, 5 other errors -> caught (proofs on)
N4 any rational exponent: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 10 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

**No survivor, so none is listed.** Where each mutant breaks: each was compiled separately from the
same text (`~/scratch/adr41/lean/mutsites/run.py`, output `sites.out`), and the errors were mapped to
their declarations.

- **K1** (`expAn` is `exp(2a)`): `expAn_mk`, by meaning (the reading is not `exp ∘ f`).
- **K2** (`ExpDomain` without injectivity): `injOn`, by meaning (`E` injective needs it), and
  `no_domain_iPi`, by meaning. `cSDom` and `negDom` break by shape only (the field is gone).
- **K3** (`ExpDomain` without analyticity): `toExpLog`'s laws and `injOn`, by meaning (`exp` of a
  non-analytic germ is `0`). `cSDom` and `negDom` break by shape.
- **K4** (`cvalL` reads `log` by the principal branch):
  - `kbridge`, by meaning (`Lg` gives the chosen branch, not the principal one);
  - `eNeg_defined_eval`, by meaning (the principal log of `−1 − cos² t` is not `ℓ`);
  - `cvalL_principal`, by proof shape only (the statement stays true under K4).
- **K5** (`kbridge`'s branch only analytic, not a logarithm): `kbridge`, by meaning (the argument's
  germ must be `exp` of the branch to lie in `P`); `eNeg_defined_eval` by shape.
- **K6** (`σZ` reads `i` as `−I`): `kbridge`, by meaning (a constant's value disagrees with
  `cvalL`'s `σC`).
- **N1** (`ℓ` without `iπ`): `eNeg_defined_eval`, by meaning (`exp(log(1 + cos²)) ≠ −1 − cos²`), and
  `negF_half_sq`, by meaning. Its errors in `ellNeg_analytic`, `negDom_inj` and `negDom_not_real` are
  proof shape.
- **N2** (the domain generated by `ℓ`, not `ℓ/2`): `eNeg_defined_eval`, by meaning (`ℓ/2 ∉ ℤ·ℓ`
  for `γ = 1/2`). Its errors in `negDom` and `negDom_inj` are proof shape (`mem_closure_pair`).
- **N3** (`iπ` added to the domain): `negDom`'s injectivity, by meaning (`2πi` enters). The error
  lines are attributed to `cos_sq_not_const`, `negDom` and `eNeg_defined_eval`, because the inserted
  line shifts them: the proof of `negDom_inj` uses `mem_closure_pair` on a two-element set.
- **N4** (any rational `γ`): `negRad_not_elementary`, **by proof shape only** (the proof uses
  `hγ`). By meaning the mutated statement is unproved but not shown false: for `γ = 1/3`,
  `kbridge`'s `hexp` fails in `negDom`, but another domain might host it, and `routeTrig3`'s verdict
  on such `γ` is not guarded.
- The proofs-on caveat of ADR 0037 applies: a compile failure is weaker evidence than a `#guard`.

**v2 (review L-1, L-3): the review's X1–X7 added to the spec.** The same command on the v2 draft
and tests (`mut2.out`):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
BASE (proofs on): 0 #guard failures, 0 other errors
K1 expAn is exp(2a): 0 #guard failures, 1 other errors -> caught (proofs on)
K2 ExpDomain without injectivity: 0 #guard failures, 10 other errors -> caught (proofs on)
K3 ExpDomain without analyticity: 0 #guard failures, 14 other errors -> caught (proofs on)
K4 cvalL reads log by the principal branch: 0 #guard failures, 4 other errors -> caught (proofs on)
K5 kbridge: branch analytic only (not a logarithm): 0 #guard failures, 6 other errors -> caught (proofs on)
K6 sigmaZ reads i as -I: 0 #guard failures, 1 other errors -> caught (proofs on)
N1 ell without i pi (a real log of 1 + cos^2): 0 #guard failures, 5 other errors -> caught (proofs on)
N2 domain generated by ell, not ell/2: 0 #guard failures, 5 other errors -> caught (proofs on)
N3 domain also contains i pi: 0 #guard failures, 8 other errors -> caught (proofs on)
N4 any rational exponent: 0 #guard failures, 3 other errors -> caught (proofs on)
X1 (review) domain generator 2iX instead of iX: 0 #guard failures, 3 other errors -> caught (proofs on)
X2 (review) domain generator ell/3 instead of ell/2: 0 #guard failures, 5 other errors -> caught (proofs on)
X3 (review) finer domain generator ell/4 (argued equivalent by meaning: still a domain hosting the entries; caught by proof shape): 0 #guard failures, 5 other errors -> caught (proofs on)
X4 (review) the other branch ell = log(1+cos^2) - i pi (argued equivalent by meaning: negRad_not_elementary_branch at k = -1; caught by proof shape): 0 #guard failures, 5 other errors -> caught (proofs on)
X5 (review) branch = principal log of the radicand: 0 #guard failures, 5 other errors -> caught (proofs on)
X6 (review) ExpDomain inj only at constants (argued equivalent by meaning: expAn_eq_one_iff; caught by proof shape): 0 #guard failures, 7 other errors -> caught (proofs on)
X7 (review) kbridge hlogA dropped: 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 17 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []
exit 0
```

17 caught, no listing (with `--strict-listings`, a caught mutant cannot be listed). Notes for
X1–X7 (the review's, checked):

- **X1** (`2iX`) and **X2** (`ℓ/3`): by meaning, at `eNeg_defined_eval` (`iX ∉ ℤ·2iX`,
  `ℓ/2 ∉ ℤ·ℓ/3`).
- **X3** (`ℓ/4`): **argued equivalent by meaning** (still a domain hosting the entries); caught
  by proof shape only.
- **X4** (the other branch `log(1 + cos²) − iπ`): **argued equivalent by meaning, recorded as such
  (the lead's brief, L-1)**: v2's `negRad_not_elementary_branch` at `k = −1` proves the conclusion
  for that branch. Caught by proof shape only.
- **X5** (principal `log` of the radicand): by meaning, at `ellNeg_analytic` (not analytic on the
  slit).
- **X6** (`inj` only at constants): **argued equivalent by meaning** (`expAn_eq_one_iff`: `exp a = 1`
  forces `a` constant); caught by proof shape only.
- **X7** (`kbridge` without `hlogA`): by meaning, at `kbridge`'s `log` case.

Of the 17, by proof shape only: N4, X3, X4, X6 (the last three argued equivalent). The A4a library
spec carries all 17 forward (re-targeted at the library, harness rule 10).

### 9. Corpus reach

There is no reach claim: no answer changes.

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| `kbridge` | points, branches, domains | `negDom` at every real `r` (`eNeg_defined_eval`), and `cSDom` |
| A4-N | trig runs answering `notElementary` on `eNeg γ`, real `r` | the four entries' `#guard`s (S-1); `eNeg_defined_eval` gives the structure at every real `r` |
| `ExpDomain` | — | `cSDom`, `negDom` (constructed, proved) |
| a domain for a covered case (L2, v1.1) | sets of analytic germs | `exists_domain_iff` (the condition); `negGens_cond` meets it, `iPi_cond_fails` does not |
| A5a's meaning (Part III; v2, M-1(c)) | branch choices making `e` defined | ADR 0040's `cbridge` at real points under ADR 0026's conditions: `cS r` = `cSDom r`, principal branches (`cvalL_principal`) |

Each has a failure-site row.

### 11. Routing conservativity

Not applicable: no routing change.

### 12. Negative controls are non-vacuous

- **Control 1 (`no_domain_iPi`):** `iπ` is the constant nearest to the domain. It is the logarithm
  that `log(−1)` would need, and its double, `2πi`, breaks injectivity
  (`not_inj_twoPiI`, a true statement, proved).
- **Control 2 (`negDom_not_real`):** it adds to the honest domain's generator `ℓ/2` exactly one
  germ, the real logarithm `log(1 + cos²)` that every fixed domain containing the real model has.
  The pair forces `iπ`.
- **Mutants:** K2 (no injectivity) and N3 (`iπ` added) are the forgery side: each is a near-honest
  domain in which `log(−1)` becomes definable.

### 13. Implementations of a level's questions

Not applicable: no new implementations.

### 14. Statement check in ci.yml

`Test/Adr41Statements.lean` will contain verbatim copies with `type_of%` and `#same_binders`, and
body pins of D-F1, D-F2, D-K1, D-K2 and A4-N's data. Its script, `scripts/test_adr41_statements.py`,
has negative-control rows and the link check of the four copied corpus lines. It joins `ci.yml`'s
statement step in the merge that adds it to `fullsuite.sh` (A4a).

## Build log (A4a, 2026-11-18; branch `adr41-a4-build`, worktree `~/scratch/wt-adr41b`)

Started from `main` at `85da2323` (this ADR, signed off as v2), with `.lake/build` copied from
`~/scratch/wt-adr40b` (CLAUDE.md rule 13; rebuild 139.87 s, then 6.22 s with `Branch` added).

| step | commit | result |
|---|---|---|
| port | `96a9f7f4` | `Risch/Analytic/Branch.lean` (711 lines): the draft v2 text with v1.1 and v2, **body identical** (`diff` from the first section on prints nothing; only the module docstring's title and a v1.1/v2 paragraph changed). `Test/Adr41.lean` (217 lines): the tests, with a narrow import and `noncomputable section` (the draft's tests ran inside the draft's). `lake build Risch` passed; `check_imports.py` passed (764 files). 17 axiom lines, all `[propext, Classical.choice, Quot.sound]`; the four `#guard`s pass. |
| statement check | `3ff732cf` | `Test/Adr41Statements.lean` (204 lines): 11 statements verbatim (`ExpDomain.injOn`, `Lg_E`, `Lg_mk`, `kbridge`, `negDom_inj`, `eNeg_defined_eval`, `negRad_not_elementary`, `negRad_not_elementary_branch`, `expAn_eq_one_iff`, `exists_domain_iff`, `ofClosure_cond_of_const`), each with `type_of%` `rfl` and `#same_binders`; body pins of D-F1–D-F3, D-K1–D-K2 and A4-N's data. `scripts/test_adr41_statements.py` (249 lines): `Adr41Statements negative control passed (2 positive, 19 negative controls; corpus link check passed, 3 negative controls)`, 52.17 s, exit 0. Each control was compiled once more to read its first error (rule 12): all 19 fail on a type error (or `binders differ`, for the binder-kind control) at the perturbed text. In the first version, three "without a hypothesis" controls failed on `Unknown identifier` in the proof term, which says nothing about the statement. They now drop the argument from the proof too, so they fail on the library lemma's type. The `negGens` pattern also had Python's `}}` escape in it, so it would not have matched; it was fixed before the script's first run. The link check: the helpers are full lines of both `RouteNorm02` and `RouteNorm03`, and each entry's line is a full line in its `:NNN:` section (197 in `RouteNorm02`; 192, 206 and 211 in `RouteNorm03`). The script names no documentation path, so the tripwire passes. **Trust base (reported):** the new script, plus one line each in `scripts/fullsuite.sh` and `.github/workflows/ci.yml`'s statement step (checklist item 14), in the same merge. |
| lemma map | `0d393e05` | rows RISCH-0041-1..4 (`proved`). `check_lemma_map.py`: `passed (273 proved rows, 24 superseded rows, 22 headlines checked, 554 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`. The first run asked for `Lg_mk` and `ofClosure_cond_of_const` to be named in a row, and they were added. |
| mutation (library) | `ae5c3b71` | `notes/decisions/0041-mutants.json`: draft `../../Risch/Analytic/Branch.lean`, tests `../../Test/Adr41.lean` (harness rule 10, narrow import dropped). `main`'s `scripts/mutate_common.py --strict-listings`: `17 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings []`, exit 0; **output identical** to the draft v2 run (item 8). |
| CI self-tests | — | `ci.yml` changed and a CI-reachable script was added, so all four were run: `test_ci_local.sh` (all ok, 266.69 s), `test_docs_only.sh` (all ok; its tripwire covered 83 CI scripts, including `test_adr41_statements.py`), `test_gate_merge.sh` (all ok, 102.93 s), `test_preflight.sh` (all ok); each exit 0. |
| timing (A4-S3) | — | Under `flock ~/scratch/ci-local/lock timeout 300`: `Test/Adr41.lean` 2.39 s, 3,938,244 KB; `Test/Adr41Statements.lean` 2.37 s, 3,875,148 KB. Well under the 300 s default and the 6,144 MB cap. **A4-S3 did not fire.** |

**Stop triggers:** A4-S1 did not fire (no signed-off definition or statement of ADR 0040 changed).
A4-S2 did not fire (no definition of this ADR changed at build: the body is identical). A4-S3 did
not fire (above). **Size:** 1,480 lines new: 711 library, 217 tests, 204 statement check, 249
script, 99 spec. The statement check and the script are the part the estimate called new, at 453
lines, against 300–450.

## Commands run (2026-11-18)

All correctness runs: `nice -n 19`, no gate lock; compiled from `~/scratch/wt-adr40b` (ADR 0040's
build, `f1ff365c`; its `Risch` is the code of `main`'s `14f4a914`).

- Reservation: `git worktree add ~/scratch/wt-adr41 -b adr41-a4 origin/main`, then the commit
  adding row 0041 to `RESERVED.md` (and updating row 0040's status). It is merged docs-only under
  `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr41/reserve_merge.sh` (result below).
- `lake env lean ~/scratch/adr41/lean/Chk.lean`: the Mathlib names. `analyticOnNhd_cos` does not
  exist; `Real.analyticOnNhd_cos` does. The names `expG` and `expG_ne_zero` were already taken in
  `Risch.Analytic` (`Gaussian.lean`), so D-F1's exponential is `expAn`.
- `cat DraftA4.lean TestsA4.lean > AllA4.lean; lake env lean AllA4.lean`: exit 0, `3.82 s 4023260
  KB`, **no `sorry` and no warning**. The `#guard` passes. Axioms: all ten printed declarations use
  `[propext, Classical.choice, Quot.sound]` (Summary).
- The mutation run (item 8), exit 0, and the per-mutant compiles (`mutsites/sites.out`).
- `python3 check_failure_sites_main.py notes/decisions/0041-analytic-a4.md --section "7.
  Failure-site table" --draft ~/scratch/adr41/lean/AllA4.lean --root ~/scratch/wt-adr41`
  (`origin/main`'s script): `failure-site check passed (14 rows, …)`, exit 0, every row `ok`.

### v1.1 addendum (2026-11-18, after the review of `08318b0b` started)

- `cat DraftA4.lean TestsA4.lean > AllA4.lean; lake env lean AllA4.lean`: exit 0, `3.90 s 4019656
  KB`, no `sorry`, no warning. All fourteen printed declarations (the ten of v1, plus
  `exists_domain_iff`, `negGens_cond`, `iPi_cond_fails`, `expAn_kernel_controls`) use
  `[propext, Classical.choice, Quot.sound]`.
- Mutation re-run, same spec and command (`mut11.out`): `proofs-on summary: 10 caught, 0 listed
  survivors, 0 unexplained survivors [], 0 stale listings []`, exit 0. It differs from v1's table
  only in error counts: K2 4→8, K3 11→13, N2 3→4, N3 5→7, all of them breakages in the addendum.
- `check_failure_sites_main.py` (same command): `failure-site check passed (15 rows, …)`, exit 0.
- `diff` v1 → v1.1: additions only (Appendix B).

### v2 (2026-11-18, after the review; the lead's brief)

- Provenance: `python3 -I ~/scratch/adr41/prov/prov41.py <the reviewer's transcript>` (output in
  the review note); the copy is byte-identical to REPORT.md (`awk` between the separators, `diff`).
- `cat DraftA4.lean TestsA4.lean > AllA4.lean; lake env lean AllA4.lean`: exit 0, `4.30 s 4058384
  KB`, no `sorry`, no warning, the four `#guard`s pass. All 17 printed declarations use
  `[propext, Classical.choice, Quot.sound]` (counted: 17 of 17 lines).
- Mutation (item 8, v2): 17 caught, `--strict-listings`, exit 0.
- `check_failure_sites_main.py` (same command): `failure-site check passed (18 rows, …)`, exit 0.
- `diff` v1.1 → v2: additions only (`DraftA4.lean` lines 634–703; `TestsA4.lean` 148–189 and
  206–208; `mutants-a4.json` the seven X entries).
- **The `A ≡ −1` probe** (`~/scratch/adr41/probe/Probe.lean`, `Probe2.lean`: `Test/RouteNorm03.lean`'s
  helpers, lines 1–139, then `#eval`s; compiled from `~/scratch/wt-adr40b`, 2.66 s 4.5 GB):

  ```
  eNeg 1 (gamma integer): toTrig false; routeTrig3 (no producers) tag noRoute, verdict none
  eNeg -1 (gamma integer): toTrig false; routeTrig3 (no producers) tag noRoute, verdict none
  (-1)^(1/2): toTrig false; routeTrig3 (no producers) tag noRoute, verdict none
  (-1)^(1/2) * cos: toTrig true; routeTrig3 (no producers) tag base base direct report, verdict none
  (-cos^2 - 1 + cos^2)^(1/2): toTrig true; routeTrig3 (no producers) tag base base direct report, verdict none
  (-2)^(1/2) * cos: toTrig true; routeTrig3 (no producers) tag base base direct report, verdict none
  (-1 - cos^2)^(1/2) [192 shape]: toTrig true; routeTrig3 (no producers) tag base base direct report, verdict none
  ```

  ```
  (-1)^(1/2) * cos: aT==-1 true; toXY true; routable false
  (-cos^2 - 1 + cos^2)^(1/2): aT==-1 true; toXY true; routable false
  (-1)^(3/2) * cos^2: aT==-1 true; toXY true; routable false
  (-2)^(1/2) * cos: aT==-1 false; toXY true; routable false
  192: aT==-1 false; toXY true; routable true
  ```

  `routable false` means no producer is consulted (each router tests it first), so the verdict
  `none` holds for every producer on the three `aT = −1` inputs. (192 is routable: its verdict
  comes from Hyp with the corpus producers, `Test/RouteNorm03.lean`.)

## Appendix A: the Lean draft v1 (`~/scratch/adr41/lean/DraftA4.lean`, `TestsA4.lean`, verbatim; compiled in that order)

### `DraftA4.lean`

```lean
import Risch.Analytic.TrigTransfer

/-!
# ADR 0041 (the analytic model, stage A4), draft v1

* **D-F1** `AnG z₀`, `anSub z₀`: the analytic germs at `z₀ ∈ ℂ` (an additive subgroup of `M z₀`);
  `expAn z₀`: `Complex.exp ∘ ·` on them.
* **D-F2** `ExpDomain z₀`: an additive subgroup `A` of analytic germs on which `expAn` is injective
  (`expAn a = 1 → a = 0`); `ExpDomain.toExpLog`: its exp/log structure (`E = expAn` on `A`,
  `P = E(A)`, `Lg = E⁻¹`), all seven laws proved. ADR 0040's `cS r` is one such domain (`Ac r`);
  the per-expression structures are others.
* **D-K1** `σZ z₀ : ℚ(i) →+* M z₀` (`σC` read as constant germs); **D-K2** `cvalL L`: the complex
  reading of an `ExprK ℚ(i)` with a chosen **local log branch** `L a` for each `log a` node.
* **A4-K** `kbridge` (the `ExprK` bridge): if each chosen branch is a logarithm of its argument's
  reading near `z₀` (`exp (L a) = cvalL L a`), each inverted subterm is nonzero at `z₀`, and a
  domain `D` contains every `exp` argument's and every chosen logarithm's germ, then `e` is defined
  in `(σZ z₀, D.toExpLog)` at `X z₀`, with value the germ of `cvalL L e`.
* **A4-N** `negRad_not_elementary`: the trig route's negative-radicand entries (Rubi 4.2.7: 192,
  197, 206, 211: `(−1 − cos²x)^γ`, `γ ∈ {1/2, 3/2, −1/2, −3/2}`) at every real `r`, in the
  per-expression domain `ℤ·iX + ℤ·ℓ/2` (`ℓ = log(1 + cos² z) + iπ`; `negDom_inj`): with
  `routeTrig3`'s `notElementary` (hypothesis `hv`, `#guard`-checked), no elementary germ at `r` is an
  antiderivative of `exp(γ·(log(1 + cos² z) + iπ))`, the honest branch of `(−1 − cos² z)^γ`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build Risch.M2I Risch.Trig Risch.Route

/-! ## D-F: exp/log structures from domains of analytic germs -/

section Family

variable (z₀ : ℂ)

/-- **D-F1.** The analytic germs at `z₀`. -/
def AnG : Set (M z₀) := {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, a = mk z₀ f hf.meromorphicAt}

/-- **D-F1.** The analytic germs as an additive subgroup. -/
def anSub : AddSubgroup (M z₀) where
  carrier := AnG z₀
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

open Classical in
/-- **D-F1.** `exp` on analytic germs (`0` off them). -/
def expAn (a : M z₀) : M z₀ :=
  if h : a ∈ AnG z₀ then
    mk z₀ (Complex.exp ∘ h.choose) h.choose_spec.choose.cexp.meromorphicAt
  else 0

variable {z₀}

theorem expAn_mk {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    expAn z₀ (mk z₀ f hf.meromorphicAt) = mk z₀ (Complex.exp ∘ f) hf.cexp.meromorphicAt := by
  have hm : mk z₀ f hf.meromorphicAt ∈ AnG z₀ := ⟨f, hf, rfl⟩
  rw [expAn, dite_eq_left hm, mk_eq_mk]
  have := (mk_eq_mk z₀ _ _).1 hm.choose_spec.choose_spec.symm
  filter_upwards [this] with z hz
  exact congrArg Complex.exp hz

theorem expAn_add {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀) :
    expAn z₀ (a + b) = expAn z₀ a * expAn z₀ b := by
  obtain ⟨f, hf, rfl⟩ := ha
  obtain ⟨g, hg, rfl⟩ := hb
  rw [mk_add, expAn_mk (hf.add hg), expAn_mk hf, expAn_mk hg, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp [Complex.exp_add]

theorem expAn_ne_zero {a : M z₀} (ha : a ∈ AnG z₀) : expAn z₀ a ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := ha
  rw [expAn_mk hf]
  exact mk_ne_zero _ hf.cexp (Complex.exp_ne_zero _)

variable (z₀)

/-- **D-F2. A domain for the exponential at `z₀`:** an additive subgroup of analytic germs on
which `exp` is injective. -/
structure ExpDomain where
  A : AddSubgroup (M z₀)
  an : ∀ a ∈ A, a ∈ AnG z₀
  inj : ∀ a ∈ A, expAn z₀ a = 1 → a = 0

variable {z₀}

namespace ExpDomain

variable (D : ExpDomain z₀)

/-- `P = E(A)`. -/
def P : Set (M z₀) := {p | ∃ a ∈ D.A, expAn z₀ a = p}

open Classical in
/-- `Lg`: the logarithm in `A` (unique, `injOn`). -/
def Lg (p : M z₀) : M z₀ := if h : p ∈ D.P then h.choose else 0

theorem injOn {a b : M z₀} (ha : a ∈ D.A) (hb : b ∈ D.A) (h : expAn z₀ a = expAn z₀ b) :
    a = b := by
  have hab : a - b ∈ D.A := D.A.sub_mem ha hb
  have h1 : expAn z₀ (a - b) * expAn z₀ b = expAn z₀ b := by
    rw [← expAn_add (D.an _ hab) (D.an _ hb), sub_add_cancel, h]
  have h2 : expAn z₀ (a - b) = 1 := by
    have hne := expAn_ne_zero (D.an _ hb)
    calc expAn z₀ (a - b) = expAn z₀ (a - b) * expAn z₀ b / expAn z₀ b := by field_simp
      _ = 1 := by rw [h1, div_self hne]
  exact sub_eq_zero.mp (D.inj _ hab h2)

theorem Lg_E {a : M z₀} (ha : a ∈ D.A) : D.Lg (expAn z₀ a) = a := by
  have hp : expAn z₀ a ∈ D.P := ⟨a, ha, rfl⟩
  rw [Lg, dite_eq_left hp]
  exact D.injOn hp.choose_spec.1 ha hp.choose_spec.2

/-- **D-F2. The exp/log structure of a domain** (ADR 0008 D2's seven laws). -/
def toExpLog : ExpLog (M z₀) where
  A := D.A
  P := D.P
  E := expAn z₀
  Lg := D.Lg
  P_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact expAn_ne_zero (D.an _ ha)
  E_mem := fun a ha => ⟨a, ha, rfl⟩
  Lg_mem := by
    intro p hp
    rw [Lg, dite_eq_left hp]
    exact hp.choose_spec.1
  E_add := fun a ha b hb => expAn_add (D.an _ ha) (D.an _ hb)
  E_Lg := by
    intro p hp
    rw [Lg, dite_eq_left hp]
    exact hp.choose_spec.2
  Lg_E := fun a ha => D.Lg_E ha
  deriv_E := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := D.an _ ha
    rw [expAn_mk hf, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.cexp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-- A germ of the form `exp ∘ ℓ` with `mk ℓ ∈ A` is in `P`, with logarithm `mk ℓ`. -/
theorem Lg_mk {ℓ : ℂ → ℂ} (hℓ : AnalyticAt ℂ ℓ z₀) (hA : Risch.Analytic.mk z₀ ℓ hℓ.meromorphicAt ∈ D.A) :
    Risch.Analytic.mk z₀ (Complex.exp ∘ ℓ) hℓ.cexp.meromorphicAt ∈ D.P ∧
      D.Lg (Risch.Analytic.mk z₀ (Complex.exp ∘ ℓ) hℓ.cexp.meromorphicAt) = Risch.Analytic.mk z₀ ℓ hℓ.meromorphicAt := by
  rw [← expAn_mk hℓ]
  exact ⟨⟨_, hA, rfl⟩, D.Lg_E hA⟩

end ExpDomain

end Family

/-! ## Sanity tests of D-F (proved) -/

section FamilyTests

/-- **ADR 0040's `cS r` is a domain:** `Ac r` with `Ec_injOn`; its `E` agrees with `expAn`. -/
def cSDom (r : ℝ) : ExpDomain (r : ℂ) where
  A := Ac r
  an := by rintro _ ⟨f, hf, -, -, -, rfl⟩; exact ⟨f, hf, rfl⟩
  inj := by
    intro a ha h1
    obtain ⟨f, hf, u, hu, hfu, rfl⟩ := ha
    have h0 : (0 : M (r : ℂ)) ∈ Cset r := (Ac r).zero_mem
    apply Ec_injOn ⟨f, hf, u, hu, hfu, rfl⟩ h0
    have : (0 : M (r : ℂ)) = mk (r : ℂ) (fun _ => 0) analyticAt_const.meromorphicAt := rfl
    rw [Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩, ← expAn_mk hf, h1, this,
      Ec_mk analyticAt_const (by rw [← this]; exact h0), mk_one, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp

/-- **Negative control (the obstruction a domain must avoid):** `exp` is not injective on any
subgroup containing `2πi`. -/
theorem not_inj_twoPiI (z₀ : ℂ) (A : AddSubgroup (M z₀))
    (h : algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I) ∈ A) :
    ¬ ∀ a ∈ A, expAn z₀ a = 1 → a = 0 := by
  intro hinj
  have hm : algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I) =
      mk z₀ (fun _ => 2 * Real.pi * Complex.I) analyticAt_const.meromorphicAt := rfl
  have h1 : expAn z₀ (algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I)) = 1 := by
    rw [hm, expAn_mk analyticAt_const]
    exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp)
  have h0 := hinj _ h h1
  rw [hm] at h0
  have := mk_ne_zero z₀ (f := fun _ => 2 * Real.pi * Complex.I) analyticAt_const
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  exact this h0

end FamilyTests

/-! ## D-K: the complex reading with chosen log branches -/

section Branches

/-- **D-K1.** Constants of `ℚ(i)` as constant germs at `z₀`. -/
def σZ (z₀ : ℂ) : QI →+* M z₀ := (algebraMap ℂ (M z₀)).comp σC

/-- **D-K2. The complex reading of an `ExprK ℚ(i)` with chosen log branches:** `L a` is the
branch read at the node `log a` (any function; `kbridge` asks it to be a logarithm of `a`'s
reading near `z₀`). `cval` is the principal choice. -/
def cvalL (L : ExprK QI → ℂ → ℂ) : ExprK QI → ℂ → ℂ
  | .x => fun z => z
  | .cst c => fun _ => σC c
  | .add a b => fun z => cvalL L a z + cvalL L b z
  | .mul a b => fun z => cvalL L a z * cvalL L b z
  | .neg a => fun z => -cvalL L a z
  | .inv a => fun z => (cvalL L a z)⁻¹
  | .zpow a k => fun z => cvalL L a z ^ k
  | .exp a => fun z => Complex.exp (cvalL L a z)
  | .log a => L a

theorem σZ_const (z₀ : ℂ) (c : QI) : (σZ z₀ c)′ = 0 := const_deriv z₀ _

/-- What `kbridge` proves of a subterm. -/
def GoodL (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (s : ExprK QI) : Prop :=
  s.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L s) z₀,
    s.eval (σZ z₀) D.toExpLog (X z₀) = mk z₀ (cvalL L s) hF.meromorphicAt

theorem mk_zpowC {z₀ : ℂ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z₀) (k : ℤ) (hk : 0 ≤ k ∨ F z₀ ≠ 0) :
    ∃ hFk : AnalyticAt ℂ (fun z => F z ^ k) z₀,
      mk z₀ F hF.meromorphicAt ^ k = mk z₀ (fun z => F z ^ k) hFk.meromorphicAt := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · refine ⟨by simpa using hF.fun_pow n, ?_⟩
    rw [zpow_natCast, mk_pow, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨by simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z₀), ?_⟩
      simp only [Int.natCast_zero, neg_zero, zpow_zero]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp)
    · have h0 : F z₀ ≠ 0 := hk.resolve_left (by omega)
      have hp : AnalyticAt ℂ (fun z => F z ^ n) z₀ := hF.fun_pow n
      have hp0 : F z₀ ^ n ≠ 0 := pow_ne_zero n h0
      refine ⟨by simpa [zpow_neg, zpow_natCast] using hp.fun_inv hp0, ?_⟩
      rw [zpow_neg, zpow_natCast, mk_pow]
      rw [show mk z₀ (F ^ n) (hF.meromorphicAt.pow n) =
        mk z₀ (fun z => F z ^ n) hp.meromorphicAt from rfl, mk_inv _ hp hp0]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [zpow_neg, zpow_natCast])

/-- **A4-K (the `ExprK` bridge).** With log branches `L` that are logarithms of their arguments'
readings near `z₀`, inverted subterms nonzero at `z₀`, and a domain `D` containing the germ of every
`exp` argument's reading and of every chosen logarithm, `e` is defined in `(σZ z₀, D.toExpLog)` at
`X z₀`, and its value is the germ of `cvalL L e`. Any `e`, any `z₀ ∈ ℂ`, any branches. -/
theorem kbridge (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK QI)
    (hL : ∀ a, ExprK.log a ∈ e.subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
      e.eval (σZ z₀) D.toExpLog (X z₀) = mk z₀ (cvalL L e) hF.meromorphicAt := by
  suffices H : ∀ s, s ∈ e.subterms → GoodL z₀ L D s from H e (selfK e)
  intro s
  induction s with
  | x => intro _; exact ⟨trivial, analyticAt_id, rfl⟩
  | cst c => intro _; exact ⟨trivial, analyticAt_const, rfl⟩
  | add a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subK_trans (subK_add_left (selfK a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subK_trans (subK_add_right (selfK b)) hs)
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [ExprK.eval, ea, eb, mk_add]; rfl⟩
  | mul a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subK_trans (subK_mul_left (selfK a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subK_trans (subK_mul_right (selfK b)) hs)
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [ExprK.eval, ea, eb, mk_mul]; rfl⟩
  | neg a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .neg) rfl (selfK a)) hs)
    exact ⟨da, ha.neg, by simp only [ExprK.eval, ea, mk_neg]; rfl⟩
  | inv a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .inv) rfl (selfK a)) hs)
    have h0 : cvalL L a z₀ ≠ 0 := hnz a (List.mem_filterMap.2 ⟨.inv a, hs, rfl⟩)
    refine ⟨⟨da, ?_⟩, ha.inv h0, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha h0
    · simp only [ExprK.eval, ea]; exact mk_inv _ ha h0
  | zpow a k ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := (.zpow · k)) rfl (selfK a)) hs)
    have hk : 0 ≤ k ∨ cvalL L a z₀ ≠ 0 := by
      by_cases hk : k < 0
      · exact .inr (hnz a (List.mem_filterMap.2 ⟨.zpow a k, hs, by simp [hk]⟩))
      · exact .inl (by omega)
    obtain ⟨hFk, ek⟩ := mk_zpowC ha k hk
    refine ⟨⟨da, fun hk' => ?_⟩, hFk, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha (hk.resolve_left (by omega))
    · simp only [ExprK.eval, ea]; exact ek
  | exp a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .exp) rfl (selfK a)) hs)
    have hmem := hexp a hs ha
    refine ⟨⟨da, ?_⟩, ha.cexp, ?_⟩
    · show a.eval (σZ z₀) D.toExpLog (X z₀) ∈ D.A
      rw [ea]; exact hmem
    · show expAn z₀ (a.eval (σZ z₀) D.toExpLog (X z₀)) = _
      rw [ea, expAn_mk ha]; rfl
  | log a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subK_trans (subK_unary (f := .log) rfl (selfK a)) hs)
    obtain ⟨hLa, hEL⟩ := hL a hs
    have hmem := hlogA a hs hLa
    obtain ⟨hP, hLg⟩ := D.Lg_mk hLa hmem
    have heq : mk z₀ (Complex.exp ∘ L a) hLa.cexp.meromorphicAt =
        mk z₀ (cvalL L a) ha.meromorphicAt :=
      (mk_eq_mk _ _ _).2 (by filter_upwards [nhdsWithin_le_nhds hEL] with z hz; exact hz)
    refine ⟨⟨da, ?_⟩, hLa, ?_⟩
    · show a.eval (σZ z₀) D.toExpLog (X z₀) ∈ D.P
      rw [ea, ← heq]; exact hP
    · show D.Lg (a.eval (σZ z₀) D.toExpLog (X z₀)) = _
      rw [ea, ← heq, hLg]; rfl

end Branches

/-! ## A4-N: the trig route's negative-radicand entries -/

section NegRad

/-- `ℓ = log(1 + cos² z) + iπ`, a logarithm of `−1 − cos² z` (analytic at every real point). -/
def ellNeg (z : ℂ) : ℂ := Complex.log (1 + Complex.cos z ^ 2) + Real.pi * Complex.I

theorem one_add_cos_sq_slit (r : ℝ) : (1 + Complex.cos (r : ℂ) ^ 2) ∈ Complex.slitPlane := by
  have : (1 + Complex.cos (r : ℂ) ^ 2) = ((1 + Real.cos r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact Complex.ofReal_mem_slitPlane.2 (by positivity)

theorem ellNeg_analytic (r : ℝ) : AnalyticAt ℂ ellNeg r :=
  ((analyticAt_const.add (Complex.analyticAt_cos.pow 2)).clog (one_add_cos_sq_slit r)).add
    analyticAt_const

theorem halfEll_analytic (r : ℝ) : AnalyticAt ℂ (fun z => ellNeg z / 2) r :=
  (ellNeg_analytic r).div_const

theorem iX_analytic (z₀ : ℂ) : AnalyticAt ℂ (fun z => Complex.I * z) z₀ :=
  analyticAt_const.mul analyticAt_id

/-- **The per-expression domain** `ℤ·iX + ℤ·ℓ/2` at a real point. -/
def negGens (r : ℝ) : Set (M (r : ℂ)) :=
  {mk (r : ℂ) _ (iX_analytic r).meromorphicAt, mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt}

/-- `cos²` is not constant near any real point (identity theorem on `ℝ`). -/
theorem cos_sq_not_const (r : ℝ) : ¬ ∀ᶠ t : ℝ in 𝓝 r, Real.cos t ^ 2 = Real.cos r ^ 2 := by
  intro h
  have han : AnalyticOnNhd ℝ (fun t => Real.cos t ^ 2) Set.univ :=
    fun t _ => (Real.analyticOnNhd_cos t (Set.mem_univ t)).pow 2
  have heq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (Set.mem_univ r) h
  have h0 := heq (Set.mem_univ 0)
  have h1 := heq (Set.mem_univ (Real.pi / 2))
  simp at h0 h1
  rw [← h1] at h0
  norm_num at h0

/-- **`exp` is injective on `ℤ·iX + ℤ·ℓ/2`** at every real point: a constant
`m·it + n·ℓ(t)/2` has imaginary part `m·t + nπ/2` (so `m = 0`) and real part
`n·log(1 + cos² t)/2` (so `n = 0`, `cos²` not being constant). -/
theorem negDom_inj (r : ℝ) :
    ∀ a ∈ AddSubgroup.closure (negGens r), expAn (r : ℂ) a = 1 → a = 0 := by
  intro a ha h1
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 ha
  -- the representative `k = m·(I z) + n·(ℓ z / 2)`
  set k : ℂ → ℂ := fun z => (m : ℂ) * (Complex.I * z) + (n : ℂ) * (ellNeg z / 2) with hkdef
  have hk : AnalyticAt ℂ k r :=
    (analyticAt_const.mul (iX_analytic r)).add (analyticAt_const.mul (halfEll_analytic r))
  have hak : m • mk (r : ℂ) _ (iX_analytic r).meromorphicAt +
      n • mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt = mk (r : ℂ) k hk.meromorphicAt := by
    rw [zsmul_eq_mul, zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ))),
      ← map_intCast (algebraMap ℂ (M (r : ℂ)))]
    rfl
  rw [hak] at h1 ⊢
  rw [expAn_mk hk, mk_one, mk_eq_mk] at h1
  have hexp : ∀ᶠ z in 𝓝[≠] (r : ℂ), Complex.exp (k z) = Complex.exp (k r) := by
    have hr1 : Complex.exp (k r) = 1 :=
      eq_of_punctured (r : ℂ) hk.cexp.continuousAt continuousAt_const h1
    filter_upwards [h1] with z hz
    rw [hr1]; exact hz
  have hconst := const_of_exp_const hk hexp
  have hreal : ∀ᶠ t : ℝ in 𝓝 r, k t = k r := real_near (P := fun z => k z = k r) hconst rfl
  -- real and imaginary parts at real points
  have hlog : ∀ t : ℝ, Complex.log (1 + Complex.cos (t : ℂ) ^ 2) =
      ((Real.log (1 + Real.cos t ^ 2) : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_log (by positivity)]; push_cast; rfl
  have hkt : ∀ t : ℝ, k t = ((n * Real.log (1 + Real.cos t ^ 2) / 2 : ℝ) : ℂ) +
      ((m * t + n * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    intro t
    simp only [hkdef, ellNeg, hlog]
    push_cast; ring
  have him : ∀ᶠ t : ℝ in 𝓝 r, (m : ℝ) * t = m * r := by
    filter_upwards [hreal] with t ht
    have := congrArg Complex.im ht
    rw [hkt, hkt] at this
    simp at this
    rcases this with h | h <;> simp [h]
  have hm : m = 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 him
    have h := hball (y := r + ε / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have : (m : ℝ) * (ε / 2) = 0 := by linarith
    have hm0 : (m : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    exact_mod_cast hm0
  have hn : n = 0 := by
    by_contra hn
    apply cos_sq_not_const r
    filter_upwards [hreal] with t ht
    have := congrArg Complex.re ht
    rw [hkt, hkt] at this
    simp at this
    have hlog' : Real.log (1 + Real.cos t ^ 2) = Real.log (1 + Real.cos r ^ 2) :=
      this.resolve_right hn
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) hlog'
    linarith
  have hk0 : k = fun _ => 0 := by
    funext z; simp [hkdef, hm, hn]
  have : mk (r : ℂ) k hk.meromorphicAt = 0 :=
    (mk_eq_mk _ _ (MeromorphicAt.const 0 _)).2 (Eventually.of_forall fun z => by simp [hk0])
  exact this

/-- **The per-expression domain** for the negative-radicand entries. -/
def negDom (r : ℝ) : ExpDomain (r : ℂ) where
  A := AddSubgroup.closure (negGens r)
  an := fun a ha => (AddSubgroup.closure_le (anSub (r : ℂ))).2
    (by rintro _ (rfl | rfl) <;> exact ⟨_, by first | exact iX_analytic r | exact halfEll_analytic r, rfl⟩) ha
  inj := negDom_inj r

/-- `(−1 − cos²x)^γ` as ADR 0024's corpus writes it (192: `γ = 1/2`, 197: `3/2`, 206: `−1/2`,
211: `−3/2`). -/
def eNeg (γ : ℚ) : ExprK QI :=
  .exp (.mul (.cst ((γ : ℚ) : QI)) (.log (.add (.cst ((-1 : ℚ) : QI))
    (.neg (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2)))))

/-- The branch read at its one `log` node. -/
def LNeg : ExprK QI → ℂ → ℂ := fun _ => ellNeg

/-- Its honest function: `exp(γ·(log(1 + cos² z) + iπ))`, a branch of `(−1 − cos² z)^γ`. -/
def negF (γ : ℚ) (z : ℂ) : ℂ := Complex.exp ((γ : ℂ) * ellNeg z)

/-- **A4-N, definedness and value.** For `γ ∈ ½ℤ`, `eNeg γ` is defined in the per-expression
structure at every real `r`, with value the germ of `negF γ` (`kbridge`). -/
theorem eNeg_defined_eval (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (r : ℝ) :
    (eNeg γ).Defined (σZ r) (negDom r).toExpLog (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (negF γ) r,
      (eNeg γ).eval (σZ r) (negDom r).toExpLog (X (r : ℂ)) = mk (r : ℂ) (negF γ) hF.meromorphicAt := by
  obtain ⟨k, hk⟩ := hγ
  set Aneg : ExprK QI := .add (.cst ((-1 : ℚ) : QI))
    (.neg (.zpow (.mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x))))
      (.inv (.cst ((2 : ℚ) : QI)))) 2)) with hAneg
  have hcvA : ∀ z, cvalL LNeg Aneg z = -1 - Complex.cos z ^ 2 := by
    intro z
    simp only [hAneg, cvalL]
    rw [cos_σC z 2 rfl, map_ratCast]
    push_cast; simp; ring
  have g1mem : mk (r : ℂ) _ (iX_analytic r).meromorphicAt ∈ (negDom r).A :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have g2mem : mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt ∈ (negDom r).A :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  -- the only `log` node is `log Aneg`
  have hlogs : ∀ a, ExprK.log a ∈ (eNeg γ).subterms → a = Aneg := by
    intro a ha
    rw [ExprK.mem_subterms] at ha
    have key : ∀ s ∈ (eNeg γ).allSub, ∀ b, s = ExprK.log b → b = Aneg := by
      simp [eNeg, hAneg, ExprK.allSub]
    exact key _ ha a rfl
  have hexps : ∀ a, ExprK.exp a ∈ (eNeg γ).subterms →
      a = .mul (.cst ι) .x ∨ a = .neg (.mul (.cst ι) .x) ∨ a = .mul (.cst ((γ : ℚ) : QI)) (.log Aneg) := by
    intro a ha
    rw [ExprK.mem_subterms] at ha
    have key : ∀ s ∈ (eNeg γ).allSub, ∀ b, s = ExprK.exp b →
        b = .mul (.cst ι) .x ∨ b = .neg (.mul (.cst ι) .x) ∨
          b = .mul (.cst ((γ : ℚ) : QI)) (.log Aneg) := by
      simp [eNeg, hAneg, ExprK.allSub]
    exact key _ ha a rfl
  have hne : ∀ᶠ z in 𝓝 (r : ℂ), 1 + Complex.cos z ^ 2 ≠ 0 :=
    (analyticAt_const.add (Complex.analyticAt_cos.pow 2)).continuousAt.eventually_ne
      (Complex.slitPlane_ne_zero (one_add_cos_sq_slit r))
  have hKB := kbridge (r : ℂ) LNeg (negDom r) (eNeg γ)
    (fun a ha => by
      rw [hlogs a ha]
      refine ⟨ellNeg_analytic r, ?_⟩
      filter_upwards [hne] with z hz
      rw [hcvA, LNeg, ellNeg, Complex.exp_add, Complex.exp_log hz, Complex.exp_pi_mul_I]
      ring)
    (fun a ha => by
      rw [ExprK.conditions, List.mem_filterMap] at ha
      obtain ⟨s, hs, hf⟩ := ha
      rw [ExprK.mem_subterms] at hs
      revert s
      simp only [eNeg, ExprK.allSub]
      simp
      rintro rfl
      simp [cvalL])
    (fun a ha h => by
      rcases hexps a ha with rfl | rfl | rfl
      · convert g1mem using 1
        exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [cvalL, σC_ι])
      · have := (negDom r).A.neg_mem g1mem
        convert this using 1
        rw [mk_neg]
        exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [cvalL, σC_ι])
      · have := (negDom r).A.zsmul_mem g2mem k
        convert this using 1
        rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ)))]
        refine (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => ?_)
        have hk' : ((γ : ℚ) : ℂ) = (k : ℂ) / 2 := by
          have : ((2 * γ : ℚ) : ℂ) = ((k : ℚ) : ℂ) := by rw [hk]
          push_cast at this; linear_combination this / 2
        simp only [cvalL, LNeg, map_ratCast, hk']
        show (k : ℂ) / 2 * ellNeg z = (k : ℂ) * (ellNeg z / 2)
        ring)
    (fun a ha h => by
      rw [hlogs a ha] at h ⊢
      have := (negDom r).A.zsmul_mem g2mem 2
      convert this using 1
      rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ)))]
      refine (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => ?_)
      show ellNeg z = ((2 : ℤ) : ℂ) * (ellNeg z / 2)
      push_cast; ring)
  obtain ⟨hdef, hF, hev⟩ := hKB
  have hcv : cvalL LNeg (eNeg γ) = negF γ := by
    funext z
    simp only [eNeg, cvalL, LNeg, negF, map_ratCast]
  refine ⟨hdef, hcv ▸ hF, hev.trans ((mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by rw [hcv]))⟩

/-- **A4-N.** If `routeTrig3` answers `notElementary` on `(−1 − cos²x)^γ` (`γ ∈ ½ℤ`; the corpus
entries 192, 197, 206, 211 are `#guard`-checked), then at **every** real `r` no elementary germ is an
antiderivative of `exp(γ·(log(1 + cos² z) + iπ))`. -/
theorem negRad_not_elementary (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (pr : Producers)
    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) :
    ∃ hF : AnalyticAt ℂ (negF γ) r, ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) (negF γ) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := eNeg_defined_eval γ hγ r
  refine ⟨hF, ?_⟩
  rw [← hev]
  exact routeTrig3_notElementary_germ pr pr2 _ hv r (σZ r) (σZ_const r) _ hdef

end NegRad

end Risch.Analytic
```

### `TestsA4.lean`

```lean

/-! # ADR 0041 draft v1: tests (compiled appended to `DraftA4.lean`) -/

namespace Risch.Analytic.TestsA4

open Risch.Analytic Risch.Build Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## D-K sanity: `cval` is the principal choice of `cvalL` -/

/-- The principal branches: `log a ↦ Complex.log ∘ cval a`. -/
def Lprin : ExprK QI → ℂ → ℂ := fun a z => Complex.log (cval a z)

theorem cvalL_principal (e : ExprK QI) : cvalL Lprin e = cval e := by
  induction e with
  | x => rfl
  | cst c => rfl
  | add a b iha ihb => funext z; simp [cvalL, cval, iha, ihb]
  | mul a b iha ihb => funext z; simp [cvalL, cval, iha, ihb]
  | neg a ih => funext z; simp [cvalL, cval, ih]
  | inv a ih => funext z; simp [cvalL, cval, ih]
  | zpow a k ih => funext z; simp [cvalL, cval, ih]
  | exp a ih => funext z; simp [cvalL, cval, ih]
  | log a _ => funext z; simp [cvalL, cval, Lprin]

/-! ## D-F sanity: ADR 0040's `cS r` is a domain with the same exponential -/

theorem cSDom_E (r : ℝ) (a : M (r : ℂ)) (ha : a ∈ Ac r) : (cSDom r).toExpLog.E a = (cS r).E a := by
  obtain ⟨f, hf, u, hu, hfu, rfl⟩ := ha
  show expAn _ _ = Ec r _
  rw [expAn_mk hf, Ec_mk hf ⟨f, hf, u, hu, hfu, rfl⟩]

/-! ## Negative controls -/

/-- **Negative control 1 (the κ rule in germs):** no domain contains the constant `iπ` (so
`log(−1)` is defined under no choice of branch): it would contain `2πi`. -/
theorem no_domain_iPi (z₀ : ℂ) (D : ExpDomain z₀) :
    algebraMap ℂ (M z₀) (Real.pi * Complex.I) ∉ D.A := by
  intro h
  apply not_inj_twoPiI z₀ D.A _ D.inj
  have := D.A.zsmul_mem h 2
  rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M z₀)), ← map_mul] at this
  convert this using 2
  push_cast; ring

theorem logOneCos_analytic (r : ℝ) :
    AnalyticAt ℂ (fun z => Complex.log (1 + Complex.cos z ^ 2)) r :=
  (analyticAt_const.add (Complex.analyticAt_cos.fun_pow 2)).clog (one_add_cos_sq_slit r)

/-- **Negative control 2:** adding the real logarithm `log(1 + cos²)` to the negative-radicand domain
breaks injectivity (it would contain `ℓ − log(1 + cos²) = iπ`): no fixed domain containing the real
model hosts the four entries (ADR 0040 H-1). -/
theorem negDom_not_real (r : ℝ) (D : ExpDomain (r : ℂ))
    (h1 : mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt ∈ D.A)
    (h2 : mk (r : ℂ) (fun z => Complex.log (1 + Complex.cos z ^ 2))
      (logOneCos_analytic r).meromorphicAt ∈ D.A) : False := by
  apply no_domain_iPi (r : ℂ) D
  have hmem := D.A.sub_mem (D.A.zsmul_mem h1 2) h2
  have heq : (2 : ℤ) • mk (r : ℂ) _ (halfEll_analytic r).meromorphicAt -
      mk (r : ℂ) (fun z => Complex.log (1 + Complex.cos z ^ 2))
        (logOneCos_analytic r).meromorphicAt =
      algebraMap ℂ (M (r : ℂ)) (Real.pi * Complex.I) := by
    rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M (r : ℂ))), sub_eq_add_neg, mk_neg]
    show mk _ _ _ * mk _ _ _ + mk _ _ _ = mk _ _ _
    rw [mk_mul, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [ellNeg]; ring
  rw [heq] at hmem
  exact hmem

/-! ## Honest controls -/

-- `toTrig` accepts the four entries (interpreted).
#guard (toTrig (eNeg (1/2))).isSome && (toTrig (eNeg (3/2))).isSome &&
  (toTrig (eNeg (-1/2))).isSome && (toTrig (eNeg (-3/2))).isSome

/-- The value at entry 192 is a branch of `√(−1 − cos² t)` on `ℝ`: its square is the radicand. -/
theorem negF_half_sq (t : ℝ) : negF (1/2) t ^ 2 = -1 - Complex.cos t ^ 2 := by
  have hne : (1 + Complex.cos (t : ℂ) ^ 2) ≠ 0 := Complex.slitPlane_ne_zero (one_add_cos_sq_slit t)
  rw [negF, ← Complex.exp_nat_mul, ellNeg]
  push_cast
  rw [show (2 : ℂ) * (1 / 2 * (Complex.log (1 + Complex.cos t ^ 2) + Real.pi * Complex.I)) =
    Complex.log (1 + Complex.cos t ^ 2) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I]
  ring

/-! ## The four entries are `Test/RouteNorm0{2,3}.lean`'s (helpers and entry lines copied verbatim;
`scripts/test_adr41_statements.py` checks the copy at build) -/

abbrev EK := Risch.M2I.ExprK Risch.Trig.QI
def xK : EK := .x
def iK : EK := .cst Risch.Trig.ι
def qK (r : ℚ) : EK := .cst ((r : ℚ) : Risch.Trig.QI)
def eK192 : EK := (.exp (.mul (qK (1/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))
def eK197 : EK := (.exp (.mul (qK (3/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))
def eK206 : EK := (.exp (.mul (qK (-1/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))
def eK211 : EK := (.exp (.mul (qK (-3/2)) (.log (.add (qK (-1)) (.neg (.zpow (.mul (.add (.exp (.mul iK xK)) (.exp (.neg (.mul iK xK)))) (.inv (qK (2)))) (2)))))))

theorem eNeg_192 : eNeg (1/2) = eK192 := rfl
theorem eNeg_197 : eNeg (3/2) = eK197 := rfl
theorem eNeg_206 : eNeg (-1/2) = eK206 := rfl
theorem eNeg_211 : eNeg (-3/2) = eK211 := rfl

end Risch.Analytic.TestsA4

#print axioms Risch.Analytic.ExpDomain.toExpLog
#print axioms Risch.Analytic.kbridge
#print axioms Risch.Analytic.negDom_inj
#print axioms Risch.Analytic.eNeg_defined_eval
#print axioms Risch.Analytic.negRad_not_elementary
#print axioms Risch.Analytic.TestsA4.cvalL_principal
#print axioms Risch.Analytic.TestsA4.no_domain_iPi
#print axioms Risch.Analytic.TestsA4.negDom_not_real
#print axioms Risch.Analytic.TestsA4.eNeg_192
#print axioms Risch.Analytic.TestsA4.negF_half_sq
```

## Appendix B: the v1.1 addendum (verbatim; pure additions to Appendix A's files)

`diff` of v1 against v1.1: `DraftA4.lean` gains lines 549–633 (before its final
`end Risch.Analytic`, which moves to the end); `TestsA4.lean` gains lines 104–147 (before
`end Risch.Analytic.TestsA4`) and 160–163 (the `#print axioms` lines). No v1 line is changed.

### `DraftA4.lean`, lines 549–633

```lean
/-! ## Addendum v1.1 (after the review started): when a domain exists (lead's D2 answer) -/

section DomainExists

variable (z₀ : ℂ)

/-- An analytic `k` whose exponential is constant on a punctured neighbourhood of `z₀` is constant
there (`const_of_exp_const` at any complex point). -/
theorem const_of_exp_const' {k : ℂ → ℂ} (hk : AnalyticAt ℂ k z₀)
    (hexp : ∀ᶠ z in 𝓝[≠] z₀, Complex.exp (k z) = Complex.exp (k z₀)) :
    ∀ᶠ z in 𝓝[≠] z₀, k z = k z₀ := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht : Tendsto (fun z => k z - k z₀) (𝓝 z₀) (𝓝 0) := by
    simpa using hk.continuousAt.tendsto.sub_const (k z₀)
  have hnear : ∀ᶠ z in 𝓝 z₀, ‖k z - k z₀‖ < 2 * Real.pi := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hpi)] with z hz
    simpa using hz
  filter_upwards [hexp, nhdsWithin_le_nhds hnear] with z hz hn
  have : Complex.exp (k z - k z₀) = 1 := by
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

/-- **The kernel of `expAn`:** an analytic germ has exponential `1` iff it is a constant in
`2πiℤ`. -/
theorem expAn_eq_one_iff {a : M z₀} (ha : a ∈ AnG z₀) :
    expAn z₀ a = 1 ↔ ∃ n : ℤ, a = algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hc : ∀ c : ℂ, algebraMap ℂ (M z₀) c = mk z₀ (fun _ => c) analyticAt_const.meromorphicAt :=
    fun _ => rfl
  rw [expAn_mk hf, mk_one, mk_eq_mk]
  constructor
  · intro h1
    have hr1 : Complex.exp (f z₀) = 1 :=
      eq_of_punctured z₀ hf.cexp.continuousAt continuousAt_const h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
    refine ⟨n, ?_⟩
    rw [hc, mk_eq_mk, ← hn]
    apply const_of_exp_const' z₀ hf
    filter_upwards [h1] with z hz
    rw [hr1]; exact hz
  · rintro ⟨n, hn⟩
    rw [hc, mk_eq_mk] at hn
    filter_upwards [hn] with z hz
    simp only [Function.comp, hz]
    exact Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩

/-- **When a domain exists (D2, the lead's condition).** For a set `S` of analytic germs (the
germs `kbridge`'s `hexp`/`hlogA` must place in `D.A`), some `ExpDomain` contains `S` iff the
`ℤ`-span of `S` meets `2πiℤ` (as constant germs) only in `0`; the span itself is then the least
such domain. -/
theorem exists_domain_iff (S : Set (M z₀)) (hS : S ⊆ AnG z₀) :
    (∃ D : ExpDomain z₀, S ⊆ D.A) ↔
      ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈ AddSubgroup.closure S →
        n = 0 := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hzero : ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) = 0 → n = 0 := by
    intro n h
    rw [map_eq_zero_iff _ (algebraMap ℂ (M z₀)).injective] at h
    exact_mod_cast (mul_eq_zero.1 h).resolve_right hpi
  have hcl : AddSubgroup.closure S ≤ anSub z₀ := (AddSubgroup.closure_le _).2 hS
  constructor
  · rintro ⟨D, hD⟩ n hn
    apply hzero
    have hA := (AddSubgroup.closure_le D.A).2 hD hn
    apply D.inj _ hA
    exact (expAn_eq_one_iff z₀ (D.an _ hA)).2 ⟨n, rfl⟩
  · intro h
    refine ⟨⟨AddSubgroup.closure S, fun a ha => hcl ha, fun a ha h1 => ?_⟩,
      AddSubgroup.subset_closure⟩
    obtain ⟨n, rfl⟩ := (expAn_eq_one_iff z₀ (hcl ha)).1 h1
    rw [h n ha]; simp

end DomainExists

```

### `TestsA4.lean`, lines 104–147 and 160–163

```lean
/-! ### Addendum v1.1: `exists_domain_iff` on both sides -/

/-- **Positive control:** the four entries' generators meet the condition (from `negDom`). -/
theorem negGens_cond (r : ℝ) (n : ℤ)
    (h : algebraMap ℂ (M (r : ℂ)) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure (negGens r)) : n = 0 := by
  have hS : negGens r ⊆ AnG (r : ℂ) := by
    rintro _ (rfl | rfl)
    · exact ⟨_, iX_analytic r, rfl⟩
    · exact ⟨_, halfEll_analytic r, rfl⟩
  exact (exists_domain_iff (r : ℂ) (negGens r) hS).1
    ⟨negDom r, AddSubgroup.subset_closure⟩ n h

/-- **Negative control (the κ rule through the iff):** `{iπ}` fails the condition at `n = 1`
(`2πi = 2·iπ`), so no domain contains `iπ`, recovering `no_domain_iPi`. -/
theorem iPi_cond_fails (z₀ : ℂ) :
    ¬ ∃ D : ExpDomain z₀, ({algebraMap ℂ (M z₀) (Real.pi * Complex.I)} : Set (M z₀)) ⊆ D.A := by
  rw [exists_domain_iff z₀ _ (by
    rintro _ rfl; exact ⟨fun _ => Real.pi * Complex.I, analyticAt_const, rfl⟩)]
  intro h
  have h1 := h 1 (by
    have := (AddSubgroup.closure
      ({algebraMap ℂ (M z₀) (Real.pi * Complex.I)} : Set (M z₀))).zsmul_mem
      (AddSubgroup.subset_closure rfl) 2
    rw [zsmul_eq_mul, ← map_intCast (algebraMap ℂ (M z₀)), ← map_mul] at this
    convert this using 2
    push_cast; ring)
  exact one_ne_zero h1

/-- **`expAn`'s kernel, non-vacuity:** `2πi` is in it, `iπ` is not. -/
theorem expAn_kernel_controls (z₀ : ℂ) :
    expAn z₀ (algebraMap ℂ (M z₀) (2 * Real.pi * Complex.I)) = 1 ∧
      expAn z₀ (algebraMap ℂ (M z₀) (Real.pi * Complex.I)) ≠ 1 := by
  have hA : ∀ c : ℂ, algebraMap ℂ (M z₀) c ∈ AnG z₀ := fun c => ⟨fun _ => c, analyticAt_const, rfl⟩
  refine ⟨(expAn_eq_one_iff z₀ (hA _)).2 ⟨1, by simp⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (expAn_eq_one_iff z₀ (hA _)).1 h
  have hn' := (algebraMap ℂ (M z₀)).injective hn
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (1 : ℂ) = 2 * n := by
    apply mul_right_cancel₀ hpi
    linear_combination hn'
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

```

```lean
#print axioms Risch.Analytic.exists_domain_iff
#print axioms Risch.Analytic.TestsA4.negGens_cond
#print axioms Risch.Analytic.TestsA4.iPi_cond_fails
#print axioms Risch.Analytic.TestsA4.expAn_kernel_controls
```

## Appendix C: the v2 additions (verbatim; pure additions to Appendix A and B's files)

`DraftA4.lean` gains lines 634–703 (before the final `end Risch.Analytic`); `TestsA4.lean` gains
lines 148–189 (before `end Risch.Analytic.TestsA4`) and 206–208 (`#print axioms`).

### `DraftA4.lean`, lines 634–703

```lean
/-! ## v2 (the review of `08318b0b`): `ExpDomain.ofClosure` (L-4), every branch (L-1) -/

section ReviewV2

/-- **D-F3 (review L-4, adopted).** The domain generated by a set `S` of analytic germs whose
`ℤ`-span meets `2πiℤ` (as constant germs) only in `0` (`exists_domain_iff`: exactly the sets that
lie in some domain). -/
def ExpDomain.ofClosure (z₀ : ℂ) (S : Set (M z₀)) (hS : S ⊆ AnG z₀)
    (h : ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure S → n = 0) : ExpDomain z₀ where
  A := AddSubgroup.closure S
  an := fun _ ha => (AddSubgroup.closure_le (anSub z₀)).2 hS ha
  inj := fun a ha h1 => by
    obtain ⟨n, rfl⟩ := (expAn_eq_one_iff z₀ ((AddSubgroup.closure_le (anSub z₀)).2 hS ha)).1 h1
    rw [h n ha]; simp

theorem ExpDomain.ofClosure_A (z₀ : ℂ) (S : Set (M z₀)) (hS) (h) :
    (ExpDomain.ofClosure z₀ S hS h).A = AddSubgroup.closure S := rfl

/-- **The instances' argument (L-4):** a span with no nonzero constant germ meets the condition. -/
theorem ofClosure_cond_of_const (z₀ : ℂ) (S : Set (M z₀))
    (h : ∀ c : ℂ, algebraMap ℂ (M z₀) c ∈ AddSubgroup.closure S → c = 0) :
    ∀ n : ℤ, algebraMap ℂ (M z₀) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure S → n = 0 := by
  intro n hn
  have := h _ hn
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast (mul_eq_zero.1 this).resolve_right hpi

/-- Elementary germs are closed under multiplication by a constant. -/
theorem IsElementaryGerm.const_mul {z₀ : ℂ} {g : M z₀} (hg : IsElementaryGerm z₀ g) (c : ℂ) :
    IsElementaryGerm z₀ (algebraMap ℂ (M z₀) c * g) := by
  obtain ⟨n, t, ht, hmem⟩ := hg
  refine ⟨n, t, ht, mul_mem ?_ hmem⟩
  exact (IntermediateField.adjoin (ratZ z₀) (Set.range t)).algebraMap_mem
    (⟨algebraMap ℂ (M z₀) c, (ratZ z₀).algebraMap_mem c⟩ : ratZ z₀)

/-- **Every branch (review L-1(b)).** Every branch `ℓ + 2πik` of `log(−1 − cos²)` near a real `r`
gives the same conclusion as `negRad_not_elementary`: its power is `exp(2πikγ)·negF γ`, a nonzero
constant multiple, and elementary germs are closed under constant multiples. So the honest
reading does not depend on the branch (`k = −1` is the other sign `log(1 + cos²) − iπ`, the
review's X4). -/
theorem negRad_not_elementary_branch (γ : ℚ) (hγ : ∃ k : ℤ, 2 * γ = k) (pr : Producers)
    (pr2 : Producers2) (hv : (routeTrig3 pr pr2 (eNeg γ)).verdict = some false) (r : ℝ) (k : ℤ) :
    ∃ hF : AnalyticAt ℂ (fun z => Complex.exp ((γ : ℂ) *
        (ellNeg z + 2 * Real.pi * Complex.I * k))) r,
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) _ hF.meromorphicAt := by
  obtain ⟨hF0, hno⟩ := negRad_not_elementary γ hγ pr pr2 hv r
  set c : ℂ := Complex.exp ((γ : ℂ) * (2 * Real.pi * Complex.I * k)) with hc
  have hfun : (fun z => Complex.exp ((γ : ℂ) * (ellNeg z + 2 * Real.pi * Complex.I * k))) =
      fun z => c * negF γ z := by
    funext z; rw [hc, negF, ← Complex.exp_add]; ring_nf
  have hF : AnalyticAt ℂ (fun z => Complex.exp ((γ : ℂ) *
      (ellNeg z + 2 * Real.pi * Complex.I * k))) r := by
    rw [hfun]; exact analyticAt_const.mul hF0
  refine ⟨hF, ?_⟩
  rintro ⟨g, hg, hg'⟩
  apply hno
  refine ⟨algebraMap ℂ (M (r : ℂ)) c⁻¹ * g, hg.const_mul _, ?_⟩
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  rw [Derivation.leibniz, const_deriv, smul_zero, add_zero, smul_eq_mul, hg']
  have hm : mk (r : ℂ) _ hF.meromorphicAt =
      algebraMap ℂ (M (r : ℂ)) c * mk (r : ℂ) (negF γ) hF0.meromorphicAt := by
    show _ = mk (r : ℂ) (fun _ => c) analyticAt_const.meromorphicAt * _
    rw [mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => congrFun hfun z
  rw [hm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]

end ReviewV2

```

### `TestsA4.lean`, lines 148–189 and 206–208

```lean
/-! ### v2 (the review of `08318b0b`): L-3's `γ ∈ ℤ` row, M-1's `A ≡ −1` record, L-4 -/

/-- **L-3: `γ ∈ ℤ`.** `toTrig` rejects `eNeg 1` and `eNeg (−1)` (`radNodeK?` takes no integer
exponent), so `routeTrig3` answers `noRoute` and `hv` is false for every producer. -/
theorem eNeg_one_toTrig : (toTrig (eNeg 1)).isNone = true := by decide +kernel

theorem eNeg_one_verdict (pr : Risch.Route.Producers) (pr2 : Risch.Route.Producers2) :
    (routeTrig3 pr pr2 (eNeg 1)).verdict = none := by
  have h : toTrig (eNeg 1) = none := Option.isNone_iff_eq_none.1 eNeg_one_toTrig
  unfold routeTrig3
  split
  · rfl
  · simp_all

#guard (toTrig (eNeg 1)).isNone && (toTrig (eNeg (-1))).isNone && (toTrig (eNeg 2)).isNone

/-- `cos` as the corpus writes it. -/
def cosK : ExprK QI :=
  .mul (.add (.exp (.mul (.cst ι) .x)) (.exp (.neg (.mul (.cst ι) .x)))) (.inv (.cst ((2 : ℚ) : QI)))

/-- **M-1's exclusion `A ≡ −1`:** `(−1)^{1/2}·cos x`. `toTrig` accepts it with radicand `aT = −1`,
so `e_t` contains `log(−1)`; `integrateExpr`'s answer on `e_t` is a report that does not route, so
the producers are never consulted (`Route/Run.lean` `routeExpr`, `Run2.lean`, `Run3.lean`: each
asks `routable` first) and `routeTrig3`'s verdict is `none` for every producer. -/
def eMinusOne : ExprK QI :=
  .mul (.exp (.mul (.cst ((1/2 : ℚ) : QI)) (.log (.cst ((-1 : ℚ) : QI))))) cosK

def pr0 : Risch.Route.Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Risch.Route.Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

#guard (match toTrig eMinusOne with
  | some p => decide (p.aT = (-1 : Risch.Lvl 0)) && !(Risch.Route.routable (integrateExpr p.et))
  | none => false)
#guard (routeTrig3 pr0 pr20 eMinusOne).verdict == none

/-- **L-4:** `negDom`'s generators through `ExpDomain.ofClosure` (the condition from `negGens_cond`). -/
theorem negDom_ofClosure (r : ℝ) :
    (ExpDomain.ofClosure (r : ℂ) (negGens r) (by
      rintro _ (rfl | rfl)
      · exact ⟨_, iX_analytic r, rfl⟩
      · exact ⟨_, halfEll_analytic r, rfl⟩) (negGens_cond r)).A = (negDom r).A := rfl

```

```lean
#print axioms Risch.Analytic.TestsA4.eNeg_one_verdict
#print axioms Risch.Analytic.ExpDomain.ofClosure
#print axioms Risch.Analytic.negRad_not_elementary_branch
```
