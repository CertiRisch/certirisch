# ADR 0042: the analytic model, stage A5a (the pointwise analytic meaning of `integrateExpr`'s `integral` answers; the `Expr → ExprK` embedding)

- **Status:** **signed off by the lead (2026-11-19) as draft v2** (`d852d895`); built as A5a-b (build log below). The lead answered
  D1–D5 as recommended. v1 (`d63888ce`) was reviewed (`notes/reviews/2026-11-19-adr42.md`: one
  Medium, six Lows); v2 resolves every finding as the lead's brief directs ("Draft v2" below). The
  brief's sign-off was conditional: "If the statement changes are only those above, record ADR 0042
  as signed off by the lead". They are (the complete list is under "Draft v2"; no v1 definition or
  statement changed). Next: the build, A5a-b.
- **Number:** reserved in `RESERVED.md` on `main` (rule 14b; commit `b8bb23de`, merged docs-only at
  `9d0538da`).
- **From:** ADR 0041 (A4, signed off as v2, built and merged `567714fa`), whose Part III scoped A5a,
  and whose review (L-2) listed the points A5a must settle. The lead's A5a brief (2026-11-19),
  quoted under "Brief".
- **Session:** the analytic-model session; branch `adr42-a5a`, worktree `~/scratch/wt-adr42`.
- **Lean draft (v2):** `~/scratch/adr42/lean/DraftA5a.lean`, `TestsA5a.lean` and `KernelA5a.lean`
  (Appendix A, verbatim; in the repo at `notes/research/analytic-model/adr42/`; v1 is in git at
  `d63888ce`). Compiled against `main` at `9d0538da` (`~/scratch/wt-adr42`, `.lake/build` copied from the A4a build worktree, rule
  13). **The draft has no `sorry`:** every A5a statement is proved, and both end-to-end path tests
  are proved through the run itself (`decide +kernel`).

## Brief

> Draft A5a as a new ADR (reserve the number, rule 14b): the pointwise
> analytic meaning of integrateExpr's integral answers. Shape: the
> certificate's v + Σ cᵢ·log uᵢ + root sums, read through the run's map
> into germs at z₀ with chosen local branches, has derivative equal to
> the integrand's germ (cvalL), for every choice of branches for which
> a domain exists. From ADR 0041's review (L-2): state the excluded
> points explicitly (where some φ uᵢ or root-sum term has a zero or pole
> at z₀ while e is analytic; A6 crosses them); branches are per log
> argument, not per node; two independent layers of branch choice (the
> integrand's L, and the antiderivative's ℓᵢ, λ); the Expr → ExprK
> embedding (decision 6) with its own estimate. Non-vacuity via cSDom
> and ADR 0040's cbridge at real points where ADR 0026's conditions
> hold. Keep the roadmap order A5a → A7 (G0, Hyp, HypB, HypK) → A5b →
> A6 in view. Estimates with the stated calibration; full checklist
> with --strict-listings; stop for my review brief.

## Summary

**What an `integral` answer says today** (ADR 0008's `ExprResult.Holds`): `HasElementaryIntegral L
(e.eval S X)` in every structure where `e` is defined. It is existential and names no function.
**A5a makes it explicit and pointwise:** the run's own certificate, read into germs at a point
with chosen local logarithms, is an antiderivative germ of the integrand's reading.

1. **D-E: the embedding `toK : Expr → ExprK ℚ(i)` (ADR 0041's decision 6; proved).** The same tree,
   with `rat q ↦ cst q`. `toK_eval` and `toK_defined`: it preserves values and definedness in every
   structure and for every ring hom `σ` of the constants. This is how `Expr` inputs reach
   `kbridge`.
2. **D-B, D-A: branches and the antiderivative germ (definitions).**
   - `LogBranches z₀ φ c ℓ`: for each log term `(cᵢ, uᵢ)` of the certificate `c`, the chosen germ
     `ℓ uᵢ` is analytic at `z₀` with `exp (ℓ uᵢ) = φ uᵢ`: a local logarithm of `φ uᵢ`.
   - `RootBranches z₀ φ c ρ`: the same for each root-sum term `S_rs(α)` (`α` a root of `R_rs` in
     `ℂ`, distinct roots, as `checkTowerIntegral_sound_gen` sums them), keyed by `(rs, α)`.
   - `antiGerm z₀ φ c ℓ ρ = φ v + Σ cᵢ·ℓ uᵢ + Σ_rs Σ_α α·ρ rs α`: the certificate's
     `v + Σ cᵢ·log uᵢ + Σ α·log S(α)`, read through `φ` with the chosen branches.
3. **A5a-S (structure form; proved).** For any certificate `c` that `checkTowerIntegral` accepts on
   the run's tower and top value, in **every** exp/log structure `S` on the germ field at **any**
   `z₀ ∈ ℂ`, for **every** map `φ` of the tower representing `e` there (`IsRep`, with
   `φ o.top = e.eval S (X z₀)`), and **every** choice of branches `ℓ`, `ρ`:
   `(antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀)`.
   - Proof: `checkTowerIntegral_sound_gen` with `C = ℂ` and `ψ = φ`, then
     `logDeriv (exp a) = a′` for analytic `a` (`logDeriv_expAn`).
   - `rep_exists`: such a `φ` exists wherever `e` is defined (`repOf_sound`, `X′ = 1`).
4. **A5a (the headline, the brief's shape; proved).** If `integrateExpr e` answers `integral` with
   certificate `c`, then at any `z₀ ∈ ℂ`:
   - for every choice `L` of local branches of `e`'s logarithms **for which a domain `D` exists**
     (`kbridge`'s hypotheses on `toK e`, ADR 0041),
   - for every map `φ` representing `e` in `D`'s structure,
   - and every choice of local logarithms `ℓ`, `ρ` for the antiderivative,

   `(antiGerm z₀ φ c ℓ ρ)′` is the germ of `cvalL L (toK e)`, the integrand read with the branches
   `L`.
5. **The brief's four points (ADR 0041 review L-2):**
   - **Excluded points (A5a-X, proved, `branch_exists_iff`).** A germ has a local logarithm iff it
     is the germ of a function analytic and nonzero at `z₀`. So `LogBranches` and `RootBranches`
     can be met iff no `φ uᵢ` and no `S_rs(α)` has a zero or a pole at `z₀`. **The
     antiderivative's branch layer is silent exactly at those points** (v2, review L-3). A6 must
     cross them. **A5a's full silent set is the union of two layers:** the branch layer's points,
     and the points where the integrand's layer fails (`kbridge`'s hypotheses on `(L, D)`, or
     `IsRep` in `D`'s structure; e.g. a pole of the integrand, or no domain for any `L`). The
     layers interact: `IsRep` pins `φ` in `D.toExpLog`, so `φ uᵢ`, and with it the branch
     layer's excluded set, **depends on `(L, D)`** (for `∫ 1/(x·log x) = log(log x)` at `1`, the
     principal `L` makes `φ(log x)` vanish there and `L(log x) = log z + 2πi` does not). A6 works
     per `(L, D)`.
     - Neither term is identically `0` (v2, proved): `logArg_ne_zero` (the checker's `uᵢ ≠ 0`)
       and `rootArg_ne_zero` (`rootOkG`'s `S·A − B = R·Q` with `B ≠ 0`).
     - Controls: `X` has no local logarithm at `0` (a zero), nor has `X⁻¹` (a pole), while `X` has
       one at `1`. On the run's own certificate (v2, L-4): `inv_x_silent_at_zero`, the answer for
       `1/x` admits no `LogBranches` at `0` in any structure, while `path_inv_x` meets them at
       `1`.
   - **Branches are per argument, not per node.** `L` is keyed by the `log` argument (an
     `ExprK`), as `eval` forces (equal subterms are evaluated once). `ℓ` is keyed by the log
     argument `uᵢ`, and `ρ` by `(rs, α)`. "Every choice of local branches" means one choice per
     argument.
   - **Two independent layers of branch choice:** `L` (with its domain `D`) for the integrand, and
     `ℓ`, `ρ` for the antiderivative. They are independent: `ℓ uᵢ` need not lie in `D`. The
     antiderivative's branches enter only through their derivatives
     (`logDeriv (exp ℓ) = ℓ′`), which no choice of branch changes.
   - **The embedding has its own estimate and its own row** (Stages): it came to 44 lines against
     ADR 0041's 160–300 calibrated.
6. **Non-vacuity (A5a-NV and A5a-R; proved), via `cSDom` and `cbridge`'s induction, as the brief
   asks.**
   - `real_principal_hyps`: at a real `r` where ADR 0026's conditions of every subterm hold
     (`RealLocal`), the principal branches `Lprin` and ADR 0041's `cSDom r` (ADR 0040's `cS r` as
     a domain) satisfy `kbridge`'s hypotheses for `toK e`. The proof is `cval_toK_real`, the
     induction of `cbridge`.
   - `integral_germ_real` (A5a-R): with `integrateExpr`'s `integral` and ADR 0026's conditions at
     `r`, `e` is defined in `cSDom r`'s structure, the run's map exists, and for every such map and
     branches, `(antiGerm …)′` is the germ of `cval (toK e)`, an analytic continuation of the real
     integrand `t ↦ realValAt t e` near `r`.
   - **Proved scope (v2, review M-1(a)):** the integrand's layer of A5a is non-vacuous for
     **answers with a real point where ADR 0026's conditions hold**. With `branch_exists_iff`,
     the branch layer is met at such a point outside its excluded set.
   - **Answers with no such point (v2, M-1(b)).** The run answers `integral` on
     `log(−(x² + 1))` (and on `x·log(−(x² + 1))`), whose condition `−(r² + 1) > 0` holds at no
     real `r`. For `log(−(x² + 1))` the instance is proved: `negq_nonvacuous` at the non-real
     point `2i` (where `−(z² + 1) = 3`), with the principal branch and the domain
     `negqDom = ExpDomain.ofClosure` of its germ (no nonzero constant in the span, since the
     branch's derivative is `−4i/3 ≠ 0` there), and `negq_integral_nonvacuous` gives `e` defined
     and the run's map, for every `integral` answer. **The general case** (every `integral` answer
     with no such real point) **is assigned to A4-NG** (the roadmap). `rep_exists_of_kbridge`
     (L-6) gives the run's map for every `(L, D)` meeting `kbridge`'s hypotheses.
   - **Argued, proved at A6 (M-1(c)):** that non-excluded points exist for a given answer. The
     excluded set is discrete (at a real `r` with ADR 0026's conditions, `φ_r uᵢ` is the germ of
     one real-analytic function on an interval, and it is not identically `0`), but each `z₀` has
     its own `φ_{z₀}`, and no lemma relates `φ_r uᵢ` across `r`: that is A6's gluing. Per-answer
     non-vacuity of the full meaning, branches included, is proved for the two path examples.
7. **End-to-end path tests (checklist item 5; proved through the run, nothing hand-supplied).**
   - **`path_inv_x`** (`Test` budget: 11.8 s, 4.3 GB with the draft v2). `integrateExpr (1/x)`
     answers `integral` with the certificate `1·log x` (kernel). At `r = 1`, with the run's map and
     the branch `ℓ x = log`, `(φ v + log)′` is the germ of `F = 1/z`, and (v2, L-2) `F` is the real
     integrand `t ↦ 1/t` on `ℝ` near `1`, read through A5a-R's real-integrand clause. This
     exercises the log-term layer.
   - **Both conclusions name the run's answer** (v2, L-1):
     `integrateExpr e = .ran rc o h (.integral c hc) ∧ …`, so they cannot be re-proved from a
     hand-built certificate.
   - **`path_atan`** (kernel: 22.3 s, 7.7 GB alone; at build in `Test/Kernel/`).
     `integrateExpr (1/(x² + 1))` answers `integral` with one root sum, `R = Z² + 1/4` and
     `S = x + 2Z` (kernel). At `r = 0`, for each root `α` (`α² = −1/4`, so `x + 2α ≠ 0` at `0`),
     a local logarithm of `x + 2α` (`branch_exists_iff`) makes the antiderivative germ's
     derivative the germ of `1/(z² + 1)`. This exercises the root-sum layer: the arctangent as
     `(i/2)·log(x + i) − (i/2)·log(x − i)`.

No answer changes (rule 14): A5a adds meanings only.

| part | content | in the draft (v2) |
|---|---|---|
| D-E | `toK`; `toK_eval`, `toK_defined` | definition; lemmas **proved** |
| D-B | `rootsC`, `rootArg`, `LogBranches`, `RootBranches` | definitions |
| D-A | `antiGerm` (`logDeriv_expAn`, `ratCast_deriv`, `antiGerm_deriv`) | definition; lemmas **proved** |
| A5a-S | `integral_germ_struct`, `rep_exists` | **proved** |
| A5a | `integral_germ` | **proved** |
| A5a-X | `branch_exists_iff` | **proved** |
| A5a-NV | `Lprin`, `cvalL_Lprin`, `toK_allSub`, `mem_toK_subterms`, `cval_toK_real`, `realLocal_sub`, `real_principal_hyps` | **proved** |
| A5a-R | `integral_germ_real` | **proved** |
| v2: L-6, L-3(c) | `rep_exists_of_kbridge`; `logArg_ne_zero`, `rootArg_ne_zero` | **proved** |
| v2: M-1(b) | `negq`, `zI`, `cval_negq`, `cval_negq_zI`, `lnegq_analytic`, `lnegq_deriv_ne`, `negq_span_cond`, `negqDom`, `negq_logs`, `negq_nonvacuous`, `negq_integral_nonvacuous` | definitions (the instance's data); lemmas **proved** |
| v2 tests | `path_inv_x` (the run's answer, the real-integrand corollary), `X_zero_ne`, `inv_x_silent_at_zero` (L-4), `#guard` that the run answers `integral` on `log(−(x² + 1))`, its condition false at every real `r`, `negqDom`'s generator a member; kernel: `path_atan` (the run's answer) | **proved** (the `#guard` passes) |
| tests (v1) | `toK` sanity, `toK_rat_ne`, `logDeriv_expAn` at `X`, `no_log_X_at_zero`, `no_log_Xinv_at_zero`, `log_X_at_one`, degenerate certificates, `inv_x_log1`/`inv_x_run`/`path_inv_x`; kernel: `e2_atan`/`e2_run`/`toPoly_eval`/`path_atan` | **proved** |

Axioms (`#print axioms`, Commands run): `integral_germ_struct`, `integral_germ`,
`integral_germ_real`, `branch_exists_iff`, `real_principal_hyps`, `path_inv_x`, `no_log_X_at_zero`,
and in v2 `inv_x_silent_at_zero`, `negq_integral_nonvacuous`, `rep_exists_of_kbridge`,
`rootArg_ne_zero`, and `path_atan` all use only `[propext, Classical.choice, Quot.sound]`.

## Decisions for the lead

**The lead's answers (2026-11-19, verbatim):** "D1–D5 as you recommend (D4: path_atan to
Test/Kernel/; D5: branch independence deferred to A6, since A5a holds for every branch choice).
The review is starting."

1. **`φ` is universally quantified (recommended).** The statements hold for **every** map of the
   tower representing `e` (`IsRep` and `φ o.top = e.eval`), not only the one `repOf_sound` picks.
   This is stronger, and needs no choice of `φ` in a statement. Its existence is `rep_exists`, and
   `integral_germ_real` states it at real points. The alternative is an existential `∃ φ, … ∧ ∀
   branches, …`. It is weaker, and the run's `φ` is not canonical in the statement.
2. **Branches are analytic germs with `expAn ℓ = φ u` (recommended),** not functions with a
   representative equation. The data then carry no proof terms (`ℓ : Lvl n → M z₀`). The
   function-level reading is `branch_exists_iff`'s right-hand side, and `mk` of any analytic
   logarithm is such a germ.
3. **A5a-S takes any checked certificate (recommended).** The run's answer `hr` is not needed for
   the structure form: `checkTowerIntegral c = true` suffices, as for any witness (rule 9c: "each
   stage's soundness lemma holds for any witness that passes its checks"). The headline A5a and
   A5a-R keep `hr`, so they are statements about `integrateExpr`'s answers (rule 9c: the
   certificate is the run's). `integral_germ` passes `hr` through only, since its proof needs
   `hc`; that is said in a comment.
4. **The root-sum path test goes to `Test/Kernel/` at build.** `decide +kernel` on the run for
   `1/(x² + 1)` takes 22.3 s and 7.7 GB, over `Test/`'s 6,144 MB per-job cap. The log-term path
   test (`1/x`, 4.3 GB with the whole draft) stays in `Test/`. The alternative is to state the root
   sum's data as a hand-supplied stand-in. That would be a stand-in (item 6), and the kernel run
   avoids it.
5. **Branch independence is left as prose.** Two branch choices give antiderivative germs with
   the same derivative, so they differ by a constant (the germ field's constants are `ℂ`). A
   corollary stating this is short (`constants` in `Germ.lean`) but is not asked for. Recommended:
   add it in A6, where the jumps between branches are the subject.

## Draft v2 (the review of `d63888ce`, 2026-11-19)

The review (`notes/reviews/2026-11-19-adr42.md`) found one Medium and six Lows, and agreed with
D1–D5. The lead's brief (quoted in the review note) directs each resolution:

| finding | resolution in v2 |
|---|---|
| M-1(a) | Item 10, Summary 6 and the failure-site row restated with the proved scope ("answers with a real point where ADR 0026's conditions hold"); a failure-site row and a degenerate row added for answers with no such point (`log(−(x² + 1))`). |
| M-1(b) | The instance proved: `negq_nonvacuous` (at `2i`, principal branch, `negqDom = ExpDomain.ofClosure` of the branch's germ; the span has no nonzero constant because the branch's derivative is `−4i/3 ≠ 0`), and `negq_integral_nonvacuous` (for every `integral` answer on it: `e` defined, the run's map exists). The run's `integral` answer there is pinned by `#guard` (the kernel run was killed at the 12 GB cap after 80 s; Commands run), and a test shows its ADR 0026 condition fails at every real `r`. The general case is assigned to A4-NG in the roadmap. Size: 128 lines (107 draft, 21 tests), against the review's first guess of 40–80. |
| M-1(c) | Item 10 labels the existence of non-excluded points as argued, proved at A6; Summary 6 and the roadmap's A6 say so. |
| L-1 | `path_inv_x` and `path_atan` conclude `integrateExpr e = .ran rc o h (.integral c hc) ∧ …`. |
| L-2 | `path_inv_x` also concludes `∀ᶠ t : ℝ in 𝓝 1, (t : ℂ)⁻¹ = realValAt t (1/x)`, proved from A5a-R's real-integrand clause. Mutant Y1 (the clause replaced by `True`) is in the spec and is now caught (item 8). |
| L-3 | (a) Summary 5 and `branch_exists_iff`'s docstring say "the antiderivative's branch layer is silent exactly at …", with A5a's full silent set the union of the two layers. (b) The roadmap's A6 notes that the excluded set is per `(L, D)`. (c) Degenerate rows for `uᵢ = 0` and an identically zero root-sum term, each backed by a proved lemma (`logArg_ne_zero`, `rootArg_ne_zero`); B1's equivalence argument cites them. |
| L-4 | `inv_x_silent_at_zero`: on the run's own certificate for `1/x`, at `0`, in every structure the run's map exists and no `φ` admits `LogBranches`. The `atan` control at `i` was not added (it would be a second 60 s, 7.7 GB kernel file); the review made it optional. |
| L-5 | A5a-b's estimate is 400–550. |
| L-6 | `rep_exists_of_kbridge` (A5a-S″). |

**Statement changes in v2, complete:** the conclusions of the tests `path_inv_x` (L-1, L-2) and
`path_atan` (L-1); the new statements `rep_exists_of_kbridge` (L-6), `logArg_ne_zero`,
`rootArg_ne_zero` (L-3(c)), `negq_nonvacuous`, `negq_integral_nonvacuous` (M-1(b)) and
`inv_x_silent_at_zero` (L-4), with the instance's data `negq`, `zI`, `negqDom` and its helper lemmas
(`cval_negq`, `cval_negq_zI`, `lnegq_analytic`, `lnegq_deriv_ne`, `negq_span_cond`, `negq_logs`).
**No v1 definition or statement changed** (D-E, D-B0–D-B2, D-A, D-P; A5a-S, A5a, A5a-X, A5a-NV,
A5a-R are as in v1, `diff` in Commands run); docstrings changed for L-3(a) and M-1(a).

## Context

- **ADR 0008:** `integrateExpr`, `ExprResult`, `Expr.eval`/`Defined`; `repOf_sound` (`IsRep`).
  **ADR 0005 S14′:** `checkTowerIntegral`, `checkTowerIntegral_sound_gen` (any differential hom, `C`
  algebraically closed, root sums over the distinct roots in `C`).
- **ADR 0037:** the germ field `M z₀` (`mk`, `deriv_mk`, `const_deriv`, `X_deriv`).
- **ADR 0040:** `cval`, `σC`, `cS r`, `cbridge` (the induction A5a-NV mirrors), `real_mem_of_eq`,
  `mk_zpow`. **ADR 0026:** `realValAt`, `Expr.Cond.RealHoldsAt`, `RealLocal`,
  `realLocal_of_conditions`.
- **ADR 0041:** `AnG`, `expAn`, `ExpDomain`, `cvalL`, `σZ`, `kbridge`, `cSDom`; Part III
  (A5a's scope) and its review's L-2 (the four points).

## Scope

In: `integrateExpr`'s `integral` answers (the transcendental case: `RischResult.integral` and its
certificate), pointwise at any `z₀ ∈ ℂ`, every branch choice for which a domain exists; the
embedding.

Out (the roadmap, unchanged from ADR 0041 v2): A7 (the algebraic routes, G0, Hyp, HypB and HypK
first), then A5b (`routeTrig3`/`routeTrig` as a composition layer on A5a and A7, with A4-NG as
its prerequisite), then A6 (whole intervals, real forms, crossing A5a's excluded points).
`integrateExpr`'s other answers: `notElementary` is ADR 0040's A3-T1 and A3-H. `report` and
`unknown` carry no antiderivative.

## Definitions for sign-off (Lean text: Appendix A)

In `Risch.Analytic`; at build in `Risch/Analytic/Antideriv.lean`.

- **D-E** `toK : Expr → ExprK QI`: structural, with `.rat q ↦ .cst (q : QI)`.
- **D-B0** `rootsC rs : Finset ℂ`: the distinct roots in `ℂ` of `R_rs` mapped from `ℚ` (exactly
  `checkTowerIntegral_sound_gen`'s index set at `C = ℂ`). `rootArg z₀ φ rs α`: `S_rs` mapped by `φ`
  and evaluated at `α`.
- **D-B1** `LogBranches z₀ φ c ℓ := ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2`.
- **D-B2** `RootBranches z₀ φ c ρ := ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ρ rs α ∈ AnG z₀ ∧
  expAn z₀ (ρ rs α) = rootArg z₀ φ rs α`.
- **D-A** `antiGerm z₀ φ c ℓ ρ := φ c.v + (c.logs.map fun cu => (cu.1 : M z₀) * ℓ cu.2).sum +
  (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum`.
- **D-P** `Lprin a z := Complex.log (cval a z)`: the principal branches, used by A5a-NV and A5a-R.
  It is the same as ADR 0041's test helper of the same name, now in the library.
- **D-N (v2, M-1(b); the instance's data):** `negq := −(x·x + 1)` (an `Expr`), `zI := 2i`,
  `negqDom := ExpDomain.ofClosure zI {mk zI (Lprin (toK negq))}`. No headline statement depends on
  them; they state the instance.
- There is **no new `instance`**.

Sanity tests (Appendix A, proved):

| test | what it shows | fails if |
|---|---|---|
| `toK (.rat 2) = .cst 2`, `toK_rat_ne` | the embedding keeps constants apart | `toK` collapsed or rescaled constants (E1) |
| `toK_eval` at `negDom` | values are preserved in a non-trivial structure | `toK` misread a node (E1, E2) |
| `logDeriv (exp X) = 1` | `logDeriv_expAn` on the identity | the branch lemma were wrong |
| `no_log_X_at_zero`, `no_log_Xinv_at_zero` (negative) | a zero and a pole have no local logarithm | `branch_exists_iff` dropped `g z₀ ≠ 0` (X1) |
| `log_X_at_one` (honest) | `X` has one at `1` | the excluded set were too large |
| empty certificate parts | `antiGerm = φ v`; branch conditions vacuous | `antiGerm` had a stray term |
| `path_inv_x` | `(φ v + log)′ = 1/z` at `r = 1` through the run | any stage were wrong on log terms (E1, B2, A2, A4, …) |
| `path_atan` | the arctangent's root sum at `r = 0` through the run | any stage were wrong on root sums (B3, A1, A3, R1, …) |

## Statements for sign-off (Appendix A)

| id | name | statement (short) | status |
|---|---|---|---|
| D-E′ | `toK_eval`, `toK_defined` | `(toK e).eval σ S X = e.eval S X`; `(toK e).Defined σ S X ↔ e.Defined S X` (any `σ : QI →+* L`) | proved |
| A5a-S | `integral_germ_struct` | `checkTowerIntegral o.T o.top c = true`, any `z₀`, `S`, `φ` with `IsRep e.subterms o.T o.vals S (X z₀) φ` and `φ o.top = e.eval S (X z₀)`, `LogBranches`, `RootBranches` → `(antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀)` | proved |
| A5a-S′ | `rep_exists` | `repOf e rc = .ok o`, `e.Defined S (X z₀)` → such a `φ` exists | proved |
| A5a | `integral_germ` | `integrateExpr e = .ran rc o h (.integral c hc)`, any `z₀`, `L`, `D` with `kbridge`'s hypotheses on `toK e`, `φ` representing `e` in `D.toExpLog`, branches → `∃ hF`, `(antiGerm …)′ = mk z₀ (cvalL L (toK e))` | proved |
| A5a-X | `branch_exists_iff` | `(∃ a ∈ AnG z₀, expAn z₀ a = p) ↔ ∃ g hg, g z₀ ≠ 0 ∧ p = mk z₀ g` | proved |
| A5a-NV | `real_principal_hyps` | `∀ s ∈ e.subterms, RealLocal r s` → `kbridge`'s four hypotheses for `toK e`, `Lprin`, `cSDom r` | proved |
| A5a-R | `integral_germ_real` | `integrateExpr`'s `integral`, ADR 0026's conditions at real `r` → `e` defined in `cSDom r`, a `φ` exists, and every `φ`, `ℓ`, `ρ` give `(antiGerm …)′ = mk (cval (toK e))` with `cval (toK e) = realValAt · e` on ℝ near `r` | proved |
| A5a-S″ (v2, L-6) | `rep_exists_of_kbridge` | `repOf e rc = .ok o`, `kbridge`'s four hypotheses on `toK e`, `L`, `D` at `z₀` → `e.Defined D.toExpLog (X z₀)` and a `φ` with `IsRep` and `φ o.top = e.eval …` exists | proved |
| A5a-D (v2, L-3(c)) | `logArg_ne_zero`, `rootArg_ne_zero` | `checkTowerIntegral T f c = true` → `φ uᵢ ≠ 0` for every `cu ∈ c.logs` and ring hom `φ` into a field; `rootArg z₀ φ rs α ≠ 0` for every `rs ∈ c.roots`, `α ∈ rootsC rs` | proved |
| A5a-NV′ (v2, M-1(b)) | `negq_nonvacuous`, `negq_integral_nonvacuous` | `kbridge`'s four hypotheses for `toK (log negq)`, `Lprin`, `negqDom` at `2i`; for every `integral` answer on `log negq`, `e` is defined in `negqDom`'s structure and the run's map exists | proved |

## The roadmap (ADR 0041 v2's Part III, unchanged in order)

**A5a → A7 (G0, Hyp, HypB, HypK first) → A5b → A6.** What A5a leaves to each:

- **A7.** Its route families read their answers in a curve's function field. A local branch of the
  curve at `z₀` gives a differential hom into `M z₀`, which plays `φ`'s role. A5a's `LogBranches`,
  `RootBranches`, `antiGerm` and `branch_exists_iff` apply unchanged to each route's explicit
  antiderivative (logs and root sums over the curve). The new parts are the curve branch and its
  excluded points (branch points, poles).
- **A5b.** It composes A5a (the `direct` answers through `routeExpr`'s `.base`) and A7's G0, Hyp,
  HypB and HypK statements with the `tan(qz/2)` pullback. Its prerequisite A4-NG uses
  `ExpDomain.ofClosure`, as A5a's `kbridge` hypotheses do.
  (2026-11-20, ADR 0046's review L-6:) A7's headlines stop at `routeExpr3`; A5b also states the
  lifts above it (`routeExpr4`, `routeExpr5`'s `base_eq`). See ADR 0046, "Roadmap after A7".
- **A4-NG (v2, review M-1(b)): also A5a's general non-vacuity case.** For every `integral` answer
  of `integrateExpr` with **no real point where ADR 0026's conditions hold** (e.g.
  `log(−(x² + 1))`, `x·log(−(x² + 1))`), A4-NG states that some `(z₀, L, D)` meets `kbridge`'s
  hypotheses: the negative-radicand domain applied to `Expr` logs. A5a proves the instance
  `log(−(x² + 1))` (`negq_nonvacuous`, at `2i`, by `ExpDomain.ofClosure`).
- **A6.** It crosses A5a's excluded points (`branch_exists_iff`'s complement) and glues the
  pointwise antiderivatives on intervals with real forms. Branch independence (decision 5) belongs
  there. **The excluded set is per `(L, D)`** (review L-3): `φ` is pinned by `IsRep` in
  `D.toExpLog`. A6 also proves **that non-excluded points exist** for each answer (review
  M-1(c); argued in A5a).

## Stages, estimates, stop triggers

Estimates are in Lean lines including tests. **Calibration (as ADRs 0040 and 0041):** composition
proofs cost about 2× a first guess, and the 2× is applied to the rows marked "comp.".

**A5a's actuals against ADR 0041's estimates** (the calibration's check):

| item | ADR 0041 (calibrated) | draft v1 | ratio to the low end |
|---|---|---|---|
| A5a (composition) | 300–500 | 417 (draft without the embedding) + 252 tests = 669 | 2.2× |
| A5a′ (the `Expr → ExprK` embedding) | 160–300 | 44 | 0.28× |
| total | 460–800 | 713 | within |

The embedding was over-estimated, because `toK` is structural and needs no `eval` case analysis
beyond `map_ratCast`. The composition was under-estimated. The excess is the non-vacuity induction
(`Lprin` to `real_principal_hyps`, 188 lines), which ADR 0041 did not price, and the two
kernel path tests (252 lines of tests in all). The total landed inside ADR 0041's combined range.

| stage | content | done in the draft | first guess | calibrated |
|---|---|---|---|---|
| A5a-b (build) | port the draft to `Risch/Analytic/Antideriv.lean` (648 lines in v2, all proved); tests `Test/Adr42.lean` (narrow import); the root-sum path test in `Test/Kernel/Adr42Atan.lean` (22.3 s, 7.7 GB alone); statement check `Test/Adr42Statements.lean` and `scripts/test_adr42_statements.py` (negative controls); lemma-map rows; mutation spec re-targeted at the library (harness rule 10); `fullsuite.sh`/`ci.yml` lines (item 14) | everything but the statement check and its script | 300–450 new (statement check, script) | **400–550** (v2, review L-5: ADR 0040's check and script came to 413 lines, ADR 0041's to 453, and this one pins more declarations, several with long signatures) |
| A7 | G0, Hyp, HypB, HypK first (then G0X, G0F, Sub): the curve branch as `φ`, A5a's branch layer reused | — | 400–800 (comp.) | 800–1,600 (unchanged; the reuse of A5a's branch layer may bring it to the low end) |
| A5b | the composition layer on A5a and A7 (ADR 0041 v2) | — | 150–300 (comp.) | 300–600 |
| A4-NG | A5b's prerequisite (ADR 0041 v2); also A5a's non-vacuity for answers with no real point where ADR 0026's conditions hold (v2, M-1(b); A5a proves the instance `log(−(x² + 1))`, 128 lines with its tests) | — | 150–250 (comp.) | 300–500 |
| A5b′ | the second chart, if A5b takes it | — | 100–200 (comp.) | 200–400 |
| A6 | whole intervals, real forms, branch independence | — | not estimated | — |

Timebox for A5a-b: 1 day. Past it, stop and report.

Stop triggers (stop and report to the lead):

- **A5a-S1:** the port needs a change to a signed-off definition or statement of ADRs 0008, 0040
  or 0041 (`Expr`, `ExprK`, `IsRep`, `checkTowerIntegral`, `cval`, `cS`, `ExpDomain`, `cvalL`,
  `kbridge`, `cSDom`).
- **A5a-S2:** a definition here must change at build (D-E, D-B0–D-B2, D-A, D-P).
- **A5a-S3:** `Test/Adr42.lean` or `Test/Adr42Statements.lean` exceeds `run_tests.py`'s 300 s
  default or the 6,144 MB parallel cap. The kernel test exceeds 120 s or 12 GB under the gate lock.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| statement | input | kind |
|---|---|---|
| A5a, A5a-R | `e` | problem data |
| A5a, A5a-R | `rc`, `o`, `h`, `c`, `hc` | the run's outputs, fixed by `hr : integrateExpr e = …` (computed from `e`) |
| A5a-S | `o`, `c`, `hc` | any checked certificate (a witness; the statement holds for every one that passes `checkTowerIntegral`) |
| all | `z₀` (or real `r`) | the point: the statement's free variable |
| A5a | `L`, `D` | the integrand's branch choice and its domain: a free mathematical choice, universally quantified (rule 9c: "that freedom is part of the statement"); `kbridge`'s hypotheses are its stated conditions |
| all | `φ` | every map representing `e` (universally quantified, decision 1) |
| all | `ℓ`, `ρ` | the antiderivative's branch choice, universally quantified; `LogBranches`/`RootBranches` are its stated conditions |

No sub-problem is chosen: the certificate's `uᵢ`, `R_rs`, `S_rs` are the run's, and `rootsC` is
computed from `R_rs`.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p`, zero derivation | not applicable (`M z₀`, ADR 0037) | — |
| `z₀` not real | A5a-S and A5a hold at every `z₀ ∈ ℂ`; A5a-R is stated at real `r` | statements |
| no log term, no root sum | `antiGerm = φ v`; the branch conditions are vacuous | test (empty certificate parts) |
| a log argument with a zero at `z₀` | no local logarithm; A5a is silent | `no_log_X_at_zero` (proved) |
| a log argument with a pole at `z₀` | no local logarithm; A5a is silent | `no_log_Xinv_at_zero` (proved) |
| a root-sum term vanishing at `z₀` | the same (`branch_exists_iff` on `rootArg`) | `branch_exists_iff` |
| a log argument `uᵢ = 0` (v2, L-3(c)) | impossible: the checker checks `uᵢ ≠ 0`, so `φ uᵢ ≠ 0` for every `φ` | `logArg_ne_zero` (proved) |
| a root-sum term identically `0` (v2, L-3(c)) | impossible: `rootOkG`'s `S·A − B = R·Q` with `B ≠ 0` gives `S(α)·A(α) = φ B ≠ 0` at each root, so `RootBranches` never asks for a logarithm of `0` | `rootArg_ne_zero` (proved) |
| an `integral` answer with no real point where ADR 0026's conditions hold (v2, M-1) | A5a-NV and A5a-R never apply; for `log(−(x² + 1))` the integrand's layer is met at `2i`; the general case is A4-NG's | `negq_nonvacuous`, `negq_integral_nonvacuous` (proved); `#guard` that the run answers `integral` there |
| the run's own certificate at its excluded point (v2, L-4) | `1/x` at `0`: no `LogBranches`, in every structure, for every `φ` | `inv_x_silent_at_zero` (proved) |
| `e` undefined at `z₀` under every branch choice | `kbridge`'s hypotheses fail; A5a claims nothing; A5a-S needs `IsRep` in some structure | statements |
| a non-analytic "branch" (`ℓ ∉ AnG`) | `expAn ℓ = 0 ≠ φ u` (`logArg_ne_zero`), so `LogBranches` already fails; the same for root sums (`rootArg_ne_zero`) | mutant B1 (argued equivalent) |
| repeated roots of `R_rs` | `rootsC` takes distinct roots, as `checkTowerIntegral_sound_gen` does | definition |
| a different `φ` | every `IsRep` map works (decision 1) | statement |
| inputs beyond the call site | A5a-S: any checked certificate, any structure | statement |

### 3. Honest-input controls

A5a has no reject exit. Its exclusion (`branch_exists_iff`) has an honest control:
`log_X_at_one`, and the two path tests, whose arguments (`x` at `1`, `x ± i` at `0`) are not
excluded. The run-level control `inv_x_silent_at_zero` (v2) has its honest side in `path_inv_x`:
the same certificate at `1`.

### 4. No unstated signatures

Every stage has a stated lemma (Statements). The proof helpers `logDeriv_expAn`, `ratCast_deriv`,
`antiGerm_deriv`, `cvalL_Lprin`, `toK_allSub`, `mem_toK_subterms`, `cval_toK_real` and
`realLocal_sub` are proved, and so are v2's `cval_negq`, `cval_negq_zI`, `lnegq_analytic`,
`lnegq_deriv_ne`, `negq_span_cond` and `negq_logs`.

### 5. Path coverage

`integrateExpr`'s `integral` answer flows through:
- the run (`hr`);
- `repOf_sound` (`φ`, `rep_exists`);
- `checkTowerIntegral_sound_gen` (A5a-S);
- the branch layer: `LogBranches` for log terms, `RootBranches` for root sums;
- the embedding and `kbridge` (A5a);
- at real points, `real_principal_hyps` and `cval_toK_real` (A5a-R).

**Both end-to-end tests run through every stage on real examples, with the run computed by the
kernel:** `path_inv_x` (the log-term branch) and `path_atan` (the root-sum branch). Since v2
(L-1) their conclusions name the run's answer, so the path coverage is in the statements, not only
in the proofs. `integrateExpr`'s
other answers are out of scope (Scope).

### 6. Stand-ins

None. Both path tests take the run's certificate from the kernel (`inv_x_log1`, `e2_atan`), not
from a hand-supplied output.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the embedding misreads a constant or a node | `toK_eval`, `toK_defined` |
| the antiderivative germ is not an antiderivative in some structure | `integral_germ_struct`, `antiGerm_deriv`, `logDeriv_expAn` |
| the run's map does not exist where `e` is defined | `rep_exists` |
| the integrand's reading under branches `L` is not the derivative | `integral_germ` |
| a branch is not a logarithm, or its derivative depends on the branch | `logDeriv_expAn`, `antiGerm_deriv` |
| the excluded points are wrong (too many or too few) | `branch_exists_iff` |
| no branch choice with a domain exists, for an answer with a real point where ADR 0026's conditions hold (item 10) | `real_principal_hyps`, `integral_germ_real` |
| no branch choice with a domain exists, for an answer with no such real point (e.g. `log(−(x² + 1))`; item 10, v2 M-1) | `negq_nonvacuous`, `negq_integral_nonvacuous` (the instance; the general case is assigned to A4-NG) |
| the run's map does not exist for a branch choice with a domain (v2, L-6) | `rep_exists_of_kbridge` |
| a log argument or root-sum term is `0`, so no branch exists anywhere (v2, L-3(c)) | `logArg_ne_zero`, `rootArg_ne_zero` |
| the real-point meaning differs from the real integrand | `integral_germ_real`, `cval_toK_real` |
| `cvalL` with principal branches is not `cval` | `cvalL_Lprin` |
| the root sums are summed over the wrong index set | `antiGerm_deriv` (it matches `checkTowerIntegral_sound_gen` term by term) |
| the meaning is vacuous on log terms (no example) | `integral_germ_real`, `real_principal_hyps` (the path test `path_inv_x` is in the test file) |
| the meaning is vacuous on root sums (no example) | `branch_exists_iff`, `integral_germ_real` (the path test `path_atan` is in the kernel file) |

`check_failure_sites.py` output: see "Commands run".

### 8. Mutation table (the shared harness, `--strict-listings`)

The spec is `~/scratch/adr42/lean/mutants-a5a.json` (in the repo beside the draft). It holds the
draft and both test files, with 21 `prop_mutants` (v1's 14, the review's Y1, and v2's V1–V3, H3,
K1, K2) and no listings. The harness is `origin/main`'s `scripts/mutate_common.py` (at `6ac2a04a`
for v2; it now also reports per-run times and timeout/inconclusive counts), copied to
`~/scratch/adr42/lean/mutate_common_main.py` with `proclimit.py`. The test files have no `import`
line. Their one `#guard` (v2: the run answers `integral` on `log(−(x² + 1))`) is not on a mutated
path, so the proofs-on table is the evidence.

Command (from `~/scratch/adr42/lean`, v2): `nice -n 19 python3 mutate_common_main.py mutants-a5a.json --root ~/scratch/wt-adr42 --strict-listings`. Output (`mut-v2.out`):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (76.1 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (75.7 s)
E1 toK reads rat q as 2q: 0 #guard failures, 6 other errors -> caught (proofs on)
E2 toK reads log as exp: 0 #guard failures, 9 other errors -> caught (proofs on)
B1 LogBranches without analyticity (argued equivalent: expAn is 0 off AnG, phi u is nonzero): 0 #guard failures, 4 other errors -> caught (proofs on)
B2 LogBranches: the branch is the argument itself, not its logarithm: 0 #guard failures, 3 other errors -> caught (proofs on)
B3 RootBranches: the branch is S(alpha) itself: 0 #guard failures, 2 other errors -> caught (proofs on)
A1 antiGerm without the root sums: 0 #guard failures, 1 other errors -> caught (proofs on)
A2 antiGerm with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
A3 antiGerm without the root coefficient alpha: 0 #guard failures, 1 other errors -> caught (proofs on)
A4 antiGerm without v: 0 #guard failures, 2 other errors -> caught (proofs on)
R1 rootArg reads S at -alpha: 0 #guard failures, 3 other errors -> caught (proofs on)
X1 branch_exists_iff without g z0 /= 0: 0 #guard failures, 11 other errors -> caught (proofs on)
P1 Lprin without the logarithm: 0 #guard failures, 6 other errors -> caught (proofs on)
H1 integral_germ without hlogA: 0 #guard failures, 3 other errors -> caught (proofs on)
H2 integral_germ_struct for any phi (no IsRep): 0 #guard failures, 3 other errors -> caught (proofs on)
Y1 integral_germ_real without the real-integrand clause (review L-2; now read by path_inv_x): 0 #guard failures, 1 other errors -> caught (proofs on)
V1 negq is x^2+1 (positive on R): the instance is no longer one without a real point: 0 #guard failures, 2 other errors -> caught (proofs on)
V2 negqDom generated by the empty set (the trivial domain), not by the branch: 0 #guard failures, 2 other errors -> caught (proofs on)
V3 the instance at the real point 0 instead of 2i: 0 #guard failures, 2 other errors -> caught (proofs on)
H3 rep_exists_of_kbridge without hlogA: 0 #guard failures, 2 other errors -> caught (proofs on)
K1 logArg_ne_zero for any certificate (no hc): 0 #guard failures, 1 other errors -> caught (proofs on)
K2 rootArg_ne_zero for any certificate (no hc): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 21 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

**No survivor, so none is listed.** v1's 14 mutants are caught again (their error counts grew
where v2's new lemmas and tests also break, e.g. E1 4 → 6, P1 3 → 6). v2's seven new mutants, with
their sites (`mutsites/run2.py`, output `sites-v2.out`; `(r` and `:` are the `example (r : ℝ)` and
`example :` lines), all by meaning:

- **Y1** (`integral_germ_real`'s real-integrand clause replaced by `True`; the review's mutant):
  at `path_inv_x`, whose real-valued conclusion is read from the clause (L-2). It survived on v1.
- **V1** (`negq := x² + 1`): at the test that its ADR 0026 condition fails at every real `r`
  (`x² + 1 > 0` everywhere) and at `cval_negq`.
- **V2** (`negqDom` generated by `∅`): at `negq_nonvacuous` (the branch's germ is not in the
  trivial domain) and at the generator-membership test.
- **V3** (the instance at `0` instead of `2i`): at `cval_negq_zI` (`−(0 + 1) = −1 ≠ 3`, and `−1`
  is not in the slit plane) and at `lnegq_deriv_ne` (the derivative `2z/(z² + 1)` vanishes at `0`).
- **H3** (`rep_exists_of_kbridge` without `hlogA`): at `rep_exists_of_kbridge` (`kbridge` needs
  it); its error in `negq_integral_nonvacuous` is proof shape.
- **K1, K2** (`logArg_ne_zero`, `rootArg_ne_zero` without `hc`): each at its own lemma; both
  statements are false without the check (`logs = [(1, 0)]`; a root sum with `S = 0`).

v1's sites (below) were located on v1 (`sites.out`): To see where each mutant breaks, each was compiled once
more from the same text (`~/scratch/adr42/lean/mutsites/run.py`, output `sites.out`), and the
errors were mapped to their declarations. The locator names two of them oddly, as `:` and `{n`:
these are the `example :` and `example {n …}` lines, mapped by line number.

- **E1** (`toK` reads `rat q` as `2q`): by meaning at `toK_eval` (`σ (2q) ≠ q`), at the sanity
  test `toK (.rat 2) = .cst 2`, at `cval_toK_real` (the constant's real value) and at
  `path_atan`.
- **E2** (`toK` reads `log` as `exp`): by meaning at `toK_eval`, `toK_defined`, `cval_toK_real` and
  `real_principal_hyps`.
- **B1** (`LogBranches` without `ℓ u ∈ AnG`): **argued equivalent by meaning**. Off `AnG`,
  `expAn` is `0`, while `φ u ≠ 0` (`φ` is a ring hom out of a field, and `checkTowerIntegral`
  checks `u ≠ 0`), so the weakened condition is still unsatisfiable without analyticity. It is
  caught by proof shape at `antiGerm_deriv` (`logDeriv_expAn` needs `AnG`) and at `path_inv_x`.
- **B2** (the branch is `φ u` itself, not a logarithm): by meaning at `antiGerm_deriv` (the
  derivative would be `(φ u)′`, not `logDeriv (φ u)`), and at `path_inv_x` (`log ≠ X`).
- **B3** (the same for root sums): by meaning at `antiGerm_deriv` and `path_atan`.
- **A1, A2, A3** (`antiGerm` without the root sums; every log coefficient `1`; without the root
  coefficient `α`): by meaning at `antiGerm_deriv`, whose right-hand side keeps those terms. The
  path tests are not reached: in the proofs-on mode an error does not propagate. By meaning,
  `path_atan` would fail under A1 and A3. `path_inv_x` is unchanged under A2, since its
  coefficient is `1`.
- **A4** (`antiGerm` without `v`): by meaning at `antiGerm_deriv` and at the empty-certificate test
  (`antiGerm = φ v`).
- **R1** (`rootArg` at `−α`): by meaning at `integral_germ_struct` (the terms no longer match
  `checkTowerIntegral_sound_gen`'s), and by proof shape at `path_atan`.
- **X1** (`branch_exists_iff` without `g z₀ ≠ 0`): by meaning at `branch_exists_iff` (the
  right-to-left direction fails at a zero) and at `no_log_X_at_zero`, `no_log_Xinv_at_zero` and
  `log_X_at_one`. Its error in `path_atan` is proof shape.
- **P1** (`Lprin` without the logarithm): by meaning at `cvalL_Lprin` and `real_principal_hyps`
  (`exp (cval a) ≠ cval a`).
- **H1** (`integral_germ` without `hlogA`): by meaning at `integral_germ` (`kbridge` needs it;
  ADR 0041's X7). Its error in `integral_germ_real` is proof shape.
- **H2** (`integral_germ_struct` for any `φ`): by meaning at `integral_germ_struct` (a `φ` not
  commuting with the derivations breaks the identity). Its error in `integral_germ` is proof shape.

**By proof shape only:** B1, which is argued equivalent. The proofs-on caveat of ADR 0037 applies:
a compile failure is weaker evidence than a `#guard`. Here the path tests are kernel theorems on
the run's own answers, and they carry the meaning for E1, B1, B2, B3, R1 and X1.

### 9. Corpus reach

No reach claim: A5a adds a meaning to existing answers and changes none.

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| A5a-S | structures `S`, maps `φ`, branches `ℓ`, `ρ` | `integral_germ_real` (`S = (cSDom r).toExpLog`, `φ` from `rep_exists`) with `branch_exists_iff`; both path tests |
| A5a, answers with a real point where ADR 0026's conditions hold | branch choices `L` with a domain `D`, `φ`, `ℓ`, `ρ` | `real_principal_hyps` (`Lprin`, `cSDom r`) at every such real `r` (the brief's route: `cSDom` and `cbridge`'s induction); `rep_exists_of_kbridge`; both path tests (proved) |
| A5a, answers with no such point (v2, M-1) | the same | the instance `log(−(x² + 1))`: `negq_nonvacuous`, `negq_integral_nonvacuous` at `2i` (proved); the general case: **A4-NG** (assigned) |
| the branch layer | `ℓ`, `ρ` | `branch_exists_iff` outside the excluded set (proved); that non-excluded points exist for each answer: **argued** (the excluded set is discrete), **proved at A6** (v2, M-1(c)); for the path examples, proved (`path_inv_x` log terms, `path_atan` root sums) |

Each has a failure-site row.

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

- `no_log_X_at_zero` and `no_log_Xinv_at_zero` are genuinely false claims: a zero and a pole. They
  are next to the honest `log_X_at_one`, and the same `X` at a different point.
- `toK_rat_ne` is next to the honest `toK (.rat 2) = .cst 2`.
- `inv_x_silent_at_zero` (v2, L-4) is a genuinely false claim on the run's own certificate (a
  branch of `log x` at `0`), next to the honest `path_inv_x` (the same certificate at `1`). Its
  non-vacuity is part of its statement: the run's map exists at `0` in every structure.

### 13. Implementations of a level's questions

Not applicable: A5a implements no level's question.

### 14. Statement check in ci.yml

At the build (A5a-b): `scripts/test_adr42_statements.py` joins `ci.yml`'s statement step in the
same merge that adds it to `fullsuite.sh`. The script names no documentation path (the
`test_docs_only.sh` tripwire, CLAUDE.md rule 12).

## Build log (A5a-b, 2026-11-19; branch `adr42-a5a-build`, worktree `~/scratch/wt-adr42b`)

Started from `main` at `6ac2a04a`, with `.lake/build` copied from `~/scratch/wt-adr42` (CLAUDE.md
rule 13; `lake build Risch` 135.28 s, 4,772 jobs), then merged `main` at `f7941712` (this ADR,
signed off as v2, landed docs-only at `d4ce3ffe`; no `Risch/` change in the merge).

| step | commit | result |
|---|---|---|
| port | `3588b6d9` | `Risch/Analytic/Antideriv.lean` (650 lines): the draft v2, **body identical** (`diff` from `open Filter Topology` on prints nothing; only the module docstring's title and a sign-off line changed). `Test/Adr42.lean` (204 lines) and `Test/Kernel/Adr42Atan.lean` (123 lines): the tests, with a narrow import and `noncomputable section` (the draft's tests ran inside the draft's). `lake build Risch` passed (4,773 jobs); `check_imports.py` passed (815 files); no `sorry`; every printed axiom line is `[propext, Classical.choice, Quot.sound]`; the `#guard` passes. |
| statement check | `1623b3bb` | `Test/Adr42Statements.lean` (248 lines): 13 statements verbatim (`toK_eval`, `toK_defined`, `integral_germ_struct`, `rep_exists`, `integral_germ`, `branch_exists_iff`, `real_principal_hyps`, `integral_germ_real`, `rep_exists_of_kbridge`, `logArg_ne_zero`, `rootArg_ne_zero`, `negq_nonvacuous`, `negq_integral_nonvacuous`), each with `type_of%` `rfl` (at a common universe for `logArg_ne_zero`'s `Type*`) and `#same_binders`; body pins of D-E (per constructor), D-B0–D-B2, D-A, D-P and D-N. `scripts/test_adr42_statements.py` (235 lines): `Adr42Statements negative control passed (2 positive, 23 negative controls; path-test statement check passed, 3 negative controls)`, 113.54 s, exit 0. Each control was compiled once more to read its first error (rule 12): all 23 fail on a type error (`binders differ` for the binder-kind control) at the perturbed text; the "without a hypothesis" controls drop the argument from the proof too. **The path-test statement check (review L-1):** the signed-off statements of `path_inv_x`, `inv_x_silent_at_zero` and `path_atan` must occur verbatim, once, in their test files; its controls (the run's answer dropped, the real-integrand conclusion dropped, `path_atan` moved) each fail it. The script names no documentation path. **Trust base (reported):** the new script; one line each in `scripts/fullsuite.sh` and `.github/workflows/ci.yml`'s statement step (item 14), in the same merge; and rows in `scripts/run_tests.py`'s `TIMED` (`Test/Kernel/Adr42Atan.lean`: 300 s) and `RSS_MB` (12,000 MB) tables, in their established pattern (no logic changed), so the 7.7 GB kernel test runs in the sequential phase (decision 4). |
| lemma map | `a3596698` | rows RISCH-0042-1..4 (`proved`). `check_lemma_map.py`: `passed (281 proved rows, 24 superseded rows, 22 headlines checked, 599 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`; `--text-only` passed. Before the rows, `test_preflight.sh` failed 4 cases on exactly this (the new statements had no `proved` row), as it should. |
| mutation (library) | this commit | `notes/decisions/0042-mutants.json`: draft `../../Risch/Analytic/Antideriv.lean`, tests `../../Test/Adr42.lean`, `../../Test/Kernel/Adr42Atan.lean` (harness rule 10, narrow imports dropped). `main`'s `scripts/mutate_common.py --strict-listings`: `21 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []`, exit 0; **identical** to the draft v2 run (item 8) apart from per-run times and the library mode's first line `proofs sorried (rule 12): 27; kept: []`. |
| CI self-tests | — | `ci.yml` and CI-reachable scripts changed, so all four were run: `test_docs_only.sh` (all ok), `test_gate_merge.sh` (all ok), `test_preflight.sh` (all ok, after the lemma-map rows), `test_ci_local.sh` (all ok; a first run failed only `busy-detected`, a load-dependent case: `mean other cores '25.2' -> '32.0'` with the machine's load average near 25, and passed on the re-run); each final exit 0. `scripts/ci_local/test_run_steps.py` passed too. |
| timing (A5a-S3) | — | Under `flock ~/scratch/ci-local/lock timeout 600`: `Test/Adr42.lean` 5.52 s, 4,240,568 KB; `Test/Adr42Statements.lean` 2.44 s, 3,879,700 KB; `Test/Kernel/Adr42Atan.lean` 41.95 s, 7,698,908 KB. Under the 300 s default and the 6,144 MB cap (the first two), and under 120 s and 12 GB (the kernel file). **A5a-S3 did not fire.** |

**Stop triggers:** A5a-S1 did not fire (no signed-off definition or statement of ADRs 0008, 0040 or
0041 changed). A5a-S2 did not fire (no definition of this ADR changed at build: the body is
identical). A5a-S3 did not fire (above). **Size:** 1,581 lines new: 650 library, 204 + 123 tests,
248 statement check, 235 script, 121 spec. The statement check and its script, the part the
estimate called new, came to 483 lines, inside v2's 400–550 (v1's 300–450 would have been
exceeded, as the review's L-5 predicted).

**Merged** through the gate on 2026-11-20: merge `03954016`, CI record `bb3d9e37` (passed, 0h46m01s,
`Busy: yes`; routecheck skipped, no relevant change). **Trust base signed off retroactively by the
lead (2026-11-20):** `scripts/test_adr42_statements.py`, its `fullsuite.sh` and `ci.yml` lines, and
`run_tests.py`'s 300 s / 12,000 MB entry for `Test/Kernel/Adr42Atan.lean` (established pattern). The
lead's note for future merges: stop for trust-base sign-off before the gate, not after.

## Commands run (2026-11-19)

All correctness runs use `nice -n 19` with no gate lock, compiled from `~/scratch/wt-adr42`
(`main` at `9d0538da`).

- **Reservation:**
  - `git worktree add ~/scratch/wt-adr42 -b adr42-a5a origin/main`, then the commit adding row
    0042 to `RESERVED.md` (and updating row 0041's status), `b8bb23de`.
  - Merged docs-only under `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/adr42/reserve_merge.sh`:
    `docs_only: docs-only`, `9a47560f..9d0538da  HEAD -> main`, exit 0.
- **Build:** `.lake/build` was copied from `~/scratch/wt-adr41b` (rule 13), then
  `lake build Risch` ran: `Build completed successfully (4717 jobs)`, 2.05 s.
- **Probes** (`~/scratch/adr42/probe/`):
  - `P1.lean`, the run's answers:
    - `1/x`: `integral n=0 logs=1 roots=0 logx=true coef1=true`;
    - `x`: `integral … logs=0 roots=0`;
    - `x·eˣ`: `integral n=1 logs=0 roots=0`;
    - `1/(x² + 1)`: `integral n=0 logs=0 roots=1`.

    `inv_x_log1` by `decide +kernel`: 3.65 s and 4.19 GB for the whole file.
  - `P2.lean`, the root sum of `1/(x² + 1)`: `R=[(1 : Rat)/4, 0, 1, 0] S0x=true … S1p2=true
    S2=true`, that is, `R = Z² + 1/4` and `S = x + 2Z`.
  - `P3.lean`: `isAtan e2 = true` by `decide +kernel`, 22.31 s and 7,666,288 KB.
- **The draft:** `cat DraftA5a.lean TestsA5a.lean > …; lake env lean`: exit 0, 5.83 s,
  4,266,916 KB, no `sorry`, no warning.
  - With `KernelA5a.lean` also appended (`AllA5a.lean`): exit 0, 52.89 s, 7,754,764 KB, no
    `sorry`, no warning.
  - Axioms: all eight printed declarations use `[propext, Classical.choice, Quot.sound]`.
- **The mutation run (item 8):** see its output.
- **The failure-site check:** `python3 check_failure_sites_main.py notes/decisions/0042-analytic-a5a.md --section "7.
  Failure-site table" --draft ~/scratch/adr42/lean/AllA5a.lean --root ~/scratch/wt-adr42`
  (`origin/main`'s script): `failure-site check passed (12 rows, …)`, exit 0, every row `ok`.

- **v2 (2026-11-19, after the review):** from `~/scratch/wt-adr42` (`Risch` unchanged since
  `9d0538da`), `nice -n 19`, no lock.
  - Provenance of the review: `python3 -I ~/scratch/adr42/prov/prov42.py …` (output in the review
    note).
  - The kernel run on `log(−(x² + 1))` (`~/scratch/adr42/probe/P4.lean`,
    `isIntegral (.log negq) = true` by `decide +kernel`, under `systemd-run -p MemoryMax=12G`):
    `Command terminated by signal 15`, 79.67 s, exit 143 (killed at the 12 GB cap). So the
    `integral` answer is pinned by `#guard` (compiled), and the instance is proved for every
    `integral` answer.
  - `cat DraftA5a.lean TestsA5a.lean > …; lake env lean`: exit 0, 11.83 s, 4,277,404 KB, no warning.
  - `AllA5a.lean` (all three files) under `systemd-run -p MemoryMax=12G`: exit 0, 70.38 s,
    7,780,564 KB, no warning; `grep -c sorry`: 0, 0, 0. Axioms: all twelve printed declarations
    use `[propext, Classical.choice, Quot.sound]`.
  - `diff` of v1's and v2's `DraftA5a.lean`: only the header docstring, `branch_exists_iff`'s
    docstring, and the appended v2 section; no v1 definition or statement changed.
  - The mutation run (item 8): 21 caught, exit 0.
  - The failure-site check, as below on v2: `failure-site check passed (15 rows, draft
    /home/claude/scratch/adr42/lean/AllA5a.lean)`, exit 0, every row `ok`.

## Appendix A: the Lean draft v2 (verbatim; compiled in this order: `DraftA5a.lean`, `TestsA5a.lean`, `KernelA5a.lean`)

### `DraftA5a.lean`

```lean
import Risch.Analytic.Branch

/-!
# ADR 0042 (the analytic model, stage A5a), draft v2: the pointwise meaning of `integrateExpr`'s
`integral` answers

* **D-E** `toK : Expr → ExprK ℚ(i)` (ADR 0041's decision 6): the embedding, `rat q ↦ cst q`.
  `toK_eval`, `toK_defined`: it preserves values and definedness in every structure, for every
  ring hom `σ` of the constants.
* **D-B1** `LogBranches z₀ φ c ℓ`: for each log term `(cᵢ, uᵢ)` of the certificate `c`, the chosen
  germ `ℓ uᵢ` is analytic at `z₀` and `exp (ℓ uᵢ) = φ uᵢ` (a **local logarithm** of `φ uᵢ`; keyed
  by the argument `uᵢ`, not by its position). **D-B2** `RootBranches z₀ φ c ρ`: the same for every
  root-sum term `S_rs(α)` (`α` a root of `R_rs` in `ℂ`), keyed by `(rs, α)`.
* **D-A** `antiGerm z₀ φ c ℓ ρ = φ v + Σ cᵢ·ℓ uᵢ + Σ_rs Σ_α α·ρ rs α`: the certificate's
  antiderivative, read through `φ` with the chosen branches.
* **A5a-S** `integral_germ_struct`: if `integrateExpr e` answers `integral` with certificate `c`,
  then in **every** exp/log structure `S` on the germ field at **any** `z₀ ∈ ℂ`, for every map `φ`
  of the run's tower representing `e` there (`IsRep`; it exists when `e` is defined: `repOf_sound`)
  and every choice of branches `ℓ`, `ρ`, `(antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀)`.
* **A5a** `integral_germ` (the headline, the brief's shape): with the integrand read by `kbridge`
  (branches `L` per `log` argument and a domain `D` containing them; ADR 0041),
  `(antiGerm …)′` is the germ of `cvalL L (toK e)`. **Two independent layers of branch choice:**
  `L` (the integrand) and `ℓ`, `ρ` (the antiderivative).
* **A5a-X** `branch_exists_iff` (**the excluded points**): a germ `p` has a local logarithm iff it
  is the germ of a function analytic and nonzero at `z₀`. So **the antiderivative's branch layer**
  is silent exactly where some `φ uᵢ` or `S_rs(α)` has a zero or a pole at `z₀` (A6 crosses those
  points). A5a's full silent set is the union with **the integrand's layer** (`kbridge`'s
  hypotheses on `(L, D)`, `IsRep` in `D`'s structure); since `IsRep` pins `φ` in `D.toExpLog`, the
  branch layer's excluded set depends on `(L, D)` (review L-3).
* **A5a-NV** `real_principal_hyps`: at a real `r` where ADR 0026's conditions hold
  (`RealLocal`), the principal branches and ADR 0041's `cSDom r` satisfy `kbridge`'s hypotheses
  for `toK e` (as ADR 0040's `cbridge`); with `repOf_sound` and `branch_exists_iff`, A5a's
  hypotheses are met (`integral_germ_real`), **for answers with a real point where ADR 0026's
  conditions hold** (review M-1).
* **v2 (the review of `d63888ce`).** `rep_exists_of_kbridge` (L-6: the run's map exists for every
  `(L, D)` meeting `kbridge`'s hypotheses). `logArg_ne_zero`, `rootArg_ne_zero` (L-3(c): no log
  argument and no root-sum term is `0`, by the checker's `uᵢ ≠ 0` and `rootOkG`).
  `negq_nonvacuous`, `negq_integral_nonvacuous` (M-1(b): `log(−(x² + 1))`, an `integral` answer
  with no real point where ADR 0026's conditions hold, at the non-real point `2i` with
  `ExpDomain.ofClosure`). The general case is A4-NG's (ADR 0041).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch Risch.Build Risch.Interval Risch.M2I Risch.Trig

/-! ## D-E: the embedding `Expr → ExprK ℚ(i)` -/

/-- **D-E.** `Expr` as `ExprK ℚ(i)`: the same tree, `rat q ↦ cst q`. -/
def toK : Expr → ExprK QI
  | .x => .x
  | .rat q => .cst (q : QI)
  | .add a b => .add (toK a) (toK b)
  | .mul a b => .mul (toK a) (toK b)
  | .neg a => .neg (toK a)
  | .inv a => .inv (toK a)
  | .zpow a k => .zpow (toK a) k
  | .exp a => .exp (toK a)
  | .log a => .log (toK a)

section Embed

variable {L : Type} [Field L] [Differential L]

/-- **D-E, values.** For every ring hom `σ` of the constants. -/
theorem toK_eval (σ : QI →+* L) (S : ExpLog L) (X : L) (e : Expr) :
    (toK e).eval σ S X = e.eval S X := by
  induction e with
  | x => rfl
  | rat q => show σ ((q : ℚ) : QI) = (q : L); exact map_ratCast σ q
  | add a b iha ihb => simp only [toK, ExprK.eval, Expr.eval, iha, ihb]
  | mul a b iha ihb => simp only [toK, ExprK.eval, Expr.eval, iha, ihb]
  | neg a iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | inv a iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | zpow a k iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | exp a iha => simp only [toK, ExprK.eval, Expr.eval, iha]
  | log a iha => simp only [toK, ExprK.eval, Expr.eval, iha]

/-- **D-E, definedness.** -/
theorem toK_defined (σ : QI →+* L) (S : ExpLog L) (X : L) (e : Expr) :
    (toK e).Defined σ S X ↔ e.Defined S X := by
  induction e with
  | x => exact Iff.rfl
  | rat q => exact Iff.rfl
  | add a b iha ihb => simp only [toK, ExprK.Defined, Expr.Defined, iha, ihb]
  | mul a b iha ihb => simp only [toK, ExprK.Defined, Expr.Defined, iha, ihb]
  | neg a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha]
  | inv a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]
  | zpow a k iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]
  | exp a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]
  | log a iha => simp only [toK, ExprK.Defined, Expr.Defined, iha, toK_eval]

end Embed

/-! ## D-B, D-A: branches and the antiderivative germ -/

section Anti

variable (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n}

/-- The roots of a root sum's `R` in `ℂ` (distinct), as `checkTowerIntegral_sound_gen` sums them. -/
def rootsC (rs : RootSumX n) : Finset ℂ :=
  open Classical in ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ)).roots.toFinset

/-- `S_rs(α)` read through `φ`. -/
def rootArg (φ : Lvl n →+* M z₀) (rs : RootSumX n) (α : ℂ) : M z₀ :=
  ((CompPoly.CPolynomial.toPoly rs.S).map φ).eval (algebraMap ℂ (M z₀) α)

/-- **D-B1.** Chosen local logarithms of the certificate's log arguments, keyed by argument. -/
def LogBranches (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀) : Prop :=
  ∀ cu ∈ c.logs, ℓ cu.2 ∈ AnG z₀ ∧ expAn z₀ (ℓ cu.2) = φ cu.2

/-- **D-B2.** Chosen local logarithms of the root-sum terms `S_rs(α)`, keyed by `(rs, α)`. -/
def RootBranches (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ρ : RootSumX n → ℂ → M z₀) :
    Prop :=
  ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ρ rs α ∈ AnG z₀ ∧ expAn z₀ (ρ rs α) = rootArg z₀ φ rs α

/-- **D-A.** The certificate's antiderivative `v + Σ cᵢ·log uᵢ + Σ_rs Σ_α α·log S_rs(α)`, read
through `φ` with the chosen branches. -/
def antiGerm (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) : M z₀ :=
  φ c.v + (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum

/-- The logarithmic derivative of `exp a` is `a′` (for analytic `a`). -/
theorem logDeriv_expAn {a : M z₀} (ha : a ∈ AnG z₀) :
    Differential.logDeriv (expAn z₀ a) = a′ := by
  obtain ⟨g, hg, rfl⟩ := ha
  have hne := expAn_ne_zero (z₀ := z₀) (a := mk z₀ g hg.meromorphicAt) ⟨g, hg, rfl⟩
  have hd : (expAn z₀ (mk z₀ g hg.meromorphicAt))′ =
      (mk z₀ g hg.meromorphicAt)′ * expAn z₀ (mk z₀ g hg.meromorphicAt) := by
    rw [expAn_mk hg, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hg.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.cexp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]
  rw [Differential.logDeriv, hd, mul_div_assoc, div_self hne, mul_one]

theorem ratCast_deriv (q : ℚ) : ((q : M z₀))′ = 0 := by
  rw [← map_ratCast (algebraMap ℂ (M z₀)) q]; exact const_deriv z₀ _

/-- **The derivative of the antiderivative germ**, for any `φ` commuting with the derivations. -/
theorem antiGerm_deriv (φ : Lvl n →+* M z₀) (c : TowerIntegralCert T f) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    (antiGerm z₀ φ c ℓ ρ)′ = (φ c.v)′ +
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * Differential.logDeriv (φ cu.2)).sum +
      (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        algebraMap ℂ (M z₀) α * Differential.logDeriv (rootArg z₀ φ rs α)).sum := by
  rw [antiGerm, map_add, map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu hcu => ?_
    obtain ⟨hA, hE⟩ := hℓ cu hcu
    simp only [Function.comp_apply, Derivation.leibniz, ratCast_deriv, smul_eq_mul, mul_zero,
      add_zero]
    rw [← hE, logDeriv_expAn z₀ hA, mul_comm]
  · refine List.map_congr_left fun rs hrs => ?_
    simp only [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨hA, hE⟩ := hρ rs hrs α hα
    rw [Derivation.leibniz, const_deriv, smul_zero, add_zero, smul_eq_mul, ← hE,
      logDeriv_expAn z₀ hA, mul_comm]

end Anti

/-! ## A5a-S and A5a: the headlines -/

/-- **A5a-S (structure form).** For any certificate `c` that `checkTowerIntegral` accepts on the
run's tower and top value (in particular the one of an `integral` answer of `integrateExpr e`), in
every exp/log structure `S` on the germ field at any `z₀ ∈ ℂ`, for every map `φ` of the run's
tower that represents `e` there, and every choice of local logarithms `ℓ` (of the log arguments)
and `ρ` (of the root-sum terms), the antiderivative germ has derivative `e`'s value. -/
theorem integral_germ_struct (e : Expr) (o : RepOut)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (z₀ : ℂ) (S : ExpLog (M z₀))
    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals S (X z₀) φ)
    (htop : φ o.top = e.eval S (X z₀)) (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    (antiGerm z₀ φ c ℓ ρ)′ = e.eval S (X z₀) := by
  classical
  rw [antiGerm_deriv z₀ φ c ℓ ρ hℓ hρ, ← htop]
  have := checkTowerIntegral_sound_gen o.T c hc φ hφ.1 (C := ℂ) (const_deriv z₀)
  rw [this]
  rfl

/-- **A5a (the headline).** If `integrateExpr e` answers `integral` with certificate `c`, then at
any `z₀ ∈ ℂ`, for every choice `L` of local branches of `e`'s logarithms (per `log` argument) for
which a domain `D` exists (`kbridge`'s hypotheses on `toK e`), for every map `φ` of the run's
tower representing `e` in `D`'s structure, and every choice of local logarithms `ℓ`, `ρ` for the
antiderivative, the antiderivative germ has derivative the germ of `cvalL L (toK e)`, the
integrand's reading with the branches `L`. -/
theorem integral_germ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A)
    (φ : Lvl o.n →+* M z₀) (hφ : IsRep e.subterms o.T o.vals D.toExpLog (X z₀) φ)
    (htop : φ o.top = e.eval D.toExpLog (X z₀)) (ℓ : Lvl o.n → M z₀)
    (ρ : RootSumX o.n → ℂ → M z₀) (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ) :
    ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      (antiGerm z₀ φ c ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  -- `hr` ties `c` to the run's answer (rule 9c); the proof needs only `hc` (A5a-S).
  have _ := hr
  obtain ⟨-, hF, hev⟩ := kbridge z₀ L D (toK e) hL hnz hexp hlogA
  refine ⟨hF, ?_⟩
  rw [integral_germ_struct e o c hc z₀ D.toExpLog φ hφ htop ℓ ρ hℓ hρ,
    ← toK_eval (σZ z₀), hev]

/-- **The run's map exists** where `e` is defined (`repOf_sound`, `X′ = 1`). -/
theorem rep_exists (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) (z₀ : ℂ)
    (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ φ : Lvl o.n →+* M z₀, IsRep e.subterms o.T o.vals S (X z₀) φ ∧ φ o.top = e.eval S (X z₀) :=
  (repOf_sound e rc o h).2.2 S (X z₀) (X_deriv z₀) hdef

/-! ## A5a-X: the excluded points -/

/-- **A5a-X.** A germ has a local logarithm (an analytic germ `a` with `exp a = p`) iff it is the
germ of a function analytic and nonzero at `z₀`. So `LogBranches`/`RootBranches` can be met iff no
`φ uᵢ` and no `S_rs(α)` has a zero or a pole at `z₀`: **the antiderivative's branch layer** is
silent exactly at those points. A5a is also silent where the integrand's layer fails (`kbridge`'s
hypotheses on `(L, D)`, `IsRep`), and the branch layer's excluded set depends on `(L, D)`, through
`φ` (review L-3). -/
theorem branch_exists_iff (z₀ : ℂ) (p : M z₀) :
    (∃ a ∈ AnG z₀, expAn z₀ a = p) ↔
      ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g z₀, g z₀ ≠ 0 ∧ p = mk z₀ g hg.meromorphicAt := by
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, hf.cexp, Complex.exp_ne_zero _, expAn_mk hf⟩
  · rintro ⟨g, hg, h0, rfl⟩
    have h1 : g z₀ / g z₀ ∈ Complex.slitPlane := by
      rw [div_self h0]; exact Complex.one_mem_slitPlane
    have hq : AnalyticAt ℂ (fun z => g z / g z₀) z₀ := hg.div_const
    have hℓ : AnalyticAt ℂ (fun z => Complex.log (g z / g z₀) + Complex.log (g z₀)) z₀ :=
      (hq.clog h1).add analyticAt_const
    refine ⟨mk z₀ _ hℓ.meromorphicAt, ⟨_, hℓ, rfl⟩, ?_⟩
    rw [expAn_mk hℓ, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 z₀, g z / g z₀ ≠ 0 :=
      hq.continuousAt.eventually_ne (by rw [div_self h0]; exact one_ne_zero)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp only [Function.comp_apply, Complex.exp_add, Complex.exp_log hz, Complex.exp_log h0]
    field_simp

/-! ## A5a-NV: principal branches in `cSDom r` at real points (ADR 0026's conditions) -/

/-- The principal branches: `log a ↦ Complex.log ∘ cval a`. -/
def Lprin : ExprK QI → ℂ → ℂ := fun a z => Complex.log (cval a z)

theorem cvalL_Lprin (e : ExprK QI) : cvalL Lprin e = cval e := by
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

theorem toK_allSub (e : Expr) : (toK e).allSub = e.allSub.map toK := by
  induction e with
  | x => rfl
  | rat q => rfl
  | add a b iha ihb => simp [toK, ExprK.allSub, Expr.allSub, iha, ihb]
  | mul a b iha ihb => simp [toK, ExprK.allSub, Expr.allSub, iha, ihb]
  | neg a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | inv a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | zpow a k ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | exp a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]
  | log a ih => simp [toK, ExprK.allSub, Expr.allSub, ih]

theorem mem_toK_subterms {s : ExprK QI} {e : Expr} :
    s ∈ (toK e).subterms ↔ ∃ s' ∈ e.subterms, toK s' = s := by
  rw [ExprK.mem_subterms, toK_allSub, List.mem_map]
  simp only [Expr.mem_subterms]

/-- At a real `r` where ADR 0026's conditions of every subterm hold, `cval (toK s)` is analytic at
`r` and agrees with the real reading on `ℝ` near `r` (the induction of ADR 0040's `cbridge`). -/
theorem cval_toK_real (r : ℝ) (s : Expr) (h : ∀ t ∈ s.subterms, RealLocal r t) :
    AnalyticAt ℂ (cval (toK s)) r ∧ ∀ᶠ t : ℝ in 𝓝 r, cval (toK s) t = (realValAt t s : ℂ) := by
  induction s with
  | x => exact ⟨analyticAt_id, Eventually.of_forall fun t => rfl⟩
  | rat q =>
    refine ⟨analyticAt_const, Eventually.of_forall fun t => ?_⟩
    show σC ((q : ℚ) : QI) = _
    simp [realValAt, map_ratCast]
  | add a b iha ihb =>
    obtain ⟨ha, ra⟩ := iha fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inl hs)))
    obtain ⟨hb, rb⟩ := ihb fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inr hs)))
    refine ⟨ha.add hb, ?_⟩
    filter_upwards [ra, rb] with t h1 h2
    simp [toK, cval, realValAt, h1, h2]
  | mul a b iha ihb =>
    obtain ⟨ha, ra⟩ := iha fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inl hs)))
    obtain ⟨hb, rb⟩ := ihb fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inr hs)))
    refine ⟨ha.mul hb, ?_⟩
    filter_upwards [ra, rb] with t h1 h2
    simp [toK, cval, realValAt, h1, h2]
  | neg a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.neg) rfl).2 (.inr hs))
    refine ⟨ha.neg, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1]
  | inv a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inr hs))
    have h0 : realValAt r a ≠ 0 :=
      h _ ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inl rfl)) _ rfl
    have hF0 : cval (toK a) r ≠ 0 := by rw [ra.self_of_nhds]; exact_mod_cast h0
    refine ⟨ha.inv hF0, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1]
  | zpow a k iha =>
    obtain ⟨ha, ra⟩ := iha fun s hs =>
      h s ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inr hs))
    have h0 : k < 0 → realValAt r a ≠ 0 := fun hk =>
      h _ ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inl rfl))
        (.nonzero a) (by simp [Expr.condOf, hk])
    have hk : 0 ≤ k ∨ cval (toK a) r ≠ 0 := by
      by_cases hk : k < 0
      · right; rw [ra.self_of_nhds]; exact_mod_cast h0 hk
      · left; omega
    refine ⟨(mk_zpow ha k hk).1, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1]
  | exp a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.exp) rfl).2 (.inr hs))
    refine ⟨ha.cexp, ?_⟩
    filter_upwards [ra] with t h1
    simp [toK, cval, realValAt, h1, Complex.ofReal_exp]
  | log a iha =>
    obtain ⟨ha, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr hs))
    have hpos : 0 < realValAt r a :=
      h _ ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inl rfl)) _ rfl
    have hFr : cval (toK a) r = (realValAt r a : ℂ) := ra.self_of_nhds
    have hslit : cval (toK a) r ∈ Complex.slitPlane := by
      rw [hFr]; exact Complex.ofReal_mem_slitPlane.2 hpos
    refine ⟨ha.clog hslit, ?_⟩
    have hposn : ∀ᶠ t : ℝ in 𝓝 r, 0 < realValAt t a := by
      have hc : ContinuousAt (fun t : ℝ => (cval (toK a) t).re) r :=
        Complex.continuous_re.continuousAt.comp
          (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)
      have : ∀ᶠ t : ℝ in 𝓝 r, 0 < (cval (toK a) t).re :=
        hc.eventually (lt_mem_nhds (by show 0 < (cval (toK a) r).re; rw [hFr]; simpa using hpos))
      filter_upwards [this, ra] with t h1 h2
      rw [h2] at h1; simpa using h1
    filter_upwards [ra, hposn] with t h1 h2
    show Complex.log (cval (toK a) t) = _
    rw [h1, realValAt, Complex.ofReal_log h2.le]

/-- Subterms of a subterm are subterms (for `RealLocal`). -/
theorem realLocal_sub {r : ℝ} {e s : Expr} (h : ∀ t ∈ e.subterms, RealLocal r t)
    (hs : s ∈ e.subterms) : ∀ t ∈ s.subterms, RealLocal r t := fun t ht =>
  h t (Expr.mem_subterms.2 (Expr.allSub_trans (Expr.mem_subterms.1 ht) (Expr.mem_subterms.1 hs)))

/-- **A5a-NV.** At a real `r` where ADR 0026's conditions of every subterm of `e` hold, the
principal branches and ADR 0041's `cSDom r` (ADR 0040's `cS r` as a domain) satisfy `kbridge`'s
hypotheses for `toK e`: a branch choice with a domain exists. -/
theorem real_principal_hyps (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    (∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (Lprin a) r ∧ ∀ᶠ z in 𝓝 (r : ℂ), Complex.exp (Lprin a z) = cvalL Lprin a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL Lprin a r ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL Lprin a) r,
      mk (r : ℂ) (cvalL Lprin a) h.meromorphicAt ∈ (cSDom r).A) ∧
    (∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (Lprin a) r,
      mk (r : ℂ) (Lprin a) h.meromorphicAt ∈ (cSDom r).A) := by
  -- a log node of `toK e` is `toK` of a log node of `e`, whose argument is real and positive
  have hlog : ∀ a, ExprK.log a ∈ (toK e).subterms → ∃ a' : Expr, a = toK a' ∧
      AnalyticAt ℂ (cval (toK a')) r ∧ (∀ᶠ t : ℝ in 𝓝 r, cval (toK a') t = (realValAt t a' : ℂ)) ∧
      0 < realValAt r a' ∧ AnalyticAt ℂ (Lprin (toK a')) r ∧
      ∀ᶠ t : ℝ in 𝓝 r, Lprin (toK a') t = (realValAt t (.log a') : ℂ) := by
    intro a ha
    obtain ⟨s', hs', hs'e⟩ := mem_toK_subterms.1 ha
    cases s' <;> simp only [toK, reduceCtorEq] at hs'e
    rename_i a'
    obtain rfl := (ExprK.log.inj hs'e)
    have hl := cval_toK_real r (.log a') (realLocal_sub h hs')
    have ha' := cval_toK_real r a' fun t ht => realLocal_sub h hs' t
      ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr ht))
    have hpos : 0 < realValAt r a' := h _ hs' _ rfl
    exact ⟨a', rfl, ha'.1, ha'.2, hpos, hl.1, hl.2⟩
  -- every subterm's argument is real near `r`
  have hsub : ∀ s' ∈ e.subterms, AnalyticAt ℂ (cval (toK s')) r ∧
      ∀ᶠ t : ℝ in 𝓝 r, cval (toK s') t = (realValAt t s' : ℂ) :=
    fun s' hs' => cval_toK_real r s' (realLocal_sub h hs')
  have hchild : ∀ s' ∈ e.subterms, ∀ c ∈ s'.children, c ∈ e.subterms := fun s' hs' c hc =>
    Expr.mem_subterms.2 (Expr.allSub_trans (Expr.child_mem_allSub hc) (Expr.mem_subterms.1 hs'))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨a', rfl, han, ra', hpos, hL, -⟩ := hlog a ha
    refine ⟨hL, ?_⟩
    have hne : ∀ᶠ z in 𝓝 (r : ℂ), cval (toK a') z ≠ 0 :=
      han.continuousAt.eventually_ne (by rw [ra'.self_of_nhds]; exact_mod_cast hpos.ne')
    filter_upwards [hne] with z hz
    rw [cvalL_Lprin, Lprin, Complex.exp_log hz]
  · intro a ha
    simp only [ExprK.conditions, List.mem_filterMap] at ha
    obtain ⟨s, hs, hsx⟩ := ha
    obtain ⟨s', hs', rfl⟩ := mem_toK_subterms.1 hs
    rw [cvalL_Lprin]
    cases s' with
    | inv a' =>
      simp only [toK, Option.some.injEq, ExprK.Cond.nonzero.injEq] at hsx
      subst hsx
      have h0 : realValAt r a' ≠ 0 := h _ hs' _ rfl
      have ra' := (hsub a' (hchild _ hs' a' (by simp [Expr.children]))).2
      rw [ra'.self_of_nhds]; exact_mod_cast h0
    | zpow a' k =>
      simp only [toK] at hsx
      split_ifs at hsx with hk
      simp only [Option.some.injEq, ExprK.Cond.nonzero.injEq] at hsx
      subst hsx
      have h0 : realValAt r a' ≠ 0 := h _ hs' (.nonzero a') (by simp [Expr.condOf, hk])
      have ra' := (hsub a' (hchild _ hs' a' (by simp [Expr.children]))).2
      rw [ra'.self_of_nhds]; exact_mod_cast h0
    | _ => simp [toK] at hsx
  · intro a ha hA
    obtain ⟨s', hs', hs'e⟩ := mem_toK_subterms.1 ha
    cases s' <;> simp only [toK, reduceCtorEq] at hs'e
    rename_i a'
    obtain rfl := ExprK.exp.inj hs'e
    obtain ⟨-, ra'⟩ := hsub a' (hchild _ hs' a' (by simp [Expr.children]))
    have he : cvalL Lprin (toK a') = cval (toK a') := cvalL_Lprin _
    revert hA; rw [he]; intro hA
    exact real_mem_of_eq hA ra'
  · intro a ha hA
    obtain ⟨a', rfl, -, -, -, hL, hLr⟩ := hlog a ha
    exact real_mem_of_eq hA hLr

/-- **A5a-R (the real-point corollary, with non-vacuity).** If `integrateExpr e` answers
`integral`, then at every real `r` where ADR 0026's real readings of `e`'s conditions hold: `e` is
defined in `cSDom r`'s structure, the run's map `φ` exists there, and for every such `φ` and every
choice of local logarithms `ℓ`, `ρ`, the antiderivative germ has derivative the germ of
`cval (toK e)`, an analytic continuation of the real integrand `t ↦ realValAt t e` near `r`. -/
theorem integral_germ_real (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    e.Defined (cSDom r).toExpLog (X (r : ℂ)) ∧
    (∃ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ ∧
      φ o.top = e.eval (cSDom r).toExpLog (X (r : ℂ))) ∧
    ∀ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ →
      φ o.top = e.eval (cSDom r).toExpLog (X (r : ℂ)) →
      ∀ (ℓ : Lvl o.n → M (r : ℂ)) (ρ : RootSumX o.n → ℂ → M (r : ℂ)),
        LogBranches (r : ℂ) φ c ℓ → RootBranches (r : ℂ) φ c ρ →
        ∃ hF : AnalyticAt ℂ (cval (toK e)) r,
          (antiGerm (r : ℂ) φ c ℓ ρ)′ = mk (r : ℂ) (cval (toK e)) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 r, cval (toK e) t = (realValAt t e : ℂ) := by
  have hloc := realLocal_of_conditions r hcond
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps r e hloc
  obtain ⟨hdefK, -, -⟩ := kbridge (r : ℂ) Lprin (cSDom r) (toK e) hL hnz hexp hlogA
  have hdef : e.Defined (cSDom r).toExpLog (X (r : ℂ)) := (toK_defined (σZ r) _ _ e).1 hdefK
  refine ⟨hdef, rep_exists e rc o h r _ hdef, fun φ hφ htop ℓ ρ hℓ hρ => ?_⟩
  obtain ⟨hF, hg⟩ := integral_germ e rc o h c hc hr r Lprin (cSDom r) hL hnz hexp hlogA φ hφ htop
    ℓ ρ hℓ hρ
  have he : cvalL Lprin (toK e) = cval (toK e) := cvalL_Lprin _
  revert hF hg; rw [he]; intro hF hg
  exact ⟨hF, hg, (cval_toK_real r e hloc).2⟩

/-! ## v2 (the review of `d63888ce`): L-6, L-3(c), M-1(b) -/

/-- **L-6. The run's map exists for every `(L, D)` meeting `kbridge`'s hypotheses** (`kbridge`,
`toK_defined`, `rep_exists`): A5a's `φ` hypothesis is satisfiable wherever its `(L, D)` ones are. -/
theorem rep_exists_of_kbridge (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ φ : Lvl o.n →+* M z₀,
      IsRep e.subterms o.T o.vals D.toExpLog (X z₀) φ ∧ φ o.top = e.eval D.toExpLog (X z₀) := by
  obtain ⟨hdefK, -, -⟩ := kbridge z₀ L D (toK e) hL hnz hexp hlogA
  have hdef := (toK_defined (σZ z₀) _ _ e).1 hdefK
  exact ⟨hdef, rep_exists e rc o h z₀ _ hdef⟩

/-! ### L-3(c): no degenerate log argument or root-sum term (the checker's `uᵢ ≠ 0`, `rootOkG`) -/

/-- A checked certificate's log arguments are nonzero, so `φ uᵢ ≠ 0` for every ring hom `φ` out of
the tower's field: `LogBranches` never asks for a logarithm of `0`. -/
theorem logArg_ne_zero {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) {L : Type*} [Field L]
    (φ : Lvl n →+* L) : ∀ cu ∈ c.logs, φ cu.2 ≠ 0 := by
  simp only [checkTowerIntegral, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  intro cu hcu
  exact (map_ne_zero φ).2 (hc.1.1 cu hcu).2

/-- A checked certificate's root-sum terms are nonzero at every root: `rootOkG`'s
`S·A − B = R·Q` with `B ≠ 0` gives `S(α)·A(α) = φ B ≠ 0` at each root `α` of `R`. So no root-sum
term is identically `0`, and `RootBranches` never asks for a logarithm of `0`. -/
theorem rootArg_ne_zero (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) (φ : Lvl n →+* M z₀) :
    ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 := by
  simp only [checkTowerIntegral, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  intro rs hrs α hα
  have h := hc.1.2 rs hrs
  let _ : Differential (Lvl n) := ⟨T.D⟩
  simp only [rootSumOk, Run.rootOkG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hR0, -⟩, -⟩, -⟩, hB⟩, -⟩, -⟩, hinv⟩, -⟩ := h
  classical
  set Rq := CompPoly.CPolynomial.toPoly rs.R with hRq
  have hRq0 : Rq ≠ 0 := by
    rw [hRq, Ne, CompPoly.CPolynomial.toPoly_eq_zero_iff]; exact hR0
  have hQL : (algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ) = φ.comp (Rat.castHom (Lvl n)) :=
    RingHom.ext_rat _ _
  have hRpm : Run.pm φ (Run.toK (Lvl n) rs.R) = Rq.map ((algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ)) := by
    rw [Run.pm, Run.toPoly_toK, Polynomial.map_map, hQL]
  have hα' : α ∈ (Rq.map (algebraMap ℚ ℂ)).roots := by
    have := hα; simp only [rootsC] at this; convert Multiset.mem_toFinset.1 this
  have hr : (Run.pm φ (Run.toK (Lvl n) rs.R)).eval (algebraMap ℂ (M z₀) α) = 0 := by
    have hP : Rq.map (algebraMap ℚ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hRq0
    have h0 : (Rq.map (algebraMap ℚ ℂ)).eval α = 0 := ((Polynomial.mem_roots hP).mp hα').eq_zero
    rw [hRpm, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
  have h1 := congrArg (fun p => (Run.pm φ p).eval (algebraMap ℂ (M z₀) α)) hinv
  simp only [Run.pm_sub, Run.pm_mul, Run.pm_C, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, hr, zero_mul] at h1
  have hSA := sub_eq_zero.mp h1
  intro h0
  apply (map_ne_zero φ).mpr hB
  rw [← hSA]
  have : (Run.pm φ rs.S).eval (algebraMap ℂ (M z₀) α) = rootArg z₀ φ rs α := rfl
  rw [this, h0, zero_mul]

/-! ### M-1(b): an `integral` answer with no real point where ADR 0026's conditions hold -/

/-- `−(x² + 1)`: negative at every real point, so ADR 0026's condition on `log(−(x² + 1))` holds
nowhere on `ℝ` (A5a-NV and A5a-R never apply). -/
def negq : Expr := .neg (.add (.mul .x .x) (.rat 1))

/-- The point `2i`, where `−(z² + 1) = 3`. -/
def zI : ℂ := 2 * Complex.I

theorem cval_negq : cval (toK negq) = fun z => -(z * z + 1) := by
  funext z; simp [toK, negq, cval]

theorem cval_negq_zI : cval (toK negq) zI = 3 := by
  rw [cval_negq, zI]; ring_nf; rw [Complex.I_sq]; norm_num

/-- The principal logarithm of `−(z² + 1)`, analytic at `2i`. -/
theorem lnegq_analytic : AnalyticAt ℂ (Lprin (toK negq)) zI := by
  have ha : AnalyticAt ℂ (cval (toK negq)) zI := by rw [cval_negq]; fun_prop
  exact ha.clog (by rw [cval_negq_zI]; exact Complex.ofReal_mem_slitPlane.2 (by norm_num))

/-- Its derivative at `2i` is `−4i/3 ≠ 0`: the branch is not locally constant. -/
theorem lnegq_deriv_ne : deriv (Lprin (toK negq)) zI ≠ 0 := by
  have hq : HasDerivAt (fun z : ℂ => -(z * z + 1)) (-(1 * zI + zI * 1)) zI :=
    (((hasDerivAt_id zI).mul (hasDerivAt_id zI)).add_const 1).neg
  have hslit : (fun z : ℂ => -(z * z + 1)) zI ∈ Complex.slitPlane := by
    have := cval_negq_zI; rw [cval_negq] at this; rw [this]
    exact Complex.ofReal_mem_slitPlane.2 (by norm_num)
  have hd := hq.clog hslit
  have hfun : Lprin (toK negq) = fun z => Complex.log (-(z * z + 1)) := by
    funext z; simp only [Lprin, cval_negq]
  rw [hfun, hd.deriv]
  have h3 : (-(zI * zI + 1) : ℂ) = 3 := by
    have := cval_negq_zI; rwa [cval_negq] at this
  rw [h3, zI]
  simp [Complex.I_ne_zero]

/-- **The domain:** the `ℤ`-span of the branch's germ (ADR 0041's `ExpDomain.ofClosure`). Its
condition holds because the span has no nonzero constant germ: `n·ℓ = c` gives `n·ℓ′ = 0`, and
`ℓ′(2i) ≠ 0`. -/
theorem negq_span_cond :
    ∀ n : ℤ, algebraMap ℂ (M zI) (n * (2 * Real.pi * Complex.I)) ∈
      AddSubgroup.closure {mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt} → n = 0 := by
  apply ofClosure_cond_of_const
  intro c hc
  obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 hc
  have hd := congrArg (fun g : M zI => g′) hk
  simp only [map_zsmul, const_deriv] at hd
  by_cases hk0 : k = 0
  · subst hk0
    rw [zero_smul] at hk
    exact (map_eq_zero_iff _ (algebraMap ℂ (M zI)).injective).1 hk.symm
  · exfalso
    have h0 : (mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt)′ = 0 := by
      rw [zsmul_eq_mul] at hd
      exact (mul_eq_zero.1 hd).resolve_left (by exact_mod_cast hk0)
    rw [deriv_mk] at h0
    have hdA : AnalyticAt ℂ (deriv (Lprin (toK negq))) zI := lnegq_analytic.deriv
    exact mk_ne_zero _ hdA lnegq_deriv_ne h0

/-- The domain at `2i` generated by the principal branch of `log(−(z² + 1))`. -/
def negqDom : ExpDomain zI :=
  ExpDomain.ofClosure zI {mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt}
    (by rintro _ rfl; exact ⟨_, lnegq_analytic, rfl⟩) negq_span_cond

theorem negq_logs : ∀ a, ExprK.log a ∈ (toK (.log negq)).subterms → a = toK negq := by
  intro a ha
  simp [toK, negq, ExprK.subterms, ExprK.post, ExprK.ins] at ha
  rw [ha]; rfl

/-- **M-1(b): the instance.** For `log(−(x² + 1))` (on which `integrateExpr` answers `integral`;
`Test`'s `#guard`), at the non-real point `2i`, the principal branches and `negqDom` meet
`kbridge`'s four hypotheses, so `e` is defined there and the run's map `φ` exists
(`rep_exists_of_kbridge`): A5a's integrand-layer hypotheses are satisfiable for this answer. -/
theorem negq_nonvacuous :
    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms →
      AnalyticAt ℂ (Lprin a) zI ∧ ∀ᶠ z in 𝓝 zI, Complex.exp (Lprin a z) = cvalL Lprin a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK (.log negq)).conditions → cvalL Lprin a zI ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK (.log negq)).subterms → ∀ h : AnalyticAt ℂ (cvalL Lprin a) zI,
      mk zI (cvalL Lprin a) h.meromorphicAt ∈ negqDom.A) ∧
    (∀ a, ExprK.log a ∈ (toK (.log negq)).subterms → ∀ h : AnalyticAt ℂ (Lprin a) zI,
      mk zI (Lprin a) h.meromorphicAt ∈ negqDom.A) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha _ => ?_⟩
  · obtain rfl := negq_logs a ha
    refine ⟨lnegq_analytic, ?_⟩
    have hc : AnalyticAt ℂ (cval (toK negq)) zI := by rw [cval_negq]; fun_prop
    have hne : ∀ᶠ z in 𝓝 zI, cval (toK negq) z ≠ 0 :=
      hc.continuousAt.eventually_ne (by rw [cval_negq_zI]; norm_num)
    filter_upwards [hne] with z hz
    rw [cvalL_Lprin, Lprin, Complex.exp_log hz]
  · simp [toK, negq, ExprK.conditions, ExprK.subterms, ExprK.post, ExprK.ins] at ha
  · simp [toK, negq, ExprK.subterms, ExprK.post, ExprK.ins] at ha
  · obtain rfl := negq_logs a ha
    exact AddSubgroup.subset_closure rfl

/-- **M-1(b), for the run's answers.** Every `integral` answer of `integrateExpr` on
`log(−(x² + 1))` has, at `2i`, a branch choice with a domain and the run's map: every hypothesis
of A5a but the antiderivative's branches, which exist exactly at the points `branch_exists_iff`
allows (argued for this answer; proved at A6). -/
theorem negq_integral_nonvacuous (rc : RepCert) (o : RepOut) (h : repOf (.log negq) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (_hr : integrateExpr (.log negq) = .ran rc o h (.integral c hc)) :
    (Expr.log negq).Defined negqDom.toExpLog (X zI) ∧ ∃ φ : Lvl o.n →+* M zI,
      IsRep (Expr.log negq).subterms o.T o.vals negqDom.toExpLog (X zI) φ ∧
        φ o.top = (Expr.log negq).eval negqDom.toExpLog (X zI) := by
  obtain ⟨hL, hnz, hexp, hlogA⟩ := negq_nonvacuous
  exact rep_exists_of_kbridge _ rc o h zI Lprin negqDom hL hnz hexp hlogA

end Risch.Analytic
```

### `TestsA5a.lean`

```lean

/-! # ADR 0042 draft v2: tests (compiled appended to `DraftA5a.lean`) -/

namespace Risch.Analytic.TestsA5a

open Risch Risch.Analytic Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## D-E sanity: the embedding -/

example : toK (.rat 2) = .cst ((2 : ℚ) : QI) := rfl
example : toK (.log (.inv .x)) = .log (.inv .x) := rfl

/-- `toK` is injective on constants (it does not collapse `rat`). -/
theorem toK_rat_ne : toK (.rat 1) ≠ toK (.rat 2) := by
  simp only [toK, ne_eq, ExprK.cst.injEq]
  intro h
  have := Rat.cast_injective (α := QI) h
  norm_num at this

/-- `toK_eval` at a non-trivial structure: ADR 0041's `negDom` reads `1/x` as `1/X`. -/
example (r : ℝ) : (toK (.inv .x)).eval (σZ r) (negDom r).toExpLog (X (r : ℂ)) = (X (r : ℂ))⁻¹ :=
  toK_eval (σZ r) _ _ (.inv .x)

/-! ## `logDeriv_expAn`: sanity (`log' = 1/X` and the identity at `X`) -/

example (z₀ : ℂ) : Differential.logDeriv (expAn z₀ (X z₀)) = 1 := by
  rw [logDeriv_expAn z₀ (a := X z₀) ⟨id, analyticAt_id, rfl⟩, X_deriv]

/-! ## A5a-X: the excluded points, both sides -/

/-- **Negative control (a zero):** `X` has no local logarithm at `0`. -/
theorem no_log_X_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = X 0 := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, h0, hX⟩
  apply h0
  have hgX : g =ᶠ[𝓝[≠] 0] id := ((mk_eq_mk 0 hg.meromorphicAt (MeromorphicAt.id 0)).1 hX.symm)
  exact eq_of_punctured 0 hg.continuousAt continuousAt_id hgX

/-- **Negative control (a pole):** `X⁻¹` has no local logarithm at `0`. -/
theorem no_log_Xinv_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = (X 0)⁻¹ := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, -, hX⟩
  have hX0 : X (0 : ℂ) ≠ 0 := fun h => by
    have := X_deriv (0 : ℂ); rw [h, map_zero] at this; exact zero_ne_one this
  have h1 : X (0 : ℂ) * mk 0 g hg.meromorphicAt = 1 := by rw [← hX, mul_inv_cancel₀ hX0]
  rw [X, mk_mul, mk_one, mk_eq_mk] at h1
  have := eq_of_punctured 0 (continuousAt_id.mul hg.continuousAt) continuousAt_const h1
  simp at this

/-- **Honest control:** `X` has a local logarithm at `1` (`Complex.log`). -/
theorem log_X_at_one : ∃ a ∈ AnG 1, expAn 1 a = X 1 :=
  (branch_exists_iff 1 (X 1)).2 ⟨id, analyticAt_id, one_ne_zero, rfl⟩

/-! ## Degenerate certificates -/

/-- With no log terms and no root sums, the antiderivative is `φ v`, whatever the branches. -/
example {n : ℕ} {T : Tower n} {f : Lvl n} (z₀ : ℂ) (φ : Lvl n →+* M z₀) (v : Lvl n)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) :
    antiGerm z₀ φ (⟨v, [], []⟩ : TowerIntegralCert T f) ℓ ρ = φ v := by
  simp [antiGerm]

/-- Branch conditions are vacuous on an empty certificate part (any `ℓ`, `ρ`). -/
example {n : ℕ} {T : Tower n} {f : Lvl n} (z₀ : ℂ) (φ : Lvl n →+* M z₀) (v : Lvl n)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) :
    LogBranches z₀ φ (⟨v, [], []⟩ : TowerIntegralCert T f) ℓ ∧
      RootBranches z₀ φ (⟨v, [], []⟩ : TowerIntegralCert T f) ρ := by
  simp [LogBranches, RootBranches]

/-! ## The end-to-end path test (checklist item 5): `∫ 1/x` through the run, at `r = 1` -/

/-- The run's certificate on `1/x` has the single log term `1·log x` and no root sum. -/
def isLog1 (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) => decide (c.logs = [((1 : ℚ), Lvl.x o.n)]) && c.roots.isEmpty
  | _ => false

theorem inv_x_log1 : isLog1 (.inv .x) = true := by decide +kernel

theorem inv_x_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
      c.logs = [((1 : ℚ), Lvl.x o.n)] ∧ c.roots = [] := by
  have := inv_x_log1
  unfold isLog1 at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    exact ⟨rc, o, h, c, hc, heq, this.1, this.2⟩
  · simp at this

/-- **The path test.** `integrateExpr (1/x)` answers `integral` (the conclusion names the run's
answer, review L-1); at `r = 1`, with the run's map `φ` (which exists) and the branch
`ℓ x = log` (principal, analytic at `1`), the antiderivative germ `φ v + 1·log` has derivative the
germ of `F = z ↦ 1/z`, and `F` is the real integrand `t ↦ 1/t` on `ℝ` near `1`, read through
A5a-R's real-integrand clause (review L-2). Every stage is used: the run (`decide`), the embedding
and `kbridge` (A5a-R), `repOf_sound` (`rep_exists`), `checkTowerIntegral_sound_gen` and the branch
layer (`LogBranches`). -/
theorem path_inv_x : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ)) (ℓ : Lvl o.n → M ((1 : ℝ) : ℂ)),
    LogBranches ((1 : ℝ) : ℂ) φ c ℓ ∧
    (antiGerm ((1 : ℝ) : ℂ) φ c ℓ (fun _ _ => 0))′ =
      mk ((1 : ℝ) : ℂ) (fun z => z⁻¹) (analyticAt_id.inv (by norm_num)).meromorphicAt ∧
    ∀ᶠ t : ℝ in 𝓝 1, (t : ℂ)⁻¹ = ((realValAt t (.inv .x) : ℝ) : ℂ) := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, hroots⟩ := inv_x_run
  have hcond : ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt 1 := by
    intro cd hcd
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
    subst hcd
    simp [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨-, ⟨φ, hφ, htop⟩, hall⟩ := integral_germ_real _ rc o h c hc hr 1 hcond
  have hlog : AnalyticAt ℂ Complex.log ((1 : ℝ) : ℂ) :=
    analyticAt_clog (by simp)
  let ℓ : Lvl o.n → M ((1 : ℝ) : ℂ) := fun _ => mk _ Complex.log hlog.meromorphicAt
  have hℓ : LogBranches ((1 : ℝ) : ℂ) φ c ℓ := by
    intro cu hcu
    rw [hlogs, List.mem_singleton] at hcu
    subst hcu
    refine ⟨⟨_, hlog, rfl⟩, ?_⟩
    rw [hφ.2.1, expAn_mk hlog, X, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 ((1 : ℝ) : ℂ), z ≠ 0 :=
      continuousAt_id.eventually_ne (by simp)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp [Complex.exp_log hz]
  have hρ : RootBranches ((1 : ℝ) : ℂ) φ c (fun _ _ => 0) := by
    intro rs hrs; rw [hroots] at hrs; simp at hrs
  obtain ⟨hF, hg, hreal⟩ := hall φ hφ htop ℓ _ hℓ hρ
  refine ⟨rc, o, h, c, hc, hr, φ, ℓ, hℓ, ?_, ?_⟩
  · rw [hg, mk_eq_mk]
    exact Eventually.of_forall fun z => rfl
  · -- the real-integrand clause: `cval (toK (1/x)) t = realValAt t (1/x)` near `1`
    filter_upwards [hreal] with t ht
    exact ht

/-! ## L-4: the run's own certificate is silent at its excluded point -/

/-- `X ≠ 0` in the germ field at `0` (`X′ = 1`). -/
theorem X_zero_ne : X (0 : ℂ) ≠ 0 := fun h => by
  have := X_deriv (0 : ℂ); rw [h, map_zero] at this; exact zero_ne_one this

/-- **The negative control on the run's certificate (review L-4).** `integrateExpr (1/x)` answers
`integral` with the log term `1·log x`. At `z₀ = 0`, in **every** exp/log structure `S`, the run's
map `φ` exists (`1/x` is defined: `X ≠ 0` as a germ), and for every such `φ` no branch choice
meets `LogBranches`: `φ x = X` has a zero at `0`. The honest side is `path_inv_x` at `1`. -/
theorem inv_x_silent_at_zero : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∀ S : ExpLog (M (0 : ℂ)),
      (∃ φ : Lvl o.n →+* M (0 : ℂ), IsRep (Expr.inv .x).subterms o.T o.vals S (X 0) φ ∧
        φ o.top = (Expr.inv .x).eval S (X 0)) ∧
      ∀ φ : Lvl o.n →+* M (0 : ℂ), IsRep (Expr.inv .x).subterms o.T o.vals S (X 0) φ →
        ¬ ∃ ℓ, LogBranches (0 : ℂ) φ c ℓ := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, -⟩ := inv_x_run
  refine ⟨rc, o, h, c, hc, hr, fun S => ⟨rep_exists _ rc o h 0 S ⟨trivial, X_zero_ne⟩, ?_⟩⟩
  rintro φ hφ ⟨ℓ, hℓ⟩
  obtain ⟨hA, hE⟩ := hℓ (1, Lvl.x o.n) (by rw [hlogs]; exact List.mem_singleton_self _)
  exact no_log_X_at_zero ⟨_, hA, hE.trans hφ.2.1⟩

/-! ## M-1: the run answers `integral` on `log(−(x² + 1))` (no real point where ADR 0026's
conditions hold; the kernel run exceeds 12 GB, so it is pinned by `#guard`) -/

def isIntegral (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ _ _ (.integral _ _) => true
  | _ => false

#guard isIntegral (.log negq)

/-- ADR 0026's condition on `log(−(x² + 1))` holds at no real point. -/
example (r : ℝ) : ¬ ∀ cd ∈ (Expr.log negq).conditions, cd.RealHoldsAt r := by
  intro h
  have := h (.logArg negq) (by simp [negq, Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
  simp [Expr.Cond.RealHoldsAt, realValAt, negq] at this
  nlinarith [sq_nonneg r]

/-- The instance's domain is not the trivial one: its generator `log(−(z² + 1))` is a member. -/
example : mk zI (Lprin (toK negq)) lnegq_analytic.meromorphicAt ∈ negqDom.A :=
  AddSubgroup.subset_closure rfl

end Risch.Analytic.TestsA5a

#print axioms Risch.Analytic.integral_germ_struct
#print axioms Risch.Analytic.integral_germ
#print axioms Risch.Analytic.integral_germ_real
#print axioms Risch.Analytic.branch_exists_iff
#print axioms Risch.Analytic.real_principal_hyps
#print axioms Risch.Analytic.TestsA5a.path_inv_x
#print axioms Risch.Analytic.TestsA5a.no_log_X_at_zero
#print axioms Risch.Analytic.TestsA5a.inv_x_silent_at_zero
#print axioms Risch.Analytic.negq_integral_nonvacuous
#print axioms Risch.Analytic.rep_exists_of_kbridge
#print axioms Risch.Analytic.rootArg_ne_zero
```

### `KernelA5a.lean`

```lean

/-! # ADR 0042 draft v2: the root-sum path test (kernel; at build `Test/Kernel/`, 22 s / 7.7 GB) -/

namespace Risch.Analytic.KernelA5a

open Risch Risch.Analytic Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-- `1/(x² + 1)`. -/
def e2 : Expr := .inv (.add (.mul .x .x) (.rat 1))

/-- The run's certificate on `e2`: no log term, one root sum with `R = Z² + 1/4`, `S = x + 2Z`
(`Σ_{α² = −1/4} α·log(x + 2α)`, the arctangent). -/
def isAtan (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
    c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1/4) && decide (rs.R.coeff 1 = 0)
          && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1)
          && decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = 2)
      | _ => false
  | _ => false

theorem e2_atan : isAtan e2 = true := by decide +kernel

theorem e2_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = 1/4 ∧ rs.R.coeff 1 = 0 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = 2 := by
  have := e2_atan
  unfold isAtan at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, List.isEmpty_iff] at this
    obtain ⟨hl, hr⟩ := this
    split at hr
    · rename_i rs hrs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
      exact ⟨rc, o, h, c, hc, rs, heq, hl, hrs, h1, h2, h3, h4, h5, h6, h7⟩
    · simp at hr
  · simp at this

/-- `toPoly` of a degree-`d` polynomial is the sum of its first coefficients. -/
theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1),
        ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

/-- **The root-sum path test.** `integrateExpr (1/(x² + 1))` answers `integral` with one root sum;
at `r = 0`, with the run's map `φ` and, for each root `α` (`α² = −1/4`, so `x + 2α ≠ 0` at `0`), a
local logarithm `ρ α` of `x + 2α` (`branch_exists_iff`), the antiderivative germ has derivative the
germ of `z ↦ 1/(z² + 1)`. The conclusion names the run's answer (review L-1). -/
theorem path_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧
    ∃ (φ : Lvl o.n →+* M ((0 : ℝ) : ℂ)) (ρ : RootSumX o.n → ℂ → M ((0 : ℝ) : ℂ)),
    RootBranches ((0 : ℝ) : ℂ) φ c ρ ∧ ∃ hF : AnalyticAt ℂ (fun z => (z * z + 1)⁻¹) ((0 : ℝ) : ℂ),
    (antiGerm ((0 : ℝ) : ℂ) φ c (fun _ => 0) ρ)′ = mk ((0 : ℝ) : ℂ) _ hF.meromorphicAt := by
  classical
  obtain ⟨rc, o, h, c, hc, rs, hr, hlogs, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e2_run
  have hcond : ∀ cd ∈ e2.conditions, cd.RealHoldsAt 0 := by
    intro cd hcd
    simp [e2, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
    subst hcd
    simp [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨-, ⟨φ, hφ, htop⟩, hall⟩ := integral_germ_real e2 rc o h c hc hr 0 hcond
  -- every root α of R satisfies α² + 1/4 = 0, so α ≠ 0
  have hroot : ∀ α ∈ rootsC rs, α ≠ 0 := by
    intro α hα
    simp only [rootsC, Multiset.mem_toFinset] at hα
    have hev := (Polynomial.mem_roots'.1 hα).2
    rw [Polynomial.IsRoot, toPoly_eval rs.R (algebraMap ℚ ℂ) α,
      ← CompPoly.CPolynomial.natDegree_toPoly, hRd] at hev
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1, hR2] at hev
    rintro rfl
    norm_num at hev
  -- `S_rs(α)` read through `φ` is `X + 2α`
  have harg : ∀ α : ℂ, rootArg ((0 : ℝ) : ℂ) φ rs α =
      mk ((0 : ℝ) : ℂ) (fun z => z + 2 * α) (analyticAt_id.add analyticAt_const).meromorphicAt := by
    intro α
    rw [rootArg, toPoly_eval rs.S φ, ← CompPoly.CPolynomial.natDegree_toPoly, hSd,
      Finset.sum_range_succ, Finset.sum_range_one, hS0, hS1, hφ.2.1, map_ofNat]
    simp only [pow_zero, mul_one, pow_one]
    rw [X, show (2 : M ((0 : ℝ) : ℂ)) = algebraMap ℂ _ 2 from (map_ofNat _ 2).symm]
    rfl
  have hex : ∀ α ∈ rootsC rs, ∃ a ∈ AnG ((0 : ℝ) : ℂ), expAn _ a = rootArg ((0 : ℝ) : ℂ) φ rs α :=
    fun α hα => (branch_exists_iff _ _).2 ⟨_, analyticAt_id.add analyticAt_const,
      by simpa using mul_ne_zero two_ne_zero (hroot α hα), harg α⟩
  let ρ : RootSumX o.n → ℂ → M ((0 : ℝ) : ℂ) := fun rs' α =>
    if hα : rs' = rs ∧ α ∈ rootsC rs then (hex α hα.2).choose else 0
  have hρ : RootBranches ((0 : ℝ) : ℂ) φ c ρ := by
    intro rs' hrs' α hα
    rw [hroots, List.mem_singleton] at hrs'
    subst hrs'
    simp only [ρ, dite_eq_left (And.intro rfl hα)]
    exact (hex α hα).choose_spec
  have hℓ : LogBranches ((0 : ℝ) : ℂ) φ c (fun _ => 0) := by
    intro cu hcu; rw [hlogs] at hcu; simp at hcu
  obtain ⟨hF, hg, -⟩ := hall φ hφ htop _ ρ hℓ hρ
  have hfun : cval (toK e2) = fun z => (z * z + 1)⁻¹ := by
    funext z; simp [e2, toK, cval]
  revert hF hg; rw [hfun]; intro hF hg
  exact ⟨rc, o, h, c, hc, hr, φ, ρ, hρ, hF, hg⟩

end Risch.Analytic.KernelA5a

#print axioms Risch.Analytic.KernelA5a.path_atan
```
