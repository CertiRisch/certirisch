# ADR 0050: the analytic model, stage A6b (the real form on intervals: `G_ℝ = Re v + Σ cᵢ·log|uᵢ| + root-sum terms`, real roots by `log|·|`, non-real roots by a continuous argument, an antiderivative of the real integrand on every open interval free of excluded points)

- **Status:** **signed off by the lead (2026-11-21) as draft v1** (`dcb7c098`: `418a59d6` plus the
  lead's answers and the handover-note section), "at the build (A6b-b), fold in" the review's Lows.
  - The lead answered Q1–Q5 as recommended (under "Decisions for the lead").
  - A6a's handover note was read after v1. What it changes or confirms is recorded under "The A6a
    handover note".
  - The review of v1 (`notes/reviews/2026-11-21-adr50.md`) found no defect in a definition or a
    statement: six Lows (L-1 to L-6) and three nits, each folded in at A6b-b as the lead's brief
    directs (the note's Resolutions).
  - Built as A6b-b (Build log below). Trust base and the three new statements signed off
    (lead, 2026-11-22); goes to `main` through the gate (its record names the merge).
- **Number:** reserved in `RESERVED.md` on `main` (rule 14b). Commit `31ddef53` on `adr50-a6b`,
  merged docs-only at `34a8a101`.
- **From:**
  - ADR 0049 (A6a: coherence D-C, discreteness, non-vacuity), on `main` at `4f725465` (CI record
    `0d58816b`). This draft builds on its library `Risch/Analytic/Glue.lean`.
  - The A6 scoping report (`~/scratch/a6-scope/REPORT.md`, 2026-11-21): §3 A6-R, §4 (the corpus
    classes) and §7 (the A6b row of the estimate).
  - The lead's decisions on it (2026-11-21; ADR 0049, Brief):
    - (1) the real form `G_ℝ` is the headline, glued germs its foundation;
    - (2) non-real root pairs by the implicit continuous argument;
    - (4) crossing is folded into A6d.
  - **A6a's handover note.** The brief says it is in `notes/`. At drafting time (`origin/main`
    `bed2f676`) no such note was there: the only 2026-11-21 note is this session's
    `notes/2026-11-21-analytic-status.md`. v1 therefore works from ADR 0049 and its build log.
    - The note, `notes/2026-11-21-a6a-handover.md`, was merged afterwards (`d8aebdbb`) and read
      after v1 (see "The A6a handover note").
- **Session:** the analytic-model session (A5b's).
  - Branch `adr50-a6b`, worktree `~/scratch/wt-a6b`.
  - Compiled in a detached worktree of `adr49-a6a-build` (`94cc4377`, whose tree is the one `main`
    merged at `4f725465`), `~/scratch/wt-a6b-c`.
- **Lean draft (v1):** `~/scratch/a6b/lean/DraftA6b.lean`, `TestsA6b.lean` and `KernelA6b.lean`.
  - They are given verbatim in Appendix A, with copies in `notes/research/analytic-model/adr50/`.
  - **The draft has no `sorry`.** Every statement is proved, with standard axioms only.

## Brief

> A6a (ADR 0049) is on main; its handover note is in notes/. Next: A6b, the real form on intervals
> (the headline: the certificate's formula G_ℝ = Re v + Σ cᵢ log|uᵢ| + root-sum terms, with
> continuous arguments for non-real pairs, is an antiderivative on the interval), building on A6a,
> per ~/scratch/a6-scope/REPORT.md and the lead's decisions there. Crossing is folded into A6d
> (trig, with the ev x = X bridge clause, approved in principle). Draft A6b as an ADR; full
> checklist (--strict-listings); stop for my review brief.

## Summary

**What is missing today.** A5a and A6a are statements about germs: at each real point `s`, the run's
map `φ_s` and chosen local branches make the certificate's antiderivative a germ whose derivative is
the integrand's (A5a-R). A6a glues the maps on intervals (D-C) and shows the excluded points are
discrete. What a reader wants is one real function on an interval: the certificate's formula, read
with `log|·|` and continuous arguments, as an antiderivative of the real integrand `t ↦ realValAt t e`.
A6b states and proves that.

1. **D-V `RealRep J p V` (new definition, for sign-off): the values of germs.**
   - A function `V : ℝ → ℂ` represents a family of germs `p s ∈ M s` on `J ⊆ ℝ` if, near each
     `t ∈ J`, `V` is the restriction to `ℝ` of a function `g` analytic at `t` whose germ is `p t`.
   - The equality is on a **full** real neighbourhood of `t`, `t` included. **Corrected at A6b-b
     (review L-5):** v1 said this clause is what pins `V t`; a pointwise clause `V t = g t` pins
     it too, and for a coherent family gives D-V (the reviewer's `realRep_of_pointwise`). What the
     full neighbourhood adds is that `V` is locally the restriction of one analytic function: it is
     continuous, and representatives glue without assuming coherence, which A6b-S (no `repOf`
     proof, so no coherence) needs. D-V is kept (`not_realRep_iso`, `realRep_unique`).
2. **D-θ `ContArg J S θ` (new definition, for sign-off): a continuous argument.** `θ` is continuous
   on `J`, and `S t = ‖S t‖·exp(iθ t)` at every `t ∈ J`.
3. **D-G `realForm c V U S θ` (new definition, for sign-off): the certificate's real form.**

       G_ℝ(t) = Re V(t) + Σ cᵢ·log‖Uᵢ(t)‖ + Σ_rs Σ_{α ∈ rootsC rs} (Re α·log‖S_α(t)‖ − Im α·θ_α(t))

   - `V`, `Uᵢ` and `S_α` are the values of `v`, of the log arguments and of the root-sum terms
     `S_rs(α)`, and `θ_α` is an argument of `S_α`. The sums are the certificate's lists, as in
     `antiGerm` (ADR 0042's D-A).
   - For a real root, `Im α = 0`, and the term is `α·log|S_α|`: no argument enters.
   - For a non-real root, the term is `Re(α·Λ)` with `Λ = log‖S_α‖ + iθ_α` a continuous
     logarithm: the arctangent form, implicitly (decision 2).
4. **A6b-S `realForm_hasDerivAt_struct` (the structure form).** Take any certificate that
   `checkTowerIntegral` accepts, an open `J` on which ADR 0026's conditions hold, any family of the
   run's maps on `J`, any representatives of `v`, the log arguments and the root-sum terms whose
   values are nonzero on `J` (no excluded point in `J`), and any continuous arguments of the
   non-real roots' terms. Then `G_ℝ` has derivative `realValAt t e` at every `t ∈ J`.
   - **The proof is local.** At `t`, it takes analytic local logarithms `L`, `P` of the
     representatives' functions. They are branches in A5a's sense, so the complex function
     `Ĝ = g_V + Σ cᵢ·L + Σ α·P` has the germ `antiGerm`, whose derivative is the integrand's
     (A5a-S).
   - Near `t`: `log‖U‖ = Re L` exactly. A continuous argument differs from `Im P` by a multiple of
     `2π` that is locally constant (`eventually_eq_of_two_pi`). So `G_ℝ = Re Ĝ + const` near `t`,
     and `HasDerivAt.real_of_complex` gives the derivative.
5. **A6b-R `realForm_hasDerivAt` (the headline).** The same for `integrateExpr`'s `integral`
   answer (`hr`), on any open `J` where the conditions hold and no excluded point lies.
6. **A6b-E (existence: the hypotheses can be met).**
   - `realRep_exists`: a **coherent** family (A6a's D-C) of analytic germs on an open `J` has a
     representative. This is "the glued germs' values" (scoping report §3); without coherence it is
     false (`no_rep_pconst`).
   - `contArg_exists`: a continuous function with no zero on an open **convex** `J` has a
     continuous argument. It is a lift through Mathlib's covering map `exp : ℂ → ℂ∖{0}`
     (`Complex.isCoveringMap_exp`, `IsCoveringMap.existsUnique_continuousMap_lifts`), from `J`,
     which is contractible and so simply connected.
   - `anG_of_deriv`, `v_mem_AnG`: on `J`, `v`'s germ is analytic (its derivative is, by Morera's
     primitive on a disk). So `v` has no pole where no branch fails.
   - `realForm_reps_exist`: for the run, on an open convex `J` with the conditions and branches
     everywhere, representatives (nonzero where required) and continuous arguments exist.
7. **A6b-NV `realForm_nonvacuous`.** If `integrateExpr e` answers `integral` and the conditions hold
   at one real `r`, then every right-neighbourhood `(r, r + ε)` contains an open interval on which
   every hypothesis of A6b-R is met and its conclusion holds. The interval excludes `r`, as it must
   in general (`r` may be an excluded point; review nit 2, worded at A6b-b). The proof uses A6a's `run_branches_exist`
   on the interior of the conditions' set.
8. **Negative controls (rule 9):**
   - `not_realRep_zero` and `not_realRep_iso` (D-V's germ clause and full neighbourhood);
   - `not_contArg_jump` (D-θ's continuity);
   - `punct_rep_fails`: on `1/x`, a representative wrong at the single point `1` meets the
     punctured form at every point, and `G_ℝ` is not differentiable at `1`;
   - `excluded_point_fails` and `structNoU0_false`: a checked certificate `x²/2 + log x − log 2x` on
     `x`'s tower has an excluded point at `0 ∈ J = ℝ`. Every other hypothesis holds, `G_ℝ` is not
     differentiable at `0`, and A6b-S without the nonvanishing hypothesis is proved false;
   - `jump_arg_fails` and `structPointArg_false`: on `1/(x² + 1)`, an argument that is correct at
     every point but jumps by `2π` at `0`. `G_ℝ` jumps by `−π`, and A6b-S with arguments only
     pointwise is proved false;
   - `no_rep_pconst` and `realRepNoCoh_false`: the constant germs with value `s` at each `s` are
     analytic and have no representative, so A6b-E's gluing lemma without coherence is false.
9. **Path tests (the run computed by the kernel throughout):**
   - `path_x`: `x` on `ℝ`, a `v`-only answer, the corpus's largest class: `G_ℝ = t²/2`.
   - `path_inv2x_neg`: `1/(2x)` on `(−∞, 0)`, a log term with coefficient `1/2` on the negative
     axis, across the principal logarithm's cut: `G_ℝ = (1/2)·log|t|`, derivative `1/(2t)`.
   - `path_atan`: `1/(x² + 1)` on **all of `ℝ`**, a non-real pair `±i/2`, with arguments
     `arg(t ± i)`: `G_ℝ = arctan t − π/2`, derivative `1/(t² + 1)`.
   - `path_real_roots`: `1/(x² − 2)` on `(−√2, √2)`, real roots `±√2/4`:
     `G_ℝ = (√2/4)·(log|t − √2| − log|t + √2|)`, derivative `1/(t² − 2)`.
   - `path_invx_nv`, `path_atan_nv`: A6b-NV on `1/x` at `1` and on `1/(x² + 1)` at `0` (the
     arguments then come from `contArg_exists`).

**No answer changes** (rule 14). A6b adds a meaning to existing answers. It changes no signed-off
definition or statement and no run, and A6a's library is used as merged.

## Decisions for the lead

1. **A6b-Q1, how the formula's values enter (recommended: as drafted, quantified representatives,
   D-V).**
   - The headline holds for **every** `V, U, S, θ` meeting D-V and D-θ. A6b-E shows they exist.
     `realRep_unique` shows the representatives are unique on `J`, so `G_ℝ` is fixed up to the
     choice of arguments, each unique up to `2πk` per component of `J`.
   - The alternative defines `G_ℝ` from the germs by choice functions (a "value" of a germ). That
     needs a definition with junk values off its domain, and the same uniqueness lemmas anyway.
2. **A6b-Q2, roots one at a time, not conjugate pairs (recommended: as drafted).**
   - D-G sums `Re α·log‖S_α‖ − Im α·θ_α` over every root.
   - Grouping a pair `α, ᾱ` into `2 Re α·log|S| − 2 Im α·θ` would need `S_ᾱ = conj S_α` on `ℝ`, a
     realness lemma for the tower's readings. It is not needed for the derivative, and `path_atan`
     shows the per-root form gives the arctangent.
3. **A6b-Q3, the domain of the existence lemma (recommended: open convex `J`, as drafted).**
   - The headline holds on any open `J`; only `contArg_exists` (and so A6b-E) asks for convexity.
   - For `J ⊆ ℝ` it could be dropped by working per component. Intervals are A6b's target, so
     this is deferred and listed (degenerate settings).
4. **A6b-Q4, the excluded points as a condition on values (recommended: as drafted).**
   - A6b-S asks `Uᵢ ≠ 0` and `S_α ≠ 0` on `J`, the formula's own domain.
   - Given D-V, this is equivalent to A6a's branch condition (`RealRep.ne_zero`,
     `branch_exists_iff`). A6b-E takes the branch form, which A6a's non-vacuity supplies.
5. **A6b-Q5, `Re V` (recommended: as drafted).** `G_ℝ` takes the real part of `v`'s value.
   - `integrateExpr`'s readings are real on `ℝ` (A5a-R's real-integrand clause holds for subterms
     too), but D-G does not need that.
   - Stating `V` real would add a realness lemma for every tower element, a candidate for A6c's
     jump statements rather than for A6b.

**The lead's answers (2026-11-21, verbatim):** "Answers on ADR 0050: Q1–Q5 as you recommend (Q5:
taking Re of v's value is fine; add a short lemma that it's real on J at the build if cheap). The
A6a handover note is now on main (notes/2026-11-21-a6a-handover.md, merged d8aebdbb after you
drafted): read it now and record in the ADR anything it changes or confirms, in particular that
IsRep's uniqueness is only a docstring, not a lemma, and that D-Π's tightening (an amendment to ADR
0049) comes before A6c. Crossing stays folded into A6d. The review is starting; wait for its
report."

Recorded:
- **Q1–Q5:** as recommended; no draft text changes.
- **At the build (A6b-b), if cheap:** a lemma that `V`'s value is real on `J`, so `Re V = V` there.
  - The route: by D-V, near each `t` the function `V` is the restriction of an analytic `g` whose
    germ is `φ_t v`.
    - Every generator reads as a function that is real on `ℝ` near `t`. By `run_gens` these are
      `id` and the functions `cval (toK sub)`, and `cval_toK_real` says each of those equals
      `realValAt · sub`.
    - So does every tower element, since its coefficients are in `ℚ`. The proof is a subfield
      argument like `coherent_of_gens`.
  - Cost: a guess, 60–120 lines.
  - It is a new statement, shown for sign-off with the build's statement check. If it proves
    expensive, it is reported, not forced.

## The A6a handover note (read after v1)

`notes/2026-11-21-a6a-handover.md` (`d8aebdbb`), item by item, against this draft:

| handover item | effect on A6b |
|---|---|
| What A6a provides (`run_coherent`, `rootArg_coherent`, `run_branches_exist`, `integral_germ_real_nonvacuous`, …) | **Confirms.** These are the A6a lemmas the draft uses (Context). |
| Families live on `I` only; the pattern `I := interior {conditions}`, with the maps chosen by `(integral_germ_real …).2.1` | **Confirms.** A6b-S and A6b-R take families on `J` only. A6b-NV uses exactly this pattern, as A6a's A6-NVR does. |
| Coherence is local; A6b needs either a value of a germ at its point, or an explicit evaluation from `run_gens`' `g` | **A third route was taken (Q1, answered).** D-V quantifies over functions that are, near each point, an analytic function with the run's germ. `realRep_exists` builds one from `CohF`, through `A_t` and `eq_of_punctured`. So no germ-value definition is added, and `realRep_unique` gives uniqueness on `J`. |
| **The `IsRep` map at a point is unique, but only in `run_gens`' docstring, not as a lemma** | **Confirmed, and it matters here.** See below the table. |
| **To do before A6c: D-Π over-approximates; tightening it is an amendment to ADR 0049** | **Confirmed; A6b is unaffected.** No A6b definition or statement uses `periods`. See below the table. |
| The real form's analytic facts in Mathlib (`HasDerivAt.norm_sq`, `liftPath` or the FTC, `Real.log_abs`) | **Other routes, the same facts.** `log‖U‖ = Re L` exactly, for a local analytic logarithm `L` (`Complex.norm_exp`), so no `norm_sq` derivative is needed. Continuous arguments come from `IsCoveringMap.existsUnique_continuousMap_lifts` on a convex (hence simply connected) `J`, not from `liftPath`. |
| Corpus: 56 / 42 / 3 / 19 answers; `S(α)(t)` typically has no real zero where the integrand is analytic; crossing is mostly the trig route's | **Confirms** item 9's classes and the choice of one path test per class. |
| Kernel runs cost 7–9 GB and go to `Test/Kernel/` with `TIMED`/`RSS_MB` rows; narrow-import tests take about 5 GB | **Confirms** the build plan: `TestsA6b.lean` takes 4.38 GB (parallel phase), `KernelA6b.lean` 7.84 GB (sequential). |
| `mutate_common.py` caps memory and warns over half the cap | **The same here.** BASE peaked at 8.5 GB, a warning only (item 8). |
| `check_failure_sites.py` reads one file, so it runs on the draft and tests concatenated | **Done** (item 7, `AllK.lean`). |
| `if_pos`, `if_neg` and `dif_pos` are deprecated; use `↓reduceIte` | **Done** in the draft. v1 compiles with no warnings. |
| Already decided: the implicit continuous argument; crossing in A6d; `ev x = X` signed off with A6d's review | **Confirms** Scope. Crossing stays folded into A6d (the lead, above). |

**`IsRep`'s uniqueness.**
- `grep` over `Risch/` finds no uniqueness lemma for `IsRep` maps. The docstring cites
  `ringHom_eq_of_adjoin` and `Lvl.adjoin_gens`; both exist, and they are used together in
  `NLM/PsiX.lean` and `NLM/DescentC.lean`.
- What A6b has: its statements hold for **every** family of maps, and `realRep_unique` makes the
  representatives unique **for one family**.
- What is missing: that `G_ℝ` is the same for **every** family, that is, that the representatives
  of two families agree. That needs the uniqueness lemma, which is not proved.
- **Proposed for the build:**
  - `isRep_unique`: two maps that are `IsRep` in one structure at one point are equal. The proof is
    `ringHom_eq_of_adjoin` with `Lvl.adjoin_gens`. `IsRep`'s `x` clause pins the first generator,
    and its `vals` clause pins the others through `GenInv`, as in `run_gens`.
  - Its corollary, that any two families' representatives agree on `J`.
  - Both are new statements, for sign-off with the build. Cost: a guess, 40–80 lines.

**D-Π's tightening.** The jump statements that need the tightened lattice belong to crossing, and
crossing stays folded into A6d. So the amendment to ADR 0049 comes before A6c/A6d's jump statements,
and it is not part of A6b-b.

**Nothing in the note changes a v1 definition or statement.** Two lemmas are added to the build plan
for the review and the lead:
- that `V` is real on `J` (Q5);
- `isRep_unique` and its corollary.

## Context

- **ADR 0049 (`Risch/Analytic/Glue.lean`):** D-C `CohF`, `run_coherent`, `rootArg_coherent`,
  `run_branches_exist`, `conditions_eventually`, `sub_eval_real`.
- **ADR 0042 (`Risch/Analytic/Antideriv.lean`):** `antiGerm`, `LogBranches`, `RootBranches`,
  `rootArg`, `rootsC`, `integral_germ_struct` (A5a-S), `integral_germ_real` (A5a-R),
  `branch_exists_iff`, `cval_toK_real`, `realLocal_of_conditions`.
- **ADRs 0037, 0040 (`Germ.lean`, `Branch.lean`):** `M`, `mk`, `mk_eq_mk`, `mk_add`, `mk_mul`,
  `deriv_mk`, `eq_of_punctured`, `constants`, `X`; `AnG`, `anSub`, `expAn`, `expAn_mk`.
- **Mathlib, each `#check`ed on the pin** (`~/scratch/a6b/lean/Chk*.lean`, Commands run, item 3):
  - analytic functions: `AnalyticAt.exists_ball_analyticOnNhd`, `AnalyticOnNhd.differentiableOn`,
    `DifferentiableOn.analyticAt`, `DifferentiableOn.isExactOn_ball` (Morera; `Complex.IsExactOn`),
    `AnalyticAt.deriv`, `AnalyticAt.clog`, `AnalyticAt.eventually_analyticAt`;
  - derivatives: `HasDerivAt.real_of_complex`, `HasDerivAt.congr_of_eventuallyEq`;
  - the exponential and the argument: `Complex.norm_exp`, `Complex.exp_eq_exp_iff_exists_int`,
    `Complex.re_add_im`, `Complex.norm_mul_exp_arg_mul_I`, `Complex.continuousAt_arg`,
    `Complex.arg_conj`, `Complex.arg_of_im_pos`, `Real.arctan_eq_arcsin`,
    `Real.arccos_eq_pi_div_two_sub_arcsin`;
  - lifting: `Complex.isCoveringMap_exp`, `IsCoveringMap.existsUnique_continuousMap_lifts`,
    `Convex.contractibleSpace`, `IsOpen.locallyPathConnectedSpace`,
    `continuousOn_iff_continuous_domRestrict`;
  - sums and integers: `Int.abs_lt_one_iff`, `List.sum_map_add`, `Complex.re_sum`,
    `AddSubgroup.list_sum_mem`;
  - roots of the test polynomials: `Polynomial.card_roots'`, `Multiset.toFinset_card_le`,
    `Finset.eq_of_subset_of_card_le`.

## Scope

- **In:**
  - the definitions D-V, D-θ, D-G;
  - A6b-S, A6b-R, A6b-E, A6b-NV;
  - the negative controls and path tests above.
- **Out:**
  - A6c/A6d: crossing excluded points and the jumps there (decision 4), the trig route and
    `ev x = X` (decision 3);
  - A6e, the algebraic routes;
  - explicit Rioboo `arctan` forms (an optional later ADR, decision 2);
  - the realness of the tower's readings (Q5) and pair grouping (Q2);
  - `integrateC`, whose real meaning is A6a's A6-C;
  - A4-NG, answers with no real point where the conditions hold.

## Definitions for sign-off (Lean text: Appendix A)

| id | Lean | what |
|---|---|---|
| **D-V** | `RealRep (J : Set ℝ) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ)) (V : ℝ → ℂ) : Prop` | `∀ t (ht : t ∈ J), ∃ g, ∃ hg : AnalyticAt ℂ g t, p t ht = mk t g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s` |
| **D-θ** | `ContArg (J : Set ℝ) (S : ℝ → ℂ) (θ : ℝ → ℝ) : Prop` | `ContinuousOn θ J ∧ ∀ t ∈ J, S t = ‖S t‖ * exp (θ t * I)` |
| **D-G** | `realForm c V U S θ : ℝ → ℝ` | `(V t).re + (c.logs.map fun cu => cu.1 * log ‖U cu.2 t‖).sum + (c.roots.map fun rs => ∑ α ∈ rootsC rs, (α.re * log ‖S rs α t‖ − α.im * θ rs α t)).sum` |

`LogRep` and `RootRep` (the local logarithm data at one point) are proof devices, not meanings.

**Sanity tests** (rule: a test that fails if the definition were vacuous or trivial):
- **D-V:**
  - `realRep_X` holds (`s ↦ s` represents `X`).
  - `not_realRep_zero`: `0` does not. This would be false without the germ clause (mutant V2).
  - `not_realRep_iso`: `s ↦ s` with the value `1` at `0` does not. This would be false on
    punctured neighbourhoods (mutant V1, `viso_punct`).
- **D-θ:**
  - `contArg_upper` holds (`arg(s + i)` on `ℝ`).
  - `not_contArg_jump`: an argument correct at every point, jumping by `2π`, is not a continuous
    argument. This would be false without continuity (mutant A1).
- **D-G:** the path tests' closed forms: `t²/2`, `(1/2)·log|t|`, `arctan t − π/2` and
  `(√2/4)·(log|t − √2| − log|t + √2|)`. Each catches one term changed (mutants G1–G4).

## Statements for sign-off (Appendix A)

| id | Lean | statement (short) |
|---|---|---|
| **A6b-S** | `realForm_hasDerivAt_struct` | any checked `c`; open `J` with the conditions; the run's maps on `J`; any `V, U, S` (D-V), `Uᵢ, S_α ≠ 0` on `J`, `θ` (D-θ) for non-real `α` → `HasDerivAt G_ℝ (realValAt t e) t` for every `t ∈ J` |
| **A6b-R** | `realForm_hasDerivAt` | the same for `integrateExpr e`'s `integral` answer (`hr`): the headline |
| A6b-L | `realForm_hasDerivAt_at` | the local step at one `t` (representatives near `t`, values nonzero at `t`, arguments continuous at `t`) |
| A6b-U | `realRep_unique` | two representatives agree on `J` |
| **A6b-E** | `realRep_exists` | a coherent (D-C) family of analytic germs on an open `J` has a representative |
| A6b-E′ | `contArg_exists` | continuous, zero-free on an open convex `J` → a continuous argument exists |
| A6b-E″ | `realForm_reps_exist` | the run, open convex `J`, conditions and branches throughout → representatives (nonzero) and continuous arguments exist |
| A6b-A | `anG_of_deriv`, `v_mem_AnG` | a germ with analytic derivative is analytic; at a point with branches, `v`'s germ is analytic |
| **A6b-NV** | `realForm_nonvacuous` | `integral` answer, conditions at one real `r` → in every neighbourhood of `r` an interval `(a, b)`, `a < b`, with every hypothesis of A6b-R met and its conclusion |

Helpers (proved): `ev_real`, `eq_nhds_of_mk`, `local_log`, `mk_list_sum`, `mk_finset_sum`,
`re_list_sum`, `const_mul_mem`, `eventually_eq_of_two_pi`, `integrand_real`, `logRep_exists`,
`rootRep_exists`, `RealRep.continuousOn`, `RealRep.ne_zero`.

## Stages, estimates, stop triggers

Estimates are in Lean lines including tests. **Calibration (ADRs 0040–0042, 0049):** composition
proofs cost about 2× a first guess, applied to the "comp." rows.

**This draft's actuals against the scoping report's estimate:**

| item | report (calibrated) | draft v1 | note |
|---|---|---|---|
| A6b library | 600–1,000 (library and tests together) | 718 | within the range |
| tests | (in the above) | 483 + 530 (kernel) = 1,013 | over: four closed-form path tests and three controls with their mutated statements proved false |
| library and tests | 600–1,000 | 1,731 | **1.7× the upper end**. The tests were not estimated separately. ADR 0049's were 410 + 92. |
| statement check and script | 400–600 | — (at the build) | |

So the library matched the calibration, and the tests did not. The controls proved false as
statements (`structNoU0_false`, `structPointArg_false`, `realRepNoCoh_false`) and the closed forms
(`arctan`, `√2`) cost about 450 lines that the report's "path tests (A5a's kernel runs reused)"
did not foresee.

| stage | content | first guess | calibrated |
|---|---|---|---|
| **A6b-b (build)** | port to `Risch/Analytic/RealForm.lean` (one new module, imported from `Risch.lean`); if cheap, the realness of `V` on `J` (Q5) and `isRep_unique` with its corollary (the handover note), each for sign-off with the statement check; `Test/Adr50.lean` (narrow import) and `Test/Kernel/Adr50Roots.lean`; statement check `Test/Adr50Statements.lean` and `scripts/test_adr50_statements.py`; lemma-map rows; mutation spec re-targeted at the library (harness rule 10); `fullsuite.sh`/`ci.yml` lines (item 14); `TIMED`/`RSS_MB` rows for the kernel file | 450–650 new | **500–750** (as ADR 0049's build, 13 statements and 2 definitions; here 9 statements and 3 definitions, with longer binder lists) |
| A6d | the trig route, crossing (decision 4), `ev x = X` in the routed bridges (decision 3) | 500–900 (comp.) | 1,000–1,800 |
| A6e | the algebraic routes | 400–800 (comp.) | 800–1,600 |

Timebox for A6b-b: 1 day. Past it, stop and report.

Stop triggers:
- **A6b-S1:** the port needs a change to a signed-off definition or statement (ADR 0049's D-C,
  ADR 0042's D-B/D-A or A5a-S/A5a-R).
- **A6b-S2:** D-V, D-θ or D-G must change at the build.
- **A6b-S3:** a test file over `run_tests.py`'s limits.
  - The draft and the non-kernel tests compiled together in 16.22 s and 4.38 GB, under the
    6,144 MB parallel cap.
  - The draft and the kernel file took 106.86 s and 7.84 GB (two kernel runs; measured while the
    mutation run was going, `nice 19`, so the time is an upper bound). That needs the sequential
    phase, as ADR 0049's `Adr49Atan` (7.7 GB).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| statement | input | kind |
|---|---|---|
| A6b-R, A6b-NV, path tests | `e` | problem data |
| A6b-R, A6b-NV, path tests | `rc`, `o`, `h`, `c`, `hc` | the run's outputs, fixed by `hr : integrateExpr e = …` (computed from `e`) |
| A6b-S | `c`, `hc` | any checked certificate (a witness); A6b-S holds for every one that passes `checkTowerIntegral` (e.g. `excluded_point_fails`', with a cancelling pair) |
| A6b-S, A6b-R | `J`, `hJ`, `hcond` | the interval: a free variable, with stated conditions (open; ADR 0026's conditions throughout) |
| A6b-S, A6b-R | `φ`, `hφ`, `htop` | **every** family of the run's maps on `J` (universally quantified), each `IsRep` in `cSDom s` and reading the top value as `e`: the principal structure at each point, so no branch of the integrand is chosen by a producer |
| A6b-S, A6b-R | `V`, `U`, `S`, `θ` | **any** representatives and arguments meeting D-V and D-θ (universally quantified). D-V ties them to the run's germs; `realRep_unique` makes `V, U, S` unique on `J`. `θ` is free up to `2πk` per component, which changes `G_ℝ` by a locally constant term only |
| A6b-E | `φ`, `hfree` | any family; `hfree` is a stated condition (branches at every point of `J`) |
| A6b-NV | `r`, `ε` | free; the interval, the family, the representatives and the arguments are existential in the conclusion and constructed by the proof |

No sub-problem is chosen. The formula's terms are the certificate's (`c.v`, `c.logs`, `c.roots`,
`rootsC`).

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p`, zero derivation | not applicable (`M z₀`, ADR 0037) | — |
| `J = ∅` | A6b-S vacuous; `contArg_exists` gives `θ = 0` | `contArg_exists`' first case |
| `J` not open | A6b-S assumes `IsOpen J`: at a boundary point `θ`'s continuity within `J` says nothing about the other side, and `G_ℝ` may have no two-sided derivative | statement; **at A6b-b (review L-2):** `structNotOpen_false` (proved, the reviewer's proof: `jump_arg_fails`' data on `(−∞, 0]`); mutant S4 |
| `J` not connected | A6b-S holds (its proof is local); `contArg_exists` asks convexity, though every open `J ⊆ ℝ` admits continuous arguments per component (decision Q3) | statements |
| no log term and no root sum | `G_ℝ = Re V` | `path_x` |
| a log argument negative on `J` | `log‖U‖ = log|U|`, the principal logarithm's cut is irrelevant | `path_inv2x_neg` (on `(−∞, 0)`) |
| a real root (`Im α = 0`) | the argument does not enter; `G_ℝ`'s term is `α·log|S_α|` | `path_real_roots`; `rootRep_exists`' first case |
| a non-real root | a continuous argument is needed | `path_atan`; `jump_arg_fails`, `structPointArg_false` (proved); mutant S2 |
| an argument correct at each point but discontinuous | `G_ℝ` jumps; not a `ContArg` | `not_contArg_jump`, `jump_arg_fails` (proved); mutant A1 |
| an excluded point inside `J` (a log argument's value `0`) | A6b-S's hypothesis fails. **Reworded at A6b-b (review L-4):** in Lean `G_ℝ` is not differentiable there only through the junk value `log 0 = 0` (off the point the control's `G_ℝ` is `t²/2 − log 2`, smooth across it); mathematically `G_ℝ(t₀)` is undefined. At an excluded point where the conditions hold, log terms and real roots cross with no jump (argued: the residues cancel, `log\|·\|` singularities are symmetric); only non-real roots' arguments jump (A6c's lattice, A6d's crossing) | `excluded_point_fails`, `structNoU0_false` (proved); mutant S1 |
| an excluded point inside `J` (a root-sum term's value `0`; added at A6b-b, review L-3) | as the row above | `root_excluded_fails`, `structNoS0_false` (proved, a checked certificate with two cancelling root sums); mutant S3 |
| a cancelling pair `log x − log x` with `J ∋ 0` | `hU0` fails at `0`, yet `G_ℝ` is differentiable there (both terms `0`): the hypothesis is sufficient, not necessary | argued (`log‖x‖ − log‖x‖ = 0` everywhere) |
| a representative with one wrong value | not D-V; `G_ℝ` built from it is not differentiable there | `not_realRep_iso`, `punct_rep_fails` (proved); mutant V1 |
| the zero function as a representative | not D-V | `not_realRep_zero`; mutant V2 |
| analytic germs that do not cohere | no representative exists | `no_rep_pconst`, `realRepNoCoh_false` (proved); mutant E1 |
| `v` with a pole in `J` | impossible where branches exist (`v`'s derivative is analytic) | `anG_of_deriv`, `v_mem_AnG` |
| repeated log arguments | `U` is keyed by argument, as `LogBranches`; the formula sums the certificate's list as `antiGerm` | definitions |
| an interval of length `0` in A6b-NV | excluded by `a < b` | statement; mutant N1 |
| an answer with no real point where the conditions hold (`log(−(x² + 1))`) | A6b-NV's hypothesis unsatisfiable; A4-NG's | as ADR 0049 |

### 3. Honest-input controls

A6b has no reject exit. Each negative control has an honest twin on the same data:
- `not_realRep_zero`, `not_realRep_iso` ↔ `realRep_X`;
- `not_contArg_jump` ↔ `contArg_upper` (the same `s + i`);
- `punct_rep_fails` (`1/x`, `U` wrong at `1`) ↔ `path_invx_nv` (`1/x`, honest representatives) and
  `path_inv2x_neg` (`U = s` on `(−∞, 0)`);
- `excluded_point_fails` (`x`'s tower, a certificate with `log x − log 2x`) ↔ `path_x` (the same
  tower, the run's own certificate, no excluded point on `ℝ`);
- `jump_arg_fails` ↔ `path_atan` (the same run, family and representatives; the honest arguments);
- `no_rep_pconst` ↔ `realRep_exists` as used by `path_invx_nv` (a coherent family).

### 4. No unstated signatures

Every statement is a Lean `theorem` in the draft (Statements). The helpers are proved.

### 5. Path coverage

An `integral` answer of `integrateExpr` flows through:
- the run (`hr`);
- A6b-R, then A6b-S, then at each `t` the local step `realForm_hasDerivAt_at`;
- in the local step, `logRep_exists` (for log terms) and `rootRep_exists` (for root sums: real roots
  in its first case, non-real in its second), then A5a-S (`integral_germ_struct`) and
  `integrand_real`;
- for non-vacuity, A6b-NV, then A6a's `run_branches_exist` and `realForm_reps_exist`
  (`realRep_exists`, `contArg_exists`, `v_mem_AnG`).

**Every branch has an end-to-end test with the run computed by the kernel** (nothing
hand-supplied):

| branch | test |
|---|---|
| `v` only | `path_x` |
| log terms (coefficient `≠ 1`, negative argument) | `path_inv2x_neg` |
| a real root sum (`Im α = 0`) | `path_real_roots` |
| a non-real root sum | `path_atan` |
| non-vacuity (A6b-NV → A6b-E), log terms | `path_invx_nv` |
| non-vacuity on a root sum (A6b-E's `contArg_exists` constructs the arguments) | `path_atan_nv` |

`path_atan` supplies its arguments by hand (`arg(t ± i)`, proved continuous): honest data, not a
stand-in. `path_atan_nv` takes them from `contArg_exists`.

### 6. Stand-ins

None. Every path test takes the run's answer from the kernel (`isX_ok`, `inv2x_ok`, `invx_ok`,
`isAtanV_ok`, `isRealRoots_ok`, `ctlExcl_ok`).

### 7. Failure-site table

`check_failure_sites.py` reads one `--draft` file, so (as ADR 0049, review L-4) it runs on the draft
and both test files concatenated (`AllK.lean`), in which the controls are declared theorems. Rows
whose excluders are only controls are marked "(control)".

| failure site | excluded by |
|---|---|
| the real form reads a value the germs do not pin (an isolated wrong value) | `RealRep`, `realRep_unique`, `not_realRep_iso`, `punct_rep_fails` |
| a representative is not tied to the run's germs at all (control) | `not_realRep_zero`, `realRep_X` |
| the germs' values do not glue to one function on `J` | `realRep_exists`, `run_coherent` |
| representatives are asked of a non-coherent family (control) | `no_rep_pconst`, `realRepNoCoh_false` |
| a log argument's or root-sum term's value vanishes in `J` (an excluded point) | `realForm_hasDerivAt_struct`, `RealRep.ne_zero`, `excluded_point_fails`, `structNoU0_false` |
| the argument of a non-real root's term jumps in `J` | `ContArg`, `rootRep_exists`, `eventually_eq_of_two_pi`, `jump_arg_fails`, `structPointArg_false` |
| no continuous argument exists on the interval | `contArg_exists` |
| `v` has a pole in `J` | `anG_of_deriv`, `v_mem_AnG` |
| the real logarithm of a negative argument (the complex logarithm's cut) | `logRep_exists`, `path_inv2x_neg` |
| a real root's term needs an argument | `rootRep_exists`, `path_real_roots` |
| `G_ℝ` differs from the real part of the complex antiderivative by a non-constant term | `realForm_hasDerivAt_at`, `eventually_eq_of_two_pi` |
| the complex antiderivative is not the certificate's (`antiGerm`) for the chosen branches | `realForm_hasDerivAt_at`, `mk_list_sum`, `mk_finset_sum`, `integral_germ_struct` |
| the derivative is not the real integrand | `integrand_real`, `realForm_hasDerivAt_at` |
| a term's coefficient is wrong (`cᵢ`, `Re α`, `Im α`, `Re v`) | `path_x`, `path_inv2x_neg`, `path_real_roots`, `path_atan` |
| `J` contains a point where the conditions fail | `realForm_hasDerivAt_struct`, `integrand_real` |
| the maps are not the run's | `realForm_hasDerivAt_struct`, `realForm_hasDerivAt` |
| no realization exists (item 10): no interval, family, representatives or arguments | `realForm_nonvacuous`, `realForm_reps_exist`, `path_invx_nv`, `path_atan_nv` |
| an answer with no real point where the conditions hold | `realForm_nonvacuous` (its hypothesis; the general case is A4-NG's) |

`python3 scripts/check_failure_sites.py notes/decisions/0050-analytic-a6b.md --section "7. Failure-site table" --draft ~/scratch/a6b/lean/AllK.lean` (from `~/scratch/wt-a6b`):

```
ok   row the real form reads a value the germs do not pin (an isolated wrong value): RealRep, realRep_unique, not_realRep_iso, punct_rep_fails
ok   row a representative is not tied to the run's germs at all (control): not_realRep_zero, realRep_X
ok   row the germs' values do not glue to one function on `J`: realRep_exists, run_coherent
ok   row representatives are asked of a non-coherent family (control): no_rep_pconst, realRepNoCoh_false
ok   row a log argument's or root-sum term's value vanishes in `J` (an excluded point): realForm_hasDerivAt_struct, RealRep.ne_zero, excluded_point_fails, structNoU0_false
ok   row the argument of a non-real root's term jumps in `J`: ContArg, rootRep_exists, eventually_eq_of_two_pi, jump_arg_fails, structPointArg_false
ok   row no continuous argument exists on the interval: contArg_exists
ok   row `v` has a pole in `J`: anG_of_deriv, v_mem_AnG
ok   row the real logarithm of a negative argument (the complex logarithm's cut): logRep_exists, path_inv2x_neg
ok   row a real root's term needs an argument: rootRep_exists, path_real_roots
ok   row `G_ℝ` differs from the real part of the complex antiderivative by a non-constant term: realForm_hasDerivAt_at, eventually_eq_of_two_pi
ok   row the complex antiderivative is not the certificate's (`antiGerm`) for the chosen branches: realForm_hasDerivAt_at, mk_list_sum, mk_finset_sum, integral_germ_struct
ok   row the derivative is not the real integrand: integrand_real, realForm_hasDerivAt_at
ok   row a term's coefficient is wrong (`cᵢ`, `Re α`, `Im α`, `Re v`): path_x, path_inv2x_neg, path_real_roots, path_atan
ok   row `J` contains a point where the conditions fail: realForm_hasDerivAt_struct, integrand_real
ok   row the maps are not the run's: realForm_hasDerivAt_struct, realForm_hasDerivAt
ok   row no realization exists (item 10): no interval, family, representatives or arguments: realForm_nonvacuous, realForm_reps_exist, path_invx_nv, path_atan_nv
ok   row an answer with no real point where the conditions hold: realForm_nonvacuous
failure-site check passed (18 rows, draft /home/claude/scratch/a6b/lean/AllK.lean)
exit 0
```

### 8. Mutation table (the shared harness, `--strict-listings`)

The spec is `~/scratch/a6b/lean/mutants-a6b.json`, with a copy beside the draft.
- It holds the draft, `TestsA6b.lean` and `KernelA6b.lean`, and 12 `prop_mutants`.
- There are no executable `mutants`, since the tests have no `#guard`; every test is a theorem.
- The harness is `scripts/mutate_common.py` at `94cc4377` (the tree `main` merged at
  `4f725465`), with its memory cap (rule 13, 16,384 MB per compile).
- The test files have no `import` line.
- The proofs-on table is the evidence. Its caveat (ADR 0037) applies: a compile failure is weaker
  evidence than a `#guard`. Each mutant's site is given below, by meaning or by proof shape.

Command (from `~/scratch/a6b/lean`): `nice -n 19 python3 ~/scratch/wt-a6b-c/scripts/mutate_common.py
mutants-a6b.json --root ~/scratch/wt-a6b-c --strict-listings`. Output (`mut-v1.out`):

```
proofs sorried (rule 12): 23; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (117.5 s, peak 8476 MB)
WARNING: BASE's peak 8476 MB is over half the 16384 MB memory cap
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (115.1 s, peak 8489 MB)
WARNING: BASE (proofs on)'s peak 8489 MB is over half the 16384 MB memory cap
V1 RealRep on punctured neighbourhoods (the value at t not pinned): 0 #guard failures, 10 other errors -> caught (proofs on)
V2 RealRep without the germ clause (any analytic g): 0 #guard failures, 28 other errors -> caught (proofs on)
A1 ContArg without continuity: 0 #guard failures, 8 other errors -> caught (proofs on)
A2 ContArg without the modulus (S = exp(iθ)): 0 #guard failures, 4 other errors -> caught (proofs on)
G1 realForm with the argument term's sign flipped (+ Im α·θ): 0 #guard failures, 2 other errors -> caught (proofs on)
G2 realForm without the log terms' coefficients cᵢ: 0 #guard failures, 3 other errors -> caught (proofs on)
G3 realForm without Re v: 0 #guard failures, 3 other errors -> caught (proofs on)
G4 realForm without the root sums' log|S| terms (Re α·log‖S_α‖ dropped): 0 #guard failures, 2 other errors -> caught (proofs on)
S1 realForm_hasDerivAt_struct without the log arguments' values nonzero on J (structNoU0_false): 0 #guard failures, 2 other errors -> caught (proofs on)
S2 realForm_hasDerivAt_struct with θ an argument at each point only (no continuity; structPointArg_false): 0 #guard failures, 2 other errors -> caught (proofs on)
N1 realForm_nonvacuous: the interval may be empty (a < b dropped): 0 #guard failures, 5 other errors -> caught (proofs on)
E1 realRep_exists without coherence (realRepNoCoh_false): 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 12 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**No survivor, so none is listed.** Error sites from `mutsites/run.py`: it compiles each mutant of
the draft with both test files and names the declaration of each error. The output is in
`mutsites/sites.out` (copied beside the draft):

```
V1 -> realForm_hasDerivAt_struct, realRep_unique, RealRep.continuousOn, RealRep.ne_zero, realRep_exists, not_realRep_zero, not_realRep_iso, no_rep_pconst
V2 -> realForm_hasDerivAt_struct, realRep_unique, RealRep.continuousOn, RealRep.ne_zero, realRep_exists, rr_x, rr_zero, realRep_X, not_realRep_zero, not_realRep_iso, path_x, excluded_point_fails, no_rep_pconst, atan_data, atan_hasDerivAt, jump_arg_fails, path_real_roots
A1 -> realForm_hasDerivAt_struct, contArg_exists, contArg_upper, not_contArg_jump, contArg_shift
A2 -> realForm_hasDerivAt_struct, contArg_exists, contArg_upper, contArg_shift
G1 -> realForm_hasDerivAt_at, atan_form
G2 -> realForm_hasDerivAt_at, path_inv2x_neg, excluded_point_fails
G3 -> realForm_hasDerivAt_at, path_x, excluded_point_fails
G4 -> realForm_hasDerivAt_at, path_real_roots
S1 -> realForm_hasDerivAt_struct, realForm_hasDerivAt
S2 -> realForm_hasDerivAt_struct, realForm_hasDerivAt
N1 -> realForm_nonvacuous, path_invx_nv, path_atan_nv
E1 -> realRep_exists, realForm_reps_exist
exit 0
```

Each catch classified:
- **V1** (D-V on punctured neighbourhoods).
  - By meaning at `not_realRep_iso`: under V1, `viso` is a representative (`viso_punct`), so the
    control is false.
  - Proof shape at A6b-S, `realRep_unique`, `RealRep.continuousOn`, `RealRep.ne_zero` and
    `realRep_exists`: each takes the value at `t` from the full neighbourhood.
  - `punct_rep_fails` shows the mutated headline is false: an instance meeting V1's clause whose
    `G_ℝ` is not differentiable.
- **V2** (D-V without the germ clause). By meaning at `not_realRep_zero` (`0` would represent `X`).
  Proof shape at the library and at the tests that build representatives.
- **A1** (D-θ without continuity). By meaning at `not_contArg_jump`. Proof shape at A6b-S,
  `contArg_exists` and the tests' `contArg_*`.
- **A2** (D-θ without the modulus). By meaning at `contArg_upper` and `contArg_shift`: `s ± i` has
  modulus `√(s² + 1) ≠ 1` for `s ≠ 0`. Proof shape at A6b-S and `contArg_exists`.
- **G1** (the argument term's sign flipped).
  - By meaning at `atan_form`, whose statement `(θ(−i/2) − θ(i/2))/2` becomes false. So does
    `path_atan`'s closed form, through it.
  - Proof shape at the local step.
- **G2** (no `cᵢ`). By meaning at `path_inv2x_neg` (`log|t|` in place of `log|t|/2`) and at
  `excluded_point_fails` (its `−1` coefficient). Proof shape at the local step.
- **G3** (no `Re v`). By meaning at `path_x` (`0` in place of `t²/2`) and at
  `excluded_point_fails`. Proof shape at the local step.
- **G4** (no `Re α·log‖S_α‖`). By meaning at `path_real_roots` (`0` in place of the `√2` form).
  Proof shape at the local step.
- **S1** (A6b-S without `hU0`). Proof shape at A6b-S and A6b-R. **The mutated statement is proved
  false** (`structNoU0_false`, from `excluded_point_fails`).
- **S2** (A6b-S with pointwise arguments). Proof shape at A6b-S and A6b-R. **The mutated statement
  is proved false** (`structPointArg_false`, from `jump_arg_fails`).
- **N1** (A6b-NV without `a < b`). **Proof shape** at `path_invx_nv` and `path_atan_nv` (a
  consumer needs `a < b`; corrected at A6b-b, review nit 1: v1 said "by meaning", but both test
  statements stay true under N1) and at `realForm_nonvacuous`.
- **E1** (`realRep_exists` without coherence). Proof shape at `realRep_exists` and
  `realForm_reps_exist`. **The mutated statement is proved false** (`realRepNoCoh_false`, from
  `no_rep_pconst`).

**By proof shape only, with the mutated statement proved false in the tests:** S1, S2 and E1. (As
ADR 0049's K1: the test's statement is the mutant's, and the library's proof needs the dropped
hypothesis.) **Not mutated, argued:** `J`'s openness in A6b-S (degenerate settings) and convexity
in `contArg_exists` (decision Q3: the mutated statement is true for open `J ⊆ ℝ`, so it would be
an equivalent mutant).


### 9. Corpus reach

No new reach claim: A6b adds a meaning to existing answers and changes none.
- **Shape.** The headline's shape covers every `integrateExpr` `integral` answer, all four classes
  of the scoping report's §4:
  - 56 `v`-only answers;
  - 42 with log terms;
  - 3 with real roots;
  - 19 with non-real roots.
  Each class has a path test through the Lean entry point (item 5).
- **Where it is non-vacuous.** It is non-vacuous at every answer with a real point where ADR 0026's
  conditions hold (A6b-NV). The report found such points numerically for all 120 answers. That is
  uncertified and is not claimed here.

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| A6b-S, A6b-R | families of the run's maps, representatives, arguments | A6b-NV constructs all of them on an interval near any real point with the conditions (`realForm_reps_exist`); the path tests instantiate them on the run's own answers |
| A6b-E | coherent families of analytic germs; zero-free continuous functions | `realForm_reps_exist` (the run's families), `contArg_upper` |
| D-V, D-θ | functions | `realRep_X`, `contArg_upper` (hold); `not_realRep_zero`, `not_realRep_iso`, `not_contArg_jump` (fail) |

Each has a failure-site row ("no realization exists").

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

- `not_realRep_iso` and `punct_rep_fails`: the function differs from the honest `s ↦ s` at one
  point only, and meets D-V's clause on punctured neighbourhoods everywhere (`viso_punct`, and
  `punct_rep_fails`' second conjunct).
- `excluded_point_fails`: the certificate passes `checkTowerIntegral` (kernel) for `x`'s run tower.
  It is the run's `v` with a cancelling pair added. Every hypothesis of A6b-S except `hU0` is proved
  for it, on `J = ℝ`, where `x` has no condition.
- `jump_arg_fails`: the run's own answer, family and representatives as in `path_atan`. The
  arguments are correct at every point (`thetaJ_pointwise`); only continuity at `0` fails.
- `no_rep_pconst`: every germ of the family is analytic (constant). It is coherent nowhere, which is
  the only hypothesis of `realRep_exists` it misses.
- `structNoU0_false`, `structPointArg_false`, `realRepNoCoh_false`: each is the mutated statement
  (S1, S2, E1), written out in full, proved false by the control above it.

### 13. Implementations of a level's questions

Not applicable: A6b implements no level's question.

### 14. Statement check in ci.yml

At the build (A6b-b): `scripts/test_adr50_statements.py` joins `ci.yml`'s statement step in the same
merge that adds it to `fullsuite.sh`. The script names no documentation path (the
`test_docs_only.sh` tripwire, CLAUDE.md rule 12).

## Commands run (2026-11-21)

1. **Worktrees.**
   - `git worktree add ~/scratch/wt-a6b -b adr50-a6b origin/main` (branch first, rule 7), with a
     symlink of `.lake/packages` to the shared checkout.
   - `git worktree add --detach ~/scratch/wt-a6b-c origin/adr49-a6a-build` (`94cc4377`), for
     compiling against A6a's `Glue.lean` while A6a-b's gate ran. `.lake/build` was moved there from
     `~/scratch/wt-a5b-build` (A5b-b is merged).
   - `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19 lake build
     Risch.Analytic.Glue`: `Build completed successfully (3827 jobs)`.
2. **The reservation.** `RESERVED.md` row 0050, commit `31ddef53`, pushed. Merged docs-only by
   `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/a6b/merge_docs.sh` (fetch, a detached
   worktree, merge, `docs_only.sh origin/main HEAD`, push). It waited for A6a-b's gate. Output:
   `docs_only: docs-only`, `0d58816b..34a8a101  HEAD -> main`, `exit 0`. The branch was then
   fast-forwarded to `origin/main` (`bed2f676`).
3. **Name checks** (`Chk.lean`, `Chk2.lean`, `Chk3.lean` in `~/scratch/a6b/lean`, each by `lake env
   lean` under the memory cap). Every Mathlib name in Context was found. Not found under the names
   tried: `IsExactOn` at the root (it is `Complex.IsExactOn`), `Complex.mem_slitPlane_of_pos_im`
   (`Complex.mem_slitPlane_iff` used instead) and `Real.sqrt_eq_iff`.
   - The covering-map and contractibility lemmas need the imports
     `Mathlib.Analysis.Complex.CoveringMap`, `Mathlib.Topology.Homotopy.Lifting`,
     `Mathlib.Analysis.Convex.Contractible` and `Mathlib.Analysis.Complex.HasPrimitives`, added to
     the draft.
4. **Certificate probes** (`Probe.lean`, `Probe2.lean`, `#eval`, scratch only), to choose the path
   tests:
   - `x`: `v = x²/2`, no logs or roots;
   - `1/x`: `v = 0`, logs `[(1, x)]`;
   - `1/(2x)`: `v = 0`, logs `[(1/2, x)]`;
   - `1/(x² + 1)`: `v = 0`, one root sum;
   - `1/(x² − 2)`: `v = 0`, one root sum, `R = Z² − 1/8`, `S = x − 4Z` (found by elimination, then
     checked by the kernel in `isRealRoots_ok`).
5. **Compiles**, each by `/usr/bin/time -f '%e s %M KB' systemd-run --user --scope -q -p
   MemoryMax=16G -p MemorySwapMax=0 lake env lean <file>` from `~/scratch/wt-a6b-c`:
   - `DraftA6b.lean` alone: `6.77 s 3984528 KB`;
   - `All.lean` (draft and `TestsA6b.lean`): `16.22 s 4376068 KB`, no error, no warning;
   - `AllK1.lean` (draft and the final `KernelA6b.lean`): `106.86 s 7841044 KB`, no error, no
     warning (`nice -n 19`, while the mutation run was going).
   - Every `#print axioms` line (6 library, 12 test, 5 kernel declarations) is
     `[propext, Classical.choice, Quot.sound]`. `grep -c sorry` gives 0 for all three files.
6. `python3 scripts/check_failure_sites.py` (item 7), from `~/scratch/wt-a6b` after the
   fast-forward (`main` has `Glue.lean`).
7. **Mutation.**
   - A first run (on the kernel file before `path_atan_nv` was added) was stopped by its PIDs after
     11 minutes, without output (the harness was run without `-u`), so the table could come from
     the final files.
   - The final run, `nice -n 19 python3 -u ~/scratch/wt-a6b-c/scripts/mutate_common.py
     mutants-a6b.json --root ~/scratch/wt-a6b-c --strict-listings`, is item 8.
8. `python3 -u ~/scratch/a6b/mutsites/run.py` (each mutant compiled once more under the memory cap,
   `nice -n 19`): the error sites in item 8, `exit 0`.
9. `scripts/check_failure_sites.py` re-run after assembling the ADR (item 7).

## Build log (A6b-b, 2026-11-21; branch `adr50-a6b-build`, worktree `~/scratch/wt-a6b-build`)

Started from `main` at `f6a7c1a7` (this ADR signed off as v1 and landed docs-only at `ed80d1f4`), with `.lake/build` copied from `~/scratch/wt-a6b-c`. `lake build`: exit 0 (257 s). The review's findings are folded in as the lead's brief directs (`notes/reviews/2026-11-21-adr50.md`, Resolutions).

| step | commit | result |
|---|---|---|
| port | `1f547a94` | `Risch/Analytic/RealForm.lean` (833 lines), imported from `Risch.lean`: the draft v1 with D-V's docstring corrected (L-5; the definition's body unchanged) and three new statements, **for the lead's sign-off**: `isRep_unique` and `realRep_family_indep` (L-6, the A6a handover note's item 3; the reviewer's proofs) and `realRep_real` (the lead's Q5 answer: every representative of a tower element read by the run's maps is real on `J`; about 75 lines with its helpers `RealGerm`, `realSub` (a subfield) and `run_gens_real`, `run_gens`' proof with a realness clause from `cval_toK_real`). `check_imports.py` passed (882 files); no `sorry`. Tests, each with a narrow import, every `#print axioms` line standard: `Test/Adr50.lean` (681 lines; 16.73 s, 5.04 GB, under the 6,144 MB parallel cap) with L-3's `root_excluded_fails` (a **checked** certificate on `x`'s run, `x²/2 + Σ_{Z=1} Z·log x + Σ_{Z=−1} Z·log 2x`, witnesses by hand; `checkTowerIntegral` accepts it by `decide +kernel`) and `structNoS0_false`, L-4's rewording of `excluded_point_fails`, nit 3's `path_invx_nv` (the interval and every hypothesis), and the realness tests `inv2x_rep_real` (honest) and `realRep_const_I` (control: realness comes from `IsRep`, not D-V); `Test/Kernel/Adr50Roots.lean` (568 lines; 84.68 s, 7.82 GB) with L-2's `structNotOpen_false` (the reviewer's proof) and its mutated statement `StructNotOpen`; `Test/Kernel/Adr50LogAtan.lean` (277 lines; 59.79 s, 8.40 GB), L-1's `path_log_atan`: the run on `(x + 1)/(x² + 1)` gives `R = Z² − Z + 1/2`, `S = (x − 1) + 2Z`, roots `(1 ± i)/2`; on `ℝ`, with `S(α) = t ± i` and `θ = arg(t ± i)`, the real form is `(1/2)·log(t² + 1) + arctan t − π/2`, derivative `(t + 1)/(t² + 1)`. **Trust base (reported):** `TIMED` (300 s) and `RSS_MB` (12,000 MB) rows for the two kernel files in `scripts/run_tests.py`, in their established pattern (no logic changed). |
| statement check | `ad1e2edf` | `Test/Adr50Statements.lean` (2.94 s): the 10 signed-off statements and the build's 3, as in the library, each with `type_of%` `rfl` and `#same_binders`; body pins of D-V, D-θ (`Iff.rfl`) and D-G (`rfl`). `scripts/test_adr50_statements.py`: `Adr50Statements negative control passed (2 positive, 22 negative controls; path-test statement check passed (43 statements and definitions), 4 negative controls)`, 75.95 s, exit 0. **New in its logic** (against `test_adr49_statements.py`): a perturbation may name the statement whose block it applies to, since A6b-S and A6b-R share most of their text. The path-test check pins every path test and control statement and the definitions they read (the controls' data and the mutated statements `StructNoU0`, `StructNoS0`, `StructPointArg`, `StructNotOpen`); its controls (`path_log_atan`'s log half dropped, `path_invx_nv`'s `a < b` dropped, `StructNoS0` without `hU0`, `path_atan` moved) each fail it. First errors (`~/scratch/a6b/build/first_errors.py`, below): every control fails at its own perturbed statement. **Trust base (reported):** the new script and statement check; one line each in `scripts/fullsuite.sh` and `.github/workflows/ci.yml`'s statement step (item 14). |
| lemma map | `5f02e331` | rows RISCH-0050-1..4 (`proved`; row 4 the build's three statements). `check_lemma_map.py --audit` (the audit of `Test/Axioms.lean` on this build): `passed (317 proved rows, 24 superseded rows, 22 headlines checked, 824 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`; `check_axioms.sh`: `axiom audit passed (24371 declarations, 25 CompPoly bridge declarations)`; `--text-only` passed. |
| mutation (library) | this commit | `notes/decisions/0050-mutants.json`: draft `../../Risch/Analytic/RealForm.lean`, the three test files (harness rule 10); the draft's 12 mutants plus **S3** (no `hS0`; L-3), **S4** (no `IsOpen J`; L-2), and the review's **G5** (`log\|Re S_α\|`) and **G6** (`Re α·log‖S_α‖` dropped for non-real `α`). `main`'s `scripts/mutate_common.py --strict-listings`: **16 caught**, exit 0 (output below; 3,289 s, BASE peak 9.2 GB, the over-half-cap warning only). **G5 and G6 are now caught by meaning** at `path_log_atan` (each mutant compiled with the library and `Adr50LogAtan.lean` alone: an error inside its closed-form proof, a statement false under each; L-1 closed). S3 and S4 are proof shape at A6b-S, with their mutated statements proved false (`structNoS0_false`, `structNotOpen_false`). |
| failure sites | this commit | the table below (row 5 split into its log and root-sum halves, L-3; rows for openness, L-1's term, family independence and realness added). `python3 scripts/check_failure_sites.py notes/decisions/0050-analytic-a6b.md --section "Failure-site table (A6b-b)" --draft <library and the three test files concatenated>`: output below. |

**Stopped here for the lead's trust-base sign-off before the gate** (the brief): the new `scripts/test_adr50_statements.py` (with its block-scoped perturbations) and `Test/Adr50Statements.lean`, the `fullsuite.sh` and `ci.yml` lines, the `run_tests.py` rows; and the build's three new statements (`isRep_unique`, `realRep_family_indep`, `realRep_real`).

**Trust-base sign-off (lead, 2026-11-22), verbatim:**

> Signed off: scripts/test_adr50_statements.py and
> Test/Adr50Statements.lean (including confining a perturbation to one
> statement's text), the fullsuite.sh and ci.yml lines, run_tests.py's
> 300 s / 12,000 MB rows for the two kernel files, and the three new
> statements (isRep_unique, realRep_family_indep, realRep_real). Run
> gate_merge.sh adr50-a6b-build. After it lands, write the short A6
> status note and pause A6.

Next: `scripts/ci_local/gate_merge.sh adr50-a6b-build` (pre-flight run first).

### Failure-site table (A6b-b)

| failure site | excluded by |
|---|---|
| the real form reads a value the germs do not pin (an isolated wrong value) | `RealRep`, `realRep_unique`, `not_realRep_iso`, `punct_rep_fails` |
| a representative is not tied to the run's germs at all (control) | `not_realRep_zero`, `realRep_X` |
| the germs' values do not glue to one function on `J` | `realRep_exists`, `run_coherent` |
| representatives are asked of a non-coherent family (control) | `no_rep_pconst`, `realRepNoCoh_false` |
| a log argument's value vanishes in `J` (an excluded point) | `realForm_hasDerivAt_struct`, `RealRep.ne_zero`, `excluded_point_fails`, `structNoU0_false` |
| a root-sum term's value vanishes in `J` (an excluded point; review L-3) | `realForm_hasDerivAt_struct`, `RealRep.ne_zero`, `root_excluded_fails`, `structNoS0_false` |
| the argument of a non-real root's term jumps in `J` | `ContArg`, `rootRep_exists`, `eventually_eq_of_two_pi`, `jump_arg_fails`, `structPointArg_false` |
| `J` is not open: an argument continuous within `J` jumps just outside it (review L-2) | `realForm_hasDerivAt_struct`, `structNotOpen_false` |
| no continuous argument exists on the interval | `contArg_exists` |
| `v` has a pole in `J` | `anG_of_deriv`, `v_mem_AnG` |
| the real logarithm of a negative argument (the complex logarithm's cut) | `logRep_exists`, `path_inv2x_neg` |
| a real root's term needs an argument | `rootRep_exists`, `path_real_roots` |
| a non-real root's `log‖S_α‖` term dropped or misread (`Re α ≠ 0`; review L-1) | `realForm_hasDerivAt_at`, `path_log_atan` |
| `G_ℝ` differs from the real part of the complex antiderivative by a non-constant term | `realForm_hasDerivAt_at`, `eventually_eq_of_two_pi` |
| the complex antiderivative is not the certificate's (`antiGerm`) for the chosen branches | `realForm_hasDerivAt_at`, `mk_list_sum`, `mk_finset_sum`, `integral_germ_struct` |
| the derivative is not the real integrand | `integrand_real`, `realForm_hasDerivAt_at` |
| a term's coefficient is wrong (`cᵢ`, `Re α`, `Im α`, `Re v`) | `path_x`, `path_inv2x_neg`, `path_real_roots`, `path_atan`, `path_log_atan` |
| `J` contains a point where the conditions fail | `realForm_hasDerivAt_struct`, `integrand_real` |
| the maps are not the run's | `realForm_hasDerivAt_struct`, `realForm_hasDerivAt` |
| `G_ℝ` depends on the family of the run's maps (the A6a handover note's item 3; review L-6) | `isRep_unique`, `realRep_family_indep` |
| `Re V` drops an imaginary part of `v`'s value (the lead's Q5 answer) | `realRep_real`, `run_gens_real`, `inv2x_rep_real`, `realRep_const_I` |
| no realization exists (item 10): no interval, family, representatives or arguments | `realForm_nonvacuous`, `realForm_reps_exist`, `path_invx_nv`, `path_atan_nv` |
| an answer with no real point where the conditions hold | `realForm_nonvacuous` (its hypothesis; the general case is A4-NG's) |

```
ok   row the real form reads a value the germs do not pin (an isolated wrong value): RealRep, realRep_unique, not_realRep_iso, punct_rep_fails
ok   row a representative is not tied to the run's germs at all (control): not_realRep_zero, realRep_X
ok   row the germs' values do not glue to one function on `J`: realRep_exists, run_coherent
ok   row representatives are asked of a non-coherent family (control): no_rep_pconst, realRepNoCoh_false
ok   row a log argument's value vanishes in `J` (an excluded point): realForm_hasDerivAt_struct, RealRep.ne_zero, excluded_point_fails, structNoU0_false
ok   row a root-sum term's value vanishes in `J` (an excluded point; review L-3): realForm_hasDerivAt_struct, RealRep.ne_zero, root_excluded_fails, structNoS0_false
ok   row the argument of a non-real root's term jumps in `J`: ContArg, rootRep_exists, eventually_eq_of_two_pi, jump_arg_fails, structPointArg_false
ok   row `J` is not open: an argument continuous within `J` jumps just outside it (review L-2): realForm_hasDerivAt_struct, structNotOpen_false
ok   row no continuous argument exists on the interval: contArg_exists
ok   row `v` has a pole in `J`: anG_of_deriv, v_mem_AnG
ok   row the real logarithm of a negative argument (the complex logarithm's cut): logRep_exists, path_inv2x_neg
ok   row a real root's term needs an argument: rootRep_exists, path_real_roots
ok   row a non-real root's `log‖S_α‖` term dropped or misread (`Re α ≠ 0`; review L-1): realForm_hasDerivAt_at, path_log_atan
ok   row `G_ℝ` differs from the real part of the complex antiderivative by a non-constant term: realForm_hasDerivAt_at, eventually_eq_of_two_pi
ok   row the complex antiderivative is not the certificate's (`antiGerm`) for the chosen branches: realForm_hasDerivAt_at, mk_list_sum, mk_finset_sum, integral_germ_struct
ok   row the derivative is not the real integrand: integrand_real, realForm_hasDerivAt_at
ok   row a term's coefficient is wrong (`cᵢ`, `Re α`, `Im α`, `Re v`): path_x, path_inv2x_neg, path_real_roots, path_atan, path_log_atan
ok   row `J` contains a point where the conditions fail: realForm_hasDerivAt_struct, integrand_real
ok   row the maps are not the run's: realForm_hasDerivAt_struct, realForm_hasDerivAt
ok   row `G_ℝ` depends on the family of the run's maps (the A6a handover note's item 3; review L-6): isRep_unique, realRep_family_indep
ok   row `Re V` drops an imaginary part of `v`'s value (the lead's Q5 answer): realRep_real, run_gens_real, inv2x_rep_real, realRep_const_I
ok   row no realization exists (item 10): no interval, family, representatives or arguments: realForm_nonvacuous, realForm_reps_exist, path_invx_nv, path_atan_nv
ok   row an answer with no real point where the conditions hold: realForm_nonvacuous
failure-site check passed (23 rows, draft ~/scratch/a6b/bfs/AllB.lean)
exit 0
```

The library mutation run (`notes/research/analytic-model/adr50/mut-lib.out`):

```
proofs sorried (rule 12): 27; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (209.4 s, peak 9151 MB)
WARNING: BASE's peak 9151 MB is over half the 16384 MB memory cap
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (200.5 s, peak 9217 MB)
WARNING: BASE (proofs on)'s peak 9217 MB is over half the 16384 MB memory cap
V1 RealRep on punctured neighbourhoods (the value at t not pinned): 0 #guard failures, 11 other errors -> caught (proofs on)
V2 RealRep without the germ clause (any analytic g): 0 #guard failures, 39 other errors -> caught (proofs on)
A1 ContArg without continuity: 0 #guard failures, 11 other errors -> caught (proofs on)
A2 ContArg without the modulus (S = exp(iθ)): 0 #guard failures, 6 other errors -> caught (proofs on)
G1 realForm with the argument term's sign flipped (+ Im α·θ): 0 #guard failures, 3 other errors -> caught (proofs on)
G2 realForm without the log terms' coefficients cᵢ: 0 #guard failures, 3 other errors -> caught (proofs on)
G3 realForm without Re v: 0 #guard failures, 4 other errors -> caught (proofs on)
G4 realForm without the root sums' log|S| terms (Re α·log‖S_α‖ dropped): 0 #guard failures, 4 other errors -> caught (proofs on)
G5 realForm with log|Re S_α| for log‖S_α‖ (the review's extra mutant): 0 #guard failures, 3 other errors -> caught (proofs on)
G6 realForm without Re α·log‖S_α‖ for non-real α only (the review's extra mutant; L-1): 0 #guard failures, 2 other errors -> caught (proofs on)
S1 realForm_hasDerivAt_struct without the log arguments' values nonzero on J (structNoU0_false): 0 #guard failures, 2 other errors -> caught (proofs on)
S2 realForm_hasDerivAt_struct with θ an argument at each point only (no continuity; structPointArg_false): 0 #guard failures, 2 other errors -> caught (proofs on)
S3 realForm_hasDerivAt_struct without the root-sum terms' values nonzero on J (review L-3; structNoS0_false): 0 #guard failures, 2 other errors -> caught (proofs on)
S4 realForm_hasDerivAt_struct without IsOpen J (review L-2; structNotOpen_false): 0 #guard failures, 2 other errors -> caught (proofs on)
N1 realForm_nonvacuous: the interval may be empty (a < b dropped): 0 #guard failures, 5 other errors -> caught (proofs on)
E1 realRep_exists without coherence (realRepNoCoh_false): 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 16 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
3289.29 s 8630216 KB
exit 0
```

The statement check's controls, first errors:

```
RealRep pin: punctured neighbourhoods (mutant V1)            | L55: Iff.rfl | : Type mismatch   Iff.rfl
RealRep pin: without the germ clause (mutant V2)             | L55: Iff.rfl | : Type mismatch   Iff.rfl
RealRep pin: the pointwise clause (review L-5)               | L55: Iff.rfl | : Type mismatch   Iff.rfl
ContArg pin: without continuity (mutant A1)                  | L60: Iff.rfl | : Type mismatch   Iff.rfl
ContArg pin: without the modulus (mutant A2)                 | L60: Iff.rfl | : Type mismatch   Iff.rfl
realForm pin: the argument term with + (mutant G1)           | L67: (α.re * Real.log ‖S rs α t‖ + α.im * θ rs α t)).sum := rfl | : Type mismatch   rfl
realForm pin: without Re v (mutant G3)                       | L67: (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum := rfl | : Type mismatch   rfl
realForm pin: without Re α·log‖S_α‖ (mutant G4)              | L67: (- α.im * θ rs α t)).sum := rfl | : Type mismatch   rfl
realForm pin: log|Re S_α| (review mutant G5)                 | L67: (α.re * Real.log |(S rs α t).re| - α.im * θ rs α t)).sum := rfl | : Type mismatch   rfl
A6b-S without hU0 (mutant S1; the proof drops the argument t | L110: @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct e o c hc J hJ hc | : Application type mismatch: The argument   hS0
A6b-S without hS0 (mutant S3, review L-3; the proof drops th | L110: @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct e o c hc J hJ hc | : Application type mismatch: The argument   hθ
A6b-S without hJ (mutant S4, review L-2; the proof drops the | L111: @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct e o c hc J hcond | : Application type mismatch: The argument   hcond
A6b-S with θ an argument at each point only (mutant S2)      | L112: @_root_.Risch.Analytic.A6b.realForm_hasDerivAt_struct e o c hc J hJ hc | : Application type mismatch: The argument   hθ
A6b-R with the conclusion for f's antiderivative at one poin | L133: @_root_.Risch.Analytic.A6b.realForm_hasDerivAt e rc o h c hc hr J hJ h | : Type mismatch   A6b.realForm_hasDerivAt e rc o h c hc hr J hJ hcond φ hφ htop V U S θ hV hU hS hU0 hS0 hθ
A6b-E without coherence (mutant E1; the proof drops the argu | L147: @_root_.Risch.Analytic.A6b.realRep_exists J hJ p han | : Application type mismatch: The argument   han
A6b-E′ without convexity (argued true: per component; not th | L154: @_root_.Risch.Analytic.A6b.contArg_exists J hJ S hS hS0 | : Application type mismatch: The argument   S
A6b-E′ with J implicit                                       | L156: #same_binders contArg_exists _root_.Risch.Analytic.A6b.contArg_exists | : binders differ:   contArg_exists: [{J}, (hJ), (hJc), (S), (hS), (hS0)]
A6b-NV: the interval may be empty (mutant N1)                | L218: @_root_.Risch.Analytic.A6b.realForm_nonvacuous e rc o h c hc hr r hcon | : Type mismatch   A6b.realForm_nonvacuous e rc o h c hc hr hcond hε
A6b-NV at r itself                                           | L218: @_root_.Risch.Analytic.A6b.realForm_nonvacuous e rc o h c hc hr r hcon | : Type mismatch   A6b.realForm_nonvacuous e rc o h c hc hr hcond hε
isRep_unique without the conditions (the proof drops the arg | L227: @_root_.Risch.Analytic.A6b.isRep_unique e rc o h r φ ψ hφ hψ | : Application type mismatch: The argument   φ
realRep_family_indep for two different elements              | L239: @_root_.Risch.Analytic.A6b.realRep_family_indep e rc o h J hcond φ ψ h | : Application type mismatch: The argument   hV'
realRep_real: the real part zero                             | L250: @_root_.Risch.Analytic.A6b.realRep_real e rc o h J hcond φ hφ a V hV | : Type mismatch   A6b.realRep_real e rc o h J hcond φ hφ a V hV
```

## Appendix A: the Lean draft v1 (verbatim; compiled in this order: `DraftA6b.lean`, then `TestsA6b.lean` or `KernelA6b.lean` appended)

### `DraftA6b.lean`

```lean
import Risch.Analytic.Glue
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# ADR 0050 (stage A6b): the real form on intervals (draft v1)

From ADR 0049 (A6a: coherence, discreteness, non-vacuity, branch independence) and the A6 scoping
report's §3 (A6-R), with the lead's decisions (1) the real form `G_ℝ` is the headline and
(2) non-real root pairs by an implicit continuous argument.

* **D-V `RealRep J p V`**: a function `V : ℝ → ℂ` represents a family of germs `p` on `J ⊆ ℝ`
  if, near each `t ∈ J`, `V` is the restriction to `ℝ` of an analytic `g` whose germ is `p t`
  (on a full real neighbourhood of `t`, `t` included).
* **D-θ `ContArg J S θ`**: `θ` is a continuous argument of `S` on `J`.
* **D-G `realForm c V U S θ`**: the certificate's real formula
  `Re V + Σ cᵢ·log‖Uᵢ‖ + Σ_rs Σ_α (Re α·log‖S_α‖ − Im α·θ_α)`.
* **A6b-S** `realForm_hasDerivAt_struct`: for **any** checked certificate, the run's maps on an
  open `J` where ADR 0026's conditions hold, and **any** representatives and continuous arguments
  with the log arguments and root-sum terms nonzero on `J` (no excluded point in `J`), `G_ℝ` is an
  antiderivative of the real integrand at every point of `J`.
* **A6b-R** `realForm_hasDerivAt`: the same for `integrateExpr`'s `integral` answer (the headline).
* **A6b-E** `realForm_reps_exist`: on an open **convex** `J` free of excluded points, the
  representatives and continuous arguments exist (A6a's coherence glues the germs' values;
  continuous arguments by lifting through `exp`).
* **A6b-NV** `realForm_nonvacuous`: for an `integral` answer with a real point `r` where ADR 0026's
  conditions hold, every neighbourhood of `r` contains an interval on which every hypothesis of
  A6b-R is met and its conclusion holds.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.A6b

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential

/-! ## Definitions for sign-off -/

/-- **D-V (for sign-off).** `V : ℝ → ℂ` **represents** the family of germs `p` on `J` if near each
`t ∈ J` it is the restriction to `ℝ` of a function `g` analytic at `t` whose germ is `p t`. The
equality holds on a full real neighbourhood of `t`, **`t` included**: germs never see a single
point's value, so this is what pins `V t` (`realRep_unique`). -/
def RealRep (J : Set ℝ) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ)) (V : ℝ → ℂ) : Prop :=
  ∀ t (ht : t ∈ J), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
    p t ht = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s

/-- **D-θ (for sign-off).** `θ` is a **continuous argument** of `S` on `J`:
`S t = ‖S t‖·exp(iθ t)` at every `t ∈ J`, with `θ` continuous on `J`. -/
def ContArg (J : Set ℝ) (S : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ J ∧ ∀ t ∈ J, S t = (‖S t‖ : ℂ) * Complex.exp (θ t * Complex.I)

/-- **D-G (for sign-off).** The certificate's **real form**: with `V` the value of `v`, `U u` the
value of the log argument `u`, `S rs α` that of the root-sum term `S_rs(α)` and `θ rs α` an
argument of it,
`G_ℝ(t) = Re V(t) + Σ cᵢ·log‖Uᵢ(t)‖ + Σ_rs Σ_{α ∈ rootsC rs} (Re α·log‖S_α(t)‖ − Im α·θ_α(t))`.
For a real root `α` the term is `α·log|S_α|`; for a non-real one it is `Re(α·Λ)` with `Λ` the
continuous logarithm `log‖S_α‖ + iθ_α` (the arctangent form, implicitly). The sums are the
certificate's lists, as in `antiGerm` (ADR 0042's D-A). -/
def realForm {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (V : ℝ → ℂ)
    (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ) (θ : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (V t).re + (c.logs.map fun cu => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 t‖).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs,
      (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t)).sum

/-! ## Helpers -/

/-- A complex neighbourhood statement restricts to a real one. -/
theorem ev_real {t : ℝ} {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (t : ℂ), P z) :
    ∀ᶠ s : ℝ in 𝓝 t, P s :=
  (Complex.continuous_ofReal.tendsto t).eventually h

/-- Two analytic functions with the same germ agree on a full neighbourhood. -/
theorem eq_nhds_of_mk {z₀ : ℂ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀)
    (h : mk z₀ f hf.meromorphicAt = mk z₀ g hg.meromorphicAt) : ∀ᶠ z in 𝓝 z₀, f z = g z := by
  have h1 : f =ᶠ[𝓝[≠] z₀] g := (mk_eq_mk z₀ _ _).1 h
  have h2 : f z₀ = g z₀ := eq_of_punctured z₀ hf.continuousAt hg.continuousAt h1
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with z hz
  by_cases hz0 : z = z₀
  · subst hz0; exact h2
  · exact hz hz0

/-- A local analytic logarithm of an analytic function nonzero at `z₀`. -/
theorem local_log {z₀ : ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (h0 : g z₀ ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L z) = g z := by
  have h1 : g z₀ / g z₀ ∈ Complex.slitPlane := by
    rw [div_self h0]; exact Complex.one_mem_slitPlane
  have hq : AnalyticAt ℂ (fun z => g z / g z₀) z₀ := hg.div_const
  refine ⟨fun z => Complex.log (g z / g z₀) + Complex.log (g z₀),
    (hq.clog h1).add analyticAt_const, ?_⟩
  have hne : ∀ᶠ z in 𝓝 z₀, g z / g z₀ ≠ 0 :=
    hq.continuousAt.eventually_ne (by rw [div_self h0]; exact one_ne_zero)
  filter_upwards [hne] with z hz
  rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log h0, div_mul_cancel₀ _ h0]

/-- `mk` of a finite (list) sum of analytic functions is the sum of the `mk`s. -/
theorem mk_list_sum {ι : Type*} (z₀ : ℂ) (l : List ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F i) z₀) :
    ∃ h : AnalyticAt ℂ (fun z => (l.map fun i => F i z).sum) z₀,
      (l.map fun i => mk z₀ (F i) (hF i).meromorphicAt).sum = mk z₀ _ h.meromorphicAt := by
  induction l with
  | nil => exact ⟨analyticAt_const, rfl⟩
  | cons i l ih =>
    obtain ⟨h, e⟩ := ih
    refine ⟨(hF i).add h, ?_⟩
    rw [List.map_cons, List.sum_cons, e, mk_add]
    rfl

/-- `mk` of a finite (finset) sum of analytic functions is the sum of the `mk`s. -/
theorem mk_finset_sum {ι : Type*} (z₀ : ℂ) (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F i) z₀) :
    ∃ h : AnalyticAt ℂ (fun z => ∑ i ∈ s, F i z) z₀,
      ∑ i ∈ s, mk z₀ (F i) (hF i).meromorphicAt = mk z₀ _ h.meromorphicAt := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨analyticAt_const, rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, e⟩ := ih
    have h' : AnalyticAt ℂ (fun z => ∑ i ∈ insert a s, F i z) z₀ := by
      simp only [Finset.sum_insert ha]; exact (hF a).add h
    refine ⟨h', ?_⟩
    rw [Finset.sum_insert ha, e, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Finset.sum_insert ha]

/-- The real part of a list sum. -/
theorem re_list_sum {ι : Type*} (l : List ι) (F : ι → ℂ) :
    (l.map F).sum.re = (l.map fun i => (F i).re).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.map_cons, List.sum_cons, Complex.add_re, ih]

/-- A germ whose derivative is the germ of an analytic function is itself analytic (it has an
analytic primitive on a disk, Morera, and differs from it by a constant). -/
theorem anG_of_deriv {z₀ : ℂ} (a : M z₀) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀)
    (ha : a′ = mk z₀ f hf.meromorphicAt) : a ∈ AnG z₀ := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨F, hF⟩ := hfr.differentiableOn.isExactOn_ball
  have hFd : DifferentiableOn ℂ F (Metric.ball z₀ r) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hFa : AnalyticAt ℂ F z₀ := hFd.analyticAt (Metric.ball_mem_nhds z₀ hr)
  have hder : (mk z₀ F hFa.meromorphicAt)′ = mk z₀ f hf.meromorphicAt := by
    rw [deriv_mk, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr)] with z hz
    exact (hF z hz).deriv
  obtain ⟨C, hC⟩ := constants z₀ (a - mk z₀ F hFa.meromorphicAt) (by
    rw [map_sub, ha, hder, sub_self])
  refine ⟨F + fun _ => C, hFa.add analyticAt_const, ?_⟩
  have e : a = mk z₀ F hFa.meromorphicAt + algebraMap ℂ (M z₀) C := by rw [hC]; ring
  rw [e]
  exact mk_add z₀ hFa.meromorphicAt (MeromorphicAt.const C z₀)

/-- Constant multiples of analytic germs are analytic. -/
theorem const_mul_mem {z₀ : ℂ} (c : ℂ) {a : M z₀} (ha : a ∈ AnG z₀) :
    algebraMap ℂ (M z₀) c * a ∈ AnG z₀ := by
  obtain ⟨f, hf, rfl⟩ := ha
  refine ⟨fun z => c * f z, analyticAt_const.mul hf, ?_⟩
  exact mk_mul z₀ (MeromorphicAt.const c z₀) hf.meromorphicAt

/-- At a point with branches, `v`'s germ is analytic when the antiderivative germ is. -/
theorem v_mem_AnG {z₀ : ℂ} {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (φ : Lvl n →+* M z₀) (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hρ : RootBranches z₀ φ c ρ)
    (hA : antiGerm z₀ φ c ℓ ρ ∈ AnG z₀) : φ c.v ∈ AnG z₀ := by
  have hl : (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum ∈ anSub z₀ := by
    refine (anSub z₀).list_sum_mem fun x hx => ?_
    obtain ⟨cu, hcu, rfl⟩ := List.mem_map.1 hx
    rw [← map_ratCast (algebraMap ℂ (M z₀))]
    exact const_mul_mem _ (hℓ cu hcu).1
  have hr : (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum ∈
      anSub z₀ := by
    refine (anSub z₀).list_sum_mem fun x hx => ?_
    obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hx
    exact (anSub z₀).sum_mem fun α hα => const_mul_mem _ (hρ rs hrs α hα).1
  have e : φ c.v = antiGerm z₀ φ c ℓ ρ -
      (c.logs.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum -
      (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum := by
    simp only [antiGerm]; ring
  rw [e]
  exact (anSub z₀).sub_mem ((anSub z₀).sub_mem hA hl) hr

/-- Integer multiples of `2π` near a point, read by a continuous function: locally constant. -/
theorem eventually_eq_of_two_pi {t : ℝ} {d : ℝ → ℝ} (hd : ContinuousAt d t)
    (h : ∀ᶠ s in 𝓝 t, ∃ n : ℤ, d s = n * (2 * Real.pi)) : ∀ᶠ s in 𝓝 t, d s = d t := by
  obtain ⟨m, hm⟩ := h.self_of_nhds
  have hb : ∀ᶠ s in 𝓝 t, dist (d s) (d t) < 2 * Real.pi :=
    hd.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)
  filter_upwards [h, hb] with s ⟨n, hn⟩ hs
  rw [Real.dist_eq, hn, hm, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hs
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    push_cast
    by_contra hc
    push Not at hc
    nlinarith [Real.two_pi_pos]
  have h2 : n - m = 0 := by
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, hm, sub_eq_zero.1 h2]

/-- The integrand's germ at a real point where ADR 0026's conditions hold. -/
theorem integrand_real (e : Expr) {t : ℝ} (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t) :
    ∃ hF : AnalyticAt ℂ (cval (toK e)) t,
      e.eval (cSDom t).toExpLog (X (t : ℂ)) = mk (t : ℂ) (cval (toK e)) hF.meromorphicAt ∧
      cval (toK e) t = (realValAt t e : ℂ) := by
  have hloc := realLocal_of_conditions t hcond
  obtain ⟨hF, ev⟩ := sub_eval_real e t hloc e (Expr.mem_subterms.2 (Expr.mem_allSub_self e))
  exact ⟨hF, ev, (cval_toK_real t e hloc).2.self_of_nhds⟩

/-! ## The local step -/

/-- The local log data for a log argument: an analytic `L` at `t` whose `exp` is `p`, with
`log‖U‖ = Re L` near `t`. -/
def LogRep (t : ℝ) (p : M (t : ℂ)) (U : ℝ → ℂ) (L : ℂ → ℂ) : Prop :=
  ∃ hL : AnalyticAt ℂ L t, expAn (t : ℂ) (mk (t : ℂ) L hL.meromorphicAt) = p ∧
    ∀ᶠ s : ℝ in 𝓝 t, Real.log ‖U s‖ = (L s).re

/-- The local log data for a root-sum term: an analytic `P` at `t` whose `exp` is `p`, with the
real form's term differing from `Re(α·P)` by a constant near `t`. -/
def RootRep (t : ℝ) (p : M (t : ℂ)) (S : ℝ → ℂ) (θ : ℝ → ℝ) (α : ℂ) (P : ℂ → ℂ) : Prop :=
  ∃ hP : AnalyticAt ℂ P t, expAn (t : ℂ) (mk (t : ℂ) P hP.meromorphicAt) = p ∧
    ∀ᶠ s : ℝ in 𝓝 t, α.re * Real.log ‖S s‖ - α.im * θ s - (α * P s).re =
      α.re * Real.log ‖S t‖ - α.im * θ t - (α * P t).re

theorem logRep_exists {t : ℝ} {p : M (t : ℂ)} {U : ℝ → ℂ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g t)
    (hp : p = mk (t : ℂ) g hg.meromorphicAt) (hU : ∀ᶠ s : ℝ in 𝓝 t, U s = g s) (hU0 : U t ≠ 0) :
    ∃ L, LogRep t p U L := by
  have hg0 : g t ≠ 0 := by rw [← hU.self_of_nhds]; exact hU0
  obtain ⟨L, hL, hexp⟩ := local_log hg hg0
  refine ⟨L, hL, ?_, ?_⟩
  · rw [expAn_mk hL, hp, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hexp] with z hz
    exact hz
  · filter_upwards [hU, ev_real hexp] with s h1 h2
    rw [h1, ← h2, Complex.norm_exp, Real.log_exp]

theorem rootRep_exists {t : ℝ} {p : M (t : ℂ)} {S : ℝ → ℂ} {θ : ℝ → ℝ} (α : ℂ) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g t) (hp : p = mk (t : ℂ) g hg.meromorphicAt)
    (hS : ∀ᶠ s : ℝ in 𝓝 t, S s = g s) (hS0 : S t ≠ 0)
    (hθ : α.im ≠ 0 → ContinuousAt θ t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S s = (‖S s‖ : ℂ) * Complex.exp (θ s * Complex.I)) :
    ∃ P, RootRep t p S θ α P := by
  have hg0 : g t ≠ 0 := by rw [← hS.self_of_nhds]; exact hS0
  obtain ⟨P, hP, hexp⟩ := local_log hg hg0
  refine ⟨P, hP, ?_, ?_⟩
  · rw [expAn_mk hP, hp, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hexp] with z hz
    exact hz
  -- `log‖S‖ = Re P` near `t`
  have hre : ∀ᶠ s : ℝ in 𝓝 t, Real.log ‖S s‖ = (P s).re := by
    filter_upwards [hS, ev_real hexp] with s h1 h2
    rw [h1, ← h2, Complex.norm_exp, Real.log_exp]
  have hmul : ∀ s : ℝ, (α * P s).re = α.re * (P s).re - α.im * (P s).im := fun s => by
    simp [Complex.mul_re]
  by_cases him : α.im = 0
  · filter_upwards [hre] with s hs
    rw [hs, hre.self_of_nhds, hmul, hmul, him]; ring
  · obtain ⟨hθc, hθe⟩ := hθ him
    -- `θ − Im P` is a multiple of `2π` near `t`, hence constant
    have hd : ∀ᶠ s : ℝ in 𝓝 t, ∃ n : ℤ, θ s - (P s).im = n * (2 * Real.pi) := by
      filter_upwards [hS, ev_real hexp, hθe] with s h1 h2 h3
      have hSe : S s = Complex.exp (P s) := by rw [h1, ← h2]
      have hn : ‖S s‖ ≠ 0 := by rw [hSe, Complex.norm_exp]; exact (Real.exp_pos _).ne'
      have hnC : (‖S s‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      have h4 : Complex.exp (θ s * Complex.I) = Complex.exp ((P s).im * Complex.I) := by
        have h5 : (‖S s‖ : ℂ) * Complex.exp (θ s * Complex.I) =
            (‖S s‖ : ℂ) * Complex.exp ((P s).im * Complex.I) := by
          rw [← h3, hSe, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          exact (Complex.re_add_im (P s)).symm
        exact mul_left_cancel₀ hnC h5
      obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn'
      simp at this
      linarith
    have hcont : ContinuousAt (fun s : ℝ => θ s - (P s).im) t :=
      hθc.sub (Complex.continuous_im.continuousAt.comp
        (hP.continuousAt.comp Complex.continuous_ofReal.continuousAt))
    filter_upwards [hre, eventually_eq_of_two_pi hcont hd] with s hs hds
    rw [hs, hre.self_of_nhds, hmul, hmul]
    linear_combination (-α.im) * hds

/-- **The local step.** At a real `t` with ADR 0026's conditions, the run's map `φ` there, and
representatives of `v`, the log arguments and the root-sum terms near `t` (values nonzero at `t`),
with continuous arguments near `t` for the non-real roots: the real form has derivative the real
integrand at `t`. -/
theorem realForm_hasDerivAt_at (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true) (t : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (φ : Lvl o.n →+* M (t : ℂ))
    (hφ : IsRep e.subterms o.T o.vals (cSDom t).toExpLog (X (t : ℂ)) φ)
    (htop : φ o.top = e.eval (cSDom t).toExpLog (X (t : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ c.v = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, V s = g s)
    (hU : ∀ cu ∈ c.logs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      φ cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝 t, U cu.2 s = g s)
    (hU0 : ∀ cu ∈ c.logs, U cu.2 t ≠ 0)
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
      rootArg (t : ℂ) φ rs α = mk (t : ℂ) g hg.meromorphicAt ∧
        ∀ᶠ s : ℝ in 𝓝 t, S rs α s = g s)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, S rs α t ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContinuousAt (θ rs α) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, S rs α s = (‖S rs α s‖ : ℂ) * Complex.exp (θ rs α s * Complex.I)) :
    HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  classical
  obtain ⟨gV, hgV, hVe, hVev⟩ := hV
  -- the chosen local logarithms, keyed by argument
  let Lf : Lvl o.n → ℂ → ℂ := fun a =>
    if h : ∃ L, LogRep t (φ a) (U a) L then h.choose else fun _ => 0
  have hLf : ∀ a, AnalyticAt ℂ (Lf a) t := fun a => by
    by_cases h : ∃ L, LogRep t (φ a) (U a) L
    · simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Lf, h, ↓reduceDIte]; exact analyticAt_const
  have hLrep : ∀ cu ∈ c.logs, LogRep t (φ cu.2) (U cu.2) (Lf cu.2) := fun cu hcu => by
    obtain ⟨g, hg, he, hev⟩ := hU cu hcu
    have h : ∃ L, LogRep t (φ cu.2) (U cu.2) L := logRep_exists hg he hev (hU0 cu hcu)
    simp only [Lf, h, ↓reduceDIte]; exact h.choose_spec
  let Pf : RootSumX o.n → ℂ → ℂ → ℂ := fun rs α =>
    if h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P then h.choose
    else fun _ => 0
  have hPf : ∀ rs α, AnalyticAt ℂ (Pf rs α) t := fun rs α => by
    by_cases h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P
    · simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec.choose
    · simp only [Pf, h, ↓reduceDIte]; exact analyticAt_const
  have hPrep : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α (Pf rs α) := fun rs hrs α hα => by
    obtain ⟨g, hg, he, hev⟩ := hS rs hrs α hα
    have h : ∃ P, RootRep t (rootArg (t : ℂ) φ rs α) (S rs α) (θ rs α) α P :=
      rootRep_exists α hg he hev (hS0 rs hrs α hα) (hθ rs hrs α hα)
    simp only [Pf, h, ↓reduceDIte]; exact h.choose_spec
  -- the branches they give
  let ℓ : Lvl o.n → M (t : ℂ) := fun a => mk (t : ℂ) (Lf a) (hLf a).meromorphicAt
  let ρ : RootSumX o.n → ℂ → M (t : ℂ) := fun rs α => mk (t : ℂ) (Pf rs α) (hPf rs α).meromorphicAt
  have hℓ : LogBranches (t : ℂ) φ c ℓ := fun cu hcu =>
    ⟨⟨_, hLf cu.2, rfl⟩, (hLrep cu hcu).choose_spec.1⟩
  have hρ : RootBranches (t : ℂ) φ c ρ := fun rs hrs α hα =>
    ⟨⟨_, hPf rs α, rfl⟩, (hPrep rs hrs α hα).choose_spec.1⟩
  -- the complex antiderivative near `t`
  let Gc : ℂ → ℂ := fun z => gV z + (c.logs.map fun cu => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z).sum +
    (c.roots.map fun rs => ∑ α ∈ rootsC rs, α * Pf rs α z).sum
  obtain ⟨hA1, e1⟩ := mk_list_sum (t : ℂ) c.logs (fun cu z => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z)
    (fun cu => analyticAt_const.mul (hLf cu.2))
  have hA2' : ∀ rs : RootSumX o.n, ∃ h : AnalyticAt ℂ (fun z => ∑ α ∈ rootsC rs, α * Pf rs α z) t,
      ∑ α ∈ rootsC rs, mk (t : ℂ) (fun z => α * Pf rs α z)
        (analyticAt_const.mul (hPf rs α)).meromorphicAt = mk (t : ℂ) _ h.meromorphicAt :=
    fun rs => mk_finset_sum (t : ℂ) (rootsC rs) (fun α z => α * Pf rs α z)
      (fun α => analyticAt_const.mul (hPf rs α))
  obtain ⟨hA3, e3⟩ := mk_list_sum (t : ℂ) c.roots
    (fun rs z => ∑ α ∈ rootsC rs, α * Pf rs α z) (fun rs => (hA2' rs).1)
  have hGc : AnalyticAt ℂ Gc t := (hgV.add hA1).add hA3
  have hmk : antiGerm (t : ℂ) φ c ℓ ρ = mk (t : ℂ) Gc hGc.meromorphicAt := by
    have l1 : (c.logs.map fun cu => ((cu.1 : ℚ) : M (t : ℂ)) * ℓ cu.2) =
        c.logs.map fun cu => mk (t : ℂ) (fun z => ((cu.1 : ℚ) : ℂ) * Lf cu.2 z)
          (analyticAt_const.mul (hLf cu.2)).meromorphicAt := by
      refine List.map_congr_left fun cu _ => ?_
      rw [← map_ratCast (algebraMap ℂ (M (t : ℂ)))]
      exact mk_mul (t : ℂ) (MeromorphicAt.const _ _) (hLf cu.2).meromorphicAt
    have l2 : (c.roots.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M (t : ℂ)) α * ρ rs α) =
        c.roots.map fun rs => mk (t : ℂ) (fun z => ∑ α ∈ rootsC rs, α * Pf rs α z)
          (hA2' rs).1.meromorphicAt := by
      refine List.map_congr_left fun rs _ => ?_
      rw [← (hA2' rs).2]
      exact Finset.sum_congr rfl fun α _ =>
        mk_mul (t : ℂ) (MeromorphicAt.const α _) (hPf rs α).meromorphicAt
    simp only [antiGerm]
    rw [l1, l2, e1, e3, hVe, mk_add, mk_add]
    rfl
  -- its derivative is the integrand near `t`
  obtain ⟨hF, hev, hreal⟩ := integrand_real e hcond
  have hder : (antiGerm (t : ℂ) φ c ℓ ρ)′ = mk (t : ℂ) (cval (toK e)) hF.meromorphicAt := by
    rw [integral_germ_struct e o c hc (t : ℂ) _ φ hφ htop ℓ ρ hℓ hρ, hev]
  rw [hmk, deriv_mk, mk_eq_mk] at hder
  have hdt : deriv Gc t = cval (toK e) t :=
    eq_of_punctured (t : ℂ) hGc.deriv.continuousAt hF.continuousAt hder
  have hGd : HasDerivAt Gc (cval (toK e) t) t := by
    rw [← hdt]; exact hGc.differentiableAt.hasDerivAt
  have hRe : HasDerivAt (fun s : ℝ => (Gc s).re) (realValAt t e) t := by
    have := hGd.real_of_complex
    rwa [hreal, Complex.ofReal_re] at this
  -- the real form is `Re Gc` plus a constant near `t`
  let K : ℝ := (c.roots.map fun rs => ∑ α ∈ rootsC rs,
    (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)).sum
  have hlogEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ cu ∈ c.logs, Real.log ‖U cu.2 s‖ = (Lf cu.2 s).re :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu => (hLrep cu hcu).choose_spec.2
  have hrootEv : ∀ᶠ s : ℝ in 𝓝 t, ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s - (α * Pf rs α s).re =
        α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsC rs).finite_toSet).2 fun α hα =>
        (hPrep rs hrs α hα).choose_spec.2
  have hEq : realForm c V U S θ =ᶠ[𝓝 t] fun s => (Gc s).re + K := by
    filter_upwards [hVev, hlogEv, hrootEv] with s hv hl hrt
    simp only [realForm, Gc, K, Complex.add_re, re_list_sum, Complex.re_sum]
    rw [hv]
    have el : (c.logs.map fun cu => ((cu.1 : ℚ) : ℝ) * Real.log ‖U cu.2 s‖) =
        c.logs.map fun cu => (((cu.1 : ℚ) : ℂ) * Lf cu.2 s).re :=
      List.map_congr_left fun cu hcu => by
        rw [hl cu hcu, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
    have er : (c.roots.map fun rs => ∑ α ∈ rootsC rs,
        (α.re * Real.log ‖S rs α s‖ - α.im * θ rs α s)) =
        c.roots.map fun rs => ∑ α ∈ rootsC rs, ((α * Pf rs α s).re +
          (α.re * Real.log ‖S rs α t‖ - α.im * θ rs α t - (α * Pf rs α t).re)) :=
      List.map_congr_left fun rs hrs => Finset.sum_congr rfl fun α hα => by
        have := hrt rs hrs α hα; linarith
    rw [el, er]
    simp only [Finset.sum_add_distrib, List.sum_map_add]
    ring
  exact (hRe.add_const K).congr_of_eventuallyEq hEq

/-! ## A6b-S, A6b-R: the real form is an antiderivative on `J` -/

/-- **A6b-S (structure form).** For **any** certificate `c` that `checkTowerIntegral` accepts on the
run's tower and top value, an open `J ⊆ ℝ` where ADR 0026's conditions hold, any family of the
run's maps on `J` (each `IsRep` in `cSDom s`, reading the top value as `e`), and **any**
representatives `V`, `U`, `S` of `v`, the log arguments and the root-sum terms on `J` whose values
are nonzero on `J` (no excluded point in `J`), with continuous arguments `θ` on `J` of the terms
at non-real roots: the real form `G_ℝ` has derivative the real integrand at every point of `J`. -/
theorem realForm_hasDerivAt_struct (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJ : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep J (fun s hs => φ s hs c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  intro t ht
  have hJt : J ∈ 𝓝 t := hJ.mem_nhds ht
  refine realForm_hasDerivAt_at e o c hc t (hcond t ht) (φ t ht) (hφ t ht) (htop t ht) V U S θ
    (hV t ht) (fun cu hcu => hU cu hcu t ht) (fun cu hcu => hU0 cu hcu t ht)
    (fun rs hrs α hα => hS rs hrs α hα t ht) (fun rs hrs α hα => hS0 rs hrs α hα t ht)
    (fun rs hrs α hα him => ?_)
  obtain ⟨hθc, hθe⟩ := hθ rs hrs α hα him
  exact ⟨hθc.continuousAt hJt, Filter.mem_of_superset hJt fun s hs => hθe s hs⟩

/-- **A6b-R (the headline).** If `integrateExpr e` answers `integral` with certificate `c`, then on
any open `J ⊆ ℝ` where ADR 0026's conditions hold, for any family of the run's maps on `J`, and any
representatives of `v`, the log arguments and the root-sum terms, nonzero on `J` (no excluded point
in `J`), with continuous arguments for the terms at non-real roots, the real form
`G_ℝ = Re v + Σ cᵢ·log|uᵢ| + Σ_rs Σ_α (Re α·log|S_α| − Im α·θ_α)` is an antiderivative of the real
integrand `t ↦ realValAt t e` on `J`. -/
theorem realForm_hasDerivAt (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJ : IsOpen J) (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep J (fun s hs => φ s hs c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)) :
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  -- `hr` ties `c` to the run's answer (rule 9c); the proof needs only `hc` (A6b-S), as A5a's.
  have _ := hr
  exact realForm_hasDerivAt_struct e o c hc J hJ hcond φ hφ htop V U S θ hV hU hS hU0 hS0 hθ

/-! ## A6b-E: the representatives and continuous arguments exist -/

/-- Representatives are unique on `J`: two of them agree at every point of `J`. -/
theorem realRep_unique {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V V' : ℝ → ℂ}
    (hV : RealRep J p V) (hV' : RealRep J p V') : ∀ t ∈ J, V t = V' t := by
  intro t ht
  obtain ⟨g, hg, he, hev⟩ := hV t ht
  obtain ⟨g', hg', he', hev'⟩ := hV' t ht
  rw [hev.self_of_nhds, hev'.self_of_nhds]
  exact (eq_nhds_of_mk hg hg' (he.symm.trans he')).self_of_nhds

/-- A representative is continuous on `J`. -/
theorem RealRep.continuousOn {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V : ℝ → ℂ}
    (hV : RealRep J p V) : ContinuousOn V J := fun t ht => by
  obtain ⟨g, hg, -, hev⟩ := hV t ht
  have : ContinuousAt (fun s : ℝ => g s) t :=
    hg.continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact (this.congr (hev.mono fun s hs => hs.symm)).continuousWithinAt

/-- Where a germ has a local logarithm, a representative's value is nonzero. -/
theorem RealRep.ne_zero {J : Set ℝ} {p : ∀ s : ℝ, s ∈ J → M (s : ℂ)} {V : ℝ → ℂ}
    (hV : RealRep J p V) {t : ℝ} (ht : t ∈ J) (hb : ∃ b ∈ AnG (t : ℂ), expAn (t : ℂ) b = p t ht) :
    V t ≠ 0 := by
  obtain ⟨g, hg, he, hev⟩ := hV t ht
  obtain ⟨g', hg', h0, he'⟩ := (branch_exists_iff (t : ℂ) (p t ht)).1 hb
  rw [hev.self_of_nhds, (eq_nhds_of_mk hg hg' (he.symm.trans he')).self_of_nhds]
  exact h0

/-- **A6b-E (values of coherent germs).** A coherent family of analytic germs on an open `J` has a
representative: the germs' values glue to one function on `J` (A6a's D-C). -/
theorem realRep_exists (J : Set ℝ) (hJ : IsOpen J) (p : ∀ s : ℝ, s ∈ J → M (s : ℂ))
    (hp : CohF J p) (han : ∀ s (hs : s ∈ J), p s hs ∈ AnG (s : ℂ)) : ∃ V, RealRep J p V := by
  classical
  let g : ∀ s : ℝ, s ∈ J → ℂ → ℂ := fun s hs => (han s hs).choose
  have hg : ∀ s (hs : s ∈ J), AnalyticAt ℂ (g s hs) s := fun s hs => (han s hs).choose_spec.choose
  have he : ∀ s (hs : s ∈ J), p s hs = mk (s : ℂ) (g s hs) (hg s hs).meromorphicAt :=
    fun s hs => (han s hs).choose_spec.choose_spec
  refine ⟨fun s => if hs : s ∈ J then g s hs s else 0, fun t ht => ⟨g t ht, hg t ht, he t ht, ?_⟩⟩
  obtain ⟨A, eA⟩ := hp t ht
  obtain ⟨hAt, eAt⟩ := eA.self_of_nhds ht
  -- `g t = A` on a punctured complex neighbourhood of `t`, and `g t` is analytic near `t`
  have h1 : g t ht =ᶠ[𝓝[≠] (t : ℂ)] A := (mk_eq_mk (t : ℂ) _ hAt).1 ((he t ht).symm.trans eAt)
  have h2 : ∀ᶠ z in 𝓝 (t : ℂ), (z ≠ (t : ℂ) → g t ht z = A z) ∧ AnalyticAt ℂ (g t ht) z :=
    (eventually_nhdsWithin_iff.1 h1).and (hg t ht).eventually_analyticAt
  have h3 : ∀ᶠ s : ℝ in 𝓝 t, ∀ᶠ z in 𝓝 (s : ℂ),
      (z ≠ (t : ℂ) → g t ht z = A z) ∧ AnalyticAt ℂ (g t ht) z :=
    ev_real h2.eventually_nhds
  filter_upwards [h3, eA, hJ.mem_nhds ht] with s hs eAs hsJ
  simp only [hsJ, ↓reduceDIte]
  by_cases hst : s = t
  · subst hst; rfl
  · have hst' : (s : ℂ) ≠ (t : ℂ) := fun h => hst (Complex.ofReal_injective h)
    obtain ⟨hAs, eAs⟩ := eAs hsJ
    have h4 : g s hsJ =ᶠ[𝓝[≠] (s : ℂ)] A := (mk_eq_mk (s : ℂ) _ hAs).1 ((he s hsJ).symm.trans eAs)
    have h5 : ∀ᶠ z in 𝓝 (s : ℂ), g t ht z = A z := by
      filter_upwards [hs, isOpen_ne.mem_nhds hst'] with z hz hzt
      exact hz.1 hzt
    have h6 : g s hsJ =ᶠ[𝓝[≠] (s : ℂ)] g t ht := by
      filter_upwards [h4, nhdsWithin_le_nhds h5] with z hz1 hz2
      rw [hz1, hz2]
    exact eq_of_punctured (s : ℂ) (hg s hsJ).continuousAt hs.self_of_nhds.2.continuousAt h6

/-- **A6b-E (continuous arguments).** A continuous function with no zero on an open convex `J` has a
continuous argument there (a lift through `exp : ℂ → ℂ∖{0}`, a covering map, from the simply
connected `J`). -/
theorem contArg_exists (J : Set ℝ) (hJ : IsOpen J) (hJc : Convex ℝ J) (S : ℝ → ℂ)
    (hS : ContinuousOn S J) (hS0 : ∀ t ∈ J, S t ≠ 0) : ∃ θ : ℝ → ℝ, ContArg J S θ := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, continuousOn_empty _, fun t ht => ht.elim⟩
  have : ContractibleSpace J := hJc.contractibleSpace hne
  have : LocallyPathConnectedSpace J := hJ.locallyPathConnectedSpace
  let f : C(J, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨S x, hS0 x x.2⟩, (continuousOn_iff_continuous_domRestrict.1 hS).subtype_mk _⟩
  obtain ⟨a₀⟩ := hne.to_subtype
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f a₀
    (Complex.log (S a₀)) (Subtype.ext (Complex.exp_log (hS0 _ a₀.2)))
  refine ⟨fun t => if ht : t ∈ J then (F ⟨t, ht⟩).im else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : J.domRestrict (fun t => if ht : t ∈ J then (F ⟨t, ht⟩).im else 0) =
        fun x => (F x).im := by
      funext x; simp [Set.domRestrict, x.2]
    rw [this]; exact Complex.continuous_im.comp F.continuous
  · intro t ht
    have h1 : Complex.exp (F ⟨t, ht⟩) = S t := congrArg Subtype.val (congrFun hF ⟨t, ht⟩)
    simp only [ht, ↓reduceDIte]
    rw [← h1, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im _).symm

/-- **A6b-E (for the run).** On an open convex `J` where ADR 0026's conditions hold and every point
has branches (no excluded point in `J`), for any family of the run's maps, representatives of `v`,
of the log arguments and of the root-sum terms exist, nonzero on `J` where required, and so do
continuous arguments of every root-sum term. -/
theorem realForm_reps_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (hfree : ∀ s (hs : s ∈ J), ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ) :
    ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ),
      RealRep J (fun s hs => φ s hs c.v) V ∧
      (∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
        RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg J (S rs α) (θ rs α)) := by
  classical
  have hcoh := run_coherent e rc o h J hcond φ hφ
  -- `v` is analytic at every point of `J` (its derivative is, A5a-S)
  have hvA : ∀ s (hs : s ∈ J), φ s hs c.v ∈ AnG (s : ℂ) := fun s hs => by
    obtain ⟨ℓ, ρ, hℓ, hρ⟩ := hfree s hs
    obtain ⟨hF, hev, -⟩ := integrand_real e (hcond s hs)
    have hd := integral_germ_struct e o c hc (s : ℂ) _ (φ s hs) (hφ s hs) (htop s hs) ℓ ρ hℓ hρ
    rw [hev] at hd
    exact v_mem_AnG c (φ s hs) ℓ ρ hℓ hρ (anG_of_deriv _ hF hd)
  -- the branch points: analytic germs
  have hlogA : ∀ cu ∈ c.logs, ∀ s (hs : s ∈ J), φ s hs cu.2 ∈ AnG (s : ℂ) := fun cu hcu s hs => by
    obtain ⟨ℓ, ρ, hℓ, -⟩ := hfree s hs
    obtain ⟨g, hg, -, he⟩ := (branch_exists_iff (s : ℂ) _).1 ⟨_, (hℓ cu hcu).1, (hℓ cu hcu).2⟩
    exact ⟨g, hg, he⟩
  have hrootA : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s (hs : s ∈ J),
      rootArg (s : ℂ) (φ s hs) rs α ∈ AnG (s : ℂ) := fun rs hrs α hα s hs => by
    obtain ⟨ℓ, ρ, -, hρ⟩ := hfree s hs
    obtain ⟨g, hg, -, he⟩ :=
      (branch_exists_iff (s : ℂ) _).1 ⟨_, (hρ rs hrs α hα).1, (hρ rs hrs α hα).2⟩
    exact ⟨g, hg, he⟩
  obtain ⟨V, hV⟩ := realRep_exists J hJ _ (hcoh c.v) hvA
  let U : Lvl o.n → ℝ → ℂ := fun a =>
    if h : ∃ U', RealRep J (fun s hs => φ s hs a) U' then h.choose else fun _ => 0
  have hU : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2) := fun cu hcu => by
    have h : ∃ U', RealRep J (fun s hs => φ s hs cu.2) U' :=
      realRep_exists J hJ _ (hcoh cu.2) (hlogA cu hcu)
    simp only [U, h, ↓reduceDIte]; exact h.choose_spec
  let S : RootSumX o.n → ℂ → ℝ → ℂ := fun rs α =>
    if h : ∃ S', RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) S' then h.choose
    else fun _ => 0
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α) := fun rs hrs α hα => by
    have h : ∃ S', RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) S' :=
      realRep_exists J hJ _ (rootArg_coherent J φ hcoh rs α) (hrootA rs hrs α hα)
    simp only [S, h, ↓reduceDIte]; exact h.choose_spec
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0 := fun cu hcu s hs => by
    obtain ⟨ℓ, ρ, hℓ, -⟩ := hfree s hs
    exact (hU cu hcu).ne_zero hs ⟨_, (hℓ cu hcu).1, (hℓ cu hcu).2⟩
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0 := fun rs hrs α hα s hs => by
    obtain ⟨ℓ, ρ, -, hρ⟩ := hfree s hs
    exact (hS rs hrs α hα).ne_zero hs ⟨_, (hρ rs hrs α hα).1, (hρ rs hrs α hα).2⟩
  let θ : RootSumX o.n → ℂ → ℝ → ℝ := fun rs α =>
    if h : ∃ θ', ContArg J (S rs α) θ' then h.choose else fun _ => 0
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg J (S rs α) (θ rs α) := fun rs hrs α hα => by
    have h : ∃ θ', ContArg J (S rs α) θ' :=
      contArg_exists J hJ hJc _ (hS rs hrs α hα).continuousOn (hS0 rs hrs α hα)
    simp only [θ, h, ↓reduceDIte]; exact h.choose_spec
  exact ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩

/-! ## A6b-NV: non-vacuity from one real point -/

/-- **A6b-NV.** If `integrateExpr e` answers `integral` and ADR 0026's conditions hold at a real
`r`, then every neighbourhood of `r` contains an open interval `(a, b)` on which **every**
hypothesis of A6b-R is met (the conditions, a family of the run's maps, representatives nonzero
where required, continuous arguments) and its conclusion holds: the real form is an
antiderivative of the real integrand on `(a, b)`. -/
theorem realForm_nonvacuous (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) {r : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, r < a ∧ a < b ∧ b < r + ε ∧
      (∀ s ∈ Set.Ioo a b, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) ∧
      ∃ φ : ∀ s : ℝ, s ∈ Set.Ioo a b → (Lvl o.n →+* M (s : ℂ)),
        (∀ s (hs : s ∈ Set.Ioo a b),
          IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
        (∀ s (hs : s ∈ Set.Ioo a b), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
        ∃ (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
          (θ : RootSumX o.n → ℂ → ℝ → ℝ),
          RealRep (Set.Ioo a b) (fun s hs => φ s hs c.v) V ∧
          (∀ cu ∈ c.logs, RealRep (Set.Ioo a b) (fun s hs => φ s hs cu.2) (U cu.2)) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
            RealRep (Set.Ioo a b) (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α)) ∧
          (∀ cu ∈ c.logs, ∀ s ∈ Set.Ioo a b, U cu.2 s ≠ 0) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ Set.Ioo a b, S rs α s ≠ 0) ∧
          (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (Set.Ioo a b) (S rs α) (θ rs α)) ∧
          ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) (realValAt t e) t := by
  classical
  -- the run's maps on the interior of the conditions' set (as A6a's A6-NVR)
  let I : Set ℝ := interior {t | ∀ cd ∈ e.conditions, cd.RealHoldsAt t}
  have hI : IsOpen I := isOpen_interior
  have hrI : r ∈ I := mem_interior_iff_mem_nhds.2 (conditions_eventually e hcond)
  have hcI : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => interior_subset hs
  have hex : ∀ s (hs : s ∈ I), ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => (integral_germ_real e rc o h c hc hr s (hcI s hs)).2.1
  let φI : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)) := fun s hs => (hex s hs).choose
  have hφI : ∀ s (hs : s ∈ I),
      IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φI s hs) :=
    fun s hs => (hex s hs).choose_spec.1
  have htI : ∀ s (hs : s ∈ I), φI s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => (hex s hs).choose_spec.2
  -- a punctured neighbourhood of `r` where every point has branches (A6-NV)
  have hev := run_branches_exist e rc o h c hc I hI hcI φI hφI hrI
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  let η : ℝ := min δ ε / 2
  have hη : 0 < η := by positivity
  have hηδ : η < δ := by have := min_le_left δ ε; simp only [η]; linarith
  have hηε : η < ε := by have := min_le_right δ ε; simp only [η]; linarith
  have hgood : ∀ s ∈ Set.Ioo (r + η / 2) (r + η), ∃ hs : s ∈ I,
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) (φI s hs) c ℓ ∧ RootBranches (s : ℂ) (φI s hs) c ρ := by
    intro s ⟨h1, h2⟩
    refine hball ?_ ?_
    · rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    · intro hsr; rw [hsr] at h1; linarith
  have hJI : ∀ s ∈ Set.Ioo (r + η / 2) (r + η), s ∈ I := fun s hs => (hgood s hs).1
  let J := Set.Ioo (r + η / 2) (r + η)
  let φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)) := fun s hs => φI s (hJI s hs)
  have hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs) :=
    fun s hs => hφI s (hJI s hs)
  have htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => htI s (hJI s hs)
  have hcJ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => hcI s (hJI s hs)
  have hfree : ∀ s (hs : s ∈ J), ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
      LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ :=
    fun s hs => (hgood s hs).2
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ :=
    realForm_reps_exist e rc o h c hc J isOpen_Ioo (convex_Ioo _ _) hcJ φ hφ htop hfree
  refine ⟨r + η / 2, r + η, by linarith, by linarith, by linarith, hcJ, φ, hφ, htop,
    V, U, S, θ, hV, hU, hS, hU0, hS0, hθ, ?_⟩
  exact realForm_hasDerivAt e rc o h c hc hr J isOpen_Ioo hcJ φ hφ htop V U S θ hV hU hS hU0 hS0
    (fun rs hrs α hα _ => hθ rs hrs α hα)

end Risch.Analytic.A6b

#print axioms Risch.Analytic.A6b.realForm_hasDerivAt_struct
#print axioms Risch.Analytic.A6b.realForm_hasDerivAt
#print axioms Risch.Analytic.A6b.realRep_exists
#print axioms Risch.Analytic.A6b.contArg_exists
#print axioms Risch.Analytic.A6b.realForm_reps_exist
#print axioms Risch.Analytic.A6b.realForm_nonvacuous
```

### `TestsA6b.lean`

```lean
/-! # ADR 0050 (stage A6b): tests (draft v1)

Sanity tests of D-V and D-θ; path tests through the runs on `x` (a `v`-only answer), `1/(2x)` on
the negative axis (a log term with coefficient `1/2`, read as `log|x|`) and `1/x` (A6b-NV); and the
negative controls: an isolated wrong value, an excluded point inside `J`, and the mutated
statement without the values' nonvanishing, proved false. The root-sum path tests (a non-real pair,
real roots) and the discontinuous-argument control are in `KernelA6b*.lean`. -/

noncomputable section

namespace Risch.Analytic.TestsA6b

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Shared helpers -/

/-- A family of the run's maps on any `J` where ADR 0026's conditions hold (A5a-R). -/
theorem run_family (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (J : Set ℝ)
    (hJ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s) :
    ∃ φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ))) := by
  choose φ hφ using fun s (hs : s ∈ J) => (integral_germ_real e rc o h c hc hr s (hJ s hs)).2.1
  exact ⟨φ, fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2⟩

/-- The run's maps read `x` as `X`, represented by `s ↦ s`. -/
theorem rr_x {e : Expr} {o : RepOut} {J : Set ℝ} (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    RealRep J (fun s hs => φ s hs (Lvl.x o.n)) (fun s => (s : ℂ)) := fun t ht =>
  ⟨id, analyticAt_id, (hφ t ht).2.1, Eventually.of_forall fun _ => rfl⟩

/-- `0` is represented by `0`. -/
theorem rr_zero {n : ℕ} {J : Set ℝ} (φ : ∀ s : ℝ, s ∈ J → (Lvl n →+* M (s : ℂ))) :
    RealRep J (fun s hs => φ s hs 0) (fun _ => 0) := fun t ht =>
  ⟨fun _ => 0, analyticAt_const, by show φ t ht 0 = _; rw [map_zero]; rfl,
    Eventually.of_forall fun _ => rfl⟩

/-- A function continuous at `t` that a function differs from at `t` only is not continuous. -/
theorem not_continuousAt_of_punct {F G : ℝ → ℝ} {t : ℝ} (hG : ContinuousAt G t)
    (hFG : F =ᶠ[𝓝[≠] t] G) (hne : F t ≠ G t) : ¬ ContinuousAt F t := fun hF =>
  hne (eq_of_punctured t hF hG hFG)

/-- A jump at `0` is not continuous. -/
theorem step_not_continuousAt {c : ℝ} (hc : c ≠ 0) :
    ¬ ContinuousAt (fun s : ℝ => if 0 < s then c else 0) 0 := by
  intro h
  have h1 : Tendsto (fun s : ℝ => if 0 < s then c else 0) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => by
      simp only [show (0 : ℝ) < s from hs, ↓reduceIte])
  have h2 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [lt_self_iff_false, ↓reduceIte] at h2
  exact hc (tendsto_nhds_unique h1 h2)

/-! ## D-V: sanity tests -/

/-- **Honest.** `s ↦ s` represents `X` on `ℝ`. -/
theorem realRep_X : RealRep Set.univ (fun s _ => X (s : ℂ)) (fun s => (s : ℂ)) :=
  fun _ _ => ⟨id, analyticAt_id, rfl, Eventually.of_forall fun _ => rfl⟩

/-- **D-V is not trivial.** `0` does not represent `X` (the germ clause matters; mutant V2). -/
theorem not_realRep_zero : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) (fun _ => 0) := by
  intro h
  obtain ⟨g, hg, he, hev⟩ := h 1 trivial
  have h1 := (eq_nhds_of_mk analyticAt_id hg he).self_of_nhds
  have h2 := hev.self_of_nhds
  simp only [id, Complex.ofReal_one] at h1 h2
  rw [← h1] at h2
  exact zero_ne_one h2

/-- `s ↦ s` with the value `1` at `0`. -/
def viso (s : ℝ) : ℂ := if s = 0 then 1 else s

/-- `viso` meets D-V's clause on punctured neighbourhoods (mutant V1's form). -/
theorem viso_punct : ∀ t (_ : t ∈ (Set.univ : Set ℝ)), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
    X (t : ℂ) = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝[≠] t, viso s = g s := by
  intro t _
  refine ⟨id, analyticAt_id, rfl, ?_⟩
  by_cases ht : t = 0
  · subst ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    simp [viso, hs']
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht)] with s hs
    simp [viso, hs]

/-- **D-V pins the value at the point.** `viso` does not represent `X` (mutant V1: the punctured
form accepts it, `viso_punct`). -/
theorem not_realRep_iso : ¬ RealRep Set.univ (fun s _ => X (s : ℂ)) viso := by
  intro h
  obtain ⟨g, hg, he, hev⟩ := h 0 trivial
  have h1 := (eq_nhds_of_mk analyticAt_id hg he).self_of_nhds
  have h2 := hev.self_of_nhds
  simp only [viso, ↓reduceIte, id, Complex.ofReal_zero] at h1 h2
  rw [← h1] at h2
  exact one_ne_zero h2

/-! ## D-θ: sanity tests -/

theorem upper_mem (s : ℝ) : (s : ℂ) + Complex.I ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (.inr (by simp))

/-- **Honest.** `arg (s + i)` is a continuous argument of `s + i` on `ℝ`. -/
theorem contArg_upper : ContArg Set.univ (fun s : ℝ => (s : ℂ) + Complex.I)
    (fun s => Complex.arg ((s : ℂ) + Complex.I)) := by
  refine ⟨fun s _ => ?_, fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hc : Continuous (fun s : ℝ => (s : ℂ) + Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + Complex.I)
    (Complex.continuousAt_arg (upper_mem s)) hc.continuousAt).continuousWithinAt

/-- `arg (s + i)`, shifted by `2π` for `s > 0`: an argument at every point, not continuous. -/
def thetaJump (s : ℝ) : ℝ := Complex.arg ((s : ℂ) + Complex.I) + if 0 < s then 2 * Real.pi else 0

theorem thetaJump_pointwise (S : ℂ) (a : ℝ) (h : S = (‖S‖ : ℂ) * Complex.exp (a * Complex.I))
    (k : ℝ) (hk : k = 2 * Real.pi ∨ k = 0) :
    S = (‖S‖ : ℂ) * Complex.exp (((a + k : ℝ) : ℂ) * Complex.I) := by
  rcases hk with rfl | rfl
  · rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    push_cast
    rw [add_mul, Complex.exp_add, show (2 * (Real.pi : ℂ) * Complex.I) = 2 * Real.pi * Complex.I
      from rfl, Complex.exp_two_pi_mul_I, mul_one]
  · simpa using h

theorem thetaJump_not_continuous : ¬ ContinuousAt thetaJump 0 := by
  intro h
  have ha : ContinuousAt (fun s : ℝ => Complex.arg ((s : ℂ) + Complex.I)) 0 :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (upper_mem 0))
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  have := h.sub ha
  refine step_not_continuousAt (c := 2 * Real.pi) (by positivity) ?_
  refine this.congr (Eventually.of_forall fun s => ?_)
  simp [thetaJump]

/-- **D-θ asks for continuity** (mutant A1): `thetaJump` is an argument of `s + i` at every point
but not a continuous argument on `ℝ`. -/
theorem not_contArg_jump :
    (∀ t ∈ (Set.univ : Set ℝ), ((t : ℂ) + Complex.I) =
      (‖(t : ℂ) + Complex.I‖ : ℂ) * Complex.exp (thetaJump t * Complex.I)) ∧
    ¬ ContArg Set.univ (fun s : ℝ => (s : ℂ) + Complex.I) thetaJump := by
  refine ⟨fun t _ => ?_, fun h => thetaJump_not_continuous
    ((h.1 0 trivial).continuousAt Filter.univ_mem)⟩
  unfold thetaJump
  split_ifs
  · exact thetaJump_pointwise _ _ (Complex.norm_mul_exp_arg_mul_I _).symm _ (.inl rfl)
  · exact thetaJump_pointwise _ _ (Complex.norm_mul_exp_arg_mul_I _).symm _ (.inr rfl)

/-! ## The runs (kernel) -/

/-- The run's certificate on `x`: `v = x²/2`, no log term, no root sum. -/
def isX : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      decide (c.v = Lvl.x o.n * Lvl.x o.n / 2) && c.logs.isEmpty && c.roots.isEmpty
  | _ => false

theorem isX_ok : isX = true := by decide +kernel

theorem x_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr .x = .ran rc o h (.integral c hc) ∧
      c.v = Lvl.x o.n * Lvl.x o.n / 2 ∧ c.logs = [] ∧ c.roots = [] := by
  have := isX_ok
  unfold isX at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    exact ⟨rc, o, h, c, hc, heq, this.1.1, this.1.2, this.2⟩
  · simp at this

/-- The run's certificate on `e`: `v = 0`, the single log term `q·log x`, no root sum. -/
def isLogq (q : ℚ) (e : Expr) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) =>
      decide (c.v = 0) && decide (c.logs = [(q, Lvl.x o.n)]) && c.roots.isEmpty
  | _ => false

/-- `1/(2x)`. -/
def inv2x : Expr := .inv (.mul (.rat 2) .x)

theorem inv2x_ok : isLogq (1/2) inv2x = true := by decide +kernel
theorem invx_ok : isLogq 1 (.inv .x) = true := by decide +kernel

theorem logq_run {q : ℚ} {e : Expr} (hok : isLogq q e = true) :
    ∃ (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
      (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
      integrateExpr e = .ran rc o h (.integral c hc) ∧
        c.v = 0 ∧ c.logs = [(q, Lvl.x o.n)] ∧ c.roots = [] := by
  unfold isLogq at hok
  split at hok
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
    exact ⟨rc, o, h, c, hc, heq, hok.1.1, hok.1.2, hok.2⟩
  · simp at hok

theorem x_cond (s : ℝ) : ∀ cd ∈ Expr.x.conditions, cd.RealHoldsAt s := fun cd hcd => by
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd

theorem inv2x_cond {s : ℝ} (hs : s ≠ 0) : ∀ cd ∈ inv2x.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [inv2x, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp [Expr.Cond.RealHoldsAt, realValAt, hs]

theorem invx_cond {s : ℝ} (hs : s ≠ 0) : ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp [Expr.Cond.RealHoldsAt, realValAt, hs]

/-! ## Path tests -/

/-- `X·X/2` is the germ of `z ↦ z·z/2`. -/
theorem half_sq_mk (s : ℝ) : ∃ hA : AnalyticAt ℂ (fun z : ℂ => z * z / 2) (s : ℂ),
    X (s : ℂ) * X (s : ℂ) / 2 = mk (s : ℂ) (fun z : ℂ => z * z / 2) hA.meromorphicAt := by
  have hA : AnalyticAt ℂ (fun z : ℂ => z * z / 2) (s : ℂ) :=
    (analyticAt_id.mul analyticAt_id).div_const
  refine ⟨hA, ?_⟩
  rw [div_eq_iff (two_ne_zero), ← map_ofNat (algebraMap ℂ (M (s : ℂ))) 2]
  show mk _ id _ * mk _ id _ = mk _ _ _ * mk _ (fun _ => (2 : ℂ)) (MeromorphicAt.const 2 _)
  rw [mk_mul, mk_mul, mk_eq_mk]
  exact Eventually.of_forall fun z => by simp only [Pi.mul_apply, id]; ring

/-- **Path test (a `v`-only answer, the corpus's largest class).** `integrateExpr x` answers
`integral`; on `ℝ`, `s ↦ s²/2` represents `v` for every family of the run's maps, and the real form
is `t²/2`, with derivative `t` (A6b-R). -/
theorem path_x : ∃ (rc : RepCert) (o : RepOut) (h : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr .x = .ran rc o h (.integral c hc) ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧
      ∀ t : ℝ, realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)
          (fun _ _ _ => 0) t = t * t / 2 ∧
        HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0)
          (fun _ _ _ => 0)) t t := by
  obtain ⟨rc, o, h, c, hc, hr, hv, hlogs, hroots⟩ := x_run
  obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c hc hr Set.univ fun s _ => x_cond s
  have hV : RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) := by
    intro t ht
    obtain ⟨hA, e⟩ := half_sq_mk t
    refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
    simp only [hv, map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
  refine ⟨rc, o, h, c, hc, hr, φ, hφ, hV, fun t => ⟨?_, ?_⟩⟩
  · simp only [realForm, hlogs, hroots, List.map_nil, List.sum_nil, add_zero]
    simp [Complex.mul_re]
  · have := realForm_hasDerivAt _ rc o h c hc hr Set.univ isOpen_univ (fun s _ => x_cond s) φ hφ
      htop (fun s => (s : ℂ) * s / 2) (fun _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) hV
      (by simp [hlogs]) (by simp [hroots]) (by simp [hlogs]) (by simp [hroots]) (by simp [hroots])
      t trivial
    simpa [realValAt] using this

/-- **Path test (a log term, on the negative axis).** `integrateExpr (1/(2x))` answers `integral`
with `(1/2)·log x`; on `(−∞, 0)`, where the complex principal logarithm of `x` is discontinuous
across the cut, the real form is `(1/2)·log|t|`, with derivative `1/(2t)` (A6b-R). -/
theorem path_inv2x_neg : ∃ (rc : RepCert) (o : RepOut) (h : repOf inv2x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr inv2x = .ran rc o h (.integral c hc) ∧ c.logs = [((1/2 : ℚ), Lvl.x o.n)] ∧
    ∃ φ : ∀ s : ℝ, s ∈ Set.Iio (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ Set.Iio (0 : ℝ)),
        IsRep inv2x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      RealRep (Set.Iio 0) (fun s hs => φ s hs c.v) (fun _ => 0) ∧
      (∀ cu ∈ c.logs, RealRep (Set.Iio 0) (fun s hs => φ s hs cu.2) (fun s => (s : ℂ))) ∧
      ∀ t < 0, realForm c (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0) (fun _ _ _ => 0) t =
          Real.log |t| / 2 ∧
        HasDerivAt (realForm c (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0)
          (fun _ _ _ => 0)) (1 / (2 * t)) t := by
  obtain ⟨rc, o, h, c, hc, hr, hv, hlogs, hroots⟩ := logq_run inv2x_ok
  have hcJ : ∀ s ∈ Set.Iio (0 : ℝ), ∀ cd ∈ inv2x.conditions, cd.RealHoldsAt s :=
    fun s hs => inv2x_cond (ne_of_lt hs)
  obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c hc hr _ hcJ
  have hV : RealRep (Set.Iio 0) (fun s hs => φ s hs c.v) (fun _ => 0) := by
    rw [hv]; exact rr_zero φ
  have hU : ∀ cu ∈ c.logs, RealRep (Set.Iio 0) (fun s hs => φ s hs cu.2) (fun s => (s : ℂ)) := by
    intro cu hcu; rw [hlogs, List.mem_singleton] at hcu; subst hcu; exact rr_x φ hφ
  refine ⟨rc, o, h, c, hc, hr, hlogs, φ, hφ, hV, hU, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [realForm, hlogs, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Complex.zero_re, zero_add, Complex.norm_real, Real.norm_eq_abs]
    push_cast; ring
  · have := realForm_hasDerivAt _ rc o h c hc hr (Set.Iio 0) isOpen_Iio hcJ φ hφ htop
      (fun _ => 0) (fun _ s => (s : ℂ)) (fun _ _ _ => 0) (fun _ _ _ => 0) hV hU (by simp [hroots])
      (fun cu hcu s hs => by simpa using ne_of_lt hs) (by simp [hroots]) (by simp [hroots]) t ht
    convert this using 1
    simp [realValAt, inv2x]

/-- **Path test (A6b-NV).** For `1/x` at `r = 1`: within `(1, 2)` there is an interval on which every
hypothesis of A6b-R holds, and the real form is an antiderivative of `1/t` at its points. -/
theorem path_invx_nv : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ (t : ℝ) (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ), 1 < t ∧ t < 2 ∧
      HasDerivAt (realForm c V U S θ) t⁻¹ t := by
  obtain ⟨rc, o, h, c, hc, hr, -⟩ := logq_run invx_ok
  obtain ⟨a, b, h1, h2, h3, -, -, -, -, V, U, S, θ, -, -, -, -, -, -, hd⟩ :=
    realForm_nonvacuous _ rc o h c hc hr (r := 1) (invx_cond one_ne_zero) one_pos
  refine ⟨rc, o, h, c, hc, hr, (a + b) / 2, V, U, S, θ, by linarith, by linarith, ?_⟩
  have := hd ((a + b) / 2) ⟨by linarith, by linarith⟩
  simpa [realValAt] using this

/-! ## Negative controls -/

/-- **Negative control (D-V's full neighbourhood).** On `1/x`'s run and `J = (0, ∞)`, the function
`viso' = s` except `viso' 1 = 2` meets D-V's clause on punctured neighbourhoods at every point of `J`
(mutant V1's form), and the real form `log‖viso'‖` built from it is not differentiable at `1`. -/
def viso' (s : ℝ) : ℂ := if s = 1 then 2 else s

theorem punct_rep_fails : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ φ : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ Set.Ioi (0 : ℝ)),
        IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ cu ∈ c.logs, ∀ t (ht : t ∈ Set.Ioi (0 : ℝ)), ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t,
        φ t ht cu.2 = mk (t : ℂ) g hg.meromorphicAt ∧ ∀ᶠ s : ℝ in 𝓝[≠] t, viso' s = g s) ∧
      ¬ HasDerivAt (realForm c (fun _ => 0) (fun _ => viso') (fun _ _ _ => 0) (fun _ _ _ => 0))
        (realValAt 1 (.inv .x)) 1 := by
  obtain ⟨rc, o, h, c, hc, hr, hv, hlogs, hroots⟩ := logq_run invx_ok
  obtain ⟨φ, hφ, -⟩ := run_family _ rc o h c hc hr (Set.Ioi 0) fun s hs => invx_cond (ne_of_gt hs)
  refine ⟨rc, o, h, c, hc, hr, φ, hφ, fun cu hcu t ht => ?_, fun hd => ?_⟩
  · rw [hlogs, List.mem_singleton] at hcu; subst hcu
    refine ⟨id, analyticAt_id, (hφ t ht).2.1, ?_⟩
    by_cases h1 : t = 1
    · subst h1
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 1 := hs
      simp [viso', hs']
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1)] with s hs
      simp [viso', hs]
  · have hF : realForm c (fun _ => 0) (fun _ => viso') (fun _ _ _ => 0) (fun _ _ _ => 0) =
        fun s => Real.log ‖viso' s‖ := by
      funext s; simp [realForm, hlogs, hroots]
    rw [hF] at hd
    refine not_continuousAt_of_punct (G := fun s : ℝ => Real.log |s|) ?_ ?_ ?_ hd.continuousAt
    · exact (Real.continuousAt_log (by norm_num)).comp continuous_abs.continuousAt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s ≠ 1 := hs
      simp [viso', hs']
    · simp [viso']
      norm_num [Real.log_ne_zero]

/-- The control certificate on `x`'s run: `x²/2 + log x − log 2x` (checked: the pair cancels). -/
def ctlExcl : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral _ _) =>
      checkTowerIntegral o.T o.top
        ⟨Lvl.x o.n * Lvl.x o.n / 2, [((1 : ℚ), Lvl.x o.n), ((-1 : ℚ), 2 * Lvl.x o.n)], []⟩ &&
      decide (2 * Lvl.x o.n ≠ Lvl.x o.n)
  | _ => false

theorem ctlExcl_ok : ctlExcl = true := by decide +kernel

/-- The control's real form: `s²/2 + log|s| − log|2s|`. -/
def ctlU {n : ℕ} (a : Lvl n) (s : ℝ) : ℂ := if a = Lvl.x n then (s : ℂ) else 2 * s

/-- **Negative control (an excluded point inside `J`).** On `x`'s run, a **checked** certificate
(the run's tower; `x²/2 + log x − log 2x`), `J = ℝ` (no condition fails), a family of the run's
maps and representatives meeting every hypothesis of A6b-S **except** that the log arguments'
values vanish at `0`: the real form is not differentiable at `0` (its value there is `0`, its
limit `−log 2`). Crossing such points is A6d's (decision 4). -/
theorem excluded_point_fails : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true)
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ))),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = Expr.x.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      RealRep Set.univ (fun s hs => φ s hs c.v) (fun s => (s : ℂ) * s / 2) ∧
      (∀ cu ∈ c.logs, RealRep Set.univ (fun s hs => φ s hs cu.2) (ctlU cu.2)) ∧
      c.roots = [] ∧ (∃ cu ∈ c.logs, ctlU cu.2 0 = 0) ∧
      ¬ HasDerivAt (realForm c (fun s => (s : ℂ) * s / 2) ctlU (fun _ _ _ => 0) (fun _ _ _ => 0))
        (realValAt 0 .x) 0 := by
  have hok := ctlExcl_ok
  unfold ctlExcl at hok
  split at hok
  · rename_i rc o h c0 hc0 hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hc, hne⟩ := hok
    obtain ⟨φ, hφ, htop⟩ := run_family _ rc o h c0 hc0 hr Set.univ fun s _ => x_cond s
    have hV : RealRep Set.univ (fun s hs => φ s hs (Lvl.x o.n * Lvl.x o.n / 2))
        (fun s => (s : ℂ) * s / 2) := by
      intro t ht
      obtain ⟨hA, e⟩ := half_sq_mk t
      refine ⟨_, hA, ?_, Eventually.of_forall fun s => rfl⟩
      simp only [map_div₀, map_mul, map_ofNat, (hφ t ht).2.1, e]
    refine ⟨rc, o, h, _, hc, φ, hφ, htop, hV, fun cu hcu t ht => ?_, rfl,
      ⟨_, List.mem_cons_self, by simp [ctlU]⟩, fun hd => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
      rcases hcu with rfl | rfl
      · refine ⟨id, analyticAt_id, (hφ t ht).2.1, Eventually.of_forall fun s => ?_⟩
        simp [ctlU]
      · refine ⟨fun z => 2 * z, analyticAt_const.mul analyticAt_id, ?_,
          Eventually.of_forall fun s => by simp [ctlU, hne]⟩
        show φ t ht (2 * Lvl.x o.n) = _
        rw [map_mul, map_ofNat, (hφ t ht).2.1, ← map_ofNat (algebraMap ℂ (M (t : ℂ))) 2]
        exact mk_mul (t : ℂ) (MeromorphicAt.const 2 _) (MeromorphicAt.id _)
    · let G : ℝ → ℝ := fun s => s * s / 2 - Real.log 2
      refine not_continuousAt_of_punct (G := G) (by fun_prop) ?_ ?_ hd.continuousAt
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ 0 := hs
        simp only [realForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ctlU, ↓reduceIte, hne, G]
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
          Real.log_mul (by norm_num) (abs_ne_zero.2 hs')]
        simp [Complex.mul_re]
        ring
      · simp only [realForm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          ctlU, ↓reduceIte, hne, G]
        simp
        norm_num
  · simp at hok

/-- **Mutant S1, proved false.** A6b-S without the hypothesis that the log arguments' values are
nonzero on `J`. -/
def StructNoU0 : Prop :=
  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (_ : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (_ : IsOpen J) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (_ : RealRep J (fun s hs => φ s hs c.v) V)
    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg J (S rs α) (θ rs α)),
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t

theorem structNoU0_false : ¬ StructNoU0 := by
  intro H
  obtain ⟨rc, o, h, c, hc, φ, hφ, htop, hV, hU, hroots, -, hd⟩ := excluded_point_fails
  exact hd (H .x o c hc Set.univ isOpen_univ (fun s _ => x_cond s) φ hφ htop _ ctlU
    (fun _ _ _ => 0) (fun _ _ _ => 0) hV hU (by simp [hroots]) (by simp [hroots])
    (by simp [hroots]) 0 trivial)

/-! ## Negative control: representatives need coherence -/

/-- At each `s`, the constant germ with value `s`: analytic at every point, not coherent. -/
def pconst (s : ℝ) (_ : s ∈ (Set.univ : Set ℝ)) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) s

/-- **Negative control (A6b-E needs A6a's coherence).** `pconst` is a family of analytic germs with
no representative: near each `t` one would have `V = t`. -/
theorem no_rep_pconst : ¬ ∃ V, RealRep Set.univ pconst V := by
  rintro ⟨V, hV⟩
  have hloc : ∀ t : ℝ, ∀ᶠ s in 𝓝 t, V s = t := fun t => by
    obtain ⟨g, hg, he, hev⟩ := hV t trivial
    have he' : mk (t : ℂ) (fun _ => (t : ℂ)) (analyticAt_const (v := (t : ℂ))).meromorphicAt =
        mk (t : ℂ) g hg.meromorphicAt := he
    filter_upwards [hev, ev_real (eq_nhds_of_mk analyticAt_const hg he')] with s hs h2
    rw [hs, ← h2]
  obtain ⟨s, hs, hs0⟩ := ((hloc 0).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {s : ℝ | s ≠ 0} ∈ 𝓝[≠] (0 : ℝ)) |>.exists
  have h1 := (hloc s).self_of_nhds
  rw [hs] at h1
  exact hs0 (by exact_mod_cast h1.symm)

/-- **Mutant E1, proved false.** A6b-E's gluing lemma without coherence. -/
theorem realRepNoCoh_false : ¬ (∀ (J : Set ℝ), IsOpen J → ∀ p : ∀ s : ℝ, s ∈ J → M (s : ℂ),
    (∀ s (hs : s ∈ J), p s hs ∈ AnG (s : ℂ)) → ∃ V, RealRep J p V) := fun H =>
  no_rep_pconst (H Set.univ isOpen_univ pconst fun s _ => ⟨fun _ => s, analyticAt_const, rfl⟩)

end Risch.Analytic.TestsA6b

#print axioms Risch.Analytic.TestsA6b.not_realRep_zero
#print axioms Risch.Analytic.TestsA6b.not_realRep_iso
#print axioms Risch.Analytic.TestsA6b.contArg_upper
#print axioms Risch.Analytic.TestsA6b.not_contArg_jump
#print axioms Risch.Analytic.TestsA6b.path_x
#print axioms Risch.Analytic.TestsA6b.path_inv2x_neg
#print axioms Risch.Analytic.TestsA6b.path_invx_nv
#print axioms Risch.Analytic.TestsA6b.punct_rep_fails
#print axioms Risch.Analytic.TestsA6b.excluded_point_fails
#print axioms Risch.Analytic.TestsA6b.structNoU0_false
#print axioms Risch.Analytic.TestsA6b.no_rep_pconst
#print axioms Risch.Analytic.TestsA6b.realRepNoCoh_false
```

### `KernelA6b.lean`

```lean
/-! # ADR 0050 (stage A6b): the root-sum path tests and the argument control (kernel)

* `path_atan`: the run on `1/(x² + 1)` (`v = 0`, one root sum `R = Z² + 1/4`, `S = x + 2Z`, roots
  `±i/2`, a non-real pair): on **all of `ℝ`**, with the continuous arguments `arg(t ± i)`, the real
  form is `arctan t − π/2`, with derivative `1/(t² + 1)` (A6b-R).
* `path_real_roots`: the run on `1/(x² − 2)` (`v = 0`, one root sum `R = Z² − 1/8`, `S = x − 4Z`,
  real roots `±√2/4`): on `(−√2, √2)`, where both `S(α)` have constant signs of opposite kinds, the
  real form is `(√2/4)·(log|t − √2| − log|t + √2|)`, with derivative `1/(t² − 2)`.
* `path_atan_nv`: A6b-NV on the same run at `0`, the continuous arguments constructed by A6b-E.
* `jump_arg_fails`, `structPointArg_false`: the same `1/(x² + 1)` data with an argument that is an
  argument at every point but jumps by `2π` at `0`: the real form is not differentiable at `0`, so
  A6b-S without the continuity of `θ` is false. -/

noncomputable section

namespace Risch.Analytic.KernelA6b

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Build Risch.Interval
open Risch.M2I Risch.Trig
open scoped Differential
open Filter Topology

/-! ## Root sums with a quadratic `R` and a linear `S` -/

/-- `toPoly` of a polynomial evaluated through a ring hom is the sum of its first coefficients
(ADR 0042's `Adr42Atan` lemma). -/
theorem toPoly_eval {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K)
    {L : Type} [Field L] (ψ : K →+* L) (y : L) :
    ((CompPoly.CPolynomial.toPoly p).map ψ).eval y =
      ∑ i ∈ Finset.range ((CompPoly.CPolynomial.toPoly p).natDegree + 1),
        ψ (p.coeff i) * y ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := (CompPoly.CPolynomial.toPoly p).natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]

/-- The roots of `R = Z² + c₀`, given two distinct ones. -/
theorem rootsC_quad {n : ℕ} (rs : RootSumX n) (c₀ : ℚ) (hd : rs.R.natDegree = 2)
    (h0 : rs.R.coeff 0 = c₀) (h1 : rs.R.coeff 1 = 0) (h2 : rs.R.coeff 2 = 1) (a b : ℂ)
    (hab : a ≠ b) (ha : a ^ 2 + c₀ = 0) (hb : b ^ 2 + c₀ = 0) : rootsC rs = {a, b} := by
  classical
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : (CompPoly.CPolynomial.toPoly rs.R).natDegree = 2 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  have hne : P ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).2 fun h => ?_
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  have hev : ∀ z : ℂ, P.eval z = z ^ 2 + c₀ := fun z => by
    rw [hP, toPoly_eval rs.R (algebraMap ℚ ℂ), hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h1, h2]
    rw [eq_ratCast (algebraMap ℚ ℂ) c₀]; push_cast; ring
  have hmem : ∀ z : ℂ, z ^ 2 + (c₀ : ℂ) = 0 → z ∈ rootsC rs := fun z hz => by
    simp only [rootsC, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots' ).2 ⟨hne, by rw [Polynomial.IsRoot, hev, hz]⟩
  have hsub : ({a, b} : Finset ℂ) ⊆ rootsC rs := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hmem _ ha, hmem _ hb]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hab]
  calc (rootsC rs).card ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ (CompPoly.CPolynomial.toPoly rs.R).natDegree := Polynomial.natDegree_map_le
    _ = 2 := hdeg

/-- `S = x + κ·Z` read at `α` through a map reading `x` as `X`: the germ of `z ↦ z + κα`. -/
theorem rootArg_lin {n : ℕ} (rs : RootSumX n) (hd : rs.S.natDegree = 1)
    (h0 : rs.S.coeff 0 = Lvl.x n) {z₀ : ℂ} (φ : Lvl n →+* M z₀) (hx : φ (Lvl.x n) = X z₀)
    (κ : ℂ) (hκ : φ (rs.S.coeff 1) = algebraMap ℂ (M z₀) κ) (α : ℂ) :
    ∃ hA : AnalyticAt ℂ (fun z => z + κ * α) z₀,
      rootArg z₀ φ rs α = mk z₀ (fun z => z + κ * α) hA.meromorphicAt := by
  have hA : AnalyticAt ℂ (fun z => z + κ * α) z₀ := analyticAt_id.add analyticAt_const
  refine ⟨hA, ?_⟩
  have hdeg : (CompPoly.CPolynomial.toPoly rs.S).natDegree = 1 := by
    rw [← CompPoly.CPolynomial.natDegree_toPoly, hd]
  rw [rootArg, toPoly_eval rs.S φ, hdeg, Finset.sum_range_succ, Finset.sum_range_one, h0, hx, hκ,
    pow_zero, mul_one, pow_one, ← map_mul]
  show mk z₀ id _ + mk z₀ (fun _ => κ * α) _ = _
  rw [mk_add]; rfl

/-! ## `1/(x² + 1)`: a non-real pair -/

/-- `1/(x² + 1)`. -/
def e2 : Expr := .inv (.add (.mul .x .x) (.rat 1))

/-- The run's certificate on `e2`: `v = 0`, no log term, one root sum `R = Z² + 1/4`, `S = x + 2Z`. -/
def isAtanV : Bool :=
  match integrateExpr e2 with
  | .ran _ o _ (.integral c _) =>
    decide (c.v = 0) && c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1/4) &&
          decide (rs.R.coeff 1 = 0) && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = 2)
      | _ => false
  | _ => false

theorem isAtanV_ok : isAtanV = true := by decide +kernel

theorem e2_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = 1/4 ∧ rs.R.coeff 1 = 0 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = 2 := by
  have := isAtanV_ok
  unfold isAtanV at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    obtain ⟨⟨hv, hl⟩, hr⟩ := this
    split at hr
    · rename_i rs hrs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
      exact ⟨rc, o, h, c, hc, rs, heq, hv, hl, hrs, h1, h2, h3, h4, h5, h6, h7⟩
    · simp at hr
  · simp at this

theorem e2_cond (s : ℝ) : ∀ cd ∈ e2.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e2, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have : (0 : ℝ) < s * s + 1 := by nlinarith
  exact ne_of_gt (by exact_mod_cast this)

theorem I2_ne : Complex.I / 2 ≠ -(Complex.I / 2) := by
  intro h
  have := congrArg Complex.im h
  simp at this
  norm_num at this

theorem e2_roots {n : ℕ} (rs : RootSumX n) (hd : rs.R.natDegree = 2) (h0 : rs.R.coeff 0 = 1/4)
    (h1 : rs.R.coeff 1 = 0) (h2 : rs.R.coeff 2 = 1) :
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} :=
  rootsC_quad rs (1/4) hd h0 h1 h2 _ _ I2_ne
    (by ring_nf; rw [Complex.I_sq]; ring)
    (by ring_nf; rw [Complex.I_sq]; ring)

/-- `t + 2α` at the roots `±i/2` lies off the real axis. -/
theorem shift_mem (t : ℝ) {α : ℂ} (hα : α = Complex.I / 2 ∨ α = -(Complex.I / 2)) :
    (t : ℂ) + 2 * α ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inr ?_)
  rcases hα with rfl | rfl <;> simp

theorem contArg_shift {α : ℂ} (hα : α = Complex.I / 2 ∨ α = -(Complex.I / 2)) :
    ContArg Set.univ (fun s : ℝ => (s : ℂ) + 2 * α) (fun s => Complex.arg ((s : ℂ) + 2 * α)) := by
  refine ⟨fun s _ => ?_, fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hc : Continuous (fun s : ℝ => (s : ℂ) + 2 * α) :=
    Complex.continuous_ofReal.add continuous_const
  exact (ContinuousAt.comp (g := Complex.arg) (f := fun s : ℝ => (s : ℂ) + 2 * α)
    (Complex.continuousAt_arg (shift_mem s hα)) hc.continuousAt).continuousWithinAt

/-- The real form of the atan data, for any arguments `θ`: `(θ(−i/2) − θ(i/2))/2`. -/
theorem atan_form {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (rs : RootSumX n)
    (hl : c.logs = []) (hr : c.roots = [rs])
    (hroots : rootsC rs = {Complex.I / 2, -(Complex.I / 2)}) (S : RootSumX n → ℂ → ℝ → ℂ)
    (θ : RootSumX n → ℂ → ℝ → ℝ) (t : ℝ) :
    realForm c (fun _ => 0) (fun _ _ => 0) S θ t =
      (θ rs (-(Complex.I / 2)) t - θ rs (Complex.I / 2) t) / 2 := by
  simp only [realForm, hl, hr, hroots, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
    add_zero, Complex.zero_re, zero_add]
  rw [Finset.sum_pair I2_ne]
  simp
  ring

/-- `arg (t + i) = π/2 − arctan t`. -/
theorem arg_add_I (t : ℝ) : Complex.arg ((t : ℂ) + Complex.I) = Real.pi / 2 - Real.arctan t := by
  have hn : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
    have := Complex.norm_add_mul_I t 1
    simp only [Complex.ofReal_one, one_mul, one_pow] at this
    rw [this, add_comm]
  rw [Complex.arg_of_im_pos (by simp), Real.arccos_eq_pi_div_two_sub_arcsin, Real.arctan_eq_arcsin]
  simp [hn]

/-- `arg (t − i) = −arg (t + i)`. -/
theorem arg_sub_I (t : ℝ) : Complex.arg ((t : ℂ) - Complex.I) = -Complex.arg ((t : ℂ) + Complex.I) := by
  have hc : (starRingEnd ℂ) ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
    simp [map_add, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have hpi : Complex.arg ((t : ℂ) + Complex.I) ≠ Real.pi := by
    rw [arg_add_I]
    have := Real.arctan_lt_pi_div_two t
    have := Real.neg_pi_div_two_lt_arctan t
    intro h; linarith [Real.pi_pos]
  rw [← hc, Complex.arg_conj]
  simp only [hpi, ↓reduceIte]

/-- The data of the run on `1/(x² + 1)`: the certificate, the roots, a family of the run's maps on
`ℝ`, and the representatives `t + 2α` of the root-sum terms. -/
theorem atan_data : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      ∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
        (fun s => (s : ℂ) + 2 * α) := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e2_run
  choose φ hφ using fun s (_ : s ∈ (Set.univ : Set ℝ)) =>
    (integral_germ_real e2 rc o h c hc hr s (e2_cond s)).2.1
  refine ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, e2_roots rs hRd hR0 hR1 hR2, φ,
    fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2, fun α _ t ht => ?_⟩
  obtain ⟨hA, e⟩ := rootArg_lin rs hSd hS0 (φ t ht) (hφ t ht).1.2.1 2
    (by rw [hS1, map_ofNat, map_ofNat]) α
  exact ⟨_, hA, e, Eventually.of_forall fun _ => rfl⟩

theorem mem_pair {α : ℂ} (hα : α ∈ ({Complex.I / 2, -(Complex.I / 2)} : Finset ℂ)) :
    α = Complex.I / 2 ∨ α = -(Complex.I / 2) := by simp at hα; exact hα

/-- A6b-R on the atan data with the honest arguments. -/
theorem atan_hasDerivAt {rc : RepCert} {o : RepOut} {h : repOf e2 rc = .ok o}
    {c : TowerIntegralCert o.T o.top} {hc : checkTowerIntegral o.T o.top c = true}
    {rs : RootSumX o.n} (hr : integrateExpr e2 = .ran rc o h (.integral c hc)) (hv : c.v = 0)
    (hl : c.logs = []) (hroots : c.roots = [rs])
    (hR : rootsC rs = {Complex.I / 2, -(Complex.I / 2)})
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ (Set.univ : Set ℝ)),
      φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ)))
    (hSrep : ∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
      (fun s => (s : ℂ) + 2 * α)) (t : ℝ) :
    HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
      (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))) (1 / (t ^ 2 + 1)) t := by
  have := realForm_hasDerivAt _ rc o h c hc hr Set.univ isOpen_univ (fun s _ => e2_cond s) φ hφ
    htop (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
    (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))
    (by rw [hv]; intro t ht; exact ⟨fun _ => 0, analyticAt_const, by
      show φ t ht 0 = _; rw [map_zero]; rfl, Eventually.of_forall fun _ => rfl⟩)
    (by simp [hl])
    (fun rs' hrs' α hα => by
      rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα)
    (by simp [hl])
    (fun rs' hrs' α hα s _ => by
      rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
      exact Complex.slitPlane_ne_zero (shift_mem s (mem_pair hα)))
    (fun rs' hrs' α hα _ => by
      rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
      exact contArg_shift (mem_pair hα)) t trivial
  convert this using 1
  simp [realValAt, e2, sq]

/-- **Path test (a non-real pair, on all of `ℝ`).** `integrateExpr (1/(x² + 1))` answers `integral`
with `v = 0` and one root sum over `±i/2`; with the representatives `t + 2α` and the continuous
arguments `arg(t + 2α)`, every hypothesis of A6b-R holds on `ℝ`, the real form is
`arctan t − π/2`, and it has derivative `1/(t² + 1)` at every `t` (A6b-R). -/
theorem path_atan : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧
    rootsC rs = {Complex.I / 2, -(Complex.I / 2)} ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ α ∈ rootsC rs, RealRep Set.univ (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
        (fun s => (s : ℂ) + 2 * α)) ∧
      (∀ α ∈ rootsC rs, ContArg Set.univ (fun s : ℝ => (s : ℂ) + 2 * α)
        (fun s => Complex.arg ((s : ℂ) + 2 * α))) ∧
      ∀ t : ℝ,
        realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
          (fun _ α s => Complex.arg ((s : ℂ) + 2 * α)) t = Real.arctan t - Real.pi / 2 ∧
        HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
          (fun _ α s => Complex.arg ((s : ℂ) + 2 * α))) (1 / (t ^ 2 + 1)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hR, φ, hφ, htop, hSrep⟩ := atan_data
  refine ⟨rc, o, h, c, hc, rs, hr, hroots, hR, φ, hφ, hSrep,
    fun α hα => contArg_shift (mem_pair (hR ▸ hα)), fun t => ⟨?_,
      atan_hasDerivAt hr hv hl hroots hR φ hφ htop hSrep t⟩⟩
  rw [atan_form c rs hl hroots hR]
  have e1 : (t : ℂ) + 2 * -(Complex.I / 2) = (t : ℂ) - Complex.I := by ring
  have e2' : (t : ℂ) + 2 * (Complex.I / 2) = (t : ℂ) + Complex.I := by ring
  simp only [e1, e2', arg_sub_I, arg_add_I]
  ring

/-! ## Negative control: an argument that jumps -/

/-- A jump at `0` is not continuous. -/
theorem step_not_continuousAt {c : ℝ} (hc : c ≠ 0) :
    ¬ ContinuousAt (fun s : ℝ => if 0 < s then c else 0) 0 := by
  intro h
  have h1 : Tendsto (fun s : ℝ => if 0 < s then c else 0) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => by
      simp only [show (0 : ℝ) < s from hs, ↓reduceIte])
  have h2 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [lt_self_iff_false, ↓reduceIte] at h2
  exact hc (tendsto_nhds_unique h1 h2)

/-- The honest arguments of `t + 2α`, with a `2π` jump at `0` at the root `i/2`. -/
def thetaJ (α : ℂ) (s : ℝ) : ℝ :=
  Complex.arg ((s : ℂ) + 2 * α) + if α = Complex.I / 2 ∧ 0 < s then 2 * Real.pi else 0

theorem thetaJ_pointwise (α : ℂ) (t : ℝ) :
    (t : ℂ) + 2 * α = (‖(t : ℂ) + 2 * α‖ : ℂ) * Complex.exp (thetaJ α t * Complex.I) := by
  unfold thetaJ
  split_ifs
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm
  · simp only [add_zero]
    exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- **Negative control (θ's continuity).** On the run for `1/(x² + 1)`, on `ℝ`, with a family of the
run's maps, the representatives `t + 2α`, and arguments `thetaJ` that are arguments at **every**
point but jump by `2π` at `0` (at `α = i/2`): every hypothesis of A6b-S holds except the continuity
in D-θ, and the real form is not differentiable at `0` (it jumps by `−π`). -/
theorem jump_arg_fails : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧
    ∃ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) ∧
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)), φ s hs o.top = e2.eval (cSDom s).toExpLog (X (s : ℂ))) ∧
      RealRep Set.univ (fun s hs => φ s hs c.v) (fun _ => 0) ∧ c.logs = [] ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, RealRep Set.univ
        (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (fun s => (s : ℂ) + 2 * α)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ (Set.univ : Set ℝ), (s : ℂ) + 2 * α ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ t ∈ (Set.univ : Set ℝ),
        (t : ℂ) + 2 * α = (‖(t : ℂ) + 2 * α‖ : ℂ) * Complex.exp (thetaJ α t * Complex.I)) ∧
      ¬ HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) + 2 * α)
        (fun _ α s => thetaJ α s)) (realValAt 0 e2) 0 := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hR, φ, hφ, htop, hSrep⟩ := atan_data
  refine ⟨rc, o, h, c, hc, hr, φ, hφ, htop, ?_, hl, fun rs' hrs' α hα => ?_,
    fun rs' hrs' α hα s _ => ?_, fun _ _ α _ t _ => thetaJ_pointwise α t, fun hd => ?_⟩
  · rw [hv]; intro t ht
    exact ⟨fun _ => 0, analyticAt_const, by show φ t ht 0 = _; rw [map_zero]; rfl,
      Eventually.of_forall fun _ => rfl⟩
  · rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα
  · rw [hroots, List.mem_singleton] at hrs'; subst hrs'; rw [hR] at hα
    exact Complex.slitPlane_ne_zero (shift_mem s (mem_pair hα))
  · -- the honest real form is differentiable, so the jump would be continuous
    have hhon := (atan_hasDerivAt hr hv hl hroots hR φ hφ htop hSrep 0).continuousAt
    have hdiff := hhon.sub hd.continuousAt
    refine step_not_continuousAt (c := Real.pi) Real.pi_ne_zero (hdiff.congr ?_)
    refine Eventually.of_forall fun s => ?_
    show realForm _ _ _ _ _ s - realForm _ _ _ _ _ s = (if 0 < s then Real.pi else 0)
    rw [atan_form c rs hl hroots hR, atan_form c rs hl hroots hR]
    have hne : -(Complex.I / 2) ≠ Complex.I / 2 := I2_ne.symm
    simp only [thetaJ, hne, false_and, ↓reduceIte, true_and, add_zero]
    split_ifs <;> ring

/-- **Mutant S2, proved false.** A6b-S with the continuity of `θ` dropped (the representation
`S = ‖S‖·exp(iθ)` asked at every point of `J` only). -/
def StructPointArg : Prop :=
  ∀ (e : Expr) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (_ : checkTowerIntegral o.T o.top c = true)
    (J : Set ℝ) (_ : IsOpen J) (_ : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (_ : RealRep J (fun s hs => φ s hs c.v) V)
    (_ : ∀ cu ∈ c.logs, RealRep J (fun s hs => φ s hs cu.2) (U cu.2))
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α) (S rs α))
    (_ : ∀ cu ∈ c.logs, ∀ s ∈ J, U cu.2 s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J, S rs α s ≠ 0)
    (_ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ∀ t ∈ J, S rs α t = (‖S rs α t‖ : ℂ) * Complex.exp (θ rs α t * Complex.I)),
    ∀ t ∈ J, HasDerivAt (realForm c V U S θ) (realValAt t e) t

theorem structPointArg_false : ¬ StructPointArg := by
  intro H
  obtain ⟨rc, o, h, c, hc, -, φ, hφ, htop, hV, hl, hS, hS0, hθ, hd⟩ := jump_arg_fails
  exact hd (H e2 o c hc Set.univ isOpen_univ (fun s _ => e2_cond s) φ hφ htop (fun _ => 0)
    (fun _ _ => 0) _ _ hV (by simp [hl]) hS (by simp [hl]) hS0
    (fun rs hrs α hα _ t ht => hθ rs hrs α hα t ht) 0 trivial)

/-! ## `1/(x² − 2)`: real roots -/

/-- `1/(x² − 2)`. -/
def e3 : Expr := .inv (.add (.mul .x .x) (.rat (-2)))

/-- The run's certificate on `e3`: `v = 0`, no log term, one root sum `R = Z² − 1/8`, `S = x − 4Z`. -/
def isRealRoots : Bool :=
  match integrateExpr e3 with
  | .ran _ o _ (.integral c _) =>
    decide (c.v = 0) && c.logs.isEmpty && match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = -1/8) &&
          decide (rs.R.coeff 1 = 0) && decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n) && decide (rs.S.coeff 1 = -4)
      | _ => false
  | _ => false

theorem isRealRoots_ok : isRealRoots = true := by decide +kernel

theorem e3_run : ∃ (rc : RepCert) (o : RepOut) (h : repOf e3 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e3 = .ran rc o h (.integral c hc) ∧ c.v = 0 ∧ c.logs = [] ∧ c.roots = [rs] ∧
      rs.R.natDegree = 2 ∧ rs.R.coeff 0 = -1/8 ∧ rs.R.coeff 1 = 0 ∧ rs.R.coeff 2 = 1 ∧
      rs.S.natDegree = 1 ∧ rs.S.coeff 0 = Lvl.x o.n ∧ rs.S.coeff 1 = -4 := by
  have := isRealRoots_ok
  unfold isRealRoots at this
  split at this
  · rename_i rc o h c hc heq
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    obtain ⟨⟨hv, hl⟩, hr⟩ := this
    split at hr
    · rename_i rs hrs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hr
      exact ⟨rc, o, h, c, hc, rs, heq, hv, hl, hrs, h1, h2, h3, h4, h5, h6, h7⟩
    · simp at hr
  · simp at this

/-- `√2/4`. -/
def a3 : ℝ := Real.sqrt 2 / 4

theorem a3_sq : (a3 : ℂ) ^ 2 + ((-1/8 : ℚ) : ℂ) = 0 := by
  have : (a3 : ℝ) ^ 2 = 1 / 8 := by
    simp only [a3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h' : ((a3 ^ 2 : ℝ) : ℂ) = 1 / 8 := by rw [this]; push_cast; ring
  push_cast at h' ⊢
  rw [h']; ring

theorem a3_pos : 0 < a3 := by unfold a3; positivity

theorem e3_cond {s : ℝ} (hs : s ∈ Set.Ioo (-Real.sqrt 2) (Real.sqrt 2)) :
    ∀ cd ∈ e3.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e3, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have h2 : s * s < 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [hs.1, hs.2, Real.sqrt_nonneg 2]
  push_cast
  intro h; linarith

/-- **Path test (real roots).** `integrateExpr (1/(x² − 2))` answers `integral` with one root sum
over the real roots `±√2/4`; on `(−√2, √2)`, with the representatives `t − 4α = t ∓ √2` (negative
and positive there), every hypothesis of A6b-R holds (no argument is needed: the roots are real),
the real form is `(√2/4)·(log|t − √2| − log|t + √2|)`, and it has derivative `1/(t² − 2)`. -/
theorem path_real_roots : ∃ (rc : RepCert) (o : RepOut) (h : repOf e3 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (rs : RootSumX o.n),
    integrateExpr e3 = .ran rc o h (.integral c hc) ∧ c.roots = [rs] ∧
    rootsC rs = {(a3 : ℂ), -(a3 : ℂ)} ∧
    ∀ t ∈ Set.Ioo (-Real.sqrt 2) (Real.sqrt 2),
      realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 4 * α)
          (fun _ _ _ => 0) t =
        a3 * (Real.log |t - Real.sqrt 2| - Real.log |t + Real.sqrt 2|) ∧
      HasDerivAt (realForm c (fun _ => 0) (fun _ _ => 0) (fun _ α s => (s : ℂ) - 4 * α)
        (fun _ _ _ => 0)) (1 / (t ^ 2 - 2)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, hv, hl, hroots, hRd, hR0, hR1, hR2, hSd, hS0, hS1⟩ := e3_run
  have hab : (a3 : ℂ) ≠ -(a3 : ℂ) := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [a3_pos]
  have hR : rootsC rs = {(a3 : ℂ), -(a3 : ℂ)} :=
    rootsC_quad rs (-1/8) hRd hR0 hR1 hR2 _ _ hab a3_sq (by rw [neg_sq]; exact a3_sq)
  have hmem : ∀ α ∈ rootsC rs, α = a3 ∨ α = -(a3 : ℂ) := fun α hα => by
    rw [hR] at hα; simpa using hα
  have h4a : 4 * a3 = Real.sqrt 2 := by unfold a3; ring
  let J := Set.Ioo (-Real.sqrt 2) (Real.sqrt 2)
  choose φ hφ using fun s (hs : s ∈ J) =>
    (integral_germ_real e3 rc o h c hc hr s (e3_cond hs)).2.1
  have hSrep : ∀ α ∈ rootsC rs, RealRep J (fun s hs => rootArg (s : ℂ) (φ s hs) rs α)
      (fun s => (s : ℂ) - 4 * α) := fun α _ t ht => by
    obtain ⟨hA, e⟩ := rootArg_lin rs hSd hS0 (φ t ht) (hφ t ht).1.2.1 (-4)
      (by rw [hS1, map_neg, map_neg, map_ofNat, map_ofNat]) α
    refine ⟨_, hA, e, Eventually.of_forall fun _ => ?_⟩
    simp only; ring
  have hval : ∀ α ∈ rootsC rs, ∀ s : ℝ, ‖(s : ℂ) - 4 * α‖ =
      if α = a3 then |s - Real.sqrt 2| else |s + Real.sqrt 2| := fun α hα s => by
    rcases hmem α hα with rfl | rfl
    · simp only [↓reduceIte]
      rw [show (s : ℂ) - 4 * a3 = ((s - Real.sqrt 2 : ℝ) : ℂ) by push_cast; rw [← h4a]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    · simp only [hab.symm, ↓reduceIte]
      rw [show (s : ℂ) - 4 * -(a3 : ℂ) = ((s + Real.sqrt 2 : ℝ) : ℂ) by
        push_cast; rw [← h4a]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨rc, o, h, c, hc, rs, hr, hroots, hR, fun t ht => ⟨?_, ?_⟩⟩
  · simp only [realForm, hl, hroots, List.map_nil, List.map_cons, List.sum_nil, List.sum_cons,
      add_zero, Complex.zero_re, zero_add]
    rw [hR, Finset.sum_pair hab]
    rw [hval _ (hR ▸ Finset.mem_insert_self _ _), hval _ (hR ▸ by simp)]
    simp [hab.symm]
    ring
  · have := realForm_hasDerivAt _ rc o h c hc hr J isOpen_Ioo (fun s hs => e3_cond hs) φ
      (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) (fun _ => 0) (fun _ _ => 0)
      (fun _ α s => (s : ℂ) - 4 * α) (fun _ _ _ => 0)
      (by rw [hv]; intro t ht; exact ⟨fun _ => 0, analyticAt_const, by
        show φ t ht 0 = _; rw [map_zero]; rfl, Eventually.of_forall fun _ => rfl⟩)
      (by simp [hl])
      (fun rs' hrs' α hα => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'; exact hSrep α hα)
      (by simp [hl])
      (fun rs' hrs' α hα s hs => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'
        rw [← norm_ne_zero_iff, hval α hα s]
        have h1 := hs.1; have h2 := hs.2
        split_ifs
        · exact abs_ne_zero.2 (by linarith)
        · exact abs_ne_zero.2 (by linarith))
      (fun rs' hrs' α hα him => by
        rw [hroots, List.mem_singleton] at hrs'; subst hrs'
        exfalso; rcases hmem α hα with rfl | rfl <;> simp at him) t ht
    convert this using 1
    simp [realValAt, e3, sq]
    ring

/-- **Path test (A6b-NV on a root sum).** For `1/(x² + 1)` at `r = 0`: within `(0, 1)` there is an
interval on which every hypothesis of A6b-R holds, the continuous arguments of the non-real pair
constructed by A6b-E (`contArg_exists`), and the real form is an antiderivative of `1/(t² + 1)`. -/
theorem path_atan_nv : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots ≠ [] ∧
    ∃ (a b : ℝ) (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
      (θ : RootSumX o.n → ℂ → ℝ → ℝ), 0 < a ∧ a < b ∧ b < 1 ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ContArg (Set.Ioo a b) (S rs α) (θ rs α)) ∧
      ∀ t ∈ Set.Ioo a b, HasDerivAt (realForm c V U S θ) (1 / (t ^ 2 + 1)) t := by
  obtain ⟨rc, o, h, c, hc, rs, hr, -, -, hroots, -⟩ := e2_run
  obtain ⟨a, b, h1, h2, h3, -, -, -, -, V, U, S, θ, -, -, -, -, -, hθ, hd⟩ :=
    realForm_nonvacuous _ rc o h c hc hr (r := 0) (e2_cond 0) one_pos
  refine ⟨rc, o, h, c, hc, hr, by simp [hroots], a, b, V, U, S, θ, h1, h2, by linarith, hθ,
    fun t ht => ?_⟩
  convert hd t ht using 1
  simp [realValAt, e2, sq]

end Risch.Analytic.KernelA6b

#print axioms Risch.Analytic.KernelA6b.path_atan
#print axioms Risch.Analytic.KernelA6b.jump_arg_fails
#print axioms Risch.Analytic.KernelA6b.structPointArg_false
#print axioms Risch.Analytic.KernelA6b.path_real_roots
#print axioms Risch.Analytic.KernelA6b.path_atan_nv
```
