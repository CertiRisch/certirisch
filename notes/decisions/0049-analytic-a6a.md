# ADR 0049: the analytic model, stage A6a (gluing the run's per-point maps on real intervals: coherence, discreteness of the excluded points, non-vacuity, branch independence at a point; `integrateC` at every point)

- **Status:** **signed off by the lead (2026-11-21) as draft v2.**
  - v1 (`e2be8c21`) was reviewed (`notes/reviews/2026-11-21-adr49.md`): one Medium (M-1), five Lows
    and nits.
  - v2 resolves each as the lead's brief directs (under "Draft v2"). The lead's answers to Q1–Q4
    (as recommended) are recorded under "Decisions for the lead".
  - Next: the build, A6a-b. It stops for trust-base sign-off before the gate.
- **Number:** reserved in `RESERVED.md` on `main` (rule 14b): commit `d130ce5a` on `adr49-a6a`, merged
  docs-only at `25522a9a`.
- **From:**
  - the A6 scoping report (`~/scratch/a6-scope/REPORT.md`, 2026-11-21) and its prototype
    `Glue.lean`, which this draft extends;
  - the lead's decisions on it (2026-11-21, under Brief);
  - ADR 0042 (A5a), whose excluded points, their discreteness, the existence of non-excluded
    points (review M-1(c)) and branch independence (decision 5) are assigned to A6.
- **Session:** the A6 scoping session; branch `adr49-a6a` (worktree `~/scratch/wt-a6a`).
- **Lean draft (v2):** `~/scratch/a6a/lean/DraftA6a.lean`, `TestsA6a.lean` and `KernelA6a.lean`
  (Appendix A, verbatim; copies in `notes/research/analytic-model/adr49/`; v1 is in git at
  `e2be8c21`).
  - Compiled in `~/scratch/wt-a6a`, at `main` `3aaa5330`, with `.lake/build` copied from
    `~/scratch/wt-a5b-build`. Its `Risch/Analytic/{Germ,Branch,Antideriv,Complex,Real}.lean` and
    `Risch/Tower/Uniqueness.lean` are identical to `main`'s.
  - **The draft has no `sorry`.** Every statement is proved, with standard axioms only.

## Brief

> Decisions: (1) the real form G_ℝ is the headline, glued germs its foundation; (2) non-real
> root pairs via the implicit continuous argument (explicit Rioboo forms: an optional later ADR);
> (3) ev x = X as an added clause in the routed bridges, approved in principle, formally signed
> off with A6d's review; (4) crossing folded into A6d. Next: draft A6a as an ADR (reserve the
> number, rule 14b): gluing, discreteness, non-vacuity, branch independence at a point, and the
> integrateC corollary, building on lean/Glue.lean, with the negative controls the report lists
> added first (rule 9). Calibrated estimate; full checklist (--strict-listings); stop for my
> review brief. Remove ~/scratch/wt-a6-scope when you no longer need it.

(`~/scratch/wt-a6-scope` was removed: its build moved to `~/scratch/wt-a6a`.)

## Summary

**What is missing today.** A5a (ADR 0042) is pointwise: at each `z₀`, the run's map `φ_{z₀}` into
the germ field `M z₀` and chosen local branches make the certificate an antiderivative germ. Each
point has its own `φ_{z₀}`, and "no lemma relates `φ_r uᵢ` across `r`" (review 42, M-1(c)). So
three claims stayed argued only:
- that the excluded points (no local logarithm of a log argument or a root-sum term) are discrete;
- that non-excluded points exist for each answer;
- that branch choices change the antiderivative only by periods.

A6a proves all three on real intervals, and is the foundation of A6b's real form `G_ℝ` (decision 1).

1. **D-C `CohF I p` (new definition, for sign-off): coherence.** A family of germs `p s hs ∈ M s`,
   one at each point `s` of `I ⊆ ℝ`, is coherent on `I` if, near each `r ∈ I`, the germs at the
   points of `I`, **`r` itself included**, are those of **one** function. That function is then
   meromorphic at `r`.
   - v2 drops v1's conjunct `MeromorphicAt A r`, which follows (review L-1).
   - The full neighbourhood `𝓝 r`, not `𝓝[≠] r`, matters: the punctured form accepts an isolated
     wrong germ (review M-1, `not_coh_iso`).
   - Closure lemmas: constants, `+`, `·`, `−`, `⁻¹`, powers, finite sums. The inverse needs the
     new `mk_inv'`: the library's `mk_inv` asks for analytic and nonzero, `mk_inv'` only
     meromorphic.
2. **A6-G (gluing).**
   - `coherent_of_gens`: a family of ring homs `φ s : Lvl n →+* M s` on `I` that reads every
     generator `x, t₁, …, tₙ` as the germ of a **fixed** function `g i` reads every element
     coherently. The proof is a subfield argument with the library's `Lvl.mem_of_gens`.
   - `run_gens`: the run's own maps qualify. At every real `r` with ADR 0026's conditions, every
     `φ` with `IsRep` in `cSDom r` reads generator `i` as the germ of one function:
     `g 0 = id`, and `g i = cval (toK sub)` for the subterm whose visited value is `tᵢ` (the
     library's `GenInv`). `run_coherent` combines the two.
   - `rootArg_coherent`: root-sum terms `S_rs(α)` are coherent too, as polynomials in `α` with
     coherent coefficients.
3. **A6-Z (discreteness).**
   - `branch_codiscrete`: for a coherent family, nonzero on the open `I`, the points with a local
     logarithm form a set in Mathlib's `codiscreteWithin I`. The excluded points are therefore
     discrete and closed in `I`.
   - `run_branches_codiscrete`: this holds for every log argument and every root-sum term of a
     checked certificate, for any family of the run's maps on an open `I` where ADR 0026's
     conditions hold. Nonvanishing comes from A5a's `logArg_ne_zero` and `rootArg_ne_zero`.
4. **A6-NV (non-vacuity, ADR 0042's M-1(c)).**
   - `run_branches_exist`: near every `r ∈ I`, in every punctured neighbourhood, there are points
     where `LogBranches` and `RootBranches` are met.
   - `integral_germ_real_nonvacuous`: **if `integrateExpr e` answers `integral` and ADR 0026's
     conditions hold at one real `r`, then at every point `s ≠ r` of a punctured neighbourhood of
     `r`, every hypothesis of A5a-R holds**: the conditions, the run's map in `cSDom s`, and
     branches. So does its **whole** conclusion: `(antiGerm …)′` is the germ of `cval (toK e)`,
     which is the real integrand `t ↦ realValAt t e` on `ℝ` near `s` (v2, review L-5). The proof uses
     `conditions_eventually` (the conditions are open) and chooses the run's maps on the open
     interior of the conditions' set.
5. **A6-B (branch independence at a point; ADR 0042's decision 5).**
   - **D-Π `periods c` (new definition, for sign-off):** the subgroup of `ℂ` generated by
     `2πi·cᵢ` and `2πi·α`. It is **an upper bound**, exact when the certificate's arguments are
     distinct. A certificate that repeats an argument reaches less (v2, review L-3). It is to be
     tightened before A6c.
   - `antiGerm_sub_mem_periods`: for one map `φ`, two branch choices give antiderivative germs
     whose difference is a constant in `periods c`.
   - `sub_antiGerm_const`: any germ with the same derivative differs from the certificate's by a
     constant.
6. **A6-C (`integrateC` at every point).** `integrateC_hasDerivAt_all`: an `integral` answer gives
   `HasDerivAt (realValAt · G) (realValAt r e) r` at **every** real `r` where `e`'s and `G`'s
   conditions hold, not only within `2^{-p}` of the sample point (A2-H). The proof is A2-H's with
   the certified interval replaced by the hypothesis.
7. **Negative controls (rule 9), written first, as the brief asks:**
   - `not_coh_jump`: a family whose germs jump at `0` is not coherent. D-C is not vacuous, and
     A6-G's "fixed `g`" hypothesis matters.
   - `excluded_meets_I`: a **checked** certificate (the run's on `x`, plus the cancelling pair
     `log x − log x`) has an excluded point at `0 ∈ I = ℝ`, though the integrand is analytic
     there. A6-Z's set can be a proper subset of `I`, and crossing such points (A6d, decision 4)
     is a real task.
   - `one_not_mem_periods`: the periods of `∫ 1/x`'s certificate are `2πiℤ`, not every constant.
   - `integrateC_zero_fails`: at `0`, where the conditions fail, A6-C's conclusion is false.
   - (v2, review M-1) `not_coh_iso`: the germ `1` at `0` and `0` elsewhere passes the punctured
     form of D-C (`iso_punct`) but is not coherent. This is the reviewer's counterexample.
   - (v2, review L-2) `k1_false`, `k1_mutant_false`: `integrateC 1 (exp (log x)) 2` answers
     `integral` (kernel). At `−1` the integrand's conditions hold and `G`'s fail, and the
     conclusion is false there. So A6-C needs `G`'s conditions. This is the reviewer's
     counterexample.
8. **Honest controls and path tests:**
   - `coh_X`;
   - `branch_change_nonzero`: the period `2πi` is actually reached on `∫ 1/x` at `1`;
   - `path_inv_x_a6`: the run on `1/x`, on `I = (0, ∞)`, through A6-Z and A6-NV; the log-term
     branch;
   - `path_atan_a6`: the run on `1/(x² + 1)`, on `I = ℝ`; the root-sum branch; kernel file;
   - `path_integrateC_far`: A6-C at `r = 100`, outside every certified interval around `2`.

**No answer changes** (rule 14). A6a adds meanings to existing answers. It changes no
signed-off definition or statement, and no run.

## Decisions for the lead

1. **A6a-Q1, the shape of the family (recommended: a family on `I` only, as drafted).** The maps
   are `φ : ∀ s, s ∈ I → (Lvl n →+* M s)`, and D-C quantifies over `s ∈ I`.
   - The alternative, a family on all of `ℝ`, needs a ring hom `Lvl n →+* M s` at points where
     `e` may be undefined. None is available without a transcendence-degree argument.
   - The scoping prototype used total families. The first draft hit this when building one for
     `integral_germ_real_nonvacuous` (Commands run, item 3).
2. **A6a-Q2, the excluded set's form (recommended: `codiscreteWithin I`, as drafted).** It is
   Mathlib's notion of "discrete and closed in `I`", so A6b and A6d can use Mathlib's lemmas on
   it. The punctured-neighbourhood form (`branch_eventually`) is kept as the lemma behind it.
3. **A6a-Q3, non-vacuity from one point (recommended: as drafted).**
   `integral_germ_real_nonvacuous` needs only ADR 0026's conditions at one real `r`, not an
   interval. That is ADR 0042's M-1(c) in the form it was argued: "the excluded set is discrete,
   so such points exist".
   - Answers with **no** such real point (e.g. `log(−(x² + 1))`) stay A4-NG's, as in ADR 0042.
4. **A6a-Q4, A6-C's scope (recommended: the corollary as drafted, no new definition).**
   - It strengthens A2-H's conclusion to every point where the conditions hold. A2-H itself is
     unchanged.
   - `corpus/CONST_RESULTS.md`'s wording ("e = G′ wherever G's conditions hold") then has a
     real-function reading. Changing that file is out of scope (rule 6).

**The lead's answers (2026-11-21, verbatim):** "Answers: Q1–Q4 as you recommend (the map family on I
only; codiscreteWithin I; non-vacuity from one real point; the integrateC corollary as drafted, A2-H
and CONST_RESULTS.md unchanged). Add the root-sum branch-independence test at the build. The review
is starting."

Recorded:
- **Q1–Q4:** as recommended; no draft text changes.
- **At the build (A6a-b): a root-sum test of A6-B.** On the run for `1/(x² + 1)` (ADR 0042's
  `e2_run`, in `Test/Kernel/`), two branch choices of `log(x + 2α)` at `0` differ by a nonzero
  element of `periods`. This closes item 8's note on mutant B2 (A6-B had no root-sum test).

## Draft v2 (the review of `e2be8c21`, 2026-11-21)

The lead signed off with these resolutions (brief verbatim in the review note):

| finding | resolution |
|---|---|
| M-1 (C3 not equivalent; D-C's pointwise clause untested) | The reviewer's counterexample, as a permanent control: `iso`, `iso_punct` and `not_coh_iso` (the reviewer's proofs, with L-1's dropped conjunct). Item 8's C3 paragraph is corrected: not equivalent, caught by meaning at `not_coh_iso`. A failure-site row "coherence ignores the germ at the point itself" is added. |
| L-1 (D-C's `MeromorphicAt A r` redundant; C2 equivalent) | The conjunct is dropped. D-C's docstring says meromorphy at `r` follows (`s = r`). The proofs take it from `eA.self_of_nhds` where needed (`branch_eventually`, `not_coh_jump`). v1's C2 is gone with its conjunct. The new C2 (`AnalyticAt` in place of `MeromorphicAt`) is a different, stronger requirement. |
| L-2 (K1 caught by argument only) | The reviewer's `k1_run` (kernel), `k1_false` and `k1_mutant_false`, as permanent controls. `integrateC_zero_fails`' docstring is corrected: it uses the integrand's condition and does not separate `G`'s. |
| L-3 (D-Π over-approximates on repeated arguments) | Documented in D-Π's docstring, the Summary, the Definitions table and a degenerate row: an upper bound, exact for distinct arguments, with `excluded_meets_I`'s `log x − log x` as the example. To be tightened before A6c. |
| L-4 (three failure-site rows cite a lemma that does not exclude their failure) | Those rows now cite their controls (`not_coh_jump`, `not_coh_iso`, `excluded_meets_I`, `one_not_mem_periods`, `k1_false`) as the excluders. `check_failure_sites.py` reads one `--draft` file, so item 7 runs it on the draft and both test files concatenated (`AllK.lean`), where the controls are declared theorems. |
| L-5 (A6-NVR drops the real-integrand clause) | Added to `integral_germ_real_nonvacuous`'s conclusion, and read by both path tests. New mutant N3 drops it. |
| Nits | The kernel file's line count is corrected. "Arbitrarily near" becomes "every point of a punctured neighbourhood". `run_gens`' docstring notes that the `IsRep` map is unique (`ringHom_eq_of_adjoin`, `Lvl.adjoin_gens`). |
| (the lead) at the build | The root-sum A6-B test: on `1/(x² + 1)`, two branch choices of `log(x + 2α)` whose difference is the period `−π` (A6a-b). |

**Every definition and statement change in v2:**
- D-C loses a redundant conjunct (L-1);
- A6-NVR's conclusion gains a conjunct (L-5);
- D-Π's docstring is extended (L-3).

No other statement changed. New tests: `iso`, `iso_punct`, `not_coh_iso`, `k1_run`, `k1_false`,
`k1_mutant_false`.

## Context

- `M z₀`, `mk`, `mk_eq_mk`, `mk_inv`, `constants`, `X` (`Risch/Analytic/Germ.lean`, ADR 0037).
- `AnG`, `anSub`, `expAn`, `expAn_add`, `expAn_ne_zero`, `expAn_eq_one_iff`, `cSDom`, `kbridge`
  (`Risch/Analytic/Branch.lean`, ADRs 0040–0041).
- `LogBranches`, `RootBranches`, `antiGerm`, `rootArg`, `rootsC`, `branch_exists_iff`,
  `integral_germ_real`, `real_principal_hyps`, `cval_toK_real`, `realLocal_sub`, `logArg_ne_zero`,
  `rootArg_ne_zero` (`Risch/Analytic/Antideriv.lean`, ADR 0042).
- `Lvl.mem_of_gens`, `Lvl.gens_zero` (`Risch/Tower/Uniqueness.lean`, `Risch/Build/EndToEnd.lean`);
  `GenInv`, `PosInv`, `walk_induction'`, `repOf_ok` (`Risch/Build/`).
- `hasDerivAt_of_formal`, `integrateC_sound`, `realLocal_of_conditions`
  (`Risch/Analytic/Real.lean`, `Risch/Const/Sound.lean`).
- Mathlib, each `#check`ed on the pin (A6 scoping report §6, and this draft's compile):
  - the filter lemmas: `codiscreteWithin`, `mem_codiscreteWithin`,
    `Filter.disjoint_principal_right`, `eventually_all_finite`, `eventually_nhdsWithin_iff`,
    `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`;
  - `MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero`, `MeromorphicAt.eventually_analyticAt`;
  - `Polynomial.eval_eq_sum_range'`, `Polynomial.natDegree_map_le`,
    `AddSubgroup.mem_closure_singleton`, `AddSubgroup.mem_map`;
  - `Real.continuousAt_log_iff`.

## Scope

- **In:** D-C, D-Π; A6-G, A6-Z, A6-NV, A6-B, A6-C; the negative controls and path tests above.
- **Out:**
  - A6b, the real form `G_ℝ` on intervals free of excluded points (decision 1);
  - A6d, crossing (decision 4), the trig route and `ev x = X` (decision 3);
  - A6e, the algebraic routes;
  - the optional Rioboo ADR (decision 2);
  - A4-NG, answers with no real point where ADR 0026's conditions hold;
  - off-real (complex-domain) gluing.
  - A6a is stated for `integrateExpr`'s `integral` answers (A5a) and `integrateC` (A2) only.

## Definitions for sign-off (Lean text: Appendix A)

| id | Lean | what |
|---|---|---|
| **D-C** (v2) | `CohF (I : Set ℝ) (p : ∀ s : ℝ, s ∈ I → M (s : ℂ)) : Prop` | `∀ r ∈ I, ∃ A, ∀ᶠ s in 𝓝 r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk s A h` (the full neighbourhood, `r` included) |
| **D-Π** | `periods (c : TowerIntegralCert T f) : AddSubgroup ℂ` | `AddSubgroup.closure ({2πi·cᵢ} ∪ {2πi·α : α ∈ rootsC rs, rs ∈ c.roots})`; an upper bound, exact for distinct arguments (v2, L-3) |

`cohSub` (the coherent elements as a `Subfield`) is a proof device, not a meaning.

**Sanity tests** (rule: a test that fails if the definition were vacuous or trivial):
- D-C: `coh_X` (holds for `X`).
- D-C: `not_coh_jump` (fails for a jump; false if D-C were trivial). Mutant C1, D-C with `A` chosen
  per point, is caught by `not_coh_jump`.
- D-C (v2, M-1): `not_coh_iso` (fails for an isolated wrong germ; false if D-C were the punctured
  form, mutant C3).
- D-Π: `branch_change_nonzero` (`2πi ∈ periods`, reached by an actual branch change);
  `one_not_mem_periods` (`1 ∉ periods`; false if D-Π were `⊤`, mutant B3).

## Statements for sign-off (Appendix A)

| id | Lean | statement (short) |
|---|---|---|
| A6-I | `mk_inv'` | `(mk z₀ A h)⁻¹ = mk z₀ A⁻¹ h.inv` for every meromorphic `A` |
| A6-G | `coherent_of_gens` | generators read on `I` as germs of fixed analytic `g i` → every `a` coherent |
| A6-G′ | `run_gens` | for an `ok` representation: fixed `g` reading the generators for every `r` with ADR 0026's conditions and every `IsRep` map in `cSDom r` |
| A6-G″ | `run_coherent` | the run's maps on `I` (conditions throughout, `IsRep` in `cSDom s`) read every element coherently |
| A6-G‴ | `rootArg_coherent` | coherent maps → coherent root-sum terms |
| A6-Z | `branch_eventually`, `branch_codiscrete` | coherent, nonzero on open `I` → branches on a punctured neighbourhood of each `r`; the branch set `∈ codiscreteWithin I` |
| A6-ZR | `run_branches_codiscrete` | for a checked certificate, every log argument's and root-sum term's branch set `∈ codiscreteWithin I` |
| A6-NV | `run_branches_exist` | near each `r ∈ I` (punctured): `s ∈ I` with `LogBranches` and `RootBranches` met |
| A6-O | `conditions_eventually` | ADR 0026's conditions at `r` hold near `r` |
| **A6-NVR** (v2) | `integral_germ_real_nonvacuous` | `integrateExpr`'s `integral`, conditions at one real `r` → at every point of a punctured neighbourhood of `r`: the conditions, the run's map, branches, and A5a-R's whole conclusion, the real-integrand clause included (L-5) |
| A6-B0 | `log_sub_log` | two local logarithms of one germ differ by `2πik` |
| **A6-B** | `antiGerm_sub_mem_periods` | same `φ`, two branch choices → the difference is `algebraMap p`, `p ∈ periods c` |
| A6-B′ | `sub_antiGerm_const` | same derivative → differs by a constant |
| **A6-C** | `integrateC_hasDerivAt_all` | `integrateC`'s `integral` → `HasDerivAt (realValAt · G) (realValAt r e) r` at every `r` with `e`'s and `G`'s conditions |

Helpers (proved): `tendsto_ofReal_punct`, `CohF.const/add/mul/neg/inv/pow/sum`, `sub_eval_real`,
`subterms_child`, `cond_shape`.

## Stages, estimates, stop triggers

Estimates are in Lean lines including tests. **Calibration (as ADRs 0040–0042):** composition
proofs cost about 2× a first guess, applied to the "comp." rows.

**This draft's actuals against the scoping report's estimate:**

| item | report (calibrated) | draft v1 | note |
|---|---|---|---|
| A6a library and tests | 235 done + 400–700 = 635–935 | v1: draft 563 + tests 316 + kernel test 91 = 970 (879 without the kernel file; v1 wrongly said 113 and 992, review nit). v2: 575 + 410 + 92 = 1077 | the library came to 563 against the prototype's 235 (2.4×). The kernel path test was not in the report's estimate. v2's additions are the review's controls (M-1, L-2). |
| statement check and script | 400–600 | — (at the build) | |

So the calibration held for the library and tests together. The composition again cost about 2×
the prototype, and the controls (rule 9, 4 theorems) cost about 150 lines.

| stage | content | done in the draft | first guess | calibrated |
|---|---|---|---|---|
| **A6a-b (build)** | port to `Risch/Analytic/Glue.lean` (one new module, imported from `Risch.lean`); tests `Test/Adr49.lean` (narrow import) and `Test/Kernel/Adr49*.lean`; the root-sum A6-B test (`−π` on `1/(x² + 1)`, the lead's brief); statement check `Test/Adr49Statements.lean` and `scripts/test_adr49_statements.py`; lemma-map rows; mutation spec re-targeted at the library (harness rule 10); `fullsuite.sh`/`ci.yml` lines (item 14); `TIMED`/`RSS_MB` rows for the kernel files | everything but the root-sum test, the statement check and its script | 450–650 new | **450–700** (as ADR 0042's 483 lines for 13 statements; here 13 statements and 2 definitions; plus the root-sum test, 40–80 by the review) |
| A6b | the real form `G_ℝ` on intervals free of excluded points (decision 1), with non-real pairs by an implicit continuous argument (decision 2) | — | 300–500 (comp.) | 600–1,000, plus a statement check 400–600 |
| A6d | the trig route, crossing (decision 4), `ev x = X` in the routed bridges (decision 3) | — | 500–900 (comp.) | 1,000–1,800 |
| A6e | the algebraic routes | — | 400–800 (comp.) | 800–1,600 |

Timebox for A6a-b: 1 day. Past it, stop and report.

Stop triggers:
- **A6a-S1:** the port needs a change to a signed-off definition or statement (ADR 0037's D-G,
  ADR 0041's `ExpDomain`/`kbridge`, ADR 0042's D-B/D-A or A5a-R).
- **A6a-S2:** D-C or D-Π must change at build.
- **A6a-S3:** a test file over `run_tests.py`'s limits.
  - v1: the draft and the non-kernel tests compiled together in 18.08 s and 5.14 GB, under the
    6,144 MB parallel cap.
  - v2 adds the kernel run `k1_run`: 44.48 s and 9.13 GB. At the build, `k1_run`'s control goes
    to `Test/Kernel/` unless the narrow-import measurement is under the cap.
  - The kernel file needs the sequential phase, as ADR 0042's `Adr42Atan` (7.7 GB).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| statement | input | kind |
|---|---|---|
| A6-NVR, path tests | `e` | problem data |
| A6-NVR, path tests | `rc`, `o`, `h`, `c`, `hc` | the run's outputs, fixed by `hr : integrateExpr e = …` (computed from `e`) |
| A6-ZR, A6-NV, A6-G″ | `o`, `h` | the run's representation (`repOf e rc = .ok o`) |
| A6-ZR, A6-NV | `c`, `hc` | any checked certificate (a witness); the statements hold for every one that passes `checkTowerIntegral` (e.g. `excluded_meets_I`'s, with a cancelling pair) |
| A6-ZR, A6-NV, A6-G″ | `I`, `hI`, `hcond` | the interval: a free variable, with stated conditions (open; ADR 0026's conditions throughout) |
| A6-ZR, A6-NV, A6-G″ | `φ`, `hφ` | **every** family of the run's maps on `I` (universally quantified), each `IsRep` in `cSDom s`: the principal structure at each point, so no branch of the integrand is chosen by a producer |
| A6-NVR | `r`, `hcond` | the point; `φ`, `ℓ`, `ρ` are existential in the conclusion and constructed by the proof (the run's maps from `integral_germ_real`, branches from `branch_exists_iff`) |
| A6-B | `φ`, `ℓ`, `ℓ'`, `ρ`, `ρ'` | any map and any two branch choices (universally quantified, stated conditions `LogBranches`, `RootBranches`) |
| A6-C | `e`, `G`, `x₀`, the answer, `r` | `G` is the user's candidate, checked by the run (ADR 0026); `r` is free, with stated conditions |
| A6-G, A6-Z (abstract) | `φ`, `g`, `p` | any family; `g` and `hg` are stated conditions (for the run, `run_gens` computes `g` from `e`) |

No sub-problem is chosen. The cited arguments `uᵢ` and `S_rs(α)` are the certificate's.
`g` is computed from the run's subterms (`GenInv`), and `periods` from `c`.

### 2. Degenerate settings

| setting | outcome | evidence |
|---|---|---|
| characteristic `p`, zero derivation | not applicable (`M z₀`, ADR 0037) | — |
| `I = ∅` | every `codiscreteWithin ∅` statement is trivially true; A6-NVR takes no `I` | statements |
| `I` not open | A6-G holds for any `I` (it quantifies over `s ∈ I`); A6-Z and A6-NV assume `IsOpen I` (needed: at a boundary point the punctured neighbourhood leaves `I`) | statements; mutant Z1 removes a different hypothesis |
| a family that is `0` (no branches anywhere) | excluded by `hne`; without it A6-Z is false | mutant Z1 |
| a family whose germs jump | not coherent | `not_coh_jump` (proved); mutant C1 |
| a family with one isolated wrong germ (v2, review M-1) | not coherent; the punctured form would accept it | `not_coh_iso`, `iso_punct` (proved); mutant C3 |
| a certificate repeating a log argument (v2, review L-3) | A6-B holds; `periods` is larger than the differences reached (`log x − log x`: all equal, `periods = 2πiℤ`) | D-Π's docstring; `excluded_meets_I`'s certificate |
| `G`'s conditions fail where `e`'s hold (v2, review L-2) | A6-C does not apply, and its conclusion can be false | `k1_false`, `k1_mutant_false` (proved, kernel run) |
| generator functions that depend on the point | A6-G does not apply; such families can be incoherent | mutant G1; `not_coh_jump` |
| maps in structures other than `cSDom s` (the per-`(L, D)` case, review 42 L-3) | `run_gens` and A6-G″ assume `cSDom s`; with other branches the generator functions can differ by `2πik` between points | mutant R2 (by meaning; argued) |
| a checked certificate with a cancelling pair (S14′ admits vacuous terms) | excluded points inside `I` where the integrand is analytic | `excluded_meets_I` (proved, kernel run on `x`) |
| no log term, no root sum | `run_branches_*` vacuous; `periods = ⊥`; A6-B says the two germs are equal | `periods` (closure of `∅`) |
| a log argument or root-sum term `0` | impossible (A5a's `logArg_ne_zero`, `rootArg_ne_zero`) | used in `run_branches_codiscrete` |
| an answer with no real point where the conditions hold (`log(−(x² + 1))`) | A6-NVR's hypothesis is unsatisfiable; A4-NG's | ADR 0042's `negq` tests |
| a point where the conditions fail (`r = 0` for `1/x` and `log x`) | outside every `I`; A6-C's conclusion is false there | `integrateC_zero_fails` (proved) |
| `I = ℝ` with conditions everywhere | covered | `excluded_meets_I`, `path_atan_a6` |
| two branch choices that agree | difference `0 ∈ periods` | `antiGerm_sub_mem_periods` with `ℓ = ℓ'` |
| inputs beyond the call site | the abstract lemmas hold for every family, tested on non-run families | `coh_X`, `not_coh_jump` |

### 3. Honest-input controls

A6a has no reject exit. Each negative control has an honest twin on the same data:
- `not_coh_jump` ↔ `coh_X`;
- `excluded_meets_I` (an excluded point at `0`) ↔ `path_inv_x_a6`'s second conjunct (every point
  of `(0, ∞)` has a branch for the run's own certificate on `1/x`);
- `one_not_mem_periods` ↔ `branch_change_nonzero` (the same certificate: `2πi` is a period and is
  reached);
- `integrateC_zero_fails` ↔ `path_integrateC_far` (the same run, at `0` and at `100`);
- (v2) `not_coh_iso` ↔ `coh_X` and `iso_punct` (the same `iso` passes the punctured form);
- (v2) `k1_false` ↔ `path_integrateC_far` (`k1_run` answers `integral`, as `nv3_log` does; at `−1`
  `G`'s condition fails).

### 4. No unstated signatures

Every statement is a Lean `theorem` in the draft (Statements). The helpers are proved.

### 5. Path coverage

An `integral` answer of `integrateExpr` flows through:
- the run (`hr`);
- A5a-R (`integral_germ_real`: the run's maps at each point);
- `conditions_eventually` (an open interval);
- `run_gens` (`GenInv`, `sub_eval_real`) and `coherent_of_gens`;
- for log terms, `branch_eventually` on the log arguments; for root sums, `rootArg_coherent`;
- `run_branches_exist`, then back through A5a-R's conclusion.

**Both branches have an end-to-end test with the run computed by the kernel** (nothing
hand-supplied):
- `path_inv_x_a6`: the log-term branch, `1/x` on `(0, ∞)`;
- `path_atan_a6`: the root-sum branch, `1/(x² + 1)` on `ℝ`, in `KernelA6a.lean`.

A6-C's path test is `path_integrateC_far`, through ADR 0037's kernel run `nv3_log`.

### 6. Stand-ins

None. Every path test takes the run's answer from the kernel (`inv_x_log1`, `e2_atan`, `nv3_log`,
`ctlPair_ok`).

### 7. Failure-site table

v2 (review L-4): a row whose failure is excluded by a test control cites that control.
`check_failure_sites.py` reads one `--draft` file, so it runs on the draft and both test files
concatenated (`AllK.lean`), in which the controls are declared theorems. The rows whose excluders
are only controls are marked "(control)".

| failure site | excluded by |
|---|---|
| the run's maps at different points read a tower element as unrelated germs (no gluing) | `run_coherent`, `coherent_of_gens`, `run_gens` |
| a generator's reading depends on the point (a branch of the integrand changing between points) | `run_gens`, `sub_eval_real` |
| coherence is vacuous (holds for every family) (control) | `not_coh_jump`, `not_coh_iso` |
| coherence ignores the germ at the point itself (v2, review M-1) (control) | `not_coh_iso`, `iso_punct` |
| the inverse of a meromorphic germ is not the germ of the inverse (the subfield argument fails) | `mk_inv'` |
| root-sum terms are not coherent | `rootArg_coherent` |
| the excluded set is not discrete (accumulates in `I`) | `branch_eventually`, `branch_codiscrete`, `run_branches_codiscrete` |
| the excluded set is claimed empty (no crossing needed) (control) | `excluded_meets_I` |
| no non-excluded point exists for an answer with a real point where the conditions hold (item 10) | `integral_germ_real_nonvacuous`, `run_branches_exist`, `conditions_eventually` |
| no realization of the family exists (item 10) | `integral_germ_real_nonvacuous`, `integral_germ_real` |
| an answer with no such real point | `integral_germ_real_nonvacuous` (its hypothesis; the general case is A4-NG's) |
| the non-vacuity result does not reach the real integrand (v2, review L-5) | `integral_germ_real_nonvacuous`, `path_inv_x_a6`, `path_atan_a6` |
| two branch choices give antiderivatives differing by an arbitrary function | `antiGerm_sub_mem_periods`, `log_sub_log` |
| two antiderivative germs differ by more than a constant | `sub_antiGerm_const` |
| the periods are everything (A6-B vacuous) (control) | `one_not_mem_periods`, `branch_change_nonzero` |
| the periods overstate the reachable differences when a certificate repeats an argument (v2, review L-3) | `periods` (documented as an upper bound, exact for distinct arguments; tightened before A6c), `antiGerm_sub_mem_periods` |
| `integrateC`'s answer is used where `G`'s conditions fail (v2, review L-2) (control) | `k1_false`, `k1_mutant_false` |
| `integrateC`'s answer is used where the integrand's conditions fail (control) | `integrateC_zero_fails` |
| `integrateC`'s answer holds only on the certified interval | `integrateC_hasDerivAt_all`, `path_integrateC_far` |

`python3 scripts/check_failure_sites.py notes/decisions/0049-analytic-a6a.md --section "7. Failure-site table" --draft ~/scratch/a6a/lean/AllK.lean` (from `~/scratch/wt-a6a`; v1's run on the draft alone passed with 15 rows):

```
ok   row the run's maps at different points read a tower element as unrelated germs (no gluing): run_coherent, coherent_of_gens, run_gens
ok   row a generator's reading depends on the point (a branch of the integrand changing between points): run_gens, sub_eval_real
ok   row coherence is vacuous (holds for every family) (control): not_coh_jump, not_coh_iso
ok   row coherence ignores the germ at the point itself (v2, review M-1) (control): not_coh_iso, iso_punct
ok   row the inverse of a meromorphic germ is not the germ of the inverse (the subfield argument fails): mk_inv'
ok   row root-sum terms are not coherent: rootArg_coherent
ok   row the excluded set is not discrete (accumulates in `I`): branch_eventually, branch_codiscrete, run_branches_codiscrete
ok   row the excluded set is claimed empty (no crossing needed) (control): excluded_meets_I
ok   row no non-excluded point exists for an answer with a real point where the conditions hold (item 10): integral_germ_real_nonvacuous, run_branches_exist, conditions_eventually
ok   row no realization of the family exists (item 10): integral_germ_real_nonvacuous, integral_germ_real
ok   row an answer with no such real point: integral_germ_real_nonvacuous
ok   row the non-vacuity result does not reach the real integrand (v2, review L-5): integral_germ_real_nonvacuous, path_inv_x_a6, path_atan_a6
ok   row two branch choices give antiderivatives differing by an arbitrary function: antiGerm_sub_mem_periods, log_sub_log
ok   row two antiderivative germs differ by more than a constant: sub_antiGerm_const
ok   row the periods are everything (A6-B vacuous) (control): one_not_mem_periods, branch_change_nonzero
ok   row the periods overstate the reachable differences when a certificate repeats an argument (v2, review L-3): periods, antiGerm_sub_mem_periods
ok   row `integrateC`'s answer is used where `G`'s conditions fail (v2, review L-2) (control): k1_false, k1_mutant_false
ok   row `integrateC`'s answer is used where the integrand's conditions fail (control): integrateC_zero_fails
ok   row `integrateC`'s answer holds only on the certified interval: integrateC_hasDerivAt_all, path_integrateC_far
failure-site check passed (19 rows, draft /home/claude/scratch/a6a/lean/AllK.lean)
exit 0
```

### 8. Mutation table (the shared harness, `--strict-listings`)

The spec is `~/scratch/a6a/lean/mutants-a6a.json` (a copy is in the repo beside the draft).
- It holds the draft, `TestsA6a.lean` and `KernelA6a.lean`, and 17 `prop_mutants`.
  - v2's changes: C1 and C3 re-targeted at D-C's v2 text; v1's C2 removed with its conjunct
    (L-1); a new C2 (`AnalyticAt` in place of `MeromorphicAt`); N2 re-targeted; a new N3 (L-5).
- There are no executable `mutants`, since the tests have no `#guard`; every test is a theorem.
- The harness is `main`'s `scripts/mutate_common.py` (unchanged since `3aaa5330`).
- The test files have no `import` line.
- The proofs-on table is the evidence. Its caveat (ADR 0037) applies: a compile failure is weaker
  evidence than a `#guard`. Each mutant's site is given below, by meaning or by proof shape.

Command (from `~/scratch/a6a/lean`, v2, with all three files): `nice -n 19 python3
~/scratch/wt-a6a/scripts/mutate_common.py mutants-a6a.json --root ~/scratch/wt-a6a
--strict-listings`. Output (`mut-v3.out`):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (94.2 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (97.3 s)
C1 CohF: the function A chosen per point s (quantifiers swapped: no coherence): 0 #guard failures, 12 other errors -> caught (proofs on)
C2 CohF with AnalyticAt in place of MeromorphicAt (v2: v1's C2 conjunct is gone, review L-1): 0 #guard failures, 13 other errors -> caught (proofs on)
C3 CohF on the punctured neighbourhood only (not equivalent: review M-1, not_coh_iso): 0 #guard failures, 6 other errors -> caught (proofs on)
G1 coherent_of_gens with generator functions depending on the point: 0 #guard failures, 2 other errors -> caught (proofs on)
R1 run_gens without ADR 0026's conditions at r: 0 #guard failures, 2 other errors -> caught (proofs on)
R2 run_coherent for maps in any structures (not cSDom s): the per-(L, D) case: 0 #guard failures, 3 other errors -> caught (proofs on)
Z1 branch_codiscrete without the nonvanishing hypothesis: 0 #guard failures, 2 other errors -> caught (proofs on)
Z2 run_branches_codiscrete: every point of I has branches (no exclusions): 0 #guard failures, 3 other errors -> caught (proofs on)
N1 run_branches_exist at r itself too (the full neighbourhood): 0 #guard failures, 2 other errors -> caught (proofs on)
N2 integral_germ_real_nonvacuous without A5a-R's conclusion: 0 #guard failures, 5 other errors -> caught (proofs on)
N3 integral_germ_real_nonvacuous without the real-integrand clause (v2, review L-5): 0 #guard failures, 3 other errors -> caught (proofs on)
E1 conditions_eventually for every t (not near r): 0 #guard failures, 2 other errors -> caught (proofs on)
B1 periods without the factor 2πi: 0 #guard failures, 4 other errors -> caught (proofs on)
B2 periods without the root sums' generators: 0 #guard failures, 13 other errors -> caught (proofs on)
B3 periods: every constant (the subgroup ⊤): 0 #guard failures, 16 other errors -> caught (proofs on)
B4 antiGerm_sub_mem_periods across two different maps φ, φ': 0 #guard failures, 1 other errors -> caught (proofs on)
K1 integrateC_hasDerivAt_all with only e's conditions (G's dropped): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 17 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
exit 0
```

**Two identical runs.** The file holds two runs. A first start, from a shell `&` that I believed had
died, ran alongside a second, deliberate start. Both wrote `mut-v3.out`. The file holds the
later-finishing run's full output (BASE 94.2 s), then the other run's `exit 0`. Both runs took
fresh per-mutant directories (harness rule 1), and the first run's output, read before it was
overwritten, had the same 17 verdicts and error counts (BASE 89.4 s).

v1's runs are `mut-v1.out` (draft and tests) and `mut-v2.out` (with the kernel file): 16 caught,
exit 0; the review reproduced `mut-v2.out` line by line.

**No survivor, so none is listed.** Sites from `mutsites/run.py` on the draft and `TestsA6a.lean`
(`mutsites/sites-v2.out`; v1's in `sites.out`), classified:

- **C1** (D-C with `A` chosen per point).
  - By meaning at `not_coh_jump` and `not_coh_iso`, which become false.
  - By meaning at `branch_eventually`, which needs one `A`.
  - Proof shape at the closure lemmas and `coh_X`.
- **C2** (v2: D-C with `AnalyticAt` in place of `MeromorphicAt`). By meaning at `CohF.inv` (the
  inverse of an analytic function with a zero is not analytic), and so at `coherent_of_gens`. Proof
  shape at `CohF.const`, `branch_eventually` and the controls.
  - **v1's C2** (without `MeromorphicAt A r`) is gone with the conjunct (review L-1). The review
    proved it equivalent (`cohF_iff_noMero`); v1 had wrongly classified it as caught by meaning.
- **C3** (D-C on `𝓝[≠] r`). **Not equivalent** (review M-1): v1's argument for equivalence was
  wrong, since the neighbourhood on which a punctured statement at `r'` holds may be smaller than
  `|r − r'|`.
  - Caught **by meaning at `not_coh_iso`**: under C3 `iso` is coherent (`iso_punct`), so the
    control is false.
  - Proof shape at `branch_eventually` and `not_coh_jump` (filter mismatches; both stay true under
    C3).
- **G1** (`coherent_of_gens` with point-dependent `g`). By meaning: false for jump families
  (`not_coh_jump`). Proof shape at `run_coherent`.
- **R1** (`run_gens` without the conditions). By meaning at `run_gens` (argued): without
  `RealLocal`, `cval (toK sub)` need not be analytic at `r`.
- **R2** (the run's maps in arbitrary structures). By meaning at `run_coherent` (argued: review 42's
  per-`(L, D)` case, readings shifted by `2πik` between points). Proof shape downstream.
- **Z1** (`branch_codiscrete` without `hne`). By meaning: the zero family has no branch anywhere.
- **Z2** (no exclusions). By meaning at `excluded_meets_I` and `path_inv_x_a6`. Proof shape at
  `run_branches_codiscrete`.
- **N1** (branches at `r` itself). By meaning at `run_branches_exist` (argued from
  `excluded_meets_I`'s `0`). Proof shape at `integral_germ_real_nonvacuous`.
- **N2**, **N3** (v2) (A6-NVR without A5a-R's conclusion; without the real-integrand clause). By
  meaning at `path_inv_x_a6` and `path_atan_a6`, which read the clause (L-5).
- **E1** (the conditions at every `t`). By meaning at `conditions_eventually` (`1/x` at `1` and at
  `0`).
- **B1** (periods without `2πi`). By meaning at `branch_change_nonzero` (`2πi ∉ ℤ`) and at
  `one_not_mem_periods` (`1 ∈ ℤ`).
- **B2** (periods without the root sums' generators). By meaning at `antiGerm_sub_mem_periods`'
  root part. Its test errors are proof shape (the `1/x` certificate has no root sum). The build's
  root-sum test (`−π` on `1/(x² + 1)`, the lead's brief) catches it by meaning.
- **B3** (periods `⊤`). By meaning at `one_not_mem_periods`.
- **B4** (A6-B across two maps). By meaning at `antiGerm_sub_mem_periods`.
- **K1** (A6-C with only `e`'s conditions). By meaning at `integrateC_hasDerivAt_all`, whose proof
  needs `G`'s conditions. The mutated statement is **proved false** (`k1_mutant_false`, review
  L-2).

**By proof shape only:** none in v2. (v1's C2 was, and v1's C3 was too, until M-1's control.)

### 9. Corpus reach

No reach claim: A6a adds meanings to existing answers and changes none. Its first reach is A6b's
(the scoping report §4: 101 of the 120 `integrateExpr` `integral` answers get an explicit real
form, and the other 19 an implicit argument).

### 10. Non-vacuity

| meaning | quantifies over | non-vacuity |
|---|---|---|
| A6-G″, A6-ZR, A6-NV | families of the run's maps on `I` | `integral_germ_real_nonvacuous` builds one on the interior of the conditions' set (from `integral_germ_real`); `path_inv_x_a6`, `path_atan_a6` instantiate the statements on the run's own answers |
| A6-NVR | answers with a real point where the conditions hold | the conclusion is existential and constructed; `path_inv_x_a6` at `1`, `path_atan_a6` at `0` |
| A6-B | two branch choices | `branch_change_nonzero` (two distinct choices, nonzero period) |
| A6-C | `integral` answers of `integrateC` | ADR 0037's NV3 (`nv3_log`); `path_integrateC_far` |
| D-C | families | `coh_X` (holds), `not_coh_jump`, `not_coh_iso` (fail) |

Each has a failure-site row ("no realization of the family exists", "no non-excluded point
exists").

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

- `not_coh_jump`: the jump family is a genuine family of germs, each a constant. It is near the
  honest constant family, and fails only at the jump.
- `excluded_meets_I`: the certificate passes `checkTowerIntegral` (kernel), for the run's own tower
  on `x`. The excluded point is a genuine zero of the argument `x`, where the integrand `x` is
  analytic. It is not the empty or a refused certificate.
- `one_not_mem_periods`: on the run's own certificate for `1/x`, whose periods are `2πiℤ`. `1` is
  a genuine constant, and `2πi` is reached (`branch_change_nonzero`).
- `integrateC_zero_fails`: the same run as the honest `path_integrateC_far`, at a point where the
  conditions fail; the conclusion is genuinely false there (`Real.log` is not continuous at `0`).
- (v2) `not_coh_iso`: `iso` is a genuine family of constant germs, and passes the punctured form at
  every point (`iso_punct`), so it is near the honest constant family. It fails D-C only at `0`.
- (v2) `k1_false`: on a kernel-checked `integral` answer (`k1_run`), at a point where the integrand's
  conditions hold. The conclusion is genuinely false there (`|t|′ = −1`).

### 13. Implementations of a level's questions

Not applicable: A6a implements no level's question.

### 14. Statement check in ci.yml

At the build (A6a-b): `scripts/test_adr49_statements.py` joins `ci.yml`'s statement step in the
same merge that adds it to `fullsuite.sh`. The script names no documentation path (the
`test_docs_only.sh` tripwire, CLAUDE.md rule 12).

## Commands run (2026-11-21)

1. `git worktree add ~/scratch/wt-a6a -b adr49-a6a origin/main` (`3aaa5330`), a symlink of
   `.lake/packages` to the shared checkout, and `.lake/build` moved from `~/scratch/wt-a6-scope`
   (copied there from `~/scratch/wt-a5b-build`). Then `git worktree remove ~/scratch/wt-a6-scope`.
2. The reservation: `RESERVED.md` row 0049, commit `d130ce5a`, pushed. Merged docs-only by
   `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/a6a/merge_res.sh`: fetch, a detached
   worktree, merge, `docs_only.sh origin/main HEAD` printed `docs-only`, push. Output:
   `25522a9a Merge adr49-a6a: reserve ADR 0049 (A6a). Docs only`.
3. The first draft, with total families (`φ : ∀ s : ℝ, …`). It needed a ring hom at every real
   point to build `integral_germ_real_nonvacuous`'s family; none is available off `I`. Its
   `conditions_eventually` (by `cases` and `simp`) took most of the run's 447.94 s. Both were
   replaced: families on `I` (decision Q1), and `cond_shape` with a `match`. The rewritten
   conditions lemma alone took 2.63 s.
4. `lake env lean` on `DraftA6a.lean ++ TestsA6a.lean` (`All.lean`), from `~/scratch/wt-a6a`:
   `18.08 s 5139208 KB`, no error, no warning. Every `#print axioms` line, 11 library and 7 test
   declarations, is `[propext, Classical.choice, Quot.sound]`.
5. `lake env lean` on `DraftA6a.lean ++ TestsA6a.lean ++ KernelA6a.lean` (`AllK.lean`): `59.10 s 7788816 KB`, no error; `path_atan_a6`'s axioms `[propext, Classical.choice, Quot.sound]`.
6. `python3 scripts/check_failure_sites.py` (item 7).
7. `nice -n 19 python3 ~/scratch/wt-a6a/scripts/mutate_common.py mutants-a6a.json --root
   ~/scratch/wt-a6a --strict-listings`, from `~/scratch/a6a/lean` (item 8).
8. **v2** (after the review):
   - `lake env lean` on `DraftA6a.lean ++ TestsA6a.lean` (`All.lean`): `44.48 s 9129016 KB`, then
     three warnings (two deprecated `if_neg`s and an unused binder, all in the copied probe code)
     fixed.
   - `lake env lean` on `AllK.lean` (with the kernel file): `94.30 s 9131060 KB`, no error, no
     warning. Every `#print axioms` line is `[propext, Classical.choice, Quot.sound]`, among them
     `not_coh_iso`, `k1_mutant_false` and `path_atan_a6`. `grep -c sorry` gives 0 for all three
     files.
   - Items 7 and 8 were re-run on v2, as shown there.

## Build log (A6a-b, 2026-11-21; branch `adr49-a6a-build`, worktree `~/scratch/wt-a6a-build`)

Started from `main` at `23345cf3` (this ADR signed off as v2 and landed docs-only), with `.lake/build` moved from `~/scratch/wt-a6a`. `lake build Risch`: `Build completed successfully (4835 jobs)`.

| step | commit | result |
|---|---|---|
| port | `27e14829` | `Risch/Analytic/Glue.lean` (580 lines): the draft v2, **body identical** (`diff` from `open Filter Topology` on prints nothing; only the module docstring's title and a sign-off paragraph changed), imported from `Risch.lean`. `lake build Risch` passed; `check_imports.py` passed (877 files); no `sorry`. Tests, each with a narrow import (`import Risch.Analytic.Glue`), every `#print axioms` line `[propext, Classical.choice, Quot.sound]`: `Test/Adr49.lean` (380 lines; 12.71 s, 5.15 GB, under the 6,144 MB parallel cap); `Test/Kernel/Adr49Atan.lean` (177 lines; 42.36 s, 7.74 GB), which holds `path_atan_a6` and **the root-sum A6-B test `branch_change_atan`** (the lead's brief): near `0`, shifting the branch of `log(x + 2α)` at `α = i/2` by `2πi` changes the antiderivative germ by `−π`, and `−π ∈ periods c` (`i/2 ∈ rootsC rs` proved from `R = Z² + 1/4`); `Test/Kernel/Adr49K1.lean` (54 lines; 28.34 s, 9.03 GB): review L-2's `k1_run`, `k1_false`, `k1_mutant_false`, moved out of `Test/Adr49.lean` for memory. **Trust base (reported):** rows in `scripts/run_tests.py`'s `TIMED` (300 s each) and `RSS_MB` (12,000 MB each) for the two kernel files, in their established pattern (no logic changed), so they run in the sequential phase. |
| statement check | `50e992f3` | `Test/Adr49Statements.lean` (225 lines; 2.38 s): the 15 signed-off statements verbatim (section variables written out), each with `type_of%` `rfl` and `#same_binders`; body pins of D-C (`Iff.rfl`) and D-Π (`rfl`). `scripts/test_adr49_statements.py` (232 lines): `Adr49Statements negative control passed (2 positive, 18 negative controls; path-test statement check passed (8 statements), 4 negative controls)`, 48.38 s, exit 0. Each control was compiled once more to read its first error (rule 12, `~/scratch/a6a/build/first_errors.py`): every one fails at its own perturbed statement (a type mismatch at the copy's proof, `binders differ` for the binder-kind control; output below). The path-test statement check pins `path_inv_x_a6`, `not_coh_jump`, `not_coh_iso`, `excluded_meets_I`, `one_not_mem_periods`, `path_atan_a6`, `branch_change_atan` and `k1_mutant_false`; its controls (the run's answer dropped, the real-integrand clause dropped, the period `−π` changed to `π`, `path_atan_a6` moved) each fail it. The script names no documentation path. **Trust base (reported):** the new script and statement check; one line each in `scripts/fullsuite.sh` and `.github/workflows/ci.yml`'s statement step (item 14), in the same merge. |
| lemma map | `8ee0e72f` | rows RISCH-0049-1..5 (`proved`). `check_lemma_map.py`: `passed (311 proved rows, 24 superseded rows, 22 headlines checked, 754 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`; `--text-only` passed. |
| mutation (library) | this commit | `notes/decisions/0049-mutants.json`: draft `../../Risch/Analytic/Glue.lean`, tests `../../Test/Adr49.lean`, `../../Test/Kernel/Adr49Atan.lean`, `../../Test/Kernel/Adr49K1.lean` (harness rule 10). `main`'s `scripts/mutate_common.py --strict-listings`, exit 0; output below. 17 caught, as the draft v2 run (item 8). **B1, B2, B3 have more errors** (5, 17, 21 against 4, 13, 16): `branch_change_atan` now catches them by meaning, so **B2 is caught by meaning** (its periods lack `−π`), closing item 8's note. The harness on `main` now also reports memory (BASE peak 9.7 GB, over half its 16 GB cap: a warning only). |
| pre-flight | — | `scripts/ci_local/preflight.sh`: `preflight: passed` (sorry/admit, imports, lemma map `--text-only`, user-level hook). |

**Stopped here for the lead's trust-base sign-off before the gate** (the brief): the new `scripts/test_adr49_statements.py` and `Test/Adr49Statements.lean`, the `fullsuite.sh` and `ci.yml` lines, and the `run_tests.py` table rows.

**Trust base signed off by the lead (2026-11-21, verbatim):** "Signed off: scripts/test_adr49_statements.py and Test/Adr49Statements.lean; the fullsuite.sh and ci.yml statement-step lines; run_tests.py's TIMED 300 s / RSS_MB 12,000 rows for the two kernel files. Run gate_merge.sh adr49-a6a-build." 

The library mutation run (`notes/research/analytic-model/adr49/mut-lib.out`):

```
proofs sorried (rule 12): 26; kept: []
memory cap (rule 13): 16384 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (85.1 s, peak 9716 MB)
WARNING: BASE's peak 9716 MB is over half the 16384 MB memory cap
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
BASE (proofs on): 0 #guard failures, 0 other errors (85.9 s, peak 9738 MB)
WARNING: BASE (proofs on)'s peak 9738 MB is over half the 16384 MB memory cap
C1 CohF: the function A chosen per point s (quantifiers swapped: no coherence): 0 #guard failures, 12 other errors -> caught (proofs on)
C2 CohF with AnalyticAt in place of MeromorphicAt (v2: v1's C2 conjunct is gone, review L-1): 0 #guard failures, 13 other errors -> caught (proofs on)
C3 CohF on the punctured neighbourhood only (not equivalent: review M-1, not_coh_iso): 0 #guard failures, 6 other errors -> caught (proofs on)
G1 coherent_of_gens with generator functions depending on the point: 0 #guard failures, 2 other errors -> caught (proofs on)
R1 run_gens without ADR 0026's conditions at r: 0 #guard failures, 2 other errors -> caught (proofs on)
R2 run_coherent for maps in any structures (not cSDom s): the per-(L, D) case: 0 #guard failures, 3 other errors -> caught (proofs on)
Z1 branch_codiscrete without the nonvanishing hypothesis: 0 #guard failures, 2 other errors -> caught (proofs on)
Z2 run_branches_codiscrete: every point of I has branches (no exclusions): 0 #guard failures, 3 other errors -> caught (proofs on)
N1 run_branches_exist at r itself too (the full neighbourhood): 0 #guard failures, 2 other errors -> caught (proofs on)
N2 integral_germ_real_nonvacuous without A5a-R's conclusion: 0 #guard failures, 5 other errors -> caught (proofs on)
N3 integral_germ_real_nonvacuous without the real-integrand clause (v2, review L-5): 0 #guard failures, 3 other errors -> caught (proofs on)
E1 conditions_eventually for every t (not near r): 0 #guard failures, 2 other errors -> caught (proofs on)
B1 periods without the factor 2πi: 0 #guard failures, 5 other errors -> caught (proofs on)
B2 periods without the root sums' generators: 0 #guard failures, 17 other errors -> caught (proofs on)
B3 periods: every constant (the subgroup ⊤): 0 #guard failures, 21 other errors -> caught (proofs on)
B4 antiGerm_sub_mem_periods across two different maps φ, φ': 0 #guard failures, 1 other errors -> caught (proofs on)
K1 integrateC_hasDerivAt_all with only e's conditions (G's dropped): 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 17 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

The statement check's controls, first errors (`first_errors.out`):

```
CohF pin: the punctured neighbourhood (v1 mutant C3, review  | L68: Iff.rfl | : Type mismatch   Iff.rfl
CohF pin: A chosen per point (mutant C1)                     | L68: Iff.rfl | : Type mismatch   Iff.rfl
CohF pin: v1 text (the MeromorphicAt A r conjunct back; revi | L68: Iff.rfl | : Type mismatch   Iff.rfl
periods pin: without 2πi (mutant B1)                         | L73: {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = α}) := rfl | : Type mismatch   rfl
periods pin: without the root sums (mutant B2)               | L72: AddSubgroup.closure {p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I *  | : Type mismatch   rfl
A6-G with I implicit                                         | L89: #same_binders coherent_of_gens _root_.Risch.Analytic.A6.coherent_of_ge | : binders differ:   coherent_of_gens: [{n}, {I}, (φ), (g), (hg), (a)]
A6-G with a weaker generator hypothesis (mutant G1)          | L87: _root_.Risch.Analytic.A6.coherent_of_gens I φ g hg a | : Application type mismatch: The argument   hg
A6-G' without ADR 0026's conditions (mutant R1)              | L96: _root_.Risch.Analytic.A6.run_gens e rc o h | : Type mismatch   A6.run_gens e rc o h
A6-Z without hne (mutant Z1; the proof drops the argument to | L129: _root_.Risch.Analytic.A6.branch_codiscrete I hI hp | : Type mismatch   A6.branch_codiscrete I hI hp
A6-ZR: every point of I has branches (mutant Z2)             | L145: _root_.Risch.Analytic.A6.run_branches_codiscrete e rc o h c hc I hI hc | : Type mismatch   A6.run_branches_codiscrete e rc o h c hc I hI hcond φ hφ
A6-NV at r itself (mutant N1)                                | L159: _root_.Risch.Analytic.A6.run_branches_exist e rc o h c hc I hI hcond φ | : Type mismatch   A6.run_branches_exist e rc o h c hc I hI hcond φ hφ hr
A6-O for every t (mutant E1)                                 | L166: _root_.Risch.Analytic.A6.conditions_eventually e hcond | : Type mismatch   A6.conditions_eventually e hcond
A6-NVR without the real-integrand clause (mutant N3, review  | L185: _root_.Risch.Analytic.A6.integral_germ_real_nonvacuous e rc o h c hc h | : Type mismatch   A6.integral_germ_real_nonvacuous e rc o h c hc hr hcond
A6-B across two maps (mutant B4)                             | L203: _root_.Risch.Analytic.A6.antiGerm_sub_mem_periods z₀ c φ ℓ ℓ' ρ ρ' hℓ  | : Type mismatch   A6.antiGerm_sub_mem_periods z₀ c φ ℓ ℓ' ρ ρ' hℓ hℓ' hρ hρ'
A6-B: the difference zero (no periods)                       | L203: _root_.Risch.Analytic.A6.antiGerm_sub_mem_periods z₀ c φ ℓ ℓ' ρ ρ' hℓ  | : Type mismatch   A6.antiGerm_sub_mem_periods z₀ c φ ℓ ℓ' ρ ρ' hℓ hℓ' hρ hρ'
A6-B0 without ha (the proof drops the argument too)          | L193: _root_.Risch.Analytic.A6.log_sub_log z₀ hb h | : Type mismatch   A6.log_sub_log z₀ hb ?m.39
A6-C with only e's conditions (mutant K1, review L-2)        | L221: _root_.Risch.Analytic.A6.integrateC_hasDerivAt_all e G x₀ hint r hr | : Application type mismatch: The argument   hr
A6-I: the inverse read as the germ itself                    | L78: _root_.Risch.Analytic.A6.mk_inv' h | : Type mismatch   A6.mk_inv' h
```

## Appendix A: the Lean draft v2 (verbatim; compiled in this order: `DraftA6a.lean`, `TestsA6a.lean`, `KernelA6a.lean`)

### `DraftA6a.lean`

```lean
import Risch.Analytic.Antideriv
import Risch.Tower.Uniqueness
import Risch.Build.EndToEnd

/-!
# ADR 0049 (stage A6a): gluing the run's per-point maps on real intervals (draft v2)

From ADR 0042 (A5a), whose excluded points, their discreteness, the existence of non-excluded
points (review M-1(c)) and branch independence (decision 5) are assigned to A6; and from the A6
scoping report (`~/scratch/a6-scope/REPORT.md`), whose `Glue.lean` prototype this extends.

* **D-C `CohF`** (coherence of a family of germs on a set `I ⊆ ℝ`): near each `r ∈ I`, the germs
  `p s` at the real points `s` are those of **one** function meromorphic at `r`.
* **A6-G** `coherent_of_gens`; **A6-G′** `run_gens`, `run_coherent`: the run's maps, one per point
  of an open `I` where ADR 0026's conditions hold, read every tower element coherently.
* **A6-Z** `branch_codiscrete`; `run_branches_codiscrete`: the branch layer's excluded points (no
  local logarithm of a log argument or a root-sum term) form a discrete set in `I`.
* **A6-NV** `run_branches_exist`, `integral_germ_real_nonvacuous`: every `integral` answer with a
  real point where ADR 0026's conditions hold has a punctured neighbourhood of it at **every**
  point of which every hypothesis of A5a-R holds, branches included, and its whole conclusion.
* **A6-B** `antiGerm_sub_mem_periods`: two branch choices give antiderivative germs differing by a
  constant in `2πi·(Σ ℤ·cᵢ + Σ ℤ·α)`; `sub_antiGerm_const`: any germ with the same derivative
  differs from the certificate's by a constant.
* **A6-C** `integrateC_hasDerivAt_all`: `integrateC`'s `integral` answer gives `G′ = e` at every
  real point where `e`'s and `G`'s conditions hold, not only on the certified interval.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic.A6

open Risch Risch.Analytic Risch.Build Risch.Interval Risch.M2I Risch.Trig
open scoped Differential

/-! ## Helpers on germs at real points -/

/-- The inverse of a meromorphic germ is the germ of the pointwise inverse (the library's
`mk_inv` needs analytic and nonzero). -/
theorem mk_inv' {z₀ : ℂ} {A : ℂ → ℂ} (h : MeromorphicAt A z₀) :
    (mk z₀ A h)⁻¹ = mk z₀ A⁻¹ h.inv := by
  rcases h.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · have e1 : mk z₀ A h = 0 := by
      show mk z₀ A h = mk z₀ (fun _ => 0) (MeromorphicAt.const 0 z₀)
      exact (mk_eq_mk z₀ _ _).2 h0
    have e2 : mk z₀ A⁻¹ h.inv = 0 := by
      show mk z₀ A⁻¹ h.inv = mk z₀ (fun _ => 0) (MeromorphicAt.const 0 z₀)
      refine (mk_eq_mk z₀ _ _).2 ?_
      filter_upwards [h0] with z hz
      simp [hz]
    rw [e1, e2, inv_zero]
  · apply inv_eq_of_mul_eq_one_right
    rw [mk_mul, mk_one, mk_eq_mk]
    filter_upwards [hne] with z hz
    simp [hz]

/-- The real punctured neighbourhood maps into the complex one. -/
theorem tendsto_ofReal_punct (r : ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] r) (𝓝[≠] (r : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((Complex.continuous_ofReal.tendsto r).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        exact fun h => hs (Complex.ofReal_injective h))

/-! ## D-C: coherent families of germs -/

/-- **D-C (for sign-off; v2).** A family of germs `p s hs ∈ M s`, one at each real point `s` of
`I`, is **coherent on `I`** if near each `r ∈ I` the germs `p s` (`s ∈ I` near `r`, **`r` itself
included**) are those of **one** function `A`. That `A` is meromorphic at `r` follows (take
`s = r`); v1 stated it as a separate conjunct (review L-1). The full neighbourhood `𝓝 r`, not
`𝓝[≠] r`, is what makes the germ at `r` itself the glued function's (review M-1: the punctured
form accepts an isolated wrong germ, `not_coh_iso`). -/
def CohF (I : Set ℝ) (p : ∀ s : ℝ, s ∈ I → M (s : ℂ)) : Prop :=
  ∀ r (_ : r ∈ I), ∃ A : ℂ → ℂ,
    ∀ᶠ s : ℝ in 𝓝 r, ∀ hs : s ∈ I, ∃ h : MeromorphicAt A s, p s hs = mk (s : ℂ) A h

section CohF

variable {I : Set ℝ}

theorem CohF.const (c : ℂ) : CohF I fun s _ => algebraMap ℂ (M (s : ℂ)) c :=
  fun _ _ => ⟨fun _ => c, Eventually.of_forall fun _ _ => ⟨MeromorphicAt.const c _, rfl⟩⟩

theorem CohF.add {p q : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) (hq : CohF I q) :
    CohF I fun s hs => p s hs + q s hs := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  obtain ⟨B, eB⟩ := hq r hr
  refine ⟨A + B, ?_⟩
  filter_upwards [eA, eB] with s e1 e2 hs
  obtain ⟨h1, e1⟩ := e1 hs
  obtain ⟨h2, e2⟩ := e2 hs
  exact ⟨h1.add h2, by rw [e1, e2, mk_add]⟩

theorem CohF.mul {p q : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) (hq : CohF I q) :
    CohF I fun s hs => p s hs * q s hs := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  obtain ⟨B, eB⟩ := hq r hr
  refine ⟨A * B, ?_⟩
  filter_upwards [eA, eB] with s e1 e2 hs
  obtain ⟨h1, e1⟩ := e1 hs
  obtain ⟨h2, e2⟩ := e2 hs
  exact ⟨h1.mul h2, by rw [e1, e2, mk_mul]⟩

theorem CohF.neg {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) :
    CohF I fun s hs => -p s hs := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  refine ⟨-A, ?_⟩
  filter_upwards [eA] with s e1 hs
  obtain ⟨h1, e1⟩ := e1 hs
  exact ⟨h1.neg, by rw [e1, mk_neg]⟩

theorem CohF.inv {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) :
    CohF I fun s hs => (p s hs)⁻¹ := fun r hr => by
  obtain ⟨A, eA⟩ := hp r hr
  refine ⟨A⁻¹, ?_⟩
  filter_upwards [eA] with s e1 hs
  obtain ⟨h1, e1⟩ := e1 hs
  exact ⟨h1.inv, by rw [e1, mk_inv']⟩

theorem CohF.pow {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hp : CohF I p) (k : ℕ) :
    CohF I fun s hs => p s hs ^ k := by
  induction k with
  | zero =>
    have := CohF.const (I := I) 1
    simp only [map_one] at this
    simpa only [pow_zero] using this
  | succ k ih => simpa only [pow_succ] using ih.mul hp

theorem CohF.sum {ι : Type*} (t : Finset ι) {p : ι → ∀ s : ℝ, s ∈ I → M (s : ℂ)}
    (hp : ∀ i ∈ t, CohF I (p i)) : CohF I fun s hs => ∑ i ∈ t, p i s hs := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := CohF.const (I := I) 0
    simp only [map_zero] at this
    simpa only [Finset.sum_empty] using this
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self a t)).add (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

end CohF

/-! ## A6-G: coherence from the generators -/

section Family

variable {n : ℕ} (I : Set ℝ) (φ : ∀ s : ℝ, s ∈ I → (Lvl n →+* M (s : ℂ)))

/-- The coherent elements of the tower form a subfield. -/
def cohSub : Subfield (Lvl n) where
  carrier := {a | CohF I fun s hs => φ s hs a}
  zero_mem' := by
    have := CohF.const (I := I) 0
    simp only [map_zero] at this
    simpa only [Set.mem_ofPred_eq, map_zero] using this
  one_mem' := by
    have := CohF.const (I := I) 1
    simp only [map_one] at this
    simpa only [Set.mem_ofPred_eq, map_one] using this
  add_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_add] using CohF.add ha hb
  mul_mem' := fun {a b} ha hb => by simpa only [Set.mem_ofPred_eq, map_mul] using CohF.mul ha hb
  neg_mem' := fun {a} ha => by simpa only [Set.mem_ofPred_eq, map_neg] using CohF.neg ha
  inv_mem' := fun a ha => by simpa only [Set.mem_ofPred_eq, map_inv₀] using CohF.inv ha

/-- **A6-G.** If every generator `x, t₁, …, tₙ` is read at every `s ∈ I` as the germ of a fixed
function `g i` analytic there, every element of the tower is read coherently on `I` (open). -/
theorem coherent_of_gens (g : Fin (n + 1) → ℂ → ℂ)
    (hg : ∀ i s (hs : s ∈ I), ∃ h : AnalyticAt ℂ (g i) s,
      φ s hs (Lvl.gens n i) = mk (s : ℂ) (g i) h.meromorphicAt)
    (a : Lvl n) : CohF I fun s hs => φ s hs a := by
  refine Lvl.mem_of_gens (cohSub I φ) (fun i r hr => ?_) a
  refine ⟨g i, Eventually.of_forall fun s hs => ?_⟩
  obtain ⟨h, e⟩ := hg i s hs
  exact ⟨h.meromorphicAt, e⟩

/-- Root-sum terms of coherent maps are coherent: `S_rs(α)` read through `φ s` is a polynomial
in `α` with coherent coefficients. -/
theorem rootArg_coherent (hφ : ∀ a : Lvl n, CohF I fun s hs => φ s hs a) (rs : RootSumX n)
    (α : ℂ) : CohF I fun s hs => rootArg (s : ℂ) (φ s hs) rs α := by
  let P := CompPoly.CPolynomial.toPoly rs.S
  have hrw : ∀ s (hs : s ∈ I), rootArg (s : ℂ) (φ s hs) rs α =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        φ s hs (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i := by
    intro s hs
    show (P.map (φ s hs)).eval _ = _
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
      (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp only [Polynomial.coeff_map]
  have := CohF.sum (I := I) (Finset.range (P.natDegree + 1))
    (p := fun i s hs => φ s hs (P.coeff i) * algebraMap ℂ (M (s : ℂ)) α ^ i)
    (fun i _ => (hφ _).mul ((CohF.const α).pow i))
  intro r hr
  obtain ⟨A, eA⟩ := this r hr
  refine ⟨A, ?_⟩
  filter_upwards [eA] with s e hs
  rw [hrw s hs]; exact e hs

end Family

/-! ## A6-Z: the excluded points are discrete -/

section Z

variable (I : Set ℝ)

/-- **A6-Z (eventual form).** A coherent family of germs, nonzero on the open `I`, has a local
logarithm (`branch_exists_iff`) at every real point of a punctured neighbourhood of each `r ∈ I`. -/
theorem branch_eventually {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)
    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) {r : ℝ} (hr : r ∈ I) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ hs : s ∈ I, ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = p s hs := by
  obtain ⟨A, eA⟩ := hp r hr
  obtain ⟨hA, -⟩ := eA.self_of_nhds hr
  have hI' : ∀ᶠ s : ℝ in 𝓝 r, s ∈ I := hI.mem_nhds hr
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · -- `A ≡ 0` near `r` would make `p s = 0` at points of `I`: impossible
    exfalso
    have h0' : ∀ᶠ z : ℂ in 𝓝 (r : ℂ), z ≠ (r : ℂ) → A z = 0 := eventually_nhdsWithin_iff.1 h0
    have hnear : ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0 := by
      have h2 := (Complex.continuous_ofReal.tendsto r).eventually h0'.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with s hs hsr
      have hsr' : (s : ℂ) ≠ r := fun h => hsr (Complex.ofReal_injective h)
      filter_upwards [nhdsWithin_le_nhds hs, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hsr')]
        with w hw hwr
      exact hw hwr
    obtain ⟨s, ⟨e, hsI⟩, hz⟩ :=
      (((eA.and hI').filter_mono nhdsWithin_le_nhds).and hnear).exists
    obtain ⟨hm, e⟩ := e hsI
    apply hne s hsI
    rw [e]
    show mk (s : ℂ) A hm = mk (s : ℂ) (fun _ => 0) (MeromorphicAt.const 0 _)
    exact (mk_eq_mk _ _ _).2 hz
  · have h2 := (tendsto_ofReal_punct r).eventually (h1.and hA.eventually_analyticAt)
    filter_upwards [h2, nhdsWithin_le_nhds eA] with s ⟨hnz, han⟩ e hs
    obtain ⟨hm, e⟩ := e hs
    refine (branch_exists_iff (s : ℂ) (p s hs)).2 ⟨A, han, hnz, ?_⟩
    rw [e]

/-- **A6-Z.** The points of `I` where a coherent, nonzero family has a local logarithm form a
set in `codiscreteWithin I`: the excluded points are discrete (and closed) in `I`. -/
theorem branch_codiscrete {p : ∀ s : ℝ, s ∈ I → M (s : ℂ)} (hI : IsOpen I) (hp : CohF I p)
    (hne : ∀ s (hs : s ∈ I), p s hs ≠ 0) :
    {s : ℝ | ∀ hs : s ∈ I, ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = p s hs} ∈
      codiscreteWithin I := by
  rw [mem_codiscreteWithin]
  intro r hr
  rw [Filter.disjoint_principal_right]
  filter_upwards [branch_eventually I hI hp hne hr] with s hs
  exact fun h => h.2 hs

end Z

/-! ## The run's own maps -/

/-- A subterm of `e`, at a real `r` with ADR 0026's conditions, is read in `cSDom r` as the germ
of the one function `cval (toK s)` (the same for every `r`). -/
theorem sub_eval_real (e : Expr) (r : ℝ) (hloc : ∀ s ∈ e.subterms, RealLocal r s) (s : Expr)
    (hs : s ∈ e.subterms) : ∃ hA : AnalyticAt ℂ (cval (toK s)) r,
      s.eval (cSDom r).toExpLog (X (r : ℂ)) = mk (r : ℂ) (cval (toK s)) hA.meromorphicAt := by
  have hloc' := realLocal_sub hloc hs
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps r s hloc'
  obtain ⟨-, hF, hev⟩ := kbridge (r : ℂ) Lprin (cSDom r) (toK s) hL hnz hexp hlogA
  have he : cvalL Lprin (toK s) = cval (toK s) := cvalL_Lprin _
  revert hF hev; rw [he]; intro hF hev
  exact ⟨hF, by rw [← toK_eval (σZ (r : ℂ)), hev]⟩

/-- **A6-G′ (the run's generator functions).** For an `ok` representation there are fixed
functions `g i` such that at **every** real `r` with ADR 0026's conditions and for **every** map
`φ` with `IsRep` in `cSDom r`, `φ` reads generator `i` as the germ of `g i`, analytic at `r`
(`g 0 = id`; for `i ≠ 0`, `g i = cval (toK sub)` for the subterm whose visited value is `tᵢ`,
`GenInv`). Since a ring hom out of `Lvl n` is fixed by its values on the generators
(`ringHom_eq_of_adjoin`, `Lvl.adjoin_gens`), the `IsRep` map at `r` is unique. -/
theorem run_gens (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o) :
    ∃ g : Fin (o.n + 1) → ℂ → ℂ, ∀ i (r : ℝ), (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →
      ∀ φ : Lvl o.n →+* M (r : ℂ), IsRep e.subterms o.T o.vals (cSDom r).toExpLog (X (r : ℂ)) φ →
        ∃ hA : AnalyticAt ℂ (g i) r, φ (Lvl.gens o.n i) = mk (r : ℂ) (g i) hA.meromorphicAt := by
  obtain ⟨s, hw, -, -, v, -, rfl⟩ := repOf_ok h
  have hgi : GenInv s := walk_induction' GenInv GenInv.init (fun _ _ _ _ hv h => h.visit hv) hw
  have hpos : PosInv e.subterms s :=
    walk_induction' (PosInv e.subterms) ⟨List.nodup_nil, fun q hq => by cases hq⟩
      (fun _ _ _ hn hv h => h.visit hn hv) hw
  classical
  let p : Fin (s.n + 1) → ℕ := fun i => if hi : i = 0 then 0 else (hgi i hi).choose
  refine ⟨fun i => if i = 0 then id else cval (toK (e.subterms.getD (p i) .x)), ?_⟩
  intro i r hcond φ hφ
  have hloc := realLocal_of_conditions r hcond
  by_cases hi : i = 0
  · subst hi
    refine ⟨by simpa using analyticAt_id, ?_⟩
    simp only [ite_true]
    rw [Lvl.gens_zero]; exact hφ.2.1
  · simp only [hi, ite_false]
    have hp : (p i, Lvl.gens s.n i) ∈ s.val := by
      simp only [p, hi, dite_false]; exact (hgi i hi).choose_spec
    have hlt : p i < e.subterms.length := hpos.2 _ (List.mem_map.mpr ⟨_, hp, rfl⟩)
    have hmem : e.subterms.getD (p i) .x ∈ e.subterms := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hA, ev⟩ := sub_eval_real e r hloc _ hmem
    exact ⟨hA, (hφ.2.2 _ hp).trans ev⟩

/-- **A6-G′.** Any family of the run's maps on an open `I` where ADR 0026's conditions hold (one
map at each `s ∈ I`, `IsRep` in `cSDom s`) reads every tower element coherently on `I`. -/
theorem run_coherent (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (I : Set ℝ) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (a : Lvl o.n) : CohF I fun s hs => φ s hs a := by
  obtain ⟨g, hg⟩ := run_gens e rc o h
  exact coherent_of_gens I φ g (fun i s hs => hg i s (hcond s hs) (φ s hs) (hφ s hs)) a

/-- **A6-Z for the run.** For a checked certificate, an open `I` with ADR 0026's conditions
throughout, and any family of the run's maps on `I`: for every log argument and every root-sum
term, the points of `I` where it has a local logarithm form a set in `codiscreteWithin I`. -/
theorem run_branches_codiscrete (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (I : Set ℝ) (hI : IsOpen I) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) :
    (∀ cu ∈ c.logs, {s : ℝ | ∀ hs : s ∈ I,
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2} ∈ codiscreteWithin I) ∧
    (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ I,
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈
          codiscreteWithin I) := by
  have hcoh := run_coherent e rc o h I hcond φ hφ
  refine ⟨fun cu hcu => branch_codiscrete I hI (hcoh cu.2)
      (fun s hs => logArg_ne_zero c hc (φ s hs) cu hcu), fun rs hrs α hα => ?_⟩
  exact branch_codiscrete I hI (rootArg_coherent I φ hcoh rs α)
    (fun s hs => rootArg_ne_zero (s : ℂ) c hc (φ s hs) rs hrs α hα)

/-! ## A6-NV: non-excluded points exist -/

/-- **A6-NV (on an open set).** With the hypotheses of `run_branches_codiscrete`, every `r ∈ I`
has, in each of its punctured neighbourhoods, points `s ∈ I` where **every** log argument and
every root-sum term has a local logarithm: there `LogBranches` and `RootBranches` are met. -/
theorem run_branches_exist (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (I : Set ℝ) (hI : IsOpen I) (hcond : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    {r : ℝ} (hr : r ∈ I) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∃ hs : s ∈ I,
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) (φ s hs) c ℓ ∧ RootBranches (s : ℂ) (φ s hs) c ρ := by
  have hcoh := run_coherent e rc o h I hcond φ hφ
  have hlog : ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ cu ∈ c.logs, ∀ hs : s ∈ I,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs cu.2 :=
    (eventually_all_finite c.logs.finite_toSet).2 fun cu hcu =>
      branch_eventually I hI (hcoh cu.2) (fun s hs => logArg_ne_zero c hc (φ s hs) cu hcu) hr
  have hroot : ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ hs : s ∈ I,
      ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α :=
    (eventually_all_finite c.roots.finite_toSet).2 fun rs hrs =>
      (eventually_all_finite (rootsC rs).finite_toSet).2 fun α hα =>
        branch_eventually I hI (rootArg_coherent I φ hcoh rs α)
          (fun s hs => rootArg_ne_zero (s : ℂ) c hc (φ s hs) rs hrs α hα) hr
  filter_upwards [hlog, hroot,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hI.mem_nhds hr : ∀ᶠ s in 𝓝 r, s ∈ I)]
    with s hl hrt hs
  classical
  refine ⟨hs, fun u => if hu : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs u then hu.choose
      else 0,
    fun rs α => if hra : ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α then
      hra.choose else 0,
    fun cu hcu => ?_, fun rs hrs α hα => ?_⟩
  · have hu := hl cu hcu hs
    dsimp only
    split_ifs
    exact hu.choose_spec
  · have hu := hrt rs hrs α hα hs
    dsimp only
    split_ifs
    exact hu.choose_spec

/-! ## A6-NV for the answer: from a single point -/

theorem subterms_child {e s a : Expr} (hs : s ∈ e.subterms) (ha : a ∈ s.children) :
    a ∈ e.subterms :=
  Expr.mem_subterms.2 (Expr.allSub_trans (Expr.child_mem_allSub ha) (Expr.mem_subterms.1 hs))

/-- The argument of a condition of `e` is a subterm of `e`, and the condition is one of three
shapes. -/
theorem cond_shape {e : Expr} {cd : Expr.Cond} (hcd : cd ∈ e.conditions) :
    ∃ a ∈ e.subterms, cd = .nonzero a ∨ cd = .logArg a ∨ cd = .expArg a := by
  rw [Expr.conditions_eq, List.mem_filterMap] at hcd
  obtain ⟨s, hs, hsc⟩ := hcd
  match s, hsc with
  | .inv a, hsc =>
    exact ⟨a, subterms_child hs (List.mem_singleton_self a), .inl (Option.some.inj hsc).symm⟩
  | .zpow a k, hsc =>
    refine ⟨a, subterms_child hs (List.mem_singleton_self a), .inl ?_⟩
    have h' : (if k < 0 then some (Expr.Cond.nonzero a) else none) = some cd := hsc
    split_ifs at h'
    exact (Option.some.inj h').symm
  | .exp a, hsc =>
    exact ⟨a, subterms_child hs (List.mem_singleton_self a), .inr (.inr (Option.some.inj hsc).symm)⟩
  | .log a, hsc =>
    exact ⟨a, subterms_child hs (List.mem_singleton_self a), .inr (.inl (Option.some.inj hsc).symm)⟩

/-- ADR 0026's conditions at a real `r` hold at every real point near `r`. -/
theorem conditions_eventually (e : Expr) {r : ℝ} (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    ∀ᶠ t : ℝ in 𝓝 r, ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  have hloc := realLocal_of_conditions r hcond
  have hcont : ∀ a ∈ e.subterms, ContinuousAt (fun t => realValAt t a) r := by
    intro a ha
    obtain ⟨han, hev⟩ := cval_toK_real r a (realLocal_sub hloc ha)
    have h1 : ContinuousAt (fun t : ℝ => (cval (toK a) (t : ℂ)).re) r :=
      Complex.continuous_re.continuousAt.comp
        (han.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine h1.congr ?_
    filter_upwards [hev] with t ht
    rw [ht, Complex.ofReal_re]
  refine (eventually_all_finite e.conditions.finite_toSet).2 fun cd hcd => ?_
  have hr := hcond cd hcd
  obtain ⟨a, ha, h | h | h⟩ := cond_shape hcd <;> subst h
  · exact (hcont a ha).eventually_ne hr
  · exact (hcont a ha).eventually (lt_mem_nhds hr)
  · exact Eventually.of_forall fun _ => trivial


/-- **A6-NV (the answer).** If `integrateExpr e` answers `integral` and ADR 0026's conditions hold
at a real `r`, then at **every** real point `s ≠ r` of a punctured neighbourhood of `r`, **every**
hypothesis of A5a-R holds (the conditions, the run's map `φ` in `cSDom s`, branches `ℓ`, `ρ`
meeting `LogBranches` and `RootBranches`), and so does its whole conclusion: the antiderivative
germ has derivative the germ of `cval (toK e)`, which is the real integrand `t ↦ realValAt t e`
on `ℝ` near `s` (v2, review L-5). This is ADR 0042's M-1(c): non-excluded points exist for each answer with a real
point where ADR 0026's conditions hold. -/
theorem integral_germ_real_nonvacuous (e : Expr) (rc : RepCert) (o : RepOut)
    (h : repOf e rc = .ok o) (c : TowerIntegralCert o.T o.top)
    (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) {r : ℝ}
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    ∀ᶠ s : ℝ in 𝓝[≠] r, (∀ cd ∈ e.conditions, cd.RealHoldsAt s) ∧
      ∃ φ : Lvl o.n →+* M (s : ℂ),
        IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) ∧
        ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
          LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
          ∃ hF : AnalyticAt ℂ (cval (toK e)) s,
            (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK e)) hF.meromorphicAt ∧
            ∀ᶠ t : ℝ in 𝓝 s, cval (toK e) t = (realValAt t e : ℂ) := by
  let I : Set ℝ := interior {t | ∀ cd ∈ e.conditions, cd.RealHoldsAt t}
  have hI : IsOpen I := isOpen_interior
  have hrI : r ∈ I := mem_interior_iff_mem_nhds.2 (conditions_eventually e hcond)
  have hcI : ∀ s ∈ I, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => interior_subset hs
  have hex : ∀ s (hs : s ∈ I), ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
        φ o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)) :=
    fun s hs => (integral_germ_real e rc o h c hc hr s (hcI s hs)).2.1
  let φ : ∀ s : ℝ, s ∈ I → (Lvl o.n →+* M (s : ℂ)) := fun s hs => (hex s hs).choose
  have hφ : ∀ s (hs : s ∈ I), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs) :=
    fun s hs => (hex s hs).choose_spec.1
  filter_upwards [run_branches_exist e rc o h c hc I hI hcI φ hφ hrI] with s ⟨hs, ℓ, ρ, hℓ, hρ⟩
  have htop := (hex s hs).choose_spec.2
  obtain ⟨hF, hg, hreal⟩ := (integral_germ_real e rc o h c hc hr s (hcI s hs)).2.2 (φ s hs)
    (hφ s hs) htop ℓ ρ hℓ hρ
  exact ⟨hcI s hs, φ s hs, hφ s hs, htop, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩

/-! ## A6-B: branch independence at a point -/

section Branch

variable (z₀ : ℂ) {n : ℕ} {T : Tower n} {f : Lvl n}

/-- **D-Π (for sign-off).** The periods of a certificate: the additive subgroup of `ℂ` generated by
`2πi·cᵢ` for its log terms and `2πi·α` for the roots `α` of its root sums.

**An upper bound, exact for distinct arguments** (review L-3). Branches are keyed by argument
(`LogBranches`, `RootBranches`), so log terms with the same argument `u` change together, and the
differences actually reached are `2πik·Σ_{cu.2 = u} cu.1`. When the arguments (and the `(rs, α)`
pairs) are distinct, every element of `periods c` is reached; when a certificate repeats one, it is
larger (for `log x − log x`, every two choices give equal germs while `periods = 2πiℤ`). To be
tightened (generators per distinct argument) before A6c, whose jump statements use this lattice. -/
def periods (c : TowerIntegralCert T f) : AddSubgroup ℂ :=
  AddSubgroup.closure ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪
    {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α})

/-- Two local logarithms of one germ differ by `2πik`. -/
theorem log_sub_log {a b : M z₀} (ha : a ∈ AnG z₀) (hb : b ∈ AnG z₀)
    (h : expAn z₀ a = expAn z₀ b) :
    ∃ k : ℤ, a - b = algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I)) := by
  have hab : a - b ∈ AnG z₀ := (anSub z₀).sub_mem ha hb
  have h1 : expAn z₀ (a - b) * expAn z₀ b = expAn z₀ b := by
    rw [← expAn_add hab hb, sub_add_cancel, h]
  have h2 : expAn z₀ (a - b) = 1 :=
    mul_eq_right₀ (expAn_ne_zero hb) |>.1 h1
  exact (expAn_eq_one_iff z₀ hab).1 h2

/-- **A6-B (branch independence at a point).** For the same map `φ`, two choices of branches give
antiderivative germs that differ by a constant in the certificate's periods: changing a branch of
`log uᵢ` changes the germ by `2πik·cᵢ`, of `log S(α)` by `2πik·α`. -/
theorem antiGerm_sub_mem_periods (c : TowerIntegralCert T f) (φ : Lvl n →+* M z₀)
    (ℓ ℓ' : Lvl n → M z₀) (ρ ρ' : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ φ c ℓ) (hℓ' : LogBranches z₀ φ c ℓ')
    (hρ : RootBranches z₀ φ c ρ) (hρ' : RootBranches z₀ φ c ρ') :
    ∃ p ∈ periods c, antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' = algebraMap ℂ (M z₀) p := by
  let K : AddSubgroup (M z₀) := (periods c).map (algebraMap ℂ (M z₀)).toAddMonoidHom
  suffices H : antiGerm z₀ φ c ℓ ρ - antiGerm z₀ φ c ℓ' ρ' ∈ K by
    obtain ⟨p, hp, e⟩ := AddSubgroup.mem_map.1 H
    exact ⟨p, hp, e.symm⟩
  have gen : ∀ (k : ℤ) (g : ℂ), g ∈ periods c →
      algebraMap ℂ (M z₀) (k * g) ∈ K := fun k g hg =>
    AddSubgroup.mem_map.2 ⟨k * g, by rw [← zsmul_eq_mul]; exact (periods c).zsmul_mem hg k, rfl⟩
  -- the log part
  have hlogs : ∀ L : List (ℚ × Lvl n), (∀ cu ∈ L, cu ∈ c.logs) →
      (L.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ cu.2).sum -
        (L.map fun cu => ((cu.1 : ℚ) : M z₀) * ℓ' cu.2).sum ∈ K := by
    intro L hL
    induction L with
    | nil => simp
    | cons cu L ih =>
      have hcu := hL cu List.mem_cons_self
      obtain ⟨k, hk⟩ := log_sub_log z₀ (hℓ cu hcu).1 (hℓ' cu hcu).1
        ((hℓ cu hcu).2.trans (hℓ' cu hcu).2.symm)
      have e1 : ((cu.1 : ℚ) : M z₀) * ℓ cu.2 - ((cu.1 : ℚ) : M z₀) * ℓ' cu.2 =
          algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ))) := by
        rw [← mul_sub, hk, ← map_ratCast (algebraMap ℂ (M z₀)), ← map_mul]; ring_nf
      have hmem : algebraMap ℂ (M z₀) (k * (2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ))) ∈ K :=
        gen k _ (AddSubgroup.subset_closure (.inl ⟨cu, hcu, rfl⟩))
      have := K.add_mem hmem (ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      rw [← e1] at this
      convert this using 1; ring
  -- the root-sum part
  have hroots : ∀ R : List (RootSumX n), (∀ rs ∈ R, rs ∈ c.roots) →
      (R.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α).sum -
        (R.map fun rs => ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ' rs α).sum ∈ K := by
    intro R hR
    induction R with
    | nil => simp
    | cons rs R ih =>
      have hrs := hR rs List.mem_cons_self
      have hone : ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ rs α -
          ∑ α ∈ rootsC rs, algebraMap ℂ (M z₀) α * ρ' rs α ∈ K := by
        rw [← Finset.sum_sub_distrib]
        refine K.sum_mem fun α hα => ?_
        obtain ⟨k, hk⟩ := log_sub_log z₀ (hρ rs hrs α hα).1 (hρ' rs hrs α hα).1
          ((hρ rs hrs α hα).2.trans (hρ' rs hrs α hα).2.symm)
        rw [← mul_sub, hk, ← map_mul]
        have := gen k _ (AddSubgroup.subset_closure (.inr ⟨rs, hrs, α, hα, rfl⟩))
        convert this using 2; ring
      have := K.add_mem hone (ih fun x hx => hR x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons]
      convert this using 1; ring
  have := K.add_mem (hlogs c.logs fun _ h => h) (hroots c.roots fun _ h => h)
  simp only [antiGerm]
  convert this using 1; ring

/-- Any germ with the certificate's derivative differs from its antiderivative germ by a
constant (the germ field's constants are `ℂ`, ADR 0037's `constants`). -/
theorem sub_antiGerm_const (c : TowerIntegralCert T f) (φ : Lvl n →+* M z₀)
    (ℓ : Lvl n → M z₀) (ρ : RootSumX n → ℂ → M z₀) (g : M z₀)
    (hg : g′ = (antiGerm z₀ φ c ℓ ρ)′) :
    ∃ C : ℂ, g = antiGerm z₀ φ c ℓ ρ + algebraMap ℂ (M z₀) C := by
  obtain ⟨C, hC⟩ := constants z₀ (g - antiGerm z₀ φ c ℓ ρ) (by rw [map_sub, hg, sub_self])
  exact ⟨C, by rw [hC, add_sub_cancel]⟩

end Branch

/-! ## A6-C: `integrateC`'s answer at every point where the conditions hold -/

open Risch.Const in
/-- **A6-C.** If `integrateC` answers `integral`, then at **every** real `r` where ADR 0026's real
readings of `e`'s and `G`'s conditions hold (not only within `2^{-p}` of the sample point, as
A2-H), the real reading of `G` has derivative the real reading of `e`. -/
theorem integrateC_hasDerivAt_all (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam}
    {p : ℕ} {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) (r : ℝ)
    (hr : ∀ cd ∈ e.conditions ++ G.conditions, cd.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  refine hasDerivAt_of_formal r e G (fun L _ _ _ S X hX he hG => ?_) hr
  have h := integrateC_sound e G x₀ S X hX he
  rw [hint] at h
  have hc := (Expr.defined_iff_conditions S X G).mp hG
  exact h (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)
    (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)

end Risch.Analytic.A6
```

### `TestsA6a.lean`

```lean

/-! # ADR 0049 (stage A6a): tests, negative controls (rule 9) and path tests

Appended to `DraftA6a.lean` (no `import` line, as the mutation harness requires).

* **Negative controls first** (rule 9; the scoping report's list):
  - `not_coh_jump`: a family whose readings jump at `0` is not coherent (D-C is not vacuous, and
    A6-G's "fixed `g`" hypothesis is needed);
  - `excluded_meets_I`: a checked certificate (with a cancelling pair `log x − log x`) whose
    excluded set meets `I = ℝ` at `0` (A6-Z's set can be a proper subset: the crossing is real);
  - `one_not_mem_periods`: the periods of `∫ 1/x`'s certificate are not everything;
  - `integrateC_zero_fails`: A6-C's conclusion is false at `0`, where the conditions fail;
  - (v2) `not_coh_iso` (review M-1): the germ `1` at `0`, `0` elsewhere, passes the punctured form
    of D-C (`iso_punct`) and is not coherent;
  - (v2) `k1_false`, `k1_mutant_false` (review L-2): A6-C without `G`'s conditions is false.
* **Honest controls and path tests:** `coh_X`, `path_inv_x_a6` (the run on `1/x`, through
  A6-G/Z/NV), `branch_change_nonzero` (A6-B's period reached), `path_integrateC_far` (A6-C at
  `r = 100`, outside every certified interval around `2`).
-/

noncomputable section

namespace Risch.Analytic.TestsA6a

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.M2I Risch.Trig
  Risch.Const
open scoped Differential
open Filter Topology

/-! ## D-C sanity -/

/-- **Honest control:** `X` (the germ of `id`) is coherent on `ℝ`. -/
theorem coh_X : CohF Set.univ fun s _ => X (s : ℂ) :=
  fun _ _ => ⟨id, Eventually.of_forall fun _ _ => ⟨MeromorphicAt.id _, rfl⟩⟩

/-- A germ that is a constant `c` near the real `s` forces `A = c` on a punctured neighbourhood. -/
theorem eq_const_of_mk {s : ℝ} {A : ℂ → ℂ} (h : MeromorphicAt A s) {c : ℂ}
    (e : algebraMap ℂ (M (s : ℂ)) c = mk (s : ℂ) A h) : ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = c := by
  have := (mk_eq_mk (s : ℂ) (MeromorphicAt.const c _) h).1 e
  filter_upwards [this] with w hw
  exact hw.symm

/-- The jump family: `0` at `s ≤ 0`, `1` at `s > 0`. -/
def jump (s : ℝ) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) (if s ≤ 0 then 0 else 1)

/-- **Negative control (D-C, A6-G's hypothesis).** The jump family is **not** coherent on `ℝ`:
no single meromorphic function at `0` has its germs on both sides. (Each germ is a constant: a
family whose generator reads changed with `s` would fail the same way.) -/
theorem not_coh_jump : ¬ CohF Set.univ fun s _ => jump s := by
  intro h
  obtain ⟨A, eA⟩ := h 0 trivial
  obtain ⟨hA, -⟩ := eA.self_of_nhds trivial
  -- real points on each side where `A` is the constant
  have hside : ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = (if s ≤ 0 then 0 else 1) := by
    filter_upwards [eA] with s hs
    obtain ⟨hm, e⟩ := hs trivial
    exact eq_const_of_mk hm e
  rcases hA.eventually_eq_zero_or_eventually_ne_zero with h0 | h1
  · -- `A ≡ 0` near `0`; but `A = 1` near small `s > 0`
    have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, (∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 1) ∧
        ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0 := by
      have h0c : ∀ᶠ z in 𝓝[≠] (0 : ℂ), A z = 0 := by simpa only [Complex.ofReal_zero] using h0
      have h0' : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → A z = 0 := eventually_nhdsWithin_iff.1 h0c
      have h2 := (Complex.continuous_ofReal.tendsto 0).eventually h0'.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hside, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with s hs1 hs2 hs3
      have hs3' : ¬ s ≤ 0 := not_le.2 hs3
      refine ⟨by simpa [hs3'] using hs1, ?_⟩
      have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs3)
      filter_upwards [nhdsWithin_le_nhds hs2,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with w hw hw'
      exact hw hw'
    obtain ⟨s, h1s, h0s⟩ := hpos.exists
    obtain ⟨w, hw1, hw0⟩ := (h1s.and h0s).exists
    rw [hw1] at hw0; exact one_ne_zero hw0
  · -- `A ≠ 0` near `0`; but `A = 0` near small `s < 0`
    have hneg : ∀ᶠ s : ℝ in 𝓝[<] 0, (∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0) ∧
        ∀ᶠ w in 𝓝[≠] (s : ℂ), A w ≠ 0 := by
      have h1c : ∀ᶠ z in 𝓝[≠] (0 : ℂ), A z ≠ 0 := by simpa only [Complex.ofReal_zero] using h1
      have h1' : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → A z ≠ 0 := eventually_nhdsWithin_iff.1 h1c
      have h2 := (Complex.continuous_ofReal.tendsto 0).eventually h1'.eventually_nhds
      filter_upwards [nhdsWithin_le_nhds hside, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with s hs1 hs2 hs3
      have hs3' : s ≤ 0 := le_of_lt hs3
      refine ⟨by simpa [hs3'] using hs1, ?_⟩
      have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt hs3)
      filter_upwards [nhdsWithin_le_nhds hs2,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with w hw hw'
      exact hw hw'
    obtain ⟨s, h0s, h1s⟩ := hneg.exists
    obtain ⟨w, hw0, hw1⟩ := (h0s.and h1s).exists
    exact hw1 hw0

/-! ## Review M-1: the germ at the point itself (the reviewer's counterexample and proof, a
permanent control) -/

/-- The isolated-point family: the germ `1` at `0`, the germ `0` elsewhere. -/
def iso (s : ℝ) : M (s : ℂ) := algebraMap ℂ (M (s : ℂ)) (if s = 0 then 1 else 0)

/-- **The punctured form of D-C (v1's mutant C3) holds for `iso` at every point** (the punctured neighbourhood never sees the
isolated germ). -/
theorem iso_punct : ∀ r (_ : r ∈ (Set.univ : Set ℝ)), ∃ A : ℂ → ℂ,
    ∀ᶠ s : ℝ in 𝓝[≠] r, ∀ _ : s ∈ (Set.univ : Set ℝ),
      ∃ h : MeromorphicAt A s, iso s = mk (s : ℂ) A h := by
  intro r _
  refine ⟨fun _ => 0, ?_⟩
  by_cases hr : r = 0
  · subst hr
    filter_upwards [self_mem_nhdsWithin] with s hs _
    refine ⟨MeromorphicAt.const 0 _, ?_⟩
    have hs' : ¬ s = 0 := hs
    unfold iso; simp only [hs', ite_false]; rfl
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hr)] with s hs _
    refine ⟨MeromorphicAt.const 0 _, ?_⟩
    have hs' : ¬ s = 0 := hs
    unfold iso; simp only [hs', ite_false]; rfl

/-- **Negative control (review M-1).** `iso` is **not** coherent: D-C constrains the germ at `r`
itself, which the punctured form does not, so v1's C3 is not equivalent on open `I` (here `ℝ`). -/
theorem not_coh_iso : ¬ CohF Set.univ fun s _ => iso s := by
  intro h
  obtain ⟨A, eA⟩ := h 0 trivial
  obtain ⟨hm0, e0⟩ := eA.self_of_nhds trivial
  have e0' : algebraMap ℂ (M ((0 : ℝ) : ℂ)) 1 = mk _ A hm0 := by
    rw [← e0]; show _ = iso 0; simp [iso]
  have h1 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), A w = 1 := by
    simpa only [Complex.ofReal_zero] using eq_const_of_mk hm0 e0'
  have h1' : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), z ≠ 0 → A z = 1 := eventually_nhdsWithin_iff.1 h1
  have h2 := (Complex.continuous_ofReal.tendsto 0).eventually h1'.eventually_nhds
  have hs : ∀ᶠ s : ℝ in 𝓝[≠] 0, (∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 0) ∧
      ∀ᶠ w in 𝓝[≠] (s : ℂ), A w = 1 := by
    filter_upwards [nhdsWithin_le_nhds eA, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with s hs1 hs2 hs3
    obtain ⟨hm, e⟩ := hs1 trivial
    have hs3' : ¬ s = 0 := hs3
    have e' : algebraMap ℂ (M (s : ℂ)) 0 = mk _ A hm := by
      rw [← e]; show _ = iso s; simp [iso, hs3']
    refine ⟨eq_const_of_mk hm e', ?_⟩
    have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs3'
    filter_upwards [nhdsWithin_le_nhds hs2, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)]
      with w hw hw'
    exact hw hw'
  obtain ⟨s, h0s, h1s⟩ := hs.exists
  obtain ⟨w, hw0, hw1⟩ := (h0s.and h1s).exists
  rw [hw0] at hw1; exact zero_ne_one hw1

/-! ## The run on `1/x` (as ADR 0042's tests) -/

/-- `X` has no local logarithm at `0` (ADR 0042's control). -/
theorem no_log_X_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = X 0 := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, h0, hX⟩
  apply h0
  have hgX : g =ᶠ[𝓝[≠] 0] id := ((mk_eq_mk 0 hg.meromorphicAt (MeromorphicAt.id 0)).1 hX.symm)
  exact eq_of_punctured 0 hg.continuousAt continuousAt_id hgX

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

theorem inv_x_cond {s : ℝ} (hs : 0 < s) : ∀ cd ∈ (Expr.inv .x).conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp [Expr.Cond.RealHoldsAt, realValAt, ne_of_gt hs]

/-- **The path test (checklist item 5).** `integrateExpr (1/x)` answers `integral` (the conclusion
names the run's answer). On `I = (0, ∞)`, with **any** family of the run's maps:
- (A6-Z) the points with a branch of the log argument `x` form a set in `codiscreteWithin I`;
- and in fact every point of `I` has one (the honest side of `excluded_meets_I`);
- (A6-NV) near `r = 1`, every hypothesis and the whole conclusion of A5a-R hold, the
  real-integrand clause included (v2, L-5). -/
theorem path_inv_x_a6 : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    (∀ φ : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ Set.Ioi (0 : ℝ)),
        IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →
      {s : ℝ | ∀ hs : s ∈ Set.Ioi (0 : ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∈
          codiscreteWithin (Set.Ioi (0 : ℝ)) ∧
      ∀ s (hs : s ∈ Set.Ioi (0 : ℝ)), ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)) ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 1, ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep (Expr.inv .x).subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
        ∃ hF : AnalyticAt ℂ (cval (toK (.inv .x))) s,
          (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK (.inv .x))) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 s, cval (toK (.inv .x)) t = ((realValAt t (.inv .x) : ℝ) : ℂ) := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, -⟩ := inv_x_run
  refine ⟨rc, o, h, c, hc, hr, fun φ hφ => ⟨?_, fun s hs => ?_⟩, ?_⟩
  · have := (run_branches_codiscrete _ rc o h c hc _ isOpen_Ioi
      (fun s hs => inv_x_cond hs) φ hφ).1 (1, Lvl.x o.n) (by rw [hlogs]; exact List.mem_singleton_self _)
    exact this
  · -- `φ s x = X`, analytic and nonzero at `s > 0`
    rw [(hφ s hs).2.1]
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Set.mem_Ioi.1 hs)
    exact (branch_exists_iff _ _).2 ⟨id, analyticAt_id, hs0, rfl⟩
  · filter_upwards [integral_germ_real_nonvacuous _ rc o h c hc hr (r := 1)
      (inv_x_cond one_pos)] with s ⟨_, φ, hφ, _, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩
    exact ⟨φ, hφ, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩

/-! ## Negative control: a checked certificate whose excluded set meets `I` -/

/-- On `e = x`, the run's certificate with a cancelling pair `1·log x − 1·log x` added is still
checked (S14′ admits vacuous terms). -/
def ctlPair : Bool :=
  match integrateExpr .x with
  | .ran _ o _ (.integral c _) =>
      checkTowerIntegral o.T o.top
        ⟨c.v, ((1 : ℚ), Lvl.x o.n) :: ((-1 : ℚ), Lvl.x o.n) :: c.logs, c.roots⟩
  | _ => false

theorem ctlPair_ok : ctlPair = true := by decide +kernel

/-- **Negative control (A6-Z is not "no exclusions").** On `I = ℝ`, where `x`'s conditions (none)
hold everywhere, a checked certificate for the run's tower on `x` has an excluded point inside
`I`: at `0`, for every map of the run, its log argument `x` has no local logarithm. Yet A6-Z's
codiscreteness holds for it. (Non-vacuous, item 12: the certificate passes `checkTowerIntegral`,
and the point is a genuine zero of the argument; the integrand `x` is analytic there.) -/
theorem excluded_meets_I : ∃ (rc : RepCert) (o : RepOut) (_ : repOf .x rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (_ : checkTowerIntegral o.T o.top c = true),
    ((1 : ℚ), Lvl.x o.n) ∈ c.logs ∧
    ∀ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep Expr.x.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →
      (0 : ℝ) ∉ {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∧
      {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = φ s hs (Lvl.x o.n)} ∈
          codiscreteWithin (Set.univ : Set ℝ) := by
  have := ctlPair_ok
  unfold ctlPair at this
  split at this
  · rename_i rc o h c0 _ _
    refine ⟨rc, o, h, _, this, List.mem_cons_self, fun φ hφ => ⟨fun h0 => ?_, ?_⟩⟩
    · obtain ⟨b, hb, e⟩ := h0 trivial
      rw [(hφ 0 trivial).2.1] at e
      exact no_log_X_at_zero ⟨b, by simpa using hb, by simpa using e⟩
    · exact (run_branches_codiscrete _ rc o h _ this Set.univ isOpen_univ
        (fun s _ cd hcd => by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd)
        φ hφ).1 _ List.mem_cons_self
  · simp at this

/-! ## A6-B: a period is reached, and the periods are not everything -/

/-- **Honest control (A6-B).** For `∫ 1/x` at `1`, the principal branch and the branch `+ 2πi`
give antiderivative germs differing by the nonzero period `2πi`. -/
theorem branch_change_nonzero : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧
    ∃ (φ : Lvl o.n →+* M ((1 : ℝ) : ℂ)) (ℓ ℓ' : Lvl o.n → M ((1 : ℝ) : ℂ)),
      LogBranches _ φ c ℓ ∧ LogBranches _ φ c ℓ' ∧
      antiGerm _ φ c ℓ (fun _ _ => 0) - antiGerm _ φ c ℓ' (fun _ _ => 0) =
        algebraMap ℂ _ (2 * Real.pi * Complex.I) ∧
      (2 * Real.pi * Complex.I : ℂ) ∈ periods c := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, hroots⟩ := inv_x_run
  obtain ⟨-, ⟨φ, hφ, -⟩, -⟩ := integral_germ_real _ rc o h c hc hr 1 (inv_x_cond one_pos)
  have hlog : AnalyticAt ℂ Complex.log ((1 : ℝ) : ℂ) := analyticAt_clog (by simp)
  have hlog' : AnalyticAt ℂ (fun z => Complex.log z + 2 * Real.pi * Complex.I) ((1 : ℝ) : ℂ) :=
    hlog.add analyticAt_const
  let ℓ : Lvl o.n → M ((1 : ℝ) : ℂ) := fun _ => mk _ _ hlog'.meromorphicAt
  let ℓ' : Lvl o.n → M ((1 : ℝ) : ℂ) := fun _ => mk _ _ hlog.meromorphicAt
  have hne : ∀ᶠ z in 𝓝 ((1 : ℝ) : ℂ), z ≠ 0 := continuousAt_id.eventually_ne (by simp)
  have hb : ∀ (g : ℂ → ℂ) (hg : AnalyticAt ℂ g ((1 : ℝ) : ℂ)),
      (∀ z, z ≠ 0 → Complex.exp (g z) = z) → LogBranches _ φ c (fun _ => mk _ g hg.meromorphicAt) := by
    intro g hg hexp cu hcu
    rw [hlogs, List.mem_singleton] at hcu
    subst hcu
    refine ⟨⟨_, hg, rfl⟩, ?_⟩
    rw [hφ.2.1, expAn_mk hg, X, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    exact hexp z hz
  refine ⟨rc, o, h, c, hc, hr, φ, ℓ, ℓ', hb _ hlog' fun z hz => ?_, hb _ hlog fun z hz => ?_, ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_two_pi_mul_I, mul_one]
  · exact Complex.exp_log hz
  · simp only [antiGerm, hlogs, hroots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Rat.cast_one, one_mul, ℓ, ℓ']
    rw [sub_eq_iff_eq_add,
      show algebraMap ℂ (M ((1 : ℝ) : ℂ)) (2 * Real.pi * Complex.I) =
        mk _ (fun _ => 2 * Real.pi * Complex.I) (MeromorphicAt.const _ _) from rfl,
      add_left_comm, add_right_inj, mk_add, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring
  · have hm : ((1 : ℚ), Lvl.x o.n) ∈ c.logs := by rw [hlogs]; exact List.mem_singleton_self _
    exact AddSubgroup.subset_closure (.inl ⟨(1, Lvl.x o.n), hm, by simp⟩)

/-- **Negative control (A6-B).** The periods of `∫ 1/x`'s certificate are `2πiℤ`: `1` is not one
of them, so A6-B's conclusion is not "any constant". -/
theorem one_not_mem_periods : ∃ (rc : RepCert) (o : RepOut) (h : repOf (.inv .x) rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr (.inv .x) = .ran rc o h (.integral c hc) ∧ (1 : ℂ) ∉ periods c := by
  obtain ⟨rc, o, h, c, hc, hr, hlogs, hroots⟩ := inv_x_run
  refine ⟨rc, o, h, c, hc, hr, fun h1 => ?_⟩
  have hset : ({p | ∃ cu ∈ c.logs, p = 2 * Real.pi * Complex.I * ((cu.1 : ℚ) : ℂ)} ∪
      {p | ∃ rs ∈ c.roots, ∃ α ∈ rootsC rs, p = 2 * Real.pi * Complex.I * α} : Set ℂ) =
      {2 * Real.pi * Complex.I} := by
    ext p; simp [hlogs, hroots]
  unfold periods at h1
  rw [hset, AddSubgroup.mem_closure_singleton] at h1
  obtain ⟨k, hk⟩ := h1
  have := congrArg Complex.re hk
  simp at this

/-! ## A6-C: beyond the certified interval, and a control where the condition fails -/

/-- Whether a run answers `integral`. -/
def isInt {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → Bool
  | .integral .. => true
  | .refused _ => false

set_option maxRecDepth 100000 in
theorem nv3_log : isInt (integrateC (.inv .x) (.log .x) 2) = true := by decide +kernel

/-- **Path test (A6-C).** `integrateC (1/x) (log x) 2` answers `integral`, certified on an interval
of radius at most `1` around `2`; A6-C gives `(log x)′ = 1/x` at `r = 100`, outside it. -/
theorem path_integrateC_far :
    HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 100 (.inv .x)) 100 := by
  have h := nv3_log
  revert h
  cases hr : integrateC (.inv .x) (.log .x) 2 with
  | integral c s hw hid hfam p hs =>
    intro _
    refine integrateC_hasDerivAt_all _ _ _ hr 100 fun cd hcd => ?_
    simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
    rcases hcd with rfl | rfl <;> norm_num [Expr.Cond.RealHoldsAt, realValAt]
  | refused w => simp [isInt]

/-- **Negative control (A6-C at a point where the conditions fail).** At `r = 0` the integrand's own
condition (`1/x`: `x ≠ 0`) fails, and so does the conclusion: the real reading of `log x`
(`Real.log`, i.e. `log |x|`) is not differentiable at `0`. (This does not separate `G`'s conditions
from `e`'s; `k1_false` does, review L-2.) -/
theorem integrateC_zero_fails :
    ¬ (∀ cd ∈ (Expr.inv .x).conditions ++ (Expr.log .x).conditions, cd.RealHoldsAt 0) ∧
    ¬ HasDerivAt (fun t => realValAt t (.log .x)) (realValAt 0 (.inv .x)) 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (.nonzero .x) (by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins])
    simp [Expr.Cond.RealHoldsAt, realValAt] at this
  · have hc : ContinuousAt Real.log 0 := by simpa [realValAt] using h.continuousAt
    exact (Real.continuousAt_log_iff.1 hc) rfl

/-! ## Review L-2: `G`'s conditions are needed (the reviewer's counterexample and proof, a
permanent control) -/

set_option maxRecDepth 100000 in
theorem k1_run : isInt (integrateC (.rat 1) (.exp (.log .x)) 2) = true := by decide +kernel

/-- **Negative control (review L-2).** At `−1` the integrand `1` has no conditions, `G = exp (log x)` reads as `|t|`, and
`(|t|)′ = −1 ≠ 1`. -/
theorem k1_false : (∀ cd ∈ (Expr.rat 1).conditions, cd.RealHoldsAt (-1)) ∧
    ¬ HasDerivAt (fun t => realValAt t (.exp (.log .x))) (realValAt (-1) (.rat 1)) (-1) := by
  refine ⟨by simp [Expr.conditions, Expr.subterms, Expr.post, Expr.ins], fun h => ?_⟩
  have hf : (fun t : ℝ => -t) =ᶠ[𝓝 (-1)] fun t => realValAt t (Expr.exp (.log .x)) := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    simp only [realValAt]
    rw [Real.exp_log_of_neg ht]
  have h2 := (h.congr_of_eventuallyEq hf).unique ((hasDerivAt_id (-1 : ℝ)).neg)
  norm_num [realValAt] at h2

/-- **v1's mutant K1 (A6-C without `G`'s conditions) is false**: it would give `HasDerivAt` at `−1` for this run. -/
theorem k1_mutant_false
    (H : ∀ (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ} {hsample},
      integrateC e G x₀ = .integral c s hw hid hfam p hsample → ∀ r : ℝ,
      (∀ cd ∈ e.conditions, cd.RealHoldsAt r) →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r) : False := by
  have h := k1_run
  revert h
  cases hr : integrateC (.rat 1) (.exp (.log .x)) 2 with
  | integral c s hw hid hfam p hs =>
    intro _
    exact k1_false.2 (H _ _ _ hr (-1) k1_false.1)
  | refused w => simp [isInt]

end Risch.Analytic.TestsA6a

#print axioms Risch.Analytic.A6.coherent_of_gens
#print axioms Risch.Analytic.A6.run_gens
#print axioms Risch.Analytic.A6.run_coherent
#print axioms Risch.Analytic.A6.branch_codiscrete
#print axioms Risch.Analytic.A6.run_branches_codiscrete
#print axioms Risch.Analytic.A6.run_branches_exist
#print axioms Risch.Analytic.A6.conditions_eventually
#print axioms Risch.Analytic.A6.integral_germ_real_nonvacuous
#print axioms Risch.Analytic.A6.antiGerm_sub_mem_periods
#print axioms Risch.Analytic.A6.sub_antiGerm_const
#print axioms Risch.Analytic.A6.integrateC_hasDerivAt_all
#print axioms Risch.Analytic.TestsA6a.not_coh_jump
#print axioms Risch.Analytic.TestsA6a.path_inv_x_a6
#print axioms Risch.Analytic.TestsA6a.excluded_meets_I
#print axioms Risch.Analytic.TestsA6a.branch_change_nonzero
#print axioms Risch.Analytic.TestsA6a.one_not_mem_periods
#print axioms Risch.Analytic.TestsA6a.path_integrateC_far
#print axioms Risch.Analytic.TestsA6a.integrateC_zero_fails
#print axioms Risch.Analytic.TestsA6a.not_coh_iso
#print axioms Risch.Analytic.TestsA6a.k1_mutant_false
```

### `KernelA6a.lean`

```lean

/-! # ADR 0049 (stage A6a): the root-sum path test (kernel)

Appended after `DraftA6a.lean` and `TestsA6a.lean` (no `import` line). The run on `1/(x² + 1)` is
ADR 0042's `e2_atan` (`decide +kernel`, 22 s and 7.7 GB alone there), copied. On `I = ℝ`, where
`x² + 1 ≠ 0`, A6-Z holds for the root-sum terms `x + 2α` (`α² = −1/4`), and A6-NV gives the full
A5a-R meaning near `0`. -/

noncomputable section

namespace Risch.Analytic.KernelA6a

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Build Risch.Interval Risch.M2I Risch.Trig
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

theorem e2_cond (s : ℝ) : ∀ cd ∈ e2.conditions, cd.RealHoldsAt s := by
  intro cd hcd
  simp [e2, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hcd
  subst hcd
  simp only [Expr.Cond.RealHoldsAt, realValAt]
  have : (0 : ℝ) < s * s + 1 := by nlinarith
  exact ne_of_gt (by exact_mod_cast this)

/-- **The root-sum path test.** `integrateExpr (1/(x² + 1))` answers `integral` with one root sum.
On `I = ℝ`, for **any** family of the run's maps, every root-sum term's branch points form a set
in `codiscreteWithin ℝ` (A6-Z, through `rootArg_coherent`); and near `0` every hypothesis and the
conclusion of A5a-R hold (A6-NV), root branches included. -/
theorem path_atan_a6 : ∃ (rc : RepCert) (o : RepOut) (h : repOf e2 rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true),
    integrateExpr e2 = .ran rc o h (.integral c hc) ∧ c.roots ≠ [] ∧
    (∀ φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)),
      (∀ s (hs : s ∈ (Set.univ : Set ℝ)),
        IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs)) →
      ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, {s : ℝ | ∀ hs : s ∈ (Set.univ : Set ℝ),
        ∃ b ∈ AnG (s : ℂ), expAn (s : ℂ) b = rootArg (s : ℂ) (φ s hs) rs α} ∈
          codiscreteWithin (Set.univ : Set ℝ)) ∧
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∃ φ : Lvl o.n →+* M (s : ℂ),
      IsRep e2.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) φ ∧
      ∃ (ℓ : Lvl o.n → M (s : ℂ)) (ρ : RootSumX o.n → ℂ → M (s : ℂ)),
        LogBranches (s : ℂ) φ c ℓ ∧ RootBranches (s : ℂ) φ c ρ ∧
        ∃ hF : AnalyticAt ℂ (cval (toK e2)) s,
          (antiGerm (s : ℂ) φ c ℓ ρ)′ = mk (s : ℂ) (cval (toK e2)) hF.meromorphicAt ∧
          ∀ᶠ t : ℝ in 𝓝 s, cval (toK e2) t = (realValAt t e2 : ℂ) := by
  obtain ⟨rc, o, h, c, hc, rs, hr, -, hroots, -⟩ := e2_run
  refine ⟨rc, o, h, c, hc, hr, by simp [hroots], fun φ hφ => ?_, ?_⟩
  · exact (run_branches_codiscrete _ rc o h c hc Set.univ isOpen_univ
      (fun s _ => e2_cond s) φ hφ).2
  · filter_upwards [integral_germ_real_nonvacuous _ rc o h c hc hr (r := 0) (e2_cond 0)]
      with s ⟨_, φ, hφ, _, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩
    exact ⟨φ, hφ, ℓ, ρ, hℓ, hρ, hF, hg, hreal⟩

end Risch.Analytic.KernelA6a

#print axioms Risch.Analytic.KernelA6a.path_atan_a6
```
