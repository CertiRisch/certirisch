# ADR 0046: the analytic model, stage A7 (the pointwise analytic meaning of the algebraic routes' `integral` answers: G0, Hyp, HypB, HypK)

- **Status:** **signed off by the lead (2026-11-20) as draft v1** (`d7ec62c5`), "with the lows folded in at A7-b".
  - The review (`notes/reviews/2026-11-20-adr46.md`) found no blocking finding and six Lows (L-1 to L-6). The lead's brief directs each one's resolution at the build (the note's Resolutions).
  - The lead's answers to A7-Q1 to A7-Q3 (2026-11-20) are under Decisions.
  - Built as A7-b (Build log below). It stops for trust-base sign-off before the gate.
- **Number:** reserved in `RESERVED.md` on `main` (rule 14b). The reservation commit is `5754c060` on `adr-a7`, merged docs-only at `015b3dcc`.
- **From:**
  - ADR 0042 (A5a, signed off as v2, built and merged `03954016`), whose roadmap row "A7" this is;
  - ADR 0041's Part III;
  - the A7 scoping report (`~/scratch/a7-scope/REPORT.md`, 2026-11-19);
  - **ADR 0011 amendment A** (the Hyp family's complete certificates `fullCert`, built and merged `7d5db226`).
- **The lead's decisions** (2026-11-20):
  - A7-D1 settled at the route level by amendment A: the Hyp family reads its full certificates directly.
  - D2–D5 as the scoping recommended.
  - A7-D3 by measurement: Hyp, HypB and HypK path tests run on literal inputs; G0 is a recorded stand-in.
  - The G0 section is kept as drafted.
- **Session:** the analytic-model session; branch `adr-a7`, worktree `~/scratch/wt-a7` (from `main` at `b05626d3`, then `015b3dcc`).
- **Lean draft:** `~/scratch/a7/lean/DraftA7.lean` (773 lines), `TestsA7.lean` (128) and `KernelA7.lean` (473).
  - The repo copy is in `notes/research/analytic-model/adr46/`, with the mutation spec and the kernel measurement record.
  - Appendix A has the draft and the tests verbatim. The kernel file is cited by path and sha256: 330 of its 473 lines are generated corpus data and the corpus files' helper header.
  - Compiled at `5754c060` (`main` at `220102df` plus the reservation row; `lake build Risch`: 4,821 jobs).

## Brief

> ADR 0011 amendment A is on main (merge 7d5db22): reserve A7's ADR
> number and draft the Hyp-family sections now, reading the full
> certificates directly, with the kernel results from
> ~/scratch/a7/kernel/RESULTS.md (Hyp/HypB/HypK path tests on literal
> inputs; G0 a recorded stand-in). Full checklist; stop for my review
> brief.

Earlier instructions on A7 (2026-11-20), in force:

> Draft A7's ADR from ~/scratch/a7-scope/REPORT.md once ADR 0011 amendment A (the Hyp family's complete certificates) is built and on main, reading the full certificates directly (decision D1 settled at the route level). Families G0, Hyp, HypB, HypK first; D2–D5 as the scoping recommended; measure one kernel path test per family before committing to stand-ins. Full checklist (--strict-listings); stop for my review brief.

> A7-D3: first try the cheaper option, time-boxed (about an hour): decide +kernel on each family's own entry point (rischHyp etc.) with the stored input, under the lock with the corrected measurement; if a family fits Test/Kernel/ (120 s, 12 GB), its path test kernel-checks the family's run, with the router's dispatch pinned by the existing #guards as a recorded stand-in; any family that doesn't fit uses the stand-in for its whole path, recorded with these measurements. Keep the G0 section as drafted.

## Summary

1. **What A7 states.** For each of the four algebraic families, an `integral` answer of the router is read as a statement about **germs of functions at any `z₀ ∈ ℂ`**:
   - The answer's complete antiderivative, read through the realization's embedding into the germ field `M z₀` with chosen local logarithms, is a germ whose derivative is the integrand's germ.
   - This holds for every branch choice `(L, D)` of the integrand meeting A5a's four `kbridge` hypotheses, and for every choice of the antiderivative's branches.
   - The four antiderivatives, in A5a's terms:
     - **G0:** v1's certificate on the curve's field, A5a's `antiGerm` unchanged, `φ = K.val ∘ R.ρ`.
     - **Hyp:** `∫A + (h + b)·Y`. `∫A` is amendment A's `baseInt A`, a v1 certificate read by A5a's `antiGerm` through `φ = ι ∘ R.ev`. `Y = ι R.y`.
     - **HypB:** `∫A + w·Y + Σ c·(λ⁺ − λ⁻)`, with conjugate log pairs of `a ± b·Y`.
     - **HypK:** as HypB over `ℚ(√d)`, through `ι ∘ R.evK`. It holds for every realization, so for **both** embeddings of `ℚ(√d)` (A7-D4).
2. **Two layers per family (A7-D2).**
   - **A structure form** (A7-G0-S, A7-H-S, A7-B-S, A7-K-S): for every producer and every realization in a differential field embedded in `M z₀`. These are amendment A's S-E7d (`rischHyp_fullCert` etc.) and ADR 0009's `integral_identity`, read in the germ field.
   - **A route headline** per entry point, seven in all:
     - G0 through `routeExpr` and through `routeExpr3`'s `.base (.base …)`;
     - Hyp, HypB, HypK on `routeExpr3`'s normalized routes;
     - the same three unnormalized, through `routeExpr3`'s `.base`.

     Each states that a realization **exists** (from the route's signed-off soundness theorem at the values field) and that the germ identity holds through **every** realization.
3. **Scoping corrections, settled:**
   - **C1:** A5a's branch layer applies unchanged to G0 and to every family's even part `∫A`. The Hyp family's logs are conjugate pairs, with a new pair layer (D-P).
   - **C2:** amendment A made `∫A` part of the certificate, so A7 reads the full certificate. There is no `A = 0` hypothesis and no leftover integrand.
4. **A degenerate witness found while drafting (D-NZ).** `checkLog` accepts a log term with `a = b = 0`:
   - its `logOdd` is `0`, so it changes nothing (`checkLog_zero_term`, a test);
   - both its arguments are `0`, which have no logarithm;
   - read naively, the pair layer would be **unsatisfiable everywhere** for such a certificate, and the headline vacuous.

   The fix: the antiderivative and the pair branches range over the **nondegenerate terms** only (`nzB`, `nzK`). A zero term contributes `c·((log 0)′ − (log 0)′) = 0` to amendment A's value (`logDeriv 0 = 0`), so nothing is lost. The proof drops those summands (`sum_map_filter_of_zero`).
   - Every nondegenerate term's arguments are nonzero in every realization (A7-B-X, A7-K-X).
   - The mutants H10 and H11 (the filter removed) are caught.
5. **Kernel path tests** (A7-D3, measured under the lock; `RESULTS.md`, Commands run):
   - **Hyp, HypB, HypK:** the entry point's run on the literal stored input is kernel-checked. It checks that the run's complete certificate exists **and is not degenerate**: `h + b ≠ 0` for Hyp; a nondegenerate log term for HypB and HypK.
   - **Recorded stand-ins (item 6):** the router's dispatch `hr` and the literal input's agreement `hlit`, each pinned by a compiled `#guard`.
   - **G0:** it does not fit (over 12 GB in every form tried), so its path test is a recorded stand-in for the whole path.
   - All three files together: exit 0, 68.06 s, 9,184,400 KB.
6. **Checklist results:**
   - the failure-site table has 14 rows, exit 0;
   - mutation `--strict-listings`: see item 8;
   - axioms: 25 declarations printed, all `[propext, Classical.choice, Quot.sound]`;
   - no `sorry`.
7. **Not proved here, and labelled so:**
   - that some `(z₀, L, D)` with `KHyps` exists for each corpus entry (the integrand layer's per-answer non-vacuity). It is A5a's layer, unchanged: argued at real points where ADR 0026's conditions hold, general case at A4-NG;
   - that the excluded sets are discrete (A6).
8. **Estimate for the build, A7-b:** 2,000–2,700 lines, including the statement check (Stages).

## Decisions for the lead (answered, 2026-11-20)

The lead's answers, verbatim: "Q1 restate G0 in the embedding form (one form throughout, for A5b's composition), unless disproportionate; Q2 D-NZ for this ADR, plus a recorded follow-up amendment to tighten checkLog to reject zero log terms (a = b = 0) in the Hyp-family route ADRs; Q3 the G0 stand-in accepted."

At sign-off: "My earlier follow-up to tighten checkLog is dropped (no gain in meaning)", and D-NZ is widened (review L-1).

The questions as drafted:


The lead has already settled D1–D5. Three points came up in drafting:

1. **A7-Q1, the form of the Hyp-family realizations (recommended: as drafted).**
   - The route meanings put the Hyp family's realization in an intermediate field `K'` of the values field `F ⊆ M z₀` (`hypReads`'s `K ⊆ L`).
   - So the Hyp statements take any differential field `K` with an algebra embedding `ι : K →ₐ[ℂ] M z₀` that commutes with `′`, with `ι := F.val ∘ K'.val` (`embOf`).
   - The alternative is to transport each realization to `K'.map F.val`: about 80–150 lines per family, for no gain in meaning.
   - **G0 is kept as drafted** (intermediate fields of `M z₀`, with any compatible derivation). It is the special case `ι = K.val`; the build can restate it in the embedding form if the lead prefers one form.
2. **A7-Q2, D-NZ (recommended: as drafted).** Range the pair layer over nondegenerate terms only (Summary 4).
   - Alternative (a): make `checkLog` reject zero terms. That is a change to a signed-off checker (ADR 0013's F2), and A7-S1 would fire.
   - Alternative (b): keep the vacuous reading and record it.
3. **A7-Q3, the G0 path test (recorded as a stand-in).** No kernel form of G0's run fits 12 GB on its smallest trig entry, including the literal stored input (RESULTS.md: past 12 GB at 31.6 s). The whole path is a stand-in:
   - the route's answer is pinned by `#guard isFam`;
   - `path_g0` is A7-G0-3 on that entry, with the answer as hypothesis `hr`.

   Re-running G0's kernel test after a kernel-time improvement of the v1 solver on curve towers is a follow-up. It is not part of A7.

## Context

- **ADR 0042 (A5a)** read `integrateExpr`'s `integral` answers as germs at `z₀`:
  - the integrand layer is `kbridge`'s four hypotheses on a branch choice `(L, D)`;
  - the antiderivative's branch layer is `LogBranches`, `RootBranches`, `antiGerm`;
  - the excluded points are `branch_exists_iff`.

  Its roadmap assigned the algebraic routes to A7.
- **The scoping report** (`~/scratch/a7-scope/REPORT.md`) found two corrections:
  - **C1:** A5a's branch layer fits G0 only; the Hyp family has conjugate log pairs.
  - **C2:** the Hyp family's `integral` left the even part `A` as an integrand. Its addendum showed `A ≠ 0` answers exist (the `e1`, `e2` probes).
- **ADR 0011 amendment A** answered C2 at the route level:
  - `baseInt A := risch Tower.base A` (always `integral`, `baseInt_check`);
  - the complete certificates `HypFull`, `HypBFull`, `HypKFull`;
  - `fullCert`;
  - the amended meanings, with values `HypFull.val` etc.;
  - the S-E7d lemmas `rischHyp_fullCert`, `rischHypB_fullCert`, `rischHypK_fullCert`: `R.srcVal = fullCert's value` in every realization, for every producer.

  A7 reads these directly.

## Scope

- **In:**
  - the four families' `integral` answers at every entry point the routers reach them through: G0 through `routeExpr` and `routeExpr3`'s `.base (.base …)`; Hyp, HypB, HypK normalized (`routeExpr3`) and unnormalized (`routeExpr3`'s `.base`);
  - the structure forms;
  - the pair layer;
  - the excluded points' nondegeneracy lemmas;
  - path tests.
- **Out:**
  - G0X, G0F, Sub, G0K, Sq. They are later A7 parts, as the scoping estimated, and amendment A's pattern covers G0X and Super's certificates since `220102df`.
  - The `notElementary` answers (A3's transfer covers the trig route).
  - **Tor, Jac and JacK** (A7-b, review L-6). Amendment A's `fullCert` covers them too (`HypKFull`-valued, `rischTor_fullCert` etc.), but no `routeExpr3` route reaches them. Their germ reading belongs with the later A7 parts, through `hypK_germ_struct`'s pattern (they share `HypKFull.val`).
  - Discreteness of the excluded sets (A6).
  - The general integrand-layer non-vacuity (A4-NG).
  - Routing changes: A7 changes no run, so item 11 does not apply.

## Definitions for sign-off (Lean text: Appendix A)

| id | Lean | what |
|---|---|---|
| D-K | `KHyps e z₀ L D` (structure, `Prop`) | A5a's four `kbridge` hypotheses (`hL`, `hnz`, `hexp`, `hlogA`), verbatim, bundled |
| D-G0R | `G0GermReads e inp ic z₀ L D` | G0's headline conclusion: `e` defined in `D`'s structure; `∃ hF` (the integrand's reading is analytic at `z₀`); ∃ a `D`-stable `K ⊆ M z₀` and `R : OrigRealization inp ℂ K` with `R.srcVal f` = the germ; ∀ such `K`, `R` with that source value, ∀ `ℓ`, `ρ` with `LogBranches`/`RootBranches` at `φ = K.val ∘ R.ρ`: `(antiGerm z₀ φ ic ℓ ρ)′` = the germ |
| D-NZ | `nzB`, `nzK` | the log terms with `¬ (a = 0 ∧ b = 0)` (`List.filter`) |
| D-P | `PairBranches z₀ logs u v lp lm` | for every term `l` in `logs`: `lp l`, `lm l` analytic (`AnG`) with `expAn (lp l) = u l`, `expAn (lm l) = v l` |
| D-AH | `antiHyp z₀ φ Y f ℓ ρ` | `antiGerm z₀ φ f.base ℓ ρ + φ f.odd * Y` |
| D-AB | `antiHypB z₀ φ Y f ℓ ρ lp lm` | `antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + Σ_{l ∈ nzB f.logs} c·(lp l − lm l)` |
| D-AK | `antiHypK z₀ φ φk Y f ℓ ρ lp lm` | as D-AB with `φk f.w`, `φk (const c)`, over `nzK` |
| D-HR, D-BR, D-KR | `HypGermReads`, `HypBGermReads`, `HypKGermReads` | the Hyp family's headline conclusions: as D-G0R, with realizations in any differential field `K` with `ι : K →ₐ[ℂ] M z₀` commuting with `′` (A7-Q1). The branches are at `φ = ι ∘ R.ev` (and `φk = ι ∘ R.evK`), with `Y = ι R.y`, and pair branches of `ι(a ± b·y)` over the nondegenerate terms |
| (helper) | `inGerm`, `embOf` | `K.val ∘ ψ`; `F.val ∘ K'.val` |

**Sanity tests** (rule: definitions come with tests that fail on a vacuous or trivial version):
- `nzB` drops exactly the zero terms (`decide` on a four-term list: 3 kept).
- `PairBranches` is silent at a zero of an argument (`pair_silent_at_zero`) and met nearby (`pair_met_at_one`).
- `antiHyp` and `antiHypB` reduce to `∫A` (respectively `∫A + w·Y`) when the odd part or the log part is degenerate.
- The reads' existence halves are consumed by `*Reads_realization` (non-vacuity: G3 and H13 are caught).
- `baseInt` is empty on `0`, is `x²/2` on `x` and has one log term on `1/x` (`#guard`s).

## Statements for sign-off (Appendix A)

| id | Lean | statement (abridged; the Lean text is the statement) |
|---|---|---|
| A7-G0-T | `certVal_coe` | `((certVal ℂ ψ ic : K) : M z₀) = certVal ℂ (K.val ∘ ψ) ic` for any intermediate field with a compatible derivation |
| A7-G0-C | `certVal_eq_antiGerm_deriv` | `certVal ℂ φ ic = (antiGerm z₀ φ ic ℓ ρ)′` for every ring hom `φ` and branches |
| **A7-G0-S** | `g0_germ_struct` | any `inp`; any `c` passing `checkParam` and `checkSrc`; any `ic` passing `checkTowerIntegral`; any compatible `K ⊆ M z₀`; any `R`; any branches: `(antiGerm z₀ (K.val ∘ R.ρ) ic ℓ ρ)′ = R.srcVal f` |
| **A7-G0** | `g0_germ` | `hr : routeExpr pr e = .g0 p hp hk s (.answer c hc hs (.integral ic hic))` → `∀ z₀ L D, KHyps → G0GermReads` |
| **A7-G0-3** | `g0_germ3` | the same with `hr : routeExpr3 … = .base (.base (.g0 …))` |
| A7-G0-X | `g0_branch_ne_zero` | for a checked `ic`, no `K.val (ψ uᵢ)` and no `rootArg` is `0` |
| A7-E1 | `certVal_map` | `ι (certVal ℂ ψ ic) = certVal ℂ (ι ∘ ψ) ic` for an embedding commuting with `′` |
| A7-E2 | `pairSum_deriv` | with constant coefficients and `PairBranches`, `(Σ c·(lp − lm))′ = Σ c·(logDeriv u − logDeriv v)` |
| **A7-H-S** | `hyp_germ_struct` | every producer; `hf : (rischHyp prod inp).fullCert = some f`; every `K`, `ι`; every `R : HypRealization inp ℂ K`; every `ℓ`, `ρ`: `(antiHyp z₀ (ι ∘ R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal` |
| **A7-B-S** | `hypB_germ_struct` | as A7-H-S for `rischHypB`, with `PairBranches` over `nzB f.logs` of `ι(ev a ± ev b·y)` |
| **A7-K-S** | `hypK_germ_struct` | as A7-B-S for `rischHypK` over any `k` algebraic over `ℚ`, `R : HypRealizationK k inp ℂ K`, through `ι ∘ R.evK` (every realization, so every embedding of `k`) |
| A7-H-X | `baseInt_ne_zero`, `HypResult.fullCert_base` (and `HypBResult.`, `HypKResult.`) | the even part's certificate is `baseInt A`; through any `φ`, none of its log arguments or root-sum terms is `0` |
| A7-B-X | `hypB_pair_ne_zero` | for a HypB complete certificate, every nondegenerate term's `ev a ± ev b·y` is nonzero in every realization (`norm_ev_ne_zero`, from the answer's `checkCurve`) |
| A7-K-X | `hypK_pair_ne_zero` | as A7-B-X over `k` (`ofQ_P_not_sq`) |
| (model) | `route3_model` | `routeExpr3`'s meaning at the values field of `e` in `D`'s structure, with `e`'s value the germ |
| **A7-H** | `hyp_germ3` | `hr : routeExpr3 … = .hyp p hp nq hq s r`, `hf : r.fullCert = some f` → `∀ z₀ L D, KHyps → HypGermReads z₀ e (nq.q.toHyp s) f L D` |
| **A7-B** | `hypB_germ3` | as A7-H for `.hypB` |
| **A7-K** | `hypK_germ3` | as A7-H for `.hypK` |
| **A7-H0**, **A7-B0**, **A7-K0** | `hyp_germ3_base`, `hypB_germ3_base`, `hypK_germ3_base` | the same for `routeExpr3`'s `.base (.base (.hyp …))`, `.base (.hypB …)`, `.base (.hypK …)` (the unnormalized curve, `g = 1`) |

**Path-test statements (signed off with the tests, as A5a's `path_inv_x`):**
- `path_g0`: the stand-in, A7-G0-3 on the G0 entry.
- `path_hyp`, `path_hypB`, `path_hypK`: given the dispatch `hr` and `hlit`, there is an `f` with `r.fullCert = some f` that is nondegenerate (`f.odd ≠ 0`, respectively `nzB/nzK f.logs ≠ []`), and A7-H/B/K holds for it.

## Roadmap after A7 (A7-b, review L-6)

- **A5b** composes A5a and A7 on `routeTrig3`, which calls `routeExpr3`. A7's headlines stop at `routeExpr3`.
- **The routers above it** reach these answers as `.base (.base …)`:
  - `routeExpr4` returns `routeExpr3`'s answers through `.base`;
  - `routeExpr5` returns `routeExpr4`'s, by `Risch/G0F/Route.lean`'s `base_eq`.
- **A5b states the lifts** (one-liners from `base_eq` and a `routeExpr4` analogue). Where A5b does not need them, they go with the G0X/G0F parts of A7.
- ADR 0042's roadmap entry for A5b points here.

## Stages, estimates, stop triggers

- **A7-a (this ADR):**
  - Draft: 773 lines (G0 236, Hyp family 537). Tests: 128. Kernel path tests: 473 (330 of them generated corpus data and the corpus files' helper header).
  - Against the scoping's first guess of 450–750 for the four families' statements, the draft is at its high end. The scoping did not price D-NZ, the nonvanishing lemmas, or the unnormalized headlines (about 150 lines together).
- **A7-b (the build), estimate 2,000–2,700 lines** (raised at sign-off to **about 2,300–3,200**, review L-5: library 800–1,200 at A5a-b's port ratio, tests 150–250, kernel 650–750, statement check 600–900 for about 20 pinned declarations, the G0 restatement 50–100):
  - the library port: about 800 lines, `Risch/Analytic/Algebraic.lean`, body identical to the draft;
  - tests: about 150 lines;
  - three `Test/Kernel/` files, one per Hyp-family entry, each with the helper header: about 650 lines;
  - the statement check and its negative-control script: 400–550 lines, as ADRs 0040–0042;
  - lemma-map rows.
- **Test/Kernel budgets** (from the measurements): each Hyp-family path test alone takes 20–29 s and 7.4–9.0 GB. The three together, with the draft, take 68 s and 9.2 GB. All fit 120 s and 12 GB, in the sequential phase (`TIMED` / `RSS_MB` rows: **trust-base changes, which come to the lead before the gate**).
- **Stop triggers:**
  - **A7-S1:** a signed-off definition or statement needs a change. That includes the route meanings, `HypResult`/`HypBResult`/`HypKResult.Holds`, `fullCert`, `OrigRealization`, `HypRealization(K)`, `normXY`, A5a's D-B/D-A, and `checkLog` (A7-Q2 (a)).
  - **A7-S2:** `valField_model` does not apply as it stands. It did not fire.
  - **A7-S3:** a family's kernel path test exceeds 120 s or 12 GB. It fired for G0 (recorded stand-in, A7-Q3); not for Hyp, HypB, HypK.
  - **A7-S4:** amendment A's `baseInt` cannot be identified without the kernel. It did not fire: the statements read `fullCert` directly, and the path tests check `fullCert` by the kernel.

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | kind | source |
|---|---|---|
| `e` | problem | the user |
| `p` (`toXY e`), `nq` (`normXY p`), `hp`, `hq`, `hk`, `hn` | problem data computed from `e` | ADR 0014's `toXY`, ADR 0024's `normXY` |
| G0's `s : G0Stored`; the Hyp family's `s : HypStored` (`A`, `B`) | problem data, stored by untrusted producers | checked by `checkSrc` / `checkSrcH` against `p` / `nq.q` |
| G0's `c : ParamCert`, `ic`; Hyp's `HypCert`; HypB's `HypLogCert`; HypK's `HypKOffer` | witnesses | checked by `checkParam`, `checkTowerIntegral`, `checkCurve`, `checkLin`, `checkLog`, `checkLogK`. **The structure forms hold for every producer.** |
| `baseInt A` | computed from problem data (`A`) by the deterministic `risch Tower.base` | amendment A's D-E1; checked (`baseInt_check`) |
| `f` (`fullCert`) | computed from the run's answer | amendment A's D-E2; the statements take `hf : r.fullCert = some f` |
| `z₀`, `L`, `D` | the integrand's reading | quantified: every `(L, D)` with `KHyps` |
| `K`, `ι`, `R` | the realization | (existence) one exists; (∀) every one |
| `ℓ`, `ρ`, `lp`, `lm` | the antiderivative's branches | quantified: every choice meeting the branch predicates |

No statement takes problem data except through the run's own answer (`hr`, `hf`). The path tests' `hlit` is a recorded stand-in (item 6), not problem data supplied to a stage.

### 2. Degenerate settings

| setting | outcome | backing |
|---|---|---|
| a log term with `a = b = 0` (accepted by `checkLog`) | excluded from the antiderivative and the branches (D-NZ); contributes `0` to the value | `checkLog_zero_term` (the forgery passes), `nzB` test, mutants H10/H11 caught, `sum_map_filter_of_zero` |
| **(A7-b, review L-1)** a log term with `c = 0`, or with exactly one of `a`, `b` zero (accepted by `checkLog`; contributes `0`: `c·…`, `logDeriv (−u) = logDeriv u`, `logDeriv a − logDeriv a`) | excluded too: D-NZ widened to keep only `c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0`, so a producer cannot add excluded points at no cost | `checkLog_czero_term` (permanent test), the widened `nzB` test and its `nzK` twin, `logDeriv_neg_eq`, mutant H15 |
| **(A7-b, review L-1)** cancelling pairs `⟨c, a, b⟩`, `⟨−c, a, b⟩` (accepted; the pair sums to `0`) | not filtered (not a term-local property): **the pair layer's excluded set depends on the certificate**, not only on the answer's antiderivative (a function of the checked witness, rule 9c). Nothing is false or vacuous: each pair adds finitely many excluded points | stated here and in the failure-site table |
| `logs = []` (stage 2a's `integral` through HypB, or a pure-algebraic answer) | the pair layer is vacuous (met by every choice); `antiHypB = ∫A + w·Y` | test (`PairBranches` on `[]`); `hypB_pair_ne_zero`'s `stage2a` case |
| `h + b = 0` (odd part zero) | `antiHyp = ∫A` | test |
| `A = 0` | `baseInt 0` is the empty certificate; `∫A = 0` | `#guard` |
| `A = x` (amendment A's `e1`) | `∫A = x²/2`, no branch | `#guard` |
| `A = 1/x` | `∫A` has a log term: the even part's branch layer is A5a's, with excluded point `0` | `#guard`; `baseInt_ne_zero` |
| `b = 0` in a log term | `u⁺ = u⁻ = a`, nonzero for a nondegenerate term | `hypB_pair_ne_zero` (`norm_ev_ne_zero`'s `b = 0` case) |
| `ι` not commuting with `′` | not covered (a hypothesis of every Hyp-family statement) | mutant H12 caught |
| HypK's `.base` answer through `routeExpr3` | `False` in the route meaning (unreachable); in the structure form, HypB's certificate read over `k` (`HypBFull.toK`) | `hypK_germ3`'s `base` case; `hypK_pair_ne_zero`'s `base` case |
| G0: `ic.logs = ic.roots = []` | `antiGerm = φ v` | no case split (A7-G0-S) |
| G0: a derivation on `K` not compatible with `M z₀`'s | not covered (hypothesis) | mutant G6 caught |
| the zero derivation, characteristic `p` | not in scope: `M z₀` has `d/dz` and characteristic `0`; every realization has `(ev x)′ = 1` | `HypRealization.x_deriv`, `OrigRealization.x_deriv` |

Every row is checked against each stage statement's own hypotheses. The structure forms assume only `hf` (the run's answer), which covers every checked certificate the run can return.

### 3. Honest-input controls

A7 has no reject exit; its silent points are the excluded points. Controls:
- the pair layer is silent at a zero of an argument (`pair_silent_at_zero`: `X` at `0`) and met at `1` (`pair_met_at_one`);
- `pairSum_deriv` evaluates on the met pair;
- A5a's controls (`inv_x_silent_at_zero` and `path_inv_x`) cover the even part's layer, which is A5a's.

### 4. No unstated signatures

Every statement above is a Lean `theorem` in the draft. The path tests' stand-ins are hypotheses (`hr`, `hlit`), each pinned by a `#guard`.

### 5. Path coverage

`routeExpr3` on the four families' target class:

| run's answer | statement |
|---|---|
| `.base (.base (.g0 … (.answer … (.integral ic hic))))` | A7-G0-3 (and A7-G0 on `routeExpr`) |
| `.base (.base (.hyp … (.integral ..)))` | A7-H0 |
| `.base (.hypB … r)` with `r.fullCert = some f` (`stage2a (.integral ..)` or `integralLog`) | A7-B0 |
| `.base (.hypK … (.integralLogK ..))` | A7-K0 |
| `.hyp … (.integral ..)` (normalized) | A7-H |
| `.hypB …` with `fullCert = some f` (normalized) | A7-B |
| `.hypK … (.integralLogK ..)` (normalized) | A7-K |
| `.hypK … (.base _)` | unreachable (`False` in the meaning; `hypK_germ3`'s `base` case) |
| any non-`integral` answer | outside A7: `fullCert = none`. `notElementary` is A3's (trig) or later |

- **End-to-end path tests** on real corpus entries, the smallest per family (RESULTS.md):
  - G0: `E4_7_7_Trig_functions_m_1336`;
  - Hyp: `…_m_657`;
  - HypB: `E4_6_7_…_csc…_m_59`;
  - HypK: `E4_5_7_…_sec…_m_458`.
- Each flows through its family's stage:
  - **Hyp, HypB, HypK:** the entry point's run on the literal input is kernel-checked to have a nondegenerate complete certificate, and A7-H/B/K is applied to the router's answer.
  - **G0:** the route's tag is pinned by `#guard`, and A7-G0-3 is applied.
- **Fate table against the README:** the README claims for these routes are the routed answers' formal meaning (ADRs 0014, 0017, 0024, amendment A). A7 adds a reading and changes no claim.

### 6. Stand-ins (recorded)

| path test | stand-in | pinned by | why |
|---|---|---|---|
| all four | the router's dispatch `hr` (the route's answer constructor) | the `#guard isFam` / corpus `#guard`s (compiled) | A7-D3: the router's kernel run exceeds 12 GB on every family (RESULTS.md: 19.0–21.9 GB, G0 over 300 s) |
| Hyp, HypB, HypK | `hlit : nq.q.toHyp s = qLit.toHyp s` (the literal input is the router's computed one) | a `#guard` comparing `normXY (toXY e)`'s `a` (by `decide`) and `src.f` (by `repr`) with the literal | `toXY`/`normXY` in the kernel take 49–50 s and 8.1–8.7 GB on the Hyp entry alone |
| G0 | the whole path (the entry point's run too) | `#guard isFam` | over 12 GB in every kernel form, the literal input included (31.6 s) |

These stand-ins are temporary (item 6): re-run with the computed path if kernel cost drops. Hyp-family path tests check the entry point's run by the kernel; only the dispatch and the input's identity are stand-ins.

### 7. Failure-site table

| failure site | where A7 is silent or what goes wrong | excluded by |
|---|---|---|
| the integrand's branches `(L, D)` fail `kbridge`'s hypotheses at `z₀` (zeros and poles of the radicand: every branch point; poles of inverted subterms; logs without a local branch) | all seven headlines assume `KHyps` | `kbridge_eval`, `route3_model` |
| no realization exists (item 10) | the existence halves are proved from the routes' soundness at the values field | `g0_germ3`, `hyp_germ3`, `route3_model`, `valField_germ` |
| G0's log argument or root-sum term has a zero or pole at `z₀` | `LogBranches`/`RootBranches` at `φ = K.val ∘ R.ρ` unsatisfiable there; none is identically `0` | `g0_branch_ne_zero`, `branch_exists_iff` |
| G0's parametrization: poles of `t(z)` or of `X′(t(z))` | harmless (meromorphic germs; `certVal` never divides by `X′`) | `g0_germ_struct`, `integral_identity` |
| the even part's certificate `∫A` has a log or root-sum argument with a zero or pole at `z₀` | A5a's layer at `φ = ι ∘ R.ev`; none identically `0` | `baseInt_ne_zero`, `HypResult.fullCert_base`, `HypBResult.fullCert_base`, `HypKResult.fullCert_base` |
| a HypB pair argument `a ± b·Y` has a zero or pole at `z₀` | `PairBranches` unsatisfiable there; none identically `0` | `hypB_pair_ne_zero`, `emb_ne_zero`, `branch_exists_iff` |
| a HypK pair argument (per embedding of `ℚ(√d)`) | as HypB, per realization (the two embeddings give conjugate arguments) | `hypK_pair_ne_zero`, `emb_ne_zero` |
| a degenerate log term (`a = b = 0`; since A7-b also `c = 0`, `a = 0` or `b = 0`, review L-1) in a checked certificate | dropped (D-NZ); contributes `0` | `hypB_germ_struct`, `sum_map_filter_of_zero` |
| the pair layer's excluded set depends on the certificate (cancelling pairs `⟨c, a, b⟩`, `⟨−c, a, b⟩`; review L-1) | the zeros and poles of each kept pair's arguments, for the certificate the run returned (a function of the checked witness) | `hypB_pair_ne_zero`, `hypK_pair_ne_zero` |
| the answer is not `integral` (`fullCert = none`) | outside A7 (no statement) | `hyp_germ3`, `HypResult.fullCert_isSome_iff` |
| HypK's `.base` answer through `routeExpr3` | unreachable (`False`) | `hypK_germ3` |
| the realization's field is nested (`K' ⊆ F ⊆ M z₀`) | read through `ι = F.val ∘ K'.val` | `embOf_deriv`, `hyp_germ3` |
| the realization's `ι` does not commute with `′` | not covered (hypothesis) | `hyp_germ_struct`, `certVal_map` |
| the even part is left as an integrand (C2) | not possible: `f.base = baseInt A` is part of the statement | `hyp_germ_struct`, `rischHyp_fullCert` |
| HypK read through one embedding only (A7-D4) | every realization: both embeddings | `hypK_germ_struct` |

`check_failure_sites.py` output: Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

- **Spec:** `notes/research/analytic-model/adr46/mutants-a7.json`. Draft `DraftA7.lean`; tests `TestsA7.lean` and `KernelA7.lean` (the kernel path tests are included, so every mutant is compiled through them); no helpers sorry'd. 20 proofs-on mutants:
  - **G1–G6 (G0):** the reads' antiderivative, hypotheses and existence half; `KHyps`; A7-G0-S's `hic` and `hKd`.
  - **H1–H3:** the pair predicate.
  - **H4–H9:** the three antiderivatives, including **H5, the pre-amendment gap C2** (the even part dropped).
  - **H10–H11:** D-NZ.
  - **H12–H13:** the reads' derivation hypothesis and existence half.
  - **H14:** a headline without `hf`.
- **Command:** `nice -n 19 python3 scripts/mutate_common.py ~/scratch/a7/lean/mutants-a7.json --strict-listings`, from `~/scratch/wt-a7` (main's harness).
- **Output**, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (67.8 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (67.2 s)
G1 G0GermReads: the antiderivative without its root sums: 0 #guard failures, 1 other errors -> caught (proofs on)
G2 G0GermReads: the for-all half without the source-value hypothesis: 0 #guard failures, 2 other errors -> caught (proofs on)
G3 G0GermReads: no existence half (no realization claimed): 0 #guard failures, 6 other errors -> caught (proofs on)
G4 KHyps without hlogA: 0 #guard failures, 2 other errors -> caught (proofs on)
G5 g0_germ_struct for any v1 certificate (no hic): 0 #guard failures, 3 other errors -> caught (proofs on)
G6 g0_germ_struct for any derivation on K (no compatibility): 0 #guard failures, 3 other errors -> caught (proofs on)
H1 PairBranches: the branch is the argument itself, not its logarithm: 0 #guard failures, 3 other errors -> caught (proofs on)
H2 PairBranches without the analyticity of the conjugate branch: 0 #guard failures, 4 other errors -> caught (proofs on)
H3 PairBranches: the conjugate branch is a log of the first argument: 0 #guard failures, 1 other errors -> caught (proofs on)
H4 antiHyp without the odd part (h + b)·Y: 0 #guard failures, 1 other errors -> caught (proofs on)
H5 antiHyp without the even part's certificate (the pre-amendment gap C2): 0 #guard failures, 2 other errors -> caught (proofs on)
H6 antiHypB: the pair as lp + lm: 0 #guard failures, 1 other errors -> caught (proofs on)
H7 antiHypB with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
H8 antiHypB without w·Y: 0 #guard failures, 2 other errors -> caught (proofs on)
H9 antiHypK with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
H10 nzB keeps the zero terms (D-NZ dropped): 0 #guard failures, 4 other errors -> caught (proofs on)
H11 nzK keeps the zero terms: 0 #guard failures, 2 other errors -> caught (proofs on)
H12 HypGermReads: the for-all half for embeddings not commuting with the derivation: 0 #guard failures, 4 other errors -> caught (proofs on)
H13 HypBGermReads: no existence half: 0 #guard failures, 8 other errors -> caught (proofs on)
H14 hyp_germ3 for any Hyp answer (no hf): 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 20 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **Result:** 20 caught, 0 survivors, 0 listings, exit 0.
- Every mutant is caught in the proofs-on mode: by the draft's own proofs or by the tests that consume its definitions. No `#guard` catches one.
- **First errors (A7-b, review L-2):** the review compiled each mutant and read its errors (REPORT.md, Q5). Its classification, adopted here:
  - **caught by meaning** (a false statement must be proved, or a test consumes the dropped conjunct): G1–G6, H1, H3–H14;
  - G2, G4 and H12 are caught at arity or projection sites of a hypothesis the mutant drops;
  - H10 and H11's mutated headlines are vacuously true. They are caught through A7-B-X / A7-K-X (`tauto` fails: a zero term's arguments are `0`) and, for H10, the `nzB` test. A7-b adds the `nzK` twin;
  - **H2 by proof shape only** (equivalent for the headlines; item 12).

### 9. Corpus reach

A7 changes no run. Its corpus statement is the path tests: one entry per family, smallest by source size, all four answering `integral` (RESULTS.md).

### 10. Non-vacuity

- **Realizations:** every headline's existence half proves that a realization exists wherever `KHyps` holds (`route3_model` from `routeExpr3_sound`, `valField_model`). The tests `*Reads_realization` consume it.
- **The branch layer per answer:**
  - the path tests' kernel check shows the run's certificate is nondegenerate (`h + b ≠ 0`; a nondegenerate log term);
  - A7-B-X and A7-K-X show those arguments are nonzero elements, so they have branches away from their zeros and poles;
  - `pair_met_at_one` shows the predicate is satisfiable.
- **The integrand layer per answer** (some `(z₀, L, D)` with `KHyps` for each corpus `e`): **argued, not proved here.** It is A5a's layer, unchanged:
  - `real_principal_hyps` gives `(L, D)` at a real point where ADR 0026's conditions hold;
  - the trig entries with negative radicands go through A4-NG, as in ADR 0042's M-1;
  - discreteness of the excluded set is A6.
- Failure-site row 2 is "no realization exists".

### 11. Routing conservativity

A7 changes no routing.

### 12. Negative controls are non-vacuous

| control | its perturbation is genuinely false |
|---|---|
| `pair_silent_at_zero` | `z` has a zero at `0` |
| the path tests' forged certificates (`EC*.lean`, before the kernel runs) | a certificate moved by 1 is refused |
| the literal-agreement `#guard` | compares the computed input |
| `checkLog_zero_term` | shows the zero-term forgery is accepted by the checker (the reason for D-NZ) |

**Corrected at A7-b (review L-2).** Nineteen of the twenty draft mutants are caught by meaning: the mutated statement is false, or it drops a conjunct that a test consumes. Their first errors are classified in item 8. **H2 is caught only by proof shape** (destructuring in `pairSum_deriv` and the two controls). It is equivalent for the headlines, as A5a's B1: `expAn` is `0` off `AnG`, and every kept term's conjugate argument is nonzero, so `expAn (lm l) = v l` forces `lm l ∈ AnG`. The library spec lists it as equivalent (Build log).

### 13. Implementations of a level's questions

None: A7 implements no question.

### 14. Statement check in ci.yml

At build (A7-b), in the same merge as `fullsuite.sh`.

## Build log (A7-b, 2026-11-20; branch `adr46-a7-build`, worktree `~/scratch/wt-a7b`)

Started from `adr-a7` (with `main` merged at `d90d30cb`). `.lake/build` was copied from `~/scratch/wt-a7` (rule 13), then `lake build Risch` ran: `Build completed successfully (4823 jobs)`.

| step | commit | result |
|---|---|---|
| port | `84bf0785` | `Risch/Analytic/Algebraic.lean` (765 lines): the signed-off draft, with the lead's Q1 (G0 restated in the embedding form: `certVal_coe`/`inGerm`/coercion lemmas dropped, `certVal_map` shared) and the review's L-1 (D-NZ keeps `c ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0`; `logDeriv_neg_eq`) and L-6 docstrings (D-HR's remark on `ι (R.ev x)`; "every embedding for which a realization exists"). The two draft namespaces are merged into `Risch.Analytic.Alg`. The body is identical to the scratch v2 draft (`diff` from `noncomputable section` on prints nothing). Narrow imports. `Risch.lean` imports it after `Antideriv`. `lake build Risch`: 4,824 jobs; `check_imports.py` passed (866 files); no `sorry`, no warning. |
| tests | `963a3621`, `9bd4d8f3` | `Test/Adr46.lean`: the draft's tests, with L-1's `checkLog_czero_term` (permanent) and the widened `nzB` test, L-2's `nzK` twin, and L-3's distinct-conjugate controls `pair2_silent_at_two` / `pair2_met_at_one` (`u = X`, `v = 2 − X`, silent at `2`, met at `1`, derivative nonzero). `Test/Adr46Path.lean`: G0's stand-in. `Test/Kernel/Adr46{Hyp,HypB,HypK}.lean`: the kernel path tests, each with L-4's `#guard isFam` next to the literal-input guard. Narrow imports (`Risch.Trig.Run3`, harness rule 10); each path/kernel file in its own namespace, without the corpus header's unused root-level `G0KResult.isIntegral`, so the five compile together (76.65 s, 8.59 GB, exit 0). |
| statement check | `19f2c816` | `Test/Adr46Statements.lean` (generated from the library by `~/scratch/a7/stmt/gen_stmts.py`, committed as text): 30 statements verbatim with `type_of%` `rfl` (at common universes for the two `Type*` lemmas) and `#same_binders`, in sections repeating the library's `variable`/`include`/`omit` lines; body pins of `nzB`, `nzK`, `PairBranches`, `antiHyp`, `antiHypB`, `antiHypK`, `KHyps` (four fields, both ways), `G0GermReads`, `embOf`, `HypGermReads`, `HypBGermReads`, `HypKGermReads`. `scripts/test_adr46_statements.py` (`test_adr42_statements.py`'s logic, ADR 0046's rows): `Adr46Statements negative control passed (3 positive, 25 negative controls; path-test statement check passed, 4 negative controls)`, 140.92 s, exit 0. Each control was compiled once more to read its first error (rule 12): body-pin controls fail at their `rfl`/`Iff.rfl`, statement controls at the `apply … <;> assumption` proof (`assumption`/`apply` unification/instance synthesis), the binder-kind control at `#same_binders`, the `omit` control at `type_of%`. |
| lemma map | `30766290` | rows RISCH-0046-1..4 (`proved`). `check_lemma_map.py`: `passed (296 proved rows, 24 superseded rows, 22 headlines checked, 688 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`; `--text-only` passed. |
| ADR text | `a8da92a5` | L-1, L-2, L-5, L-6 folded in (degenerate and failure-site rows, item 12, item 8's classification, estimate, Out, Roadmap after A7; ADR 0042's A5b entry points there). `check_failure_sites.py … --draft Risch/Analytic/Algebraic.lean`: `failure-site check passed (15 rows)`, exit 0. |
| mutation (library) | this commit | `notes/decisions/0046-mutants.json`: draft `../../Risch/Analytic/Algebraic.lean`; tests the five test files. 20 proofs-on mutants (the draft's, with G0's patterns for the embedding form and H10/H11 for the widened filter, plus **H15**: the `c = 0` terms kept); **H2 moved to the `#guard`-only mutants and listed as `equivalent`** (review L-2: caught only by proof shape). **Why `#guard`-only mode:** the harness's `equivalent` listing applies to the `#guard`-only mutants. In the proofs-on mode H2 is caught (its proof breaks by shape), so listing it as a proofs-on survivor (`prop_survivors`) would be a stale listing, which `--strict-listings` rejects. In the `#guard`-only mode no `#guard` reads the change, so H2 survives there, listed as equivalent with the review's reason. Output below. |
| timing | — | Under `flock ~/scratch/ci-local/lock timeout 600` per file (machine busy: a mutation run in parallel, load about 10–18). Output below. Every non-kernel file fits the parallel phase (under 6,144 MB); the three kernel files need the sequential phase. |
| trust base | `290e78d1` | **Signed off by the lead (2026-11-20), before the gate:** `scripts/fullsuite.sh` step "adr46 statements negative control"; `ci.yml`'s statement step `scripts/test_adr46_statements.py` (item 14, same merge); `scripts/run_tests.py` `TIMED` 300 s and `RSS_MB` 12,000 MB for the three kernel files (established pattern, logic unchanged); the new script `scripts/test_adr46_statements.py` itself (`19f2c816`). CI self-tests after the `ci.yml` change: `test_docs_only.sh`, `test_gate_merge.sh`, `test_preflight.sh`, `test_ci_local.sh`, `test_run_tests.py`: all exit 0. `scripts/ci_local/preflight.sh`: passed. |

**Library mutation run** (`nice -n 19 python3 scripts/mutate_common.py notes/decisions/0046-mutants.json --strict-listings`), verbatim:

```
proofs sorried (rule 12): 31; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (81.1 s)
H2 PairBranches without the analyticity of the conjugate branch (argued equivalent: review L-2): 0 #guard failures, 5 other errors -> survives (equivalent: Argued equivalent for the headlines (review L-2, as A5a's B1): expAn is 0 off AnG, and the headlines and structure forms range over the contributing log terms only, whose conjugate argument v l = iota(a - b y) is nonzero (A7-B-X, A7-K-X, emb_ne_zero), so expAn (lm l) = v l forces lm l in AnG. Only the general helper pairSum_deriv (arbitrary u, v) becomes false, at v l = 0; its proof breaks by shape (destructuring). Listed so that a catch by shape is not counted as a catch by meaning.)
summary: 0 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (75.2 s)
G1 G0GermReads: the antiderivative without its root sums: 0 #guard failures, 1 other errors -> caught (proofs on)
G2 G0GermReads: the for-all half without the source-value hypothesis: 0 #guard failures, 2 other errors -> caught (proofs on)
G3 G0GermReads: no existence half (no realization claimed): 0 #guard failures, 7 other errors -> caught (proofs on)
G4 KHyps without hlogA: 0 #guard failures, 2 other errors -> caught (proofs on)
G5 g0_germ_struct for any v1 certificate (no hic): 0 #guard failures, 3 other errors -> caught (proofs on)
G6 g0_germ_struct for an embedding not commuting with the derivation: 0 #guard failures, 3 other errors -> caught (proofs on)
H1 PairBranches: the branch is the argument itself, not its logarithm: 0 #guard failures, 4 other errors -> caught (proofs on)
H3 PairBranches: the conjugate branch is a log of the first argument: 0 #guard failures, 3 other errors -> caught (proofs on)
H4 antiHyp without the odd part (h + b)·Y: 0 #guard failures, 1 other errors -> caught (proofs on)
H5 antiHyp without the even part's certificate (the pre-amendment gap C2): 0 #guard failures, 2 other errors -> caught (proofs on)
H6 antiHypB: the pair as lp + lm: 0 #guard failures, 1 other errors -> caught (proofs on)
H7 antiHypB with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
H8 antiHypB without w·Y: 0 #guard failures, 2 other errors -> caught (proofs on)
H9 antiHypK with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
H10 nzB keeps the zero terms (D-NZ dropped): 0 #guard failures, 4 other errors -> caught (proofs on)
H11 nzK keeps the zero terms: 0 #guard failures, 3 other errors -> caught (proofs on)
H12 HypGermReads: the for-all half for embeddings not commuting with the derivation: 0 #guard failures, 4 other errors -> caught (proofs on)
H13 HypBGermReads: no existence half: 0 #guard failures, 8 other errors -> caught (proofs on)
H14 hyp_germ3 for any Hyp answer (no hf): 0 #guard failures, 4 other errors -> caught (proofs on)
H15 nzB keeps the c = 0 terms (review L-1 undone): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 20 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

**Timing** (`~/scratch/a7/timing.sh`), verbatim:

```
Test/Adr46.lean 3.03 s 4099636 KB
Test/Adr46Path.lean 2.78 s 4055504 KB
Test/Adr46Statements.lean 4.01 s 4081352 KB
Test/Kernel/Adr46Hyp.lean 16.22 s 7017004 KB
Test/Kernel/Adr46HypB.lean 17.09 s 7123108 KB
Test/Kernel/Adr46HypK.lean 25.20 s 8535468 KB
exit 0
```

**Size:** 2,708 lines new: library 765, tests 212 + 187, kernel tests 257 + 254 + 258, statement check 534 + script 241 (775). Inside the review's 2,300–3,200 (L-5). The library port came to 1.0× the draft (the draft was already library-shaped); the kernel files came to 769 against 650–750, because each repeats the corpus helper header.

**Stop triggers:**
- A7-S1 did not fire: no signed-off definition of another ADR changed, and the review's L-1 needs no checker change.
- A7-S2 did not fire.
- A7-S3: G0 only, as recorded (stand-in accepted, A7-Q3).
- A7-S4 did not fire.

## Commands run (2026-11-20)

All correctness runs use `nice -n 19` with no gate lock, from `~/scratch/wt-a7`. Timing runs use `flock ~/scratch/ci-local/lock timeout 400 python3 ~/scratch/a7/kernel/measure.py <file> <cap MB> <wall s>`, which stops its own process tree above the cap. Peak memory is GNU time's `%M`.

- **Reservation:** `git worktree add ~/scratch/wt-a7 -b adr-a7 origin/main`; commit `5754c060` (row 0046). Merged docs-only under `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/a7/reserve.sh`: `docs_only: docs-only`, `ede44c74..015b3dcc  HEAD -> main`, exit 0.
- **Build:** `.lake/build` copied from `~/scratch/wt-adr42b`, then `lake build Risch`: `Build completed successfully (4821 jobs)`, exit 0.
- **A7-D3 measurements:** `~/scratch/a7/kernel/RESULTS.md` (in the repo copy), with every command and result:
  - route form: 99.98–115.16 s, 18.98–21.93 GB, G0 over 300 s;
  - entry point with the computed input: over 12 GB;
  - literal input: Hyp 19.88 s / 7,444,128 KB; HypB 19.97 s / 7,573,580 KB; HypK 28.77 s / 8,990,136 KB; G0 over 12 GB at 31.6 s.
- **The draft:** `cat DraftA7.lean TestsA7.lean > DT.lean; lake env lean DT.lean`: exit 0, 6.80 s, 4,739,112 KB, no warning.
- **All three files** (`AllA7.lean`), under the lock: `TIME 68.06 s 9184400 KB`, exit 0, no output (no warning). `grep -c sorry`: 0, 0, 0.
- **Axioms:** `AxA7.lean` (`AllA7.lean` plus `#print axioms` for 21 draft declarations and 4 path tests): exit 0, 25 lines, all `[propext, Classical.choice, Quot.sound]`.
- **Mutation:** `nice -n 19 python3 scripts/mutate_common.py ~/scratch/a7/lean/mutants-a7.json --strict-listings` (main's harness): 20 caught, exit 0 (item 8).
- **Failure sites:** `python3 scripts/check_failure_sites.py notes/decisions/0046-analytic-a7.md --section "7. Failure-site table" --draft ~/scratch/a7/lean/AllA7.lean --root ~/scratch/wt-a7`: every row `ok`, `failure-site check passed (14 rows, draft /home/claude/scratch/a7/lean/AllA7.lean)`, exit 0.

## Appendix A: the Lean draft v1 (verbatim; compiled in this order: `DraftA7.lean`, `TestsA7.lean`, `KernelA7.lean`)


### `DraftA7.lean`

```lean
import Risch

/-!
# A7 draft, the G0 family (scratch; ADR number not yet reserved)

The pointwise analytic meaning of the G0 route's `integral` answers (`routeExpr`'s `.g0`, and
`routeExpr3`'s `.base (.base (.g0 …))`). G0's certificate is v1's `TowerIntegralCert` on the
transformed tower, so A5a's branch layer (`LogBranches`, `RootBranches`, `antiGerm`, ADR 0042)
applies unchanged, with `φ := K.val ∘ R.ρ` (the realization's embedding of the problem's field,
read in the germ field). `certVal` (ADR 0009's A1) is already written with `d/dz`, so `φ` need not
be a differential map (it is one for `d/dt` only after scaling, which the soundness proof absorbs).

* **A7-G0-T** (`certVal_coe`): `certVal` commutes with the inclusion of a `D`-stable subfield.
* **A7-G0-C** (`certVal_eq_antiGerm_deriv`): `certVal` in the germ field is `antiGerm`'s
  derivative, for every choice of branches.
* **A7-G0-S** (`g0_germ_struct`): any checked `ParamCert` and any checked v1 certificate, any
  realization in any `D`-stable `K ⊆ M z₀`, any branches: `(antiGerm …)′ = R.srcVal f`.
* **A7-G0** (`g0_germ`) and **A7-G0-3** (`g0_germ3`): the route headlines.
-/

noncomputable section

namespace Risch.Analytic.DraftA7G0

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## A7-G0-T, A7-G0-C: from the realization's subfield to `antiGerm` -/

section Transport

variable {z₀ : ℂ} (K : IntermediateField ℂ (M z₀))

/-- The inclusion commutes with list sums. -/
theorem coe_list_sum (l : List K) : ((l.sum : K) : M z₀) = (List.map Subtype.val l).sum :=
  map_list_sum K.val.toRingHom l

/-- `φ := K.val ∘ ψ`, the realization's embedding read in the germ field. -/
abbrev inGerm {n : ℕ} (ψ : Lvl n →+* K) : Lvl n →+* M z₀ := K.val.toRingHom.comp ψ

variable [Differential K] (hKd : ∀ a : K, ((a′ : K) : M z₀) = (a : M z₀)′)
include hKd

/-- The inclusion commutes with `logDeriv` (for a derivation on `K` compatible with `M z₀`'s). -/
theorem coe_logDeriv (a : K) :
    ((Differential.logDeriv a : K) : M z₀) = Differential.logDeriv (a : M z₀) := by
  simp only [Differential.logDeriv, IntermediateField.coe_div, hKd]

/-- **A7-G0-T.** `certVal` commutes with the inclusion of `K` (any derivation on `K` compatible
with `M z₀`'s, e.g. the restricted one of a `D`-stable `K`). -/
theorem certVal_coe {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ((certVal ℂ ψ ic : K) : M z₀) = certVal ℂ (inGerm K ψ) ic := by
  classical
  simp only [certVal, IntermediateField.coe_add, hKd]
  congr 2
  · rw [coe_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp [coe_logDeriv K hKd]
  · rw [coe_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun rs _ => ?_
    simp only [Function.comp_apply]
    refine (map_sum K.val.toRingHom _ _).trans (Finset.sum_congr rfl fun α _ => ?_)
    change ((_ * _ : K) : M z₀) = _
    rw [IntermediateField.coe_mul, coe_logDeriv K hKd]
    congr 2
    rw [Polynomial.eval_map, Polynomial.eval_map]
    exact Polynomial.hom_eval₂ _ ψ K.val.toRingHom _

end Transport

/-- **A7-G0-C.** In the germ field, `certVal` is `antiGerm`'s derivative, for every ring hom `φ`
and every choice of branches (A5a's `antiGerm_deriv`; the root index sets agree). -/
theorem certVal_eq_antiGerm_deriv (z₀ : ℂ) {n : ℕ} {T : Tower n} {g : Lvl n}
    (φ : Lvl n →+* M z₀) (ic : TowerIntegralCert T g) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ φ ic ℓ) (hρ : RootBranches z₀ φ ic ρ) :
    certVal ℂ φ ic = (antiGerm z₀ φ ic ℓ ρ)′ := by
  rw [antiGerm_deriv z₀ φ ic ℓ ρ hℓ hρ, certVal]
  rfl

/-! ## A7-G0-S: the structure form -/

/-- **A7-G0-S (structure form).** For any checked `ParamCert` `c` and any v1 certificate `ic` that
`checkTowerIntegral` accepts on the stored tower and `gOf inp c` (in particular an `integral`
answer's), any intermediate field `K ⊆ M z₀` at any `z₀ ∈ ℂ` with a derivation compatible with `M z₀`'s
(e.g. a `D`-stable `K` with the restricted one), any realization `R` of the problem in `K`
(ADR 0009's D4, over the constants `ℂ`), and any local logarithms `ℓ`, `ρ` of the certificate's
log arguments and root-sum terms read through `φ = K.val ∘ R.ρ`: the antiderivative germ has
derivative the source integrand's value `R.srcVal f`. -/
theorem g0_germ_struct (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (z₀ : ℂ)
    (K : IntermediateField ℂ (M z₀)) [Differential K]
    (hKd : ∀ a : K, ((a′ : K) : M z₀) = (a : M z₀)′) (R : OrigRealization inp ℂ K)
    (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀)
    (hℓ : LogBranches z₀ (inGerm K R.ρ) ic ℓ) (hρ : RootBranches z₀ (inGerm K R.ρ) ic ρ) :
    (antiGerm z₀ (inGerm K R.ρ) ic ℓ ρ)′ = (R.srcVal inp.src.f : M z₀) := by
  rw [integral_identity hc hs R ic hic, certVal_coe K hKd,
    certVal_eq_antiGerm_deriv z₀ _ ic ℓ ρ hℓ hρ]

/-! ## A7-G0: the route headlines -/

/-- `kbridge`'s conclusions in the form the headlines use: `e` is defined in `D`'s structure, the
integrand's reading is analytic, and `e`'s value is its germ. -/
theorem kbridge_eval (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      e.eval D.toExpLog (X z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  obtain ⟨hdefK, hF, hev⟩ := kbridge z₀ L D (toK e) hL hnz hexp hlogA
  exact ⟨(toK_defined (σZ z₀) _ _ e).1 hdefK, hF, by rw [← toK_eval (σZ z₀), hev]⟩

/-- The values field's model (`valField_model` at `M z₀`, constants `ℂ`). -/
theorem valField_germ (e : Expr) (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ hF : ∀ z ∈ valField ℂ S (X z₀) e, z′ ∈ valField ℂ S (X z₀) e,
      letI := restrictDifferential (valField ℂ S (X z₀) e) hF
      let F := valField ℂ S (X z₀) e
      let SF := restrictExpLog S F hF
      let XF : F := ⟨X z₀, mem_valField_X S (X z₀) e⟩
      (∀ c : ℂ, (algebraMap ℂ F c)′ = 0) ∧ (∀ y : F, y′ = 0 → y ∈ (algebraMap ℂ F).range) ∧
      XF′ = 1 ∧ IntermediateField.adjoin ℂ (insert XF {y | ∃ s ∈ e.subterms, y = s.eval SF XF}) = ⊤ ∧
      e.Defined SF XF ∧ ((e.eval SF XF : F) : M z₀) = e.eval S (X z₀) :=
  ⟨valField_stable (const_deriv z₀) S (X z₀) (X_deriv z₀) e hdef,
    valField_model (const_deriv z₀) (constants_range z₀) S (X z₀) (X_deriv z₀) e hdef⟩

/-- The `kbridge` hypotheses on `(L, D)` at `z₀`, bundled (A5a's four, verbatim). -/
structure KHyps (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop where
  hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
    AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z
  hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0
  hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
    mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A
  hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
    mk z₀ (L a) h.meromorphicAt ∈ D.A

/-- The headlines' conclusion for a G0 `integral` answer `(inp, ic)` on `e`: `e` is defined in
`D`'s structure, its reading is analytic at `z₀`; a realization of the problem in a `D`-stable
`K ⊆ M z₀` with source value `e`'s germ exists; and through **every** such realization and every
choice of the antiderivative's branches, the antiderivative germ has derivative `e`'s germ. -/
def G0GermReads (e : Expr) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : IntermediateField ℂ (M z₀)) (hK : ∀ z ∈ K, z′ ∈ K),
      letI := restrictDifferential K hK
      ∃ R : OrigRealization inp ℂ K,
        (R.srcVal inp.src.f : M z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : IntermediateField ℂ (M z₀)) (hK : ∀ z ∈ K, z′ ∈ K),
      letI := restrictDifferential K hK
      ∀ R : OrigRealization inp ℂ K,
        (R.srcVal inp.src.f : M z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (inGerm K R.ρ) ic ℓ → RootBranches z₀ (inGerm K R.ρ) ic ρ →
          (antiGerm z₀ (inGerm K R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- The headlines' common proof: the existence half from a route meaning at the values field
(passed as `hex`), the `∀` half from A7-G0-S. -/
theorem g0GermReads_of (e : Expr) (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) (hk : KHyps e z₀ L D)
    (hex : ∀ _hdef : e.Defined D.toExpLog (X z₀),
      ∀ hF : ∀ z ∈ valField ℂ D.toExpLog (X z₀) e, z′ ∈ valField ℂ D.toExpLog (X z₀) e,
      letI := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hF
      let F := valField ℂ D.toExpLog (X z₀) e
      let SF := restrictExpLog D.toExpLog F hF
      let XF : F := ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩
      ∃ R : OrigRealization inp ℂ F, R.srcVal inp.src.f = e.eval SF XF) :
    G0GermReads e inp ic z₀ L D := by
  obtain ⟨hdef, hF, hev⟩ := kbridge_eval e z₀ L D hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨hFs, -, -, -, -, -, hevF⟩ := valField_germ e z₀ D.toExpLog hdef
  refine ⟨hdef, hF, ⟨_, hFs, ?_⟩, fun K hK R hR ℓ ρ hℓ hρ => ?_⟩
  · obtain ⟨R, hR⟩ := hex hdef hFs
    exact ⟨R, by rw [hR, hevF, hev]⟩
  · let _ := restrictDifferential K hK
    rw [g0_germ_struct inp c hc hs ic hic z₀ K (fun _ => rfl) R ℓ ρ hℓ hρ, hR]

/-- **A7-G0 (the headline, `routeExpr`).** If `routeExpr` answers through G0 with `integral` and
v1 certificate `ic`, then at any `z₀ ∈ ℂ` and for every choice `(L, D)` of the integrand's branches
meeting `kbridge`'s hypotheses on `toK e`, `G0GermReads` holds. -/
theorem g0_germ (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert) (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr pr e = .g0 p hp hk s (.answer c hc hs (.integral ic hic)))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  refine g0GermReads_of e _ c hc hs ic hic z₀ L D hK fun hdef hF => ?_
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, -⟩ :=
    valField_model (C := ℂ) (const_deriv z₀) (constants_range z₀) D.toExpLog (X z₀)
      (X_deriv z₀) e hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hF
  have h := routeExpr_sound (C := ℂ) pr e hcF hCF _ _ hXF hgenF hdefF
  rw [hr] at h
  exact h.1

/-- **A7-G0-3 (the headline, `routeExpr3`).** The same through `routeExpr3`'s `.base (.base …)`. -/
theorem g0_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 e = .base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  refine g0GermReads_of e _ c hc hs ic hic z₀ L D hK fun hdef hF => ?_
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, -⟩ :=
    valField_model (C := ℂ) (const_deriv z₀) (constants_range z₀) D.toExpLog (X z₀)
      (X_deriv z₀) e hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hF
  have h := routeExpr3_sound (C := ℂ) pr pr2 e hcF hCF _ _ hXF hgenF hdefF
  rw [hr] at h
  exact h.1

/-! ## A7-G0-X: the excluded points of the branch layer -/

/-- **A7-G0-X.** The branch layer is A5a's at `φ = K.val ∘ R.ρ`: `LogBranches`/`RootBranches`
can be met iff no `φ uᵢ` and no `S_rs(α)` has a zero or pole at `z₀` (`branch_exists_iff`), and
none is identically `0` (`logArg_ne_zero`, `rootArg_ne_zero`, from `checkTowerIntegral`). -/
theorem g0_branch_ne_zero (inp : G0Input) (c : ParamCert)
    (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (z₀ : ℂ)
    (K : IntermediateField ℂ (M z₀)) (ψ : Lvl inp.m →+* K) :
    (∀ cu ∈ ic.logs, inGerm K ψ cu.2 ≠ 0) ∧
    ∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, rootArg z₀ (inGerm K ψ) rs α ≠ 0 :=
  ⟨logArg_ne_zero ic hic _, rootArg_ne_zero z₀ ic hic _⟩

end Risch.Analytic.DraftA7G0

/-! # The Hyp family (Hyp, HypB, HypK): the complete certificates of ADR 0011 amendment A -/

namespace Risch.Analytic.DraftA7Hyp

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart
open Risch.Route Risch.Trig Risch.M2I Risch.Analytic.DraftA7G0
open scoped Differential
open Filter Topology

/-! ## A7-E: realizations in a field embedded in the germ field -/

section Embed

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (hι : ∀ a : K, ι a′ = (ι a)′)
include hι

/-- An embedding commuting with the derivations commutes with `logDeriv`. -/
theorem map_logDeriv (a : K) : ι (Differential.logDeriv a) = Differential.logDeriv (ι a) := by
  simp only [Differential.logDeriv, map_div₀, hι]

/-- **A7-E1.** `certVal` commutes with such an embedding (A7-G0-T for an embedding). -/
theorem certVal_map {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ι (certVal ℂ ψ ic) = certVal ℂ (ι.toRingHom.comp ψ) ic := by
  classical
  simp only [certVal, map_add, hι, map_list_sum, List.map_map]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp [map_logDeriv ι hι]
  · congr 1
    funext rs
    simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_logDeriv ι hι]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 2
    rw [Polynomial.eval_map, Polynomial.eval_map, ← AlgHom.commutes ι α]
    exact Polynomial.hom_eval₂ _ ψ ι.toRingHom _

end Embed

/-! ## D-P: the pair branches (HypB, HypK) and the antiderivative germs -/

/-- **D-NZ.** The nondegenerate log terms: those with `¬ (a = 0 ∧ b = 0)`. A term with `a = b = 0`
passes `checkLog` (its `logOdd` is `0`) but both its arguments are `0`, which have no logarithm;
it contributes `c·((log 0)′ − (log 0)′) = 0` to the value (`logDeriv 0 = 0`), so the antiderivative
and its branches range over the nondegenerate terms only. -/
def nzB (logs : List LogTerm) : List LogTerm :=
  logs.filter fun l => !(decide (l.a = 0) && decide (l.b = 0))

/-- **D-NZ** over `k`. -/
def nzK {k : Type} [Field k] [DecidableEq k] [CharZero k] (logs : List (LogTermK k)) :
    List (LogTermK k) :=
  logs.filter fun l => !(decide (l.a = 0) && decide (l.b = 0))

/-- Dropping summands that are `0`. -/
theorem sum_map_filter_of_zero {α β : Type*} [AddCommMonoid β] (l : List α) (p : α → Bool)
    (g : α → β) (h : ∀ x ∈ l, p x = false → g x = 0) :
    (l.map g).sum = ((l.filter p).map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    by_cases hp : p a = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ite_false, h a List.mem_cons_self (by simpa using hp),
        zero_add]

section Anti

variable (z₀ : ℂ)

/-- **D-P.** Chosen local logarithms `λ⁺ l`, `λ⁻ l` of a log term's two conjugate arguments
`u⁺ l = a + b·Y`, `u⁻ l = a − b·Y` (read in `M z₀`), keyed by the term. -/
def PairBranches {τ : Type} (logs : List τ) (u v : τ → M z₀) (lp lm : τ → M z₀) : Prop :=
  ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l

/-- **D-AH (Hyp).** `∫A + (h + b)·Y`: the even part's v1 certificate read by A5a's `antiGerm`
through `φ` (with branches `ℓ`, `ρ`), and the odd part's coefficient times `Y`. -/
def antiHyp {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φ f.odd * Y

/-- **D-AB (HypB).** `∫A + w·Y + Σ c·(λ⁺ − λ⁻)`. -/
def antiHypB {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypBFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * (lp l - lm l)).sum

/-- **D-AK (HypK).** As `antiHypB` over `k(x)` (`k = ℚ(√d)`), through `φk`. -/
def antiHypK {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (φ : Lvl 0 →+* M z₀) (φk : LvlK k 0 →+* M z₀) (Y : M z₀) (f : HypKFull k inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +
    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * (lp l - lm l)).sum

/-- A sum of `c·(λ⁺ − λ⁻)` over pair branches has derivative `Σ c·(logDeriv u⁺ − logDeriv u⁻)`,
when the coefficients are constants. -/
theorem pairSum_deriv {τ : Type} (logs : List τ) (c u v lp lm : τ → M z₀)
    (hc : ∀ l ∈ logs, (c l)′ = 0) (h : PairBranches z₀ logs u v lp lm) :
    ((logs.map fun l => c l * (lp l - lm l)).sum)′ =
      (logs.map fun l => c l * (Differential.logDeriv (u l) - Differential.logDeriv (v l))).sum := by
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨hA, hE, hA', hE'⟩ := h l hl
  simp only [Function.comp_apply, Derivation.leibniz, hc l hl, smul_eq_mul,
    map_sub, ← hE, ← hE', logDeriv_expAn z₀ hA, logDeriv_expAn z₀ hA']
  ring

end Anti

/-! ## A7-H-S, A7-B-S, A7-K-S: the structure forms (S-E7d read in the germ field) -/

section Struct

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (hι : ∀ a : K, ι a′ = (ι a)′)
include hι

/-- **A7-H-S (structure form, Hyp).** For every producer and every input, if `rischHyp`'s
complete certificate is `f` (an `integral` answer, ADR 0011 amendment A's D-E2), then in every
realization `R` of the input in a differential field `K` embedded in `M z₀` (`ι`, commuting with
`′`), with any local logarithms `ℓ`, `ρ` of the even part's certificate read through
`φ = ι ∘ R.ev`: `(∫A + (h + b)·Y)′` is the source's germ, with `Y = ι R.y`. -/
theorem hyp_germ_struct (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  rw [rischHyp_fullCert prod inp R hf, HypFull.val, map_add, certVal_map ι hι, hι, map_mul,
    antiHyp, map_add, certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ]
  rfl

/-- **A7-B-S (structure form, HypB).** As A7-H-S for `rischHypB`'s complete certificate
`⟨∫A, w, logs⟩`, with pair branches of every log term's `a ± b·Y`. -/
theorem hypB_germ_struct (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm) :
    (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ = ι R.srcVal := by
  rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add, map_add, certVal_map ι hι,
    hι, map_mul, antiHypB, map_add, map_add, certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ,
    pairSum_deriv z₀ (nzB f.logs) _ _ _ lp lm (fun l _ => ratCast_deriv z₀ l.c) hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => !(decide (l.a = 0) && decide (l.b = 0))) _ (fun l _ hl => by
      have hl' : l.a = 0 ∧ l.b = 0 := by simpa using hl
      simp [hl'.1, hl'.2, Differential.logDeriv])]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp [map_logDeriv ι hι]

/-- **A7-K-S (structure form, HypK).** As A7-B-S for `rischHypK`'s complete certificate over
`k = ℚ(√d)` (any `k` algebraic over `ℚ`), read through `φk = ι ∘ R.evK`: **every** realization,
so both embeddings of `k` into the constants (A7-D4). -/
theorem hypK_germ_struct {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm) :
    (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
      ι R.srcVal := by
  have hc : ∀ l ∈ nzK f.logs, ((ι.toRingHom.comp R.evK) (LvlK.const l.c))′ = 0 := fun l _ => by
    exact Risch.deriv_eq_zero_of_isAlgebraic (L := M z₀)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l.c).algHom
        (((ι.toRingHom.comp R.evK).comp LvlK.const).toRatAlgHom))
  rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add, map_add,
    certVal_map ι hι, hι, map_mul, antiHypK, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, pairSum_deriv z₀ (nzK f.logs) _ _ _ lp lm hc hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => !(decide (l.a = 0) && decide (l.b = 0))) _ (fun l _ hl => by
      have hl' : l.a = 0 ∧ l.b = 0 := by simpa using hl
      simp [hl'.1, hl'.2, Differential.logDeriv])]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp [map_logDeriv ι hι]

end Struct

/-! ## A7-H-X, A7-B-X, A7-K-X: no degenerate argument (the excluded points are zeros and poles) -/

section Excluded

variable (z₀ : ℂ)

/-- The even part's certificate is `baseInt A`, which `checkTowerIntegral` accepts
(`baseInt_check`): no log argument and no root-sum term of it is `0` through any `φ`. -/
theorem baseInt_ne_zero (A : Lvl 0) (φ : Lvl 0 →+* M z₀) :
    (∀ cu ∈ (baseInt A).logs, φ cu.2 ≠ 0) ∧
    ∀ rs ∈ (baseInt A).roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 :=
  ⟨logArg_ne_zero _ (baseInt_check A) φ, rootArg_ne_zero z₀ _ (baseInt_check A) φ⟩

/-- A complete certificate's even part is `baseInt A` (Hyp). -/
theorem HypResult.fullCert_base {inp : HypInput} (r : HypResult inp) {f : HypFull inp}
    (hf : r.fullCert = some f) : f.base = baseInt inp.A := by
  cases r with
  | integral c _ _ => simp only [HypResult.fullCert, Option.some.injEq] at hf; rw [← hf]
  | notElementary _ _ _ => simp [HypResult.fullCert] at hf
  | refused _ => simp [HypResult.fullCert] at hf

/-- (HypB.) -/
theorem HypBResult.fullCert_base {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp}
    (hf : r.fullCert = some f) : f.base = baseInt inp.A := by
  rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    simp only [HypBResult.fullCert, Option.some.injEq, reduceCtorEq] at hf <;> rw [← hf]

/-- (HypK.) -/
theorem HypKResult.fullCert_base {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {inp : HypInput} (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f) :
    f.base = baseInt inp.A := by
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact HypBResult.fullCert_base r hg
  | integralLogK c _ => simp only [HypKResult.fullCert, Option.some.injEq] at hf; rw [← hf]
  | refused _ _ _ => simp [HypKResult.fullCert] at hf

variable {K : Type} [Field K] [Differential K] [Algebra ℂ K]

/-- **A7-B-X.** For a HypB complete certificate, every nondegenerate log term's arguments
`a ± b·y` are nonzero in every realization (`norm_ev_ne_zero`: `y ∉ ℂ(x)`, from the answer's
`checkCurve`): the pair layer never asks for a logarithm of `0`. -/
theorem hypB_pair_ne_zero {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp}
    (hf : r.fullCert = some f) (R : HypRealization inp ℂ K) :
    ∀ l ∈ nzB f.logs, R.ev l.a + R.ev l.b * R.y ≠ 0 ∧ R.ev l.a - R.ev l.b * R.y ≠ 0 := by
  intro l hl
  have hab : ¬ (l.a = 0 ∧ l.b = 0) := by
    have := (List.mem_filter.mp hl).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at this
    tauto
  rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨c, h⟩ | ⟨⟩ | ⟨⟩ <;>
    simp only [HypBResult.fullCert, Option.some.injEq, reduceCtorEq] at hf
  · subst hf; simp [nzB] at hl
  · subst hf
    have hc : checkCurve inp c.toCert = true := by
      simp only [Bool.and_eq_true] at h; exact h.1.1
    have hN := R.norm_ev_ne_zero hc hab
    exact ⟨left_ne_zero_of_mul hN, right_ne_zero_of_mul hN⟩

/-- **A7-K-X.** As A7-B-X over `k` (`ofQ_P_not_sq`: `P` is not a square in `k(x)`). -/
theorem hypK_pair_ne_zero {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f)
    (R : HypRealizationK k inp ℂ K) :
    ∀ l ∈ nzK f.logs, R.evK l.a + R.evK l.b * R.y ≠ 0 ∧ R.evK l.a - R.evK l.b * R.y ≠ 0 := by
  intro l hl
  have hab : ¬ (l.a = 0 ∧ l.b = 0) := by
    have := (List.mem_filter.mp hl).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at this
    tauto
  have key : ∀ (c : HypCert), checkCurve inp c = true →
      R.evK l.a + R.evK l.b * R.y ≠ 0 ∧ R.evK l.a - R.evK l.b * R.y ≠ 0 := fun c hc => by
    have hn : l.a ^ 2 - l.b ^ 2 * G0K.ofQ inp.P ≠ 0 := by
      intro h0
      by_cases hb : l.b = 0
      · apply hab; refine ⟨?_, hb⟩
        rw [hb] at h0; simpa using h0
      · apply ofQ_P_not_sq hc (l.a / l.b)
        field_simp; linear_combination h0
    have hyy : R.y ^ 2 = R.evK (G0K.ofQ inp.P) := by rw [R.agree]; exact R.rad
    have hN : (R.evK l.a + R.evK l.b * R.y) * (R.evK l.a - R.evK l.b * R.y) ≠ 0 := by
      intro h; apply (map_ne_zero R.evK).mpr hn
      rw [map_sub, map_mul, map_pow, map_pow, ← hyy]; linear_combination h
    exact ⟨left_ne_zero_of_mul hN, right_ne_zero_of_mul hN⟩
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rcases r with (⟨c, h, _⟩ | ⟨⟩ | ⟨⟩) | ⟨c, h⟩ | ⟨⟩ | ⟨⟩ <;>
      simp only [HypBResult.fullCert, Option.some.injEq, reduceCtorEq] at hg
    · subst hg; simp [nzK, HypBFull.toK] at hl
    · subst hg
      exact key c.toCert (by simp only [Bool.and_eq_true] at h; exact h.1.1)
  | integralLogK c h =>
    simp only [HypKResult.fullCert, Option.some.injEq] at hf
    exact key c.toCert (by simp only [Bool.and_eq_true] at h; exact h.1.1)
  | refused _ _ _ => simp [HypKResult.fullCert] at hf

omit [Differential K] in
/-- Through an embedding, nonzero stays nonzero (a field hom is injective). -/
theorem emb_ne_zero (ι : K →ₐ[ℂ] M z₀) {a : K} (ha : a ≠ 0) : ι a ≠ 0 :=
  (map_ne_zero ι).mpr ha

end Excluded

/-! ## A7-H, A7-B, A7-K: the route headlines (`routeExpr3`'s normalized routes) -/

section Route

variable (z₀ : ℂ)

/-- A realization's field `K' ⊆ F ⊆ M z₀` (a `D`-stable subfield of a `D`-stable subfield, as the
route meanings give it) embedded in `M z₀`: `ι = F.val ∘ K'.val`, which commutes with `′`. -/
def embOf (F : IntermediateField ℂ (M z₀)) (K' : IntermediateField ℂ F) : K' →ₐ[ℂ] M z₀ :=
  F.val.comp K'.val

theorem embOf_deriv (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F)
    (K' : IntermediateField ℂ F) :
    let _ := restrictDifferential F hF
    ∀ hK' : ∀ z ∈ K', z′ ∈ K',
    let _ := restrictDifferential K' hK'
    ∀ a : K', embOf z₀ F K' a′ = (embOf z₀ F K' a)′ := fun _ _ => rfl

/-- **D-HR (Hyp).** The Hyp headline's conclusion for a complete certificate `f` of the input
`inp` on `e`: `e` defined in `D`'s structure, its reading analytic at `z₀`; **a** realization of
`inp` in a differential field embedded in `M z₀` with source value `e`'s germ; and through
**every** such realization and every choice of the even part's branches, `(∫A + (h + b)·Y)′` is
`e`'s germ. -/
def HypGermReads (e : Expr) (inp : HypInput) (f : HypFull inp) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- **D-BR (HypB).** As D-HR, with pair branches of every log term. -/
def HypBGermReads (e : Expr) (inp : HypInput) (f : HypBFull inp) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm →
          (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- **D-KR (HypK).** As D-BR over `k`, realizations over `k` (every embedding of `k`). -/
def HypKGermReads {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : Expr) (inp : HypInput)
    (f : HypKFull k inp) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm →
          (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- The route's model at `z₀`: `e` defined, the values field `F` (`D`-stable), and `routeExpr3`'s
meaning there (`routeExpr3_sound` on `valField_model`), with `e`'s value in `F` its germ. -/
theorem route3_model (pr : Producers) (pr2 : Producers2) (e : Expr) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    ∃ hFs : ∀ z ∈ valField ℂ D.toExpLog (X z₀) e, z′ ∈ valField ℂ D.toExpLog (X z₀) e,
      let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
      let F := valField ℂ D.toExpLog (X z₀) e
      let SF := restrictExpLog D.toExpLog F hFs
      let XF : F := ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩
      (routeExpr3 pr pr2 e).Holds ℂ SF XF ∧
      ((e.eval SF XF : F) : M z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := kbridge_eval e z₀ L D hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ e z₀ D.toExpLog hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  exact ⟨hdef, hF, hFs, routeExpr3_sound (C := ℂ) pr pr2 e hcF hCF _ _ hXF hgenF hdefF,
    by rw [hevF, hev]⟩

/-- **A7-H (the Hyp headline).** If `routeExpr3` answers through Hyp on the normalized problem
with complete certificate `f` (`r.fullCert = some f`, an `integral` answer), then at any `z₀` and
for every `(L, D)` meeting `kbridge`'s hypotheses on `toK e`, `HypGermReads` holds. -/
theorem hyp_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 e p hp nq hq s r hr
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ hℓ hρ => ?_⟩
  · rw [hr] at hH
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    rw [hyp_germ_struct ι hι _ _ hf R ℓ ρ hℓ hρ, hR]

/-- **A7-B (the HypB headline).** As A7-H for `routeExpr3`'s `.hypB` (stage 2a's `integral` or
`integralLog`; complete certificate `f`). -/
theorem hypB_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hypB p hp nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 e p hp nq hq s r hr
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    have hex : hypBReads ℂ (nq.q.toHyp s) r (e.eval (restrictExpLog D.toExpLog _ hFs)
        ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩) := by
      rcases r with (⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hH | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
  · subst hrc
    rw [hypB_germ_struct ι hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

/-- **A7-K (the HypK headline).** As A7-B for `routeExpr3`'s `.hypK` (`integralLogK`, complete
certificate `f` over `ℚ(√d)`), every realization over `ℚ(√d)`, so both embeddings (A7-D4). -/
theorem hypK_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 e p hp nq hq s o r hr
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    cases r with
    | integralLogK c' hc' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | base r' => exact hH.elim
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  · subst hrc
    rw [hypK_germ_struct ι hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

/-! ### The unnormalized routes, through `routeExpr3`'s `.base` (ADR 0014's `.hyp`; ADR 0017's
`.hypB`, `.hypK`; the curve `y² = a` itself, `g = 1`) -/

/-- **A7-H0.** As A7-H for `routeExpr3`'s `.base (.base (.hyp …))` (`routeExpr`'s Hyp answer). -/
theorem hyp_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.base (.hyp p hp hk' hn s r)))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (p.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  have h2 := (routeExpr3_base_eq pr pr2 e _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 e _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr e p hp hk' hn s r h1
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ hℓ hρ => ?_⟩
  · rw [hr] at hH
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    rw [hyp_germ_struct ι hι _ _ hf R ℓ ρ hℓ hρ, hR]

/-- **A7-B0.** As A7-B for `routeExpr3`'s `.base (.hypB …)` (`routeExpr2`'s HypB answer). -/
theorem hypB_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.hypB p hp hk' hn s r))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (p.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  have h2 := (routeExpr3_base_eq pr pr2 e _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 e p hp hk' hn s r h2
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    have hex : hypBReads ℂ (p.toHyp s) r (e.eval (restrictExpLog D.toExpLog _ hFs)
        ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩) := by
      rcases r with (⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hH | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
  · subst hrc
    rw [hypB_germ_struct ι hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

/-- **A7-K0.** As A7-K for `routeExpr3`'s `.base (.hypK …)` (`routeExpr2`'s HypK answer). -/
theorem hypK_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.hypK p hp hk' hn s o r))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (p.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  have h2 := (routeExpr3_base_eq pr pr2 e _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 e p hp hk' hn s o r h2
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    cases r with
    | integralLogK c' hc' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | base r' => exact hH.elim
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  · subst hrc
    rw [hypK_germ_struct ι hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

end Route

end Risch.Analytic.DraftA7Hyp
```

### `TestsA7.lean`

```lean

/-! # ADR 0046 (A7) draft: tests (compiled appended to `DraftA7.lean`) -/

namespace Risch.Analytic.TestsA7

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart
open Risch.Route Risch.Trig Risch.M2I Risch.Analytic.DraftA7G0 Risch.Analytic.DraftA7Hyp
open scoped Differential
open Filter Topology

local notation "xx" => Lvl.x 0

/-! ## Item 2: degenerate settings -/

/-- **D-NZ** drops exactly the terms with `a = b = 0`. -/
example : (nzB [⟨1, 0, 0⟩, ⟨2, xx, 1⟩, ⟨3, 0, 1⟩, ⟨4, 1, 0⟩]).length = 3 := by decide

/-- A zero term contributes `logOdd = 0` … -/
theorem logOdd_zero (P : Lvl 0) (c : ℚ) : logOdd P ⟨c, 0, 0⟩ = 0 := by simp [logOdd]

/-- … so **a certificate with an extra zero term passes `checkLog` whenever the honest one does**
(the degenerate witness that D-NZ handles: without it, `PairBranches` would ask for `log 0`). -/
theorem checkLog_zero_term (inp : HypInput) (c : HypLogCert) (q : ℚ) :
    checkLog inp { c with logs := c.logs ++ [⟨q, 0, 0⟩] } = checkLog inp c := by
  simp [checkLog, logOdd_zero]

-- `∫A` for `A = 0`: the empty certificate.
#guard (baseInt 0).logs.isEmpty && (baseInt 0).roots.isEmpty && decide ((baseInt 0).v = 0)
-- `∫A` for `A = x` (amendment A's `e1`): `v = x²/2`, no log, no root sum.
#guard decide ((baseInt xx).v = xx ^ 2 / 2) && (baseInt xx).logs.isEmpty &&
  (baseInt xx).roots.isEmpty
-- `∫A` for `A = 1/x`: one log term, so the even part's branch layer is not always empty.
#guard (baseInt xx⁻¹).logs.length == 1 && (baseInt xx⁻¹).roots.isEmpty

/-- An empty pair layer is met by every choice (`logs = []`, e.g. stage 2a's answer through HypB). -/
example (z₀ : ℂ) (u v lp lm : Unit → M z₀) : PairBranches z₀ ([] : List Unit) u v lp lm := by
  simp [PairBranches]

/-- `h + b = 0`: the Hyp antiderivative is the even part's. -/
example (z₀ : ℂ) (inp : HypInput) (φ : Lvl 0 →+* M z₀) (Y : M z₀)
    (base : TowerIntegralCert Tower.base inp.A) (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) :
    antiHyp z₀ φ Y (⟨base, 0⟩ : HypFull inp) ℓ ρ = antiGerm z₀ φ base ℓ ρ := by
  simp [antiHyp]

/-- Only zero log terms: the HypB antiderivative is `∫A + w·Y`. -/
example (z₀ : ℂ) (inp : HypInput) (φ : Lvl 0 →+* M z₀) (Y : M z₀)
    (base : TowerIntegralCert Tower.base inp.A) (w : Lvl 0) (ℓ : Lvl 0 → M z₀)
    (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀) :
    antiHypB z₀ φ Y (⟨base, w, [⟨5, 0, 0⟩]⟩ : HypBFull inp) ℓ ρ lp lm =
      antiGerm z₀ φ base ℓ ρ + φ w * Y := by
  simp [antiHypB, nzB]

/-! ## Items 3 and 12: the pair layer is silent at a zero of an argument and met nearby -/

/-- `X` has no local logarithm at `0` (A5a's control, repeated). -/
theorem no_log_X_at_zero : ¬ ∃ a ∈ AnG 0, expAn 0 a = X 0 := by
  rw [branch_exists_iff]
  rintro ⟨g, hg, h0, hX⟩
  apply h0
  have hgX : g =ᶠ[𝓝[≠] 0] id := ((mk_eq_mk 0 hg.meromorphicAt (MeromorphicAt.id 0)).1 hX.symm)
  exact eq_of_punctured 0 hg.continuousAt continuousAt_id hgX

/-- **Control (silent).** A pair whose argument is `z` (a zero at `0`) has no branches at `0`. -/
theorem pair_silent_at_zero (lp lm : Unit → M 0) :
    ¬ PairBranches 0 [()] (fun _ => X 0) (fun _ => X 0) lp lm := fun h => by
  obtain ⟨hA, hE, -, -⟩ := h () (List.mem_singleton_self _)
  exact no_log_X_at_zero ⟨_, hA, hE⟩

/-- **Control (met).** The same pair at `1`: the principal logarithm is a branch of both. -/
theorem pair_met_at_one : ∃ lp lm : Unit → M ((1 : ℝ) : ℂ),
    PairBranches ((1 : ℝ) : ℂ) [()] (fun _ => X ((1 : ℝ) : ℂ)) (fun _ => X ((1 : ℝ) : ℂ)) lp lm := by
  have hlog : AnalyticAt ℂ Complex.log ((1 : ℝ) : ℂ) := analyticAt_clog (by simp)
  have hE : expAn ((1 : ℝ) : ℂ) (mk _ Complex.log hlog.meromorphicAt) = X ((1 : ℝ) : ℂ) := by
    rw [expAn_mk hlog, X, mk_eq_mk]
    have hne : ∀ᶠ z in 𝓝 ((1 : ℝ) : ℂ), z ≠ 0 := continuousAt_id.eventually_ne (by simp)
    filter_upwards [nhdsWithin_le_nhds hne] with z hz
    simp [Complex.exp_log hz]
  exact ⟨fun _ => _, fun _ => _, fun _ _ => ⟨⟨_, hlog, rfl⟩, hE, ⟨_, hlog, rfl⟩, hE⟩⟩

/-- **`pairSum_deriv` on the met pair:** with `u⁺ = u⁻ = X` at `1`, the contribution
`1·(λ⁺ − λ⁻)` has derivative `logDeriv X − logDeriv X = 0`. -/
example : ∃ lp lm : Unit → M ((1 : ℝ) : ℂ),
    PairBranches ((1 : ℝ) : ℂ) [()] (fun _ => X ((1 : ℝ) : ℂ)) (fun _ => X ((1 : ℝ) : ℂ)) lp lm ∧
    (([()].map fun l => (1 : M ((1 : ℝ) : ℂ)) * (lp l - lm l)).sum)′ = 0 := by
  obtain ⟨lp, lm, h⟩ := pair_met_at_one
  refine ⟨lp, lm, h, ?_⟩
  rw [pairSum_deriv _ [()] (fun _ => 1) _ _ lp lm (fun _ _ => by
    rw [← map_one (algebraMap ℂ (M ((1 : ℝ) : ℂ)))]; exact const_deriv _ _) h]
  simp

/-! ## Item 10: the reads' existence halves (a realization exists wherever `KHyps` holds) -/

/-- **G0.** -/
theorem g0Reads_realization {e : Expr} {inp : G0Input} {g : Lvl inp.m}
    {ic : TowerIntegralCert inp.T g} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : G0GermReads e inp ic z₀ L D) :
    ∃ (K : IntermediateField ℂ (M z₀)) (hK : ∀ z ∈ K, z′ ∈ K),
      let _ := restrictDifferential K hK
      Nonempty (OrigRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, hK, R, -⟩, -⟩ := h
  exact ⟨K, hK, ⟨R⟩⟩

/-- **Hyp.** -/
theorem hypReads_realization {z₀ : ℂ} {e : Expr} {inp : HypInput} {f : HypFull inp}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : HypGermReads z₀ e inp f L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

/-- **HypB.** -/
theorem hypBReads_realization {z₀ : ℂ} {e : Expr} {inp : HypInput} {f : HypBFull inp}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : HypBGermReads z₀ e inp f L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

/-- **HypK.** -/
theorem hypKReads_realization {z₀ : ℂ} {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {e : Expr} {inp : HypInput} {f : HypKFull k inp} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : HypKGermReads z₀ e inp f L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ Nonempty (HypRealizationK k inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, hι, ⟨R⟩⟩

end Risch.Analytic.TestsA7
```

### `KernelA7.lean`

`notes/research/analytic-model/adr46/KernelA7.lean`, sha256 `d54d9dd727ea37cffb4cf2c9c68daf0f42175237d4c75c526e8d6c8f919a94f0` (473 lines). It contains the corpus files' helper header (from `Test/RouteNorm01.lean`), the four entries (integrand, producers' offers) as generated by `~/scratch/a7/kernel/gen.py`, `lit.py` and `litg0.py`, and the path tests `path_g0`, `path_hyp`, `path_hypB`, `path_hypK` (statements above).
