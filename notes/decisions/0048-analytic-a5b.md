# ADR 0048: the analytic model, stage A5b (the trig route's `integral` answers, composed on A5a and A7)

- **Status:** **signed off by the lead (2026-11-21) as draft v2** (`5bd48a65`), "at the build (A5b-b), fold in" the re-review's Lows.
  - v1 (`aca06a54`) was reviewed (`notes/reviews/2026-11-21-adr48.md`): one Medium (M-1) and five Lows, resolved in v2 (under "Draft v2").
  - The targeted re-review of v2 (`notes/reviews/2026-11-21-adr48-v2.md`) found no blocking finding and three Lows (L-1 to L-3), each folded in at A5b-b as the lead's brief directs (the note's Resolutions); also, if cheap, `c = 0` pinned in the existence halves (else deferred to A6).
  - The lead's L-2 decision (during the re-review) is recorded under "Draft v2".
  - Built as A5b-b (Build log below). It stops for trust-base sign-off before the gate.
- **Number:** reserved in `RESERVED.md` (rule 14b): commit `956effc8` on `adr48-a5b`, merged docs-only (Commands run).
- **From:**
  - ADR 0041 (A4) Part III, which scoped A5b as "the composition layer on A5a and A7";
  - ADR 0042 (A5a) and its roadmap;
  - ADR 0046 (A7, signed off; A7-b built and merged through the gate: `9cee2256`, CI record `6f3e4501`), and its review's L-6 (the lifts above `routeExpr3`, stated at A5b).
- **The lead's brief** (2026-11-20, verbatim under Brief).
- **Session:** the analytic-model session; branch `adr48-a5b` (worktree `~/scratch/wt-a5b`).
- **Lean draft:** `~/scratch/a5b/lean/DraftA5b.lean`, `TestsA5b.lean` and `KernelA5b.lean`, with copies in `notes/research/analytic-model/adr48/`.
  - Compiled in `~/scratch/wt-a7b`, at A7-b's tree (`40bb8404`: `main` at `2034c11d`, plus `Risch/Analytic/Algebraic.lean`), because A5b imports A7's library file.
  - `KernelA5b.lean` is A7-b's `Test/Adr46Path.lean` and the three `Test/Kernel/Adr46*.lean` files, with A5b's trig path theorems added.

## Brief

> While it runs (standing instruction), draft A5b: the composition layer for routeTrig3's integral answers, pulled back along t = tan(qz/2), on top of A5a and A7 (all 83 trig integral answers come through G0/Hyp/HypB/HypK); the lifts above routeExpr3 (routeExpr4/5, from ADR 0046's L-6); the excluded points where cos(qz₀/2) = 0 (a second chart, u = e^{iqz}, or recorded for A6). Full checklist (--strict-listings); stop for my review brief.

## Summary

1. **What A5b states.**
   - **The question:** for a trig integrand `e : ExprK ℚ(i)` that `routeTrig3` answers `integral`, what the answer means as germs at any `z₀ ∈ ℂ`.
   - **The route:** `routeTrig3` routes `e` through `toTrig` (`t = tan(qz/2)`, `e_t = e·dz/dt`), and `routeExpr3` answers on `e_t` through G0, Hyp, HypB or HypK.
   - **The claim:** for every branch choice `(L, D)` of `e` meeting `kbridge`'s hypotheses (`KHypsK`), a realization exists, and the antiderivative germ has derivative `e`'s germ `mk (cvalL L e)`. This holds through every realization and every branch choice. The antiderivative is A7's, read through `φ = ι ∘ R.ev`, so at `x ↦ t(z)`: the pullback.
   - Seven headlines: G0; Hyp, HypB, HypK on `routeExpr3`'s normalized routes; and the same three unnormalized, through `.base`.
2. **The mechanism: a scale, not a composition operator.**
   - The trig route's `true` meaning (ADR 0022's T7, `TrigRouted3.Holds`) already reads `e_t`'s answer in the scaled field `Scaled L w`, with `w = (t′)⁻¹`, at `t`.
   - A realization there lives in `K' ⊆ Scaled F w`, with `F` the values field in `M z₀`. Its embedding `ι = F.val ∘ val ∘ K'.val` (`embS`) **scales the derivation**: `ι (a′) = w · (ι a)′` (`embS_deriv`, `rfl`).
   - **A5b-S:** A7's four structure forms hold with that scale: `w · (antiderivative)′ = ι srcVal` (`certVal_map_w`: every term of `certVal` is a derivative or a `logDeriv`, each scaled by `w`).
   - With `ι srcVal = w · (e's germ)` (`scaled_setup`: `e_t`'s value is `w·e`'s) and `w ≠ 0`, cancelling `w` gives the claim.
   - `φ(x) = ι (R.ev x)` is the germ of `t(z)` (up to a constant), so A7's antiderivative is read at `t(z)`. That is the pullback. No germ-composition map `M t₀ → M z₀` is needed.
3. **The points where `cos(qz₀/2) = 0` (restated in v2, review M-1).**
   - **No second chart is needed for the statements to hold:**
     - `t` is a meromorphic germ at `z₀` with a pole, and `w = (t′)⁻¹` a nonzero germ (with a zero);
     - `trig_model` has no hypothesis on `u + 1`.
   - **But the pair layer (A7's D-P) is generically silent there.** At `t = ∞` the conjugate arguments `a ± b·Y` of a log term generally have poles of the same order, so no branch of either exists.
     - Example: the HypK entry `m:458` at `z₀ = π`. Its term `⟨i/2, x, −i/2⟩` on `Y² = 2 + 2t⁴` has both arguments with double poles at `π`, while the antiderivative is analytic there.
   - **v2 adds the ratio form (D-PR):** one branch per contributing term, of `u⁺/u⁻`, which stays analytic and nonzero there. The ratio headlines (A5b-TBR, -TKR, -TB0R, -TK0R) hold beside the pair ones.
     - The control `pi_control` proves both halves at `π`: no pair branches, and a ratio branch.
   - **A5a-style single logs remain per term** (G0's `φ uᵢ` and `∫A`'s log arguments). Where they have nonzero order at `t = ∞`, those points stay silent through `branch_exists_iff` (recorded; A6 crosses them).
4. **The lifts above `routeExpr3`** (ADR 0046's L-6):
   - `routeExpr4_base_eq`: `routeExpr4`'s `.base r` is `routeExpr3`'s answer.
   - `routeExpr5_base_base_eq`: `routeExpr5`'s `.base (.base r)` is `routeExpr3`'s answer (`G0F.Route.base_eq`).
   - A7's headlines lifted to `routeExpr5`: `g0_germ5`, `hyp_germ5`, `hypB_germ5`, `hypK_germ5`.
5. **Path tests.** These extend A7's kernel path tests on the same four corpus entries (no new kernel run).
   - The kernel checks the entry point's run on the literal input (A7's).
   - The trig layer adds the run's `toTrig` problem `p` (`hp`, a hypothesis of the path theorem, as the router's own data), and the dispatch of `routeExpr3` on `e_t` (`hr3`, the recorded stand-in, pinned by the corpus `#guard`s on `routeTrig3`'s tag).
   - Compiled all together: exit 0, 87.39 s, 9.13 GB.
6. **Checklist:**
   - the failure-site table has 13 rows (v2), exit 0;
   - mutation `--strict-listings` (v2): 23 caught (proofs-on), T2 listed as equivalent, exit 0;
   - axioms (v2): 38 declarations printed, all `[propext, Classical.choice, Quot.sound]`; no `sorry`.
7. **Covered in v2 (review L-3):** `routeTrig3`'s **`direct`** `integral` answers, on radical-free inputs such as `sec x` and `cos x`, where `routeExpr3` falls through to `integrateExpr` on `e_t`.
   - A5b-DS is A5a's structure form with a scale, through `checkTowerIntegral_sound_gen`.
   - A5b-TD is the headline. Its existence half is the run's own representation in `Scaled (M z₀) w`, which reads `x` as `t` exactly.
   - v1's claim "the corpus has none" was true only of the radical corpus.

   **Not covered, and assigned:**
   - **Sub, G0K, Sq** answers on `e_t`: with A7's later parts.
   - **The integrand layer's per-answer non-vacuity** (some `(z₀, L, D)` with `KHypsK` for each corpus `e`): A4-NG, as for A5a and A7.

## Decisions for the lead

1. **A5b-Q1, the mechanism (recommended: the scale, as drafted).**
   - The alternative is a germ-composition map `M t₀ → M z₀` along `t(z)` (a ring hom with the chain rule), with A7's headlines applied at `t₀ = t(z₀)` with `e_t`'s own branches `(L_t, D_t)`.
   - That costs the map (about 150–250 lines). It also needs a branch transfer `L ↦ L_t` between `e`'s logs and `e_t`'s, and it fails where `t₀ = ∞`.
   - The scale reuses the trig route's signed-off meaning as it stands, and states the result on `e`'s own branches.
2. **A5b-Q2, the `cos(qz₀/2) = 0` points (restated in v2).** No chart is needed for the statements. The pair layer is generically silent there, so the ratio form is added (M-1 (a)); A5a-style single logs remain per term (Summary 3).
3. **A5b-Q3, the `direct` answers: done in v2** (the lead's brief, L-3): A5b-DS and A5b-TD.

## Draft v2 (the review of `aca06a54`, 2026-11-21)

| finding | resolution |
|---|---|
| M-1 (a) | **The ratio form, beside A7's D-P (unchanged):** D-PR `RatioBranches` (one `λ` per term with `expAn λ = u⁺/u⁻`), D-ABR `antiHypBr`, D-AKR `antiHypKr` (`… + Σ c·λ`); `ratioSum_deriv`; the scaled structure forms A5b-BSR, -KSR; the reads D-TBR, D-TKR; the headlines A5b-TBR, -TKR, -TB0R, -TK0R. **The control** `pi_control` (`TestsA5b.lean`): at `z₀ = π`, for the HypK entry `m:458`'s term `⟨i/2, x, −i/2⟩` read at `t = tan(z/2)` (as `S⁻¹`, `S = cot(z/2)`), with every `Y` such that `Y² = 2 + 2t⁴`: no pair branches of `t ± β·Y` (double poles), and a ratio branch of their quotient (analytic, value `−1`). Summary 3 and A5b-Q2 restated; A5a-style single logs remain per term (recorded). |
| L-2 | **Each existence half now names the pullback:** `w = ((tGerm D q)′)⁻¹`, and `ι (R.ev x) = tGerm D q + c` for a constant `c ∈ ℂ`. `tGerm D q` (D-T) is the germ of `tan(qz/2)`: `−i(u − 1)/(u + 1)` with `u = expAn (i·q·z)`. `coe_wOf` and `ev_x_offset` prove them. **Difference from the brief:** the brief asks for `ι (R.ev x) = tGerm` exactly. The route meanings' existence halves (`hypReads` etc., and the bridges `hyp_bridge`, `hyp_bridge_norm`, `hypK_bridge_norm`, `g0_bridge`) build their realization with `ev x = X` but do not state it, so exact equality would need a change to signed-off statements (A5b-S1). What follows from the stated facts is `x_deriv` plus the germ constants: equality up to an additive constant. For the **`direct`** answers (L-3), whose existence half is the run's own representation, the equality is exact (`ι (ψ x) = tGerm`). |
| L-3 | **A5b-D done:** A5b-DS (`integral_germ_struct_w`) and A5b-TD (`trig_direct_germ`), with D-TD `TrigDirectReads`. The claim "the corpus has none" corrected (Summary 7); the failure-site row cites `trig_direct_germ`. |
| L-1 | T2 listed as `equivalent` (in the `#guard`-only mode, as ADR 0046's H2), with the review's probe 10 as tests: `no_orig_w0`, `no_hyp_w0`, `no_hypK_w0` (`w = 0` admits no realization). The degenerate row says `w = 0` is impossible, not excluded. |
| L-4 | The harness re-run and its output pasted verbatim (item 8). M2 relabelled ("`embS_deriv`'s statement without the scale"). S2's `omit hι in` placed before the docstring. |
| L-5 | Estimate raised: A5b-b about 1,500–2,000 lines plus A5b-D's and v2's additions (Stages). |
| L-6 | Scope: the lifts (`routeExpr4_base_eq`, `routeExpr5_base_base_eq`, `*_germ5`) lift A7's non-trig headlines and close A7's L-6; the trig headlines need no lift (`routeTrig3` calls `routeExpr3` directly). `rischHypK_none_ne_base` replaces A7's `hH.elim` by an actual unreachability. `hp` in the path theorems is satisfiable (the corpus `#guard`'s routed tag implies it), and `p.et = e` ties A7-b's in-file `#guard isFam` to `hr3`. |

**The lead's decision on L-2 (2026-11-21, verbatim):** "L-2: accept equality up to a constant (ι (R.ev x) = t + c); record in the ADR that the ∀ half is the substitution law for every such s, with t + c the constructed instance, and that exposing ev x = X in the signed-off bridges is deferred to A6 if its gluing needs it."

Recorded accordingly:
- **The `∀` halves are the substitution law.** For every realization behind a scaled embedding, its `x` is read at `s(z) := ι (R.ev x)`, with `s′ = 1/w`. If its source value is `w ·` `e`'s germ, the antiderivative read at `s` has derivative `e`'s germ.
- **`t + c` is the constructed instance.** The existence halves build one at `s = tGerm + c` (`ev_x_offset`), with `w = (tGerm′)⁻¹`. For `direct` answers it is built at `s = tGerm` exactly.
- **Exposing `ev x = X` in the signed-off bridges** (`hyp_bridge`, `hyp_bridge_norm`, `hypK_bridge_norm`, `g0_bridge` and the route meanings' existence halves) is **deferred to A6**, if its gluing needs it.

**Every definition and statement change in v2** (no v1 statement was weakened):
- the four reads (D-TG0, D-TH, D-TB, D-TK) take `q`, and their existence halves gain `w = ((tGerm D q)′)⁻¹` and `∃ c, ι (R.ev x) = tGerm D q + c`;
- `trig_model` gains `((wOf …) : M z₀) = ((tGerm D p.q)′)⁻¹`;
- new definitions: D-T `tGerm`; D-PR `RatioBranches`; D-ABR `antiHypBr`; D-AKR `antiHypKr`; D-TBR `TrigHypBReadsR`; D-TKR `TrigHypKReadsR`; D-TD `TrigDirectReads`;
- new statements: `ev_x_offset`, `coe_wOf`, `ratioSum_deriv`, A5b-BSR `hypB_germ_struct_wr`, A5b-KSR `hypK_germ_struct_wr`, A5b-DS `integral_germ_struct_w`, A5b-TD `trig_direct_germ`, A5b-TBR `trig_hypB_germR`, A5b-TKR `trig_hypK_germR`, A5b-TB0R `trig_hypB_germ_baseR`, A5b-TK0R `trig_hypK_germ_baseR`;
- new tests: `pi_control` (with its lemmas), `trigDirectReads_pullback`, `no_orig_w0`, `no_hyp_w0`, `no_hypK_w0`; the `*Reads_realization` tests now also return the L-2 conjuncts;
- the path theorems' conclusions take `p.q`.

## Scope

- **In:**
  - the scaled structure forms;
  - the trig model;
  - the seven trig headlines;
  - HypK's unreachable `.base` (`rischHypK_none_ne_base`);
  - the lifts to `routeExpr4` and `routeExpr5` (A7's non-trig headlines; this closes ADR 0046's L-6; the trig headlines need no lift, since `routeTrig3` calls `routeExpr3` directly);
  - (v2) the ratio form of the pair layer, and the `direct` answers (A5b-D);
  - path tests on the four corpus entries.
- **Out:**
  - Sub, G0K and Sq answers through the trig route (Summary 7);
  - `routeTrig` (ADR 0022's `routeExpr2` version). `routeTrig3` supersedes it on the corpus, and the same proofs apply through `trueReads`;
  - discreteness (A6);
  - A4-NG.

## Definitions for sign-off (Lean text: Appendix A)

| id | Lean | what |
|---|---|---|
| D-V | `valAlg w` | `Scaled L w →ₐ[C] L` (`Scaled.ringEquiv`, `commutes'` by `rfl`) |
| D-ES | `embS F w K'` | `F.val ∘ valAlg w ∘ K'.val : K' →ₐ[ℂ] M z₀` |
| D-T (v2) | `tGerm D q` | the germ of `tan(qz/2)`: `tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) q)` (`−i(u − 1)/(u + 1)`, `u = expAn (i·q·z)`) |
| D-PR (v2) | `RatioBranches z₀ logs u v λ` | for every term: `λ l ∈ AnG`, `expAn (λ l) = u l / v l` |
| D-ABR, D-AKR (v2) | `antiHypBr`, `antiHypKr` | `∫A + w·Y + Σ_{nz} c·λ` (over `ℚ(√d)` for HypK) |
| D-TBR, D-TKR (v2) | `TrigHypBReadsR`, `TrigHypKReadsR` | D-TB, D-TK with ratio branches |
| D-TD (v2) | `TrigDirectReads e q o c z₀ L D` | as D-TG0 for a `direct` answer: the run's map `ψ` of `o`'s tower (commuting with the derivation) in place of a realization; the existence half has `ι (ψ x) = tGerm D q` exactly |
| D-KK | `KHypsK e z₀ L D` | A5a's four `kbridge` hypotheses on an `ExprK ℚ(i)` integrand `e` itself (A7's `KHyps` is for `toK e`) |
| D-TG0, D-TH, D-TB, D-TK | `TrigG0Reads`, `TrigHypReads`, `TrigHypBReads`, `TrigHypKReads` | the trig headlines' conclusions. `e` is defined in `D`'s structure (constants by `σZ z₀`) and its reading is analytic at `z₀`. **There exists** a realization in a differential field `K` with `ι : K →ₐ[ℂ] M z₀` and `w ≠ 0`, `w = (tGerm′)⁻¹` (v2), `ι (a′) = w · (ι a)′`, `ι (R.ev x) = tGerm + c` (v2), `ι srcVal = w ·` `e`'s germ. **For every** such `(K, ι, w, R)` and every branch choice, A7's antiderivative (`antiGerm`, `antiHyp`, `antiHypB`, `antiHypK`) at `φ = ι ∘ R.ρ` / `ι ∘ R.ev` has derivative `e`'s germ |

**Sanity tests** (`TestsA5b.lean`):
- with `w = 1`, A5b-HS is A7-H-S;
- `map_logDeriv_w`'s scale is read (the identity at `X`);
- the `cos(qz₀/2) = 0` point is genuinely reached (`exp(iπ) + 1 = 0`);
- HypK's `.base` is unreachable;
- the four reads' existence halves are consumed (`*Reads_realization`; mutants T3, T5).

## Statements for sign-off (Appendix A)

| id | Lean | statement (abridged) |
|---|---|---|
| A5b-E0 | `map_logDeriv_w` | `ι (logDeriv a) = w · logDeriv (ι a)` for a scaled embedding |
| A5b-E1 | `certVal_map_w` | `ι (certVal ℂ ψ ic) = w · certVal ℂ (ι ∘ ψ) ic` |
| **A5b-G0S, -HS, -BS, -KS** | `g0_germ_struct_w`, `hyp_germ_struct_w`, `hypB_germ_struct_w`, `hypK_germ_struct_w` | A7's structure forms with a scale: `w · (antiderivative)′ = ι srcVal`, for every producer, every scaled embedding, every realization and every branch choice |
| A5b-E2 | `embS_deriv` | `embS` scales the derivation by `w` (`rfl`) |
| A5b-M | `trig_model` | under `KHypsK` and a `true` verdict on `e_t`: `e` defined, its reading analytic; at the values field `F`, `w ≠ 0`, `trueReads3` holds in `Scaled F w` at `t`, and `e_t`'s value is `w ·` `e`'s germ |
| A5b-N | `rischHypK_none_ne_base` | with empty stage-2a and `ℚ`-log producers, `rischHypK` never answers `.base` |
| **A5b-TG0, -TH, -TB, -TK** | `trig_g0_germ`, `trig_hyp_germ`, `trig_hypB_germ`, `trig_hypK_germ` | `hp : toTrig e = some p`, `hr : routeExpr3 pr pr2 p.et =` the family's `integral` answer (and `hf : r.fullCert = some f`) → `∀ z₀ L D, KHypsK e z₀ L D →` the family's `Trig*Reads` |
| **A5b-TH0, -TB0, -TK0** | `trig_hyp_germ_base`, `trig_hypB_germ_base`, `trig_hypK_germ_base` | the same for `.base (.base (.hyp …))`, `.base (.hypB …)`, `.base (.hypK …)` |
| A5b-L | `routeExpr4_base_eq`, `routeExpr5_base_base_eq`; `g0_germ5`, `hyp_germ5`, `hypB_germ5`, `hypK_germ5` | the lifts |
| (v2) | `ev_x_offset`, `coe_wOf` | an element with derivative `1` behind a scaled embedding with `w = (t′)⁻¹` maps to `t + c`; the values field's `wOf` is `(tGerm′)⁻¹` |
| (v2) | `ratioSum_deriv` | with constant coefficients, nonzero conjugates and `RatioBranches`: `(Σ c·λ)′ = Σ c·(logDeriv u − logDeriv v)` |
| **A5b-BSR, -KSR** (v2) | `hypB_germ_struct_wr`, `hypK_germ_struct_wr` | A5b-BS, -KS with ratio branches (the conjugates' nonvanishing from A7's `hypB_pair_ne_zero`, `hypK_pair_ne_zero`) |
| **A5b-DS** (v2) | `integral_germ_struct_w` | A5a's structure form with a scale: any checked v1 certificate, any scaled embedding, any `ψ` commuting with the tower's derivation: `w · (antiGerm …)′ = ι (ψ f)` |
| **A5b-TD** (v2) | `trig_direct_germ` | `hp`, `hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc))))` → `∀ z₀ L D, KHypsK → TrigDirectReads e p.q o c z₀ L D` |
| **A5b-TBR, -TKR, -TB0R, -TK0R** (v2) | `trig_hypB_germR`, `trig_hypK_germR`, `trig_hypB_germ_baseR`, `trig_hypK_germ_baseR` | the ratio headlines |

**Path-test statements:**
- `path_trig_hyp`, `path_trig_hypB`, `path_trig_hypK`: for the run's `p` (`hp`), the dispatch `hr3` and `hlit`, a nondegenerate complete certificate exists (kernel), and A5b-TH/TB/TK holds for it.
- `path_trig_g0`: A5b-TG0 on the G0 entry (the stand-in).

## Stages, estimates, stop triggers

- **A5b-a (this ADR):** draft v2 985 lines, tests 273, path tests 72 new lines on A7's files (v1: 581, 79, 120). The roadmap's estimate (ADR 0042: 150–300 comp., 300–600 calibrated) fit v1's draft. The scale saved the composition map.
- **A5b-b (the build), about 2,100–2,500 lines** (re-review L-1, itemized with v2's figures; v1's itemization and the A5b-D bullet removed: A5b-D was done in v2):
  - library `Risch/Analytic/TrigGerm2.lean`: about 950–1,100 lines (A7-b ported at 1.0×);
  - tests: about 250–300;
  - path theorems added to A7-b's `Test/Adr46Path.lean` and `Test/Kernel/Adr46*.lean`: about 130 (no new kernel files; the kernel files' times are unchanged);
  - statement check and script: about 800–1,000 (A7-b's was 775 for 25 declarations; A5b pins about 35).
  - Actual: Build log.
- **Stop triggers:**
  - **A5b-S1:** a signed-off definition or statement needs a change: `TrigRouted3.Holds`, `trueReads3`, `scaled_setup`, `toTrig`, A7's definitions. It did not fire.
  - **A5b-S2:** a path test exceeds `Test/Kernel/`'s budget. It did not fire (no new kernel run; A7-b's kernel files measured 16–25 s, 7.0–8.5 GB).

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | kind | source |
|---|---|---|
| `e : ExprK ℚ(i)` | problem | the user |
| `p` (`toTrig e`), `hp` | problem data computed from `e` | ADR 0022's `toTrig` |
| `pE`, `nq`, `hpE`, `hq`, `hk'`, `hn` | problem data computed from `p.et` | `toXY`, `normXY` |
| stored parts `s`, certificates `c`, `ic`, offers `o` | stored data and witnesses, untrusted | checked by the entry points; the structure forms hold for every producer |
| `f` (`fullCert`) | computed from the run's answer | ADR 0011 amendment A |
| `z₀`, `L`, `D` | the integrand's reading | quantified (`KHypsK`) |
| `K`, `ι`, `w`, `R` | the realization and its scale | (∃) one exists; (∀) every one |
| branches `ℓ`, `ρ`, `lp`, `lm` | the antiderivative's branches | quantified |

No statement takes problem data except through the run's own answer (`hp`, `hr`, `hf`).

### 2. Degenerate settings

| setting | outcome | backing |
|---|---|---|
| `w = 0` | **impossible** (v2, review L-1): no realization lives behind a scaled embedding with `w = 0` (`x_deriv`); the `∀` halves' `w ≠ 0` is derivable, and T2 is listed as equivalent | `no_orig_w0`, `no_hyp_w0`, `no_hypK_w0` |
| `w = 1` | A5b's structure forms are A7's | test (`hyp_germ_struct_w` at `w = 1`) |
| `cos(qz₀/2) = 0` (`u = −1`, `t` a pole) | no chart needed; the pair layer is generically silent (both conjugates have poles of the same order), the ratio form is met (v2, M-1 (a)); A5a-style single logs stay per term | Summary 3; `pi_control`; the `exp(iπ) + 1 = 0` test |
| `q = 0` | impossible (`scaled_setup`'s `p.q ≠ 0`) | `scaled_setup` |
| `ι (R.ev x) = t + c` | covered: any realization with source value `w ·` `e`'s germ, read at `t(z) + c` (A7's D-HR remark) | the `∀` halves |
| HypK's `.base` answer | unreachable through `routeExpr3` | `rischHypK_none_ne_base`; mutant N1 |
| degenerate log terms, cancelling pairs, `A = 0`, `h + b = 0` | as A7 (D-NZ; the pair layer's excluded set depends on the certificate) | A7's rows |
| the zero derivation, characteristic `p` | not in scope (`M z₀`) | — |

### 3. Honest-input controls

A5b has no reject exit. Its silent points are A7's (branch layers) and A5a's (`KHypsK`); A7's and A5a's controls apply. The new layer, the scale, has a positive control (`w = 1` recovers A7's form) and a negative one (mutants E1, S1, M1, M2: a dropped scale is caught).

### 4. No unstated signatures

Every statement above is a Lean `theorem` in the draft.

### 5. Path coverage

`routeTrig3 pr pr2 e`:

| answer | statement |
|---|---|
| `.noRoute` | no answer (outside A5b) |
| `.routed p hp r₃`, `r₃ = .base (.base (.g0 … (.integral ..)))` | A5b-TG0 |
| `r₃ = .hyp …` / `.hypB …` / `.hypK …` (normalized), `fullCert = some f` | A5b-TH / TB / TK |
| `r₃ = .base (.base (.hyp …))` / `.base (.hypB …)` / `.base (.hypK …)` | A5b-TH0 / TB0 / TK0 |
| `r₃ = .hypK … (.base _)` | unreachable (A5b-N) |
| `r₃ = .base (.base (.direct (.ran … (.integral …))))` (radical-free inputs, e.g. `sec x`) | **A5b-TD** (v2) |
| `r₃ = .base (.base (.sub …))`, `.base (.g0k …)`, `.base (.sq …)` with `integral` | A7's later parts (assigned) |
| non-`integral` answers | outside A5b (`notElementary`: A3/A4) |

- **End-to-end path tests** on the four corpus entries, the smallest per family:
  - `path_trig_g0`: the stand-in;
  - `path_trig_hyp`, `path_trig_hypB`, `path_trig_hypK`: kernel on literal inputs, A7's.
- The README's claims for the trig route are its formal meaning (ADR 0022, 0024). A5b adds a reading and changes no claim.

### 6. Stand-ins (recorded)

| path test | stand-in | pinned by |
|---|---|---|
| all four | the dispatch `hr3` of `routeExpr3` on `e_t` | the corpus `#guard` on `routeTrig3`'s tag (`Test/RouteNorm0*.lean`, the same `eK`, `pr`, `pr2`) and A7-b's `#guard isFam` on `routeExpr3 pr pr2 e` (with `e = p.et` by `toTrig`) |
| Hyp, HypB, HypK | `hlit` (A7's) | A7-b's literal-agreement `#guard` |
| G0 | the whole path (A7-Q3, accepted) | as above |

`hp : toTrig eK = some p` is the router's own data, quantified in the path theorems; it is not a stand-in. Its kernel cost was measured at 14.2 s and 6.2 GB on the Hyp entry (A7-D3).

### 7. Failure-site table

| failure site | where A5b is silent or what goes wrong | excluded by |
|---|---|---|
| `e`'s branches `(L, D)` fail `kbridge`'s hypotheses at `z₀` | every headline assumes `KHypsK` | `trig_model` |
| no realization exists (item 10) | existence halves from `routeTrig3_integral` at the values field | `trig_model`, `trig_g0_germ`, `trig_hyp_germ` |
| the scale is `0` | impossible (no realization; v2, L-1) | `trig_model`, `ev_x_offset` |
| `cos(qz₀/2) = 0` (`t` a pole) | no chart needed; the pair layer generically silent there (conjugates with poles of the same order), the ratio form met; A5a-style single logs per term | `trig_hypK_germR`, `ratioSum_deriv`, `branch_exists_iff` |
| `cos(qz₀/2) = 0`, where A7's pair branches exist (A5b-b, re-review L-2) | the ratio form is met too (`λ = lp − lm`): its silent set is contained in the pair form's, and the two antiderivatives differ by a constant | `pair_to_ratio`, `trig_hypK_germR` |
| the embedding ignores the scale | not covered: `embS` scales by `w` | `embS_deriv`, `certVal_map_w` |
| a branch argument (G0's, `∫A`'s, a pair's), read at `t(z)`, has a zero or pole at `z₀` | A7's branch layers at `φ = ι ∘ R.ev` | `g0_germ_struct_w`, `hypB_germ_struct_w`, `branch_exists_iff` |
| the pair layer's excluded set depends on the certificate (A7's L-1) | as A7 | `hypB_germ_struct_w`, `hypK_germ_struct_w` |
| HypK's `.base` through `routeExpr3` | unreachable | `rischHypK_none_ne_base`, `trig_hypK_germ` |
| the answer is not `integral` | outside A5b | `trig_hyp_germ` |
| a `direct` answer on `e_t` (radical-free inputs) | covered (v2): the run's representation in `Scaled (M z₀) w` | `trig_direct_germ`, `integral_germ_struct_w` |
| Sub / G0K / Sq answers on `e_t` | not covered (A7's later parts, assigned) | `trig_model` |
| a router above `routeExpr3` (`routeExpr4`, `routeExpr5`) | lifted | `routeExpr4_base_eq`, `routeExpr5_base_base_eq`, `hyp_germ5` |
| the realization's `ι (R.ev x)` is `t + c` | covered, read at `t(z) + c`; stated in the existence halves (v2, L-2); `c = 0` not pinned, deferred to A6 (A5b-b, Build log) | `hyp_germ_struct_w`, `ev_x_offset` |

### 8. Mutation table (the shared harness, `--strict-listings`; v2)

- **Spec:** `notes/research/analytic-model/adr48/mutants-a5b.json`.
  - Draft `DraftA5b.lean`; tests `TestsA5b.lean` and `KernelA5b.lean`.
  - 23 proofs-on mutants: v1's 16 except T2, with S2's pattern and M2's label corrected (L-4); T1, T3, T5, T6 and M1's patterns follow the v2 text.
  - New: **R1–R3** (the ratio layer), **D1–D2** (A5b-D), **P1–P3** (L-2's conjuncts and `tGerm`).
  - **T2 is in the `#guard`-only mode, listed as `equivalent`** with the review's reason (L-1; ADR 0046's H2 pattern).
- **Command:** `nice -n 19 python3 scripts/mutate_common.py ~/scratch/a5b/lean/mutants-a5b.json --strict-listings`, from `~/scratch/wt-a7b`.
- **Output**, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (74.7 s)
T2 TrigG0Reads: the for-all half for w = 0 too (argued equivalent: review L-1): 0 #guard failures, 2 other errors -> survives (equivalent: Equivalent (review L-1, probe 10): w = 0 admits no realization behind a scaled embedding, since x_deriv gives 1 = iota 1 = 0 * (iota (ev x))' (TestsA5b's no_orig_w0, no_hyp_w0, no_hypK_w0). Dropping w /= 0 from the for-all half leaves its meaning unchanged; in the proofs-on mode it is caught only at a binder's arity. Listed in the #guard-only mode, where no #guard reads it, as ADR 0046's H2.)
summary: 0 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (70.5 s)
E1 certVal_map_w: the scale dropped (w = 1 in the conclusion): 0 #guard failures, 10 other errors -> caught (proofs on)
E2 map_logDeriv_w: the scale squared: 0 #guard failures, 7 other errors -> caught (proofs on)
S1 g0_germ_struct_w without the scale on the left: 0 #guard failures, 2 other errors -> caught (proofs on)
S2 hyp_germ_struct_w without hι (any embedding): 0 #guard failures, 7 other errors -> caught (proofs on)
T1 TrigG0Reads: the existence half without the scale (source value = e's germ): 0 #guard failures, 1 other errors -> caught (proofs on)
T3 TrigG0Reads: no existence half: 0 #guard failures, 12 other errors -> caught (proofs on)
T4 TrigHypReads: the for-all half without the source-value hypothesis: 0 #guard failures, 4 other errors -> caught (proofs on)
T5 TrigHypBReads: no existence half: 0 #guard failures, 14 other errors -> caught (proofs on)
T6 TrigHypKReads: the antiderivative without the even part's root sums: 0 #guard failures, 2 other errors -> caught (proofs on)
K1 KHypsK without hlogA: 0 #guard failures, 2 other errors -> caught (proofs on)
M1 trig_model: e_t's value is e's (not w times e's): 0 #guard failures, 12 other errors -> caught (proofs on)
M2 embS_deriv's statement without the scale (relabelled, review L-4): 0 #guard failures, 23 other errors -> caught (proofs on)
H1 trig_hyp_germ for any Hyp answer (no hf): 0 #guard failures, 6 other errors -> caught (proofs on)
N1 rischHypK_none_ne_base with a log producer (the stage-2b route reachable): 0 #guard failures, 6 other errors -> caught (proofs on)
L1 routeExpr4_base_eq for the g0x answer's base too (a false lift): 0 #guard failures, 4 other errors -> caught (proofs on)
R1 RatioBranches: the ratio inverted (v/u): 0 #guard failures, 2 other errors -> caught (proofs on)
R2 antiHypBr with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
R3 antiHypKr without w·Y: 0 #guard failures, 1 other errors -> caught (proofs on)
D1 integral_germ_struct_w for any certificate (no hc): 0 #guard failures, 2 other errors -> caught (proofs on)
D2 TrigDirectReads: the existence half without the pullback (ι (ψ x) = tGerm): 0 #guard failures, 4 other errors -> caught (proofs on)
P1 TrigG0Reads: the existence half without w = (t′)⁻¹: 0 #guard failures, 4 other errors -> caught (proofs on)
P2 ev_x_offset without the constant (x read at t exactly): 0 #guard failures, 12 other errors -> caught (proofs on)
P3 tGerm at u = exp(−iqz) (the conjugate chart): 0 #guard failures, 2 other errors -> caught (proofs on)
proofs-on summary: 23 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **Result:** 23 caught with proofs on, T2 equivalent, 0 survivors, 0 stale listings, exit 0.
- **First errors:** v1's mutants are classified by the review (REPORT.md, Q6).
  - **T1** is still caught at one rewrite in `trig_g0_germ`. With L-2's conjuncts its mutated statement asks for a realization with `ι (R.ev x) = t + c` whose source value is `e`'s germ without the scale. That is not shown false; the targeted re-review may judge it.
  - The new mutants' first errors are at their own definitions' uses: R1–R3 in `ratioSum_deriv` and the ratio structure forms; D1 in `integral_germ_struct_w`; D2 and P1 in the tests consuming the existence halves (`trigDirectReads_pullback`, `trigG0Reads_realization`); P2 in `ev_x_offset` and its callers; P3 in `coe_wOf`.

### 9. Corpus reach

A5b changes no run. Its corpus statement is the path tests: one entry per family, all answering `integral` (A7's RESULTS.md).

### 10. Non-vacuity

- **Realizations:** each headline's existence half proves that a realization exists wherever `KHypsK` holds (`trig_model`). The `*Reads_realization` tests consume it.
- **The branch layers per answer:** as A7 (kernel-checked nondegenerate certificates; `pair_met_at_one`, `pair2_met_at_one`).
- **The integrand layer per answer:** A4-NG (argued, as A7).
- Failure-site row 2 is "no realization exists".

### 11. Routing conservativity

A5b changes no routing.

### 12. Negative controls are non-vacuous

The mutants change a definition's value (the scale dropped, the existence half dropped, a field dropped) or drop a hypothesis. Their first errors are recorded with item 8.

### 13. Implementations of a level's questions

None.

### 14. Statement check in ci.yml

At build (A5b-b), in the same merge as `fullsuite.sh`.

## Build log (A5b-b, 2026-11-21; branch `adr48-a5b-build`, worktree `~/scratch/wt-a5b-build`)

Started from `main` at `fc4381d2` (the docs merge of this ADR). `.lake/build` was copied from `~/scratch/wt-a7b` (rule 13), then `nice -n 19 lake build Risch` ran: `Build completed successfully (4833 jobs)`.

| step | commit | result |
|---|---|---|
| port | `18a32081` | `Risch/Analytic/TrigGerm2.lean` (1,015 lines): the signed-off draft v2, with the re-review's **L-2** (`pair_to_ratio`: where A7's pair branches exist, `lp − lm` is a ratio branch, by `anSub`'s `sub_mem`, `expAn_add` and `expAn_ne_zero`) and **L-3** (`trig_direct_germ`'s docstring: `hr` documents which answer is read and the proof does not use it, ADR 0042's decision 3; the statement holds for any checked `(rc, o, h, c)`, as rule 9c asks). Otherwise the body is the draft's. Narrow imports (`Algebraic`, `TrigTransfer`, `Trig.Run3`, `Trig.Sound`, `Route.Run4`, `G0F.Route`, `Build.Rep`); `Risch.lean` imports it after `Algebraic`. `lake build Risch`: 4,834 jobs; `check_imports.py`: `import check passed (876 files under Risch/, all imported)`; no `sorry`, no warning. |
| tests | `78bd4128` | `Test/Adr48.lean`: the draft's tests, plus `pair_ratio_instance` (L-2 applied on one term; `PiControl.pi_control` shows the inclusion is strict). |
| path tests | `1557f46e` | `path_trig_g0` in `Test/Adr46Path.lean` (G0's stand-in, as A7) and `path_trig_hyp`, `path_trig_hypB`, `path_trig_hypK` in `Test/Kernel/Adr46{Hyp,HypB,HypK}.lean`, as in the draft's `KernelA5b.lean`; the four files import `Risch.Analytic.TrigGerm2` in place of `Algebraic`. No new kernel run: the kernel check is A7-b's `kernel_isEntryLit`. |
| statement check | `00c14e36` | `Test/Adr48Statements.lean` (661 lines; generated from the library by `~/scratch/a5b/stmt/gen_stmts48.py`, A7-b's generator with ADR 0048's lists, committed as text): 34 statements verbatim (`pair_to_ratio` included) with `type_of%` `rfl` and `#same_binders`; body pins of `RatioBranches`, `antiHypBr`, `antiHypKr`, `valAlg`, `embS`, `tGerm`, `KHypsK` (four fields, both ways), `TrigG0Reads`, `TrigHypReads`, `TrigHypBReads`, `TrigHypKReads`, `TrigHypBReadsR`, `TrigHypKReadsR`, `TrigDirectReads`. `scripts/test_adr48_statements.py` (233 lines; `test_adr46_statements.py`'s logic, ADR 0048's rows; the path controls perturb only inside the trig path statements, since A7's path tests share the files): `Adr48Statements negative control passed (3 positive, 23 negative controls; path-test statement check passed, 4 negative controls)`, 2 m 30 s, exit 0. Each control was compiled once more to read its first error (rule 12; output below): body-pin controls fail at their `rfl`/`Iff.rfl`, statement controls at the `apply … <;> assumption` proof, the binder-kind control at `#same_binders`. `trig_direct_germ` without `hr` (true, since the proof does not use `hr`) is still rejected: the copy cannot be proved from the library lemma without it. |
| lemma map | `ffbdfe64` | rows RISCH-0048-1..4 (`proved`). `check_lemma_map.py --audit <Test/Axioms.lean output>`: `lemma-map check passed (306 proved rows, 24 superseded rows, 22 headlines checked, 739 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)`; `--text-only` passed. |
| axioms | — | `scripts/check_axioms.sh`: `axiom audit passed (23716 declarations, 25 CompPoly bridge declarations)`, exit 0; the 59 `Risch.Analytic.A5b` declarations all `[propext, Classical.choice, Quot.sound]`. |
| ADR text | this commit | L-1 (Stages: v2's itemization, A5b-D bullet and v1's counts removed), L-2 (failure-site row; `check_failure_sites.py notes/decisions/0048-analytic-a5b.md --section "7. Failure-site table" --draft Risch/Analytic/TrigGerm2.lean`: `failure-site check passed (14 rows, draft Risch/Analytic/TrigGerm2.lean)`), L-3 (port), `c = 0` (below). |
| mutation (library) | this commit | `notes/decisions/0048-mutants.json`: draft `../../Risch/Analytic/TrigGerm2.lean`; tests `Test/Adr48.lean`, `Test/Adr46Path.lean` and the three kernel files. The draft's 23 proofs-on mutants plus **Q1** (`pair_to_ratio` with `lp + lm`); T2 in the `#guard`-only mode, listed as `equivalent` (as in v2, ADR 0046's H2). Output below (a second run, to capture the exit code, which the first run's redirection lost; the two outputs agree line by line apart from timings). |
| timing | — | Under `flock ~/scratch/ci-local/lock timeout 600` per file (`~/scratch/a5b/timing.sh`; the mutation run had finished). The non-kernel files fit the parallel phase (under 6,144 MB); the kernel files keep A7-b's `TIMED` 300 s / `RSS_MB` 12,000 entries (unchanged, within them). |
| trust base | `00c14e36`, `e2460673` | **Signed off by the lead (2026-11-21), before the gate:** the new script `scripts/test_adr48_statements.py`; `scripts/fullsuite.sh` step "adr48 statements negative control"; `ci.yml`'s statement step `scripts/test_adr48_statements.py` (item 14, same merge). `run_tests.py` unchanged. CI self-tests after the `ci.yml` change: `test_ci_local.sh`, `test_docs_only.sh`, `test_gate_merge.sh`, `test_preflight.sh` (each `all cases ok`, exit 0), `test_run_tests.py` (`self-test passed`, exit 0). |

**`c = 0` in the existence halves (the lead: "if cheap at the build"): not cheap; deferred to A6.**
- **Finding (recorded at the lead's request, 2026-11-21):** `c = 0` **cannot be derived from the source value**: `e = sec² z` gives `e_t = 1` for every translate. Exactness needs the bridges' `ev x = X` clause, **approved in principle for A6d**.
- The existence halves take their realization from the route meaning (`trueReads3`, through the signed-off bridges), which states nothing about `ev x`. So `c` can only be pinned by deriving it from the source value `e_t(t + c, ·) = e_t(t, ·)`, the re-review's argument (b).
- That needs `srcVal` evaluated as a function of `ev x` and `y`, and an argument on the curve (for the radical families, translation invariance of `P`); none of this is in the library.
- It is not derivable at all when `e_t` does not depend on `x`: e.g. `e = sec² z` (`q = 2`, `t = tan z`) has `e_t = e/t′ = 1`, and every translate gives the same source value. (That `e` is a `direct` answer, where `x` is read at `t` exactly; but it shows the source value alone does not fix `c`.)
- So pinning `c = 0` in general needs `ev x = X` exposed in the bridges, which the lead deferred to A6.

**Statement-check controls, first errors** (`~/scratch/a5b/stmt/why48.py`):

```
RatioBranches pin: the ratio inverted (mutant R1)            | 1 err | L83: ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = v l / u l := Iff.rfl | Type mismatch
RatioBranches pin: the branch need not be analytic           | 1 err | L83: ∀ l ∈ logs, expAn z₀ (lam l) = u l / v l := Iff.rfl | Type mismatch
antiHypBr pin: every log coefficient 1 (mutant R2)           | 1 err | L89: antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => lam  | Type mismatch
antiHypKr pin: without w·Y (mutant R3)                       | 1 err | L97: ((nzK f.logs).map fun l => φk (LvlK.const l.c) * lam l).sum := rfl | Type mismatch
tGerm pin: the conjugate chart u = exp(-iqz) (mutant P3)     | 1 err | L245: tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) (-q)) := rfl | Type mismatch
TrigG0Reads pin: the existence half without w = (t')^-1 (mut | 1 err | L302: (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.me | Type mismatch
TrigG0Reads pin: the existence half without the scale on the | 1 err | L302: (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.me | Type mismatch
TrigG0Reads pin: the for-all half for w = 0 too (mutant T2,  | 1 err | L302: (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.me | Type mismatch
TrigHypReads pin: realizations of the x read at t exactly (t | 1 err | L320: (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = mk z₀ (cvalL L e | Type mismatch
TrigHypBReadsR pin: pair branches in place of ratio branches | 1 err | L380: PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y)) | type expected, got
TrigDirectReads pin: the existence half without the pullback | 1 err | L420: (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = mk z₀ (cvalL L e) hF.merom | Type mismatch
KHypsK pin: hlogA outside D.A (mutant K1's field)            | 1 err | L276: ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩ | Application type mismatch: The argument
certVal_map_w: the scale dropped (mutant E1)                 | 2 err | L73: apply _root_.Risch.Analytic.A5b.certVal_map_w <;> assumption | Tactic `apply` failed: could not unify the conclusion of `@A5b.certVal
map_logDeriv_w with a implicit                               | 1 err | L67: #same_binders map_logDeriv_w _root_.Risch.Analytic.A5b.map_logDeriv_w | binders differ:
ratioSum_deriv without the conjugates' nonvanishing          | 3 err | L105: apply _root_.Risch.Analytic.A5b.ratioSum_deriv <;> assumption | Tactic `assumption` failed
pair_to_ratio with lp + lm (re-review L-2)                   | 2 err | L113: apply _root_.Risch.Analytic.A5b.pair_to_ratio <;> assumption | Tactic `apply` failed: could not unify the conclusion of `A5b.pair_to_
g0_germ_struct_w without the scale on the left (mutant S1)   | 2 err | L130: apply _root_.Risch.Analytic.A5b.g0_germ_struct_w <;> assumption | Tactic `apply` failed: could not unify the conclusion of `@A5b.g0_germ
integral_germ_struct_w for any certificate (no hc; mutant D1 | 3 err | L216: apply _root_.Risch.Analytic.A5b.integral_germ_struct_w <;> assumption | Tactic `assumption` failed
ev_x_offset without the constant (mutant P2)                 | 2 err | L252: apply _root_.Risch.Analytic.A5b.ev_x_offset <;> assumption | Tactic `apply` failed: could not unify the conclusion of `@A5b.ev_x_of
trig_model without KHypsK                                    | 3 err | L436: apply _root_.Risch.Analytic.A5b.trig_model <;> assumption | Tactic `assumption` failed
trig_hyp_germ for any Hyp answer (no hf; mutant H1)          | 3 err | L462: apply _root_.Risch.Analytic.A5b.trig_hyp_germ <;> assumption | Tactic `assumption` failed
trig_direct_germ without hr (re-review L-3: unused by the pr | 3 err | L588: apply _root_.Risch.Analytic.A5b.trig_direct_germ <;> assumption | Tactic `assumption` failed
rischHypK_none_ne_base with any stage-2a producer (mutant N1 | 3 err | L471: apply _root_.Risch.Analytic.A5b.rischHypK_none_ne_base <;> assumption | Tactic `apply` failed: could not unify the conclusion of `@A5b.rischHy
```

**Library mutation run** (`nice -n 19 python3 scripts/mutate_common.py notes/decisions/0048-mutants.json --root ~/scratch/wt-a5b-build --strict-listings`), verbatim:

```
proofs sorried (rule 12): 34; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (59.8 s)
T2 TrigG0Reads: the for-all half for w = 0 too (argued equivalent: review L-1): 0 #guard failures, 0 other errors -> survives (equivalent: Equivalent (review L-1, probe 10): w = 0 admits no realization behind a scaled embedding, since x_deriv gives 1 = iota 1 = 0 * (iota (ev x))' (TestsA5b's no_orig_w0, no_hyp_w0, no_hypK_w0). Dropping w /= 0 from the for-all half leaves its meaning unchanged; in the proofs-on mode it is caught only at a binder's arity. Listed in the #guard-only mode, where no #guard reads it, as ADR 0046's H2.)
summary: 0 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (63.1 s)
E1 certVal_map_w: the scale dropped (w = 1 in the conclusion): 0 #guard failures, 10 other errors -> caught (proofs on)
E2 map_logDeriv_w: the scale squared: 0 #guard failures, 7 other errors -> caught (proofs on)
S1 g0_germ_struct_w without the scale on the left: 0 #guard failures, 2 other errors -> caught (proofs on)
S2 hyp_germ_struct_w without hι (any embedding): 0 #guard failures, 7 other errors -> caught (proofs on)
T1 TrigG0Reads: the existence half without the scale (source value = e's germ): 0 #guard failures, 1 other errors -> caught (proofs on)
T3 TrigG0Reads: no existence half: 0 #guard failures, 12 other errors -> caught (proofs on)
T4 TrigHypReads: the for-all half without the source-value hypothesis: 0 #guard failures, 4 other errors -> caught (proofs on)
T5 TrigHypBReads: no existence half: 0 #guard failures, 14 other errors -> caught (proofs on)
T6 TrigHypKReads: the antiderivative without the even part's root sums: 0 #guard failures, 2 other errors -> caught (proofs on)
K1 KHypsK without hlogA: 0 #guard failures, 2 other errors -> caught (proofs on)
M1 trig_model: e_t's value is e's (not w times e's): 0 #guard failures, 12 other errors -> caught (proofs on)
M2 embS_deriv's statement without the scale (relabelled, review L-4): 0 #guard failures, 23 other errors -> caught (proofs on)
H1 trig_hyp_germ for any Hyp answer (no hf): 0 #guard failures, 6 other errors -> caught (proofs on)
N1 rischHypK_none_ne_base with a log producer (the stage-2b route reachable): 0 #guard failures, 6 other errors -> caught (proofs on)
L1 routeExpr4_base_eq for the g0x answer's base too (a false lift): 0 #guard failures, 4 other errors -> caught (proofs on)
R1 RatioBranches: the ratio inverted (v/u): 0 #guard failures, 3 other errors -> caught (proofs on)
R2 antiHypBr with every log coefficient 1: 0 #guard failures, 1 other errors -> caught (proofs on)
R3 antiHypKr without w·Y: 0 #guard failures, 1 other errors -> caught (proofs on)
D1 integral_germ_struct_w for any certificate (no hc): 0 #guard failures, 2 other errors -> caught (proofs on)
D2 TrigDirectReads: the existence half without the pullback (ι (ψ x) = tGerm): 0 #guard failures, 4 other errors -> caught (proofs on)
P1 TrigG0Reads: the existence half without w = (t′)⁻¹: 0 #guard failures, 4 other errors -> caught (proofs on)
P2 ev_x_offset without the constant (x read at t exactly): 0 #guard failures, 12 other errors -> caught (proofs on)
P3 tGerm at u = exp(−iqz) (the conjugate chart): 0 #guard failures, 2 other errors -> caught (proofs on)
Q1 pair_to_ratio with lp + lm (re-review L-2: the ratio branch is the difference): 0 #guard failures, 3 other errors -> caught (proofs on)
proofs-on summary: 24 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

**Timing** (`~/scratch/a5b/timing.sh`), verbatim:

```
Test/Adr48.lean 3.60 s 4119284 KB
Test/Adr48Statements.lean 4.82 s 4103356 KB
Test/Adr46Path.lean 2.75 s 4069892 KB
Test/Kernel/Adr46Hyp.lean 15.92 s 7025036 KB
Test/Kernel/Adr46HypB.lean 16.75 s 7137092 KB
Test/Kernel/Adr46HypK.lean 24.82 s 8551176 KB
exit 0
```

**Size:** about 2,270 lines new: library 1,015, tests 288, path theorems 72 (four files), statement check 661 + script 233 (894). Inside the re-review's 2,100–2,500 (L-1).

**Stop triggers:** A5b-S1 did not fire (no signed-off definition or statement of another ADR changed). A5b-S2 did not fire (no new kernel run; the kernel files measured above).

## Commands run (2026-11-20)

All correctness runs use `nice -n 19` with no gate lock, from `~/scratch/wt-a7b` (A7-b's tree, `40bb8404`).

- **Reservation:** `git worktree add ~/scratch/wt-a5b -b adr48-a5b origin/main`; commit `956effc8` (row 0048). Merged docs-only under `flock ~/scratch/ci-local/lock timeout 900 ~/scratch/a5b-reserve.sh`: `docs_only: docs-only`, `6f3e4501..916503de  HEAD -> main`, exit 0 (queued behind A7-b's gate).
- **The draft:**
  - `cat DraftA5b.lean TestsA5b.lean > DT.lean; lake env lean DT.lean`: exit 0, no warning.
  - With `KernelA5b.lean` (`AllA5b.lean`): `87.39 s 9126896 KB exit 0`, no output (no warning).
  - `grep -c sorry`: 0, 0, 0.
- **Axioms:** `AxA5b.lean` (`AllA5b.lean` plus `#print axioms` for 22 draft declarations and the 4 path theorems): exit 0, 26 lines, all `[propext, Classical.choice, Quot.sound]`.
- **Mutation:** `nice -n 19 python3 scripts/mutate_common.py ~/scratch/a5b/lean/mutants-a5b.json --strict-listings`: item 8.
- **Failure sites:** `python3 scripts/check_failure_sites.py notes/decisions/0048-analytic-a5b.md --section "7. Failure-site table" --draft ~/scratch/a5b/lean/AllA5b.lean --root ~/scratch/wt-a7b`: every row `ok`, `failure-site check passed (13 rows)`, exit 0.

- **v2 (2026-11-21, after the review):** from `~/scratch/wt-a7b`, `nice -n 19`, no lock.
  - Provenance of the review: `python3 -I ~/scratch/a5b/prov/prov48.py …` (output in the review note).
  - `cat DraftA5b.lean TestsA5b.lean KernelA5b.lean > AllA5b.lean; lake env lean`: `69.30 s 9245064 KB exit 0`, no warning; `grep -c sorry`: 0, 0, 0.
  - Axioms: `AxA5b.lean` (33 draft declarations, the 4 path theorems, `PiControl.pi_control`): exit 0, 38 lines, all `[propext, Classical.choice, Quot.sound]`. A first run named `pi_control` in the wrong namespace (`Unknown constant`); corrected and re-run.
  - Mutation: item 8.
  - Failure sites: `failure-site check passed (13 rows)`, exit 0.

## Appendix A: the Lean draft v2 (verbatim; compiled in this order: `DraftA5b.lean`, `TestsA5b.lean`, `KernelA5b.lean`; v1 is in git at `aca06a54`)

### `DraftA5b.lean`

```lean
import Risch

/-!
# A5b draft (scratch; ADR 0048): the trig route's `integral` answers, composed on A5a and A7

The trig route reads `e_t`'s answer in the scaled field `Scaled L w` (`w = (t′)⁻¹`) at
`t = tan(qz/2)` (ADR 0022's T7, `TrigRouted3.Holds`). A realization there lives in a field `K` whose
embedding `ι` into the germ field `M z₀` scales the derivation: `ι (a′) = w · (ι a)′`. **A5b-E:**
A7's structure forms hold with that scale (`w · (antiderivative)′ = ι srcVal`), and with
`ι srcVal = w · (e's germ)` (`scaled_setup`: `e_t = w·e`) the antiderivative germ, read through
`φ = ι ∘ R.ev` (so at `x ↦ t(z)`: the pullback), has derivative `e`'s germ.
-/

noncomputable section

namespace Risch.Analytic.A5b

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Build Risch.G0 Risch.Hyp Risch.HypK
open Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## A5b-E: realizations in a field embedded with a scaled derivation -/

section Embed

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
include hι

/-- **A5b-E0.** A scaled embedding scales `logDeriv`. -/
theorem map_logDeriv_w (a : K) : ι (Differential.logDeriv a) = w * Differential.logDeriv (ι a) := by
  simp only [Differential.logDeriv, map_div₀, hι, mul_div_assoc]

/-- **A5b-E1.** `certVal` through a scaled embedding is `w` times `certVal` through `ι ∘ ψ`. -/
theorem certVal_map_w {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ι (certVal ℂ ψ ic) = w * certVal ℂ (ι.toRingHom.comp ψ) ic := by
  classical
  simp only [certVal, map_add, hι, map_list_sum, List.map_map, mul_add]
  congr 1
  congr 1
  · rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp [map_logDeriv_w ι w hι]
    ring
  · rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun rs _ => ?_
    simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_logDeriv_w ι w hι,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hev : ι (Polynomial.eval ((algebraMap ℂ K) α) (Polynomial.map ψ ↑rs.S)) =
        Polynomial.eval ((algebraMap ℂ (M z₀)) α) (Polynomial.map (ι.toRingHom.comp ψ) ↑rs.S) := by
      rw [Polynomial.eval_map, Polynomial.eval_map, ← AlgHom.commutes ι α]
      exact Polynomial.hom_eval₂ _ ψ ι.toRingHom _
    rw [hev]
    ring

end Embed

/-! ## A5b-R (v2, review M-1 (a)): the ratio form of the pair layer -/

section Ratio

variable (z₀ : ℂ)

/-- **D-PR.** One local logarithm `λ l` per term of the **ratio** `u l / v l` of its conjugate
arguments (beside A7's D-P, unchanged). At a point where both conjugates have poles of the same
order (generically where `cos(qz₀/2) = 0`), the ratio can stay analytic and nonzero. -/
def RatioBranches {τ : Type} (logs : List τ) (u v lam : τ → M z₀) : Prop :=
  ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = u l / v l

/-- **D-ABR (HypB, ratio form).** `∫A + w·Y + Σ c·λ`. -/
def antiHypBr {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypBFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * lam l).sum

/-- **D-AKR (HypK, ratio form).** -/
def antiHypKr {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (φ : Lvl 0 →+* M z₀) (φk : LvlK k 0 →+* M z₀) (Y : M z₀) (f : HypKFull k inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +
    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * lam l).sum

/-- The ratio sum's derivative: `Σ c·(logDeriv u − logDeriv v)`, for nonzero conjugates. -/
theorem ratioSum_deriv {τ : Type} (logs : List τ) (c u v lam : τ → M z₀)
    (hc : ∀ l ∈ logs, (c l)′ = 0) (huv : ∀ l ∈ logs, u l ≠ 0 ∧ v l ≠ 0)
    (h : RatioBranches z₀ logs u v lam) :
    ((logs.map fun l => c l * lam l).sum)′ =
      (logs.map fun l => c l * (Differential.logDeriv (u l) - Differential.logDeriv (v l))).sum := by
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨hA, hE⟩ := h l hl
  simp only [Function.comp_apply, Derivation.leibniz, hc l hl, smul_eq_mul]
  have hd : Differential.logDeriv (u l / v l) =
      Differential.logDeriv (u l) - Differential.logDeriv (v l) := by
    unfold Differential.logDeriv
    have hu := (huv l hl).1
    have hv := (huv l hl).2
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul, inv_pow]
    field_simp
  rw [← logDeriv_expAn z₀ hA, hE, hd]
  ring

end Ratio

/-! ## A5b-S: A7's structure forms with a scale -/

section Struct

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
include hι

/-- **A5b-G0S.** A7-G0-S with a scale: `w · (antiGerm …)′ = ι (R.srcVal f)`. -/
theorem g0_germ_struct_w (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (R : OrigRealization inp ℂ K)
    (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ) :
    w * (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by
  rw [integral_identity hc hs R ic hic, certVal_map_w ι w hι,
    certVal_eq_antiGerm_deriv z₀ _ ic ℓ ρ hℓ hρ]

/-- **A5b-HS.** A7-H-S with a scale. -/
theorem hyp_germ_struct_w (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    w * (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  rw [rischHyp_fullCert prod inp R hf, HypFull.val, map_add, certVal_map_w ι w hι, hι, map_mul,
    antiHyp, map_add, certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, mul_add]
  rfl

/-- **A5b-BS.** A7-B-S with a scale. -/
theorem hypB_germ_struct_w (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm) :
    w * (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ = ι R.srcVal := by
  rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypB, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ,
    pairSum_deriv z₀ (nzB f.logs) _ _ _ lp lm (fun l _ => ratCast_deriv z₀ l.c) hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq]),
    mul_add, mul_add, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_ratCast, map_logDeriv_w ι w hι]
  ring

/-- **A5b-KS.** A7-K-S with a scale (every realization over `k`). -/
theorem hypK_germ_struct_w {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm) :
    w * (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
      ι R.srcVal := by
  have hc : ∀ l ∈ nzK f.logs, ((ι.toRingHom.comp R.evK) (LvlK.const l.c))′ = 0 := fun l _ => by
    exact Risch.deriv_eq_zero_of_isAlgebraic (L := M z₀)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l.c).algHom
        (((ι.toRingHom.comp R.evK).comp LvlK.const).toRatAlgHom))
  rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypK, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, pairSum_deriv z₀ (nzK f.logs) _ _ _ lp lm hc hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq]),
    mul_add, mul_add, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_logDeriv_w ι w hι, AlgHom.toRingHom_eq_coe,
    RingHom.coe_comp, RingHom.coe_coe]
  ring

/-- **A5b-BSR (v2, M-1 (a)).** A5b-BS in the ratio form. -/
theorem hypB_germ_struct_wr (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lam) :
    w * (antiHypBr z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lam)′ = ι R.srcVal := by
  rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypBr, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ,
    ratioSum_deriv z₀ (nzB f.logs) _ _ _ lam (fun l _ => ratCast_deriv z₀ l.c) (fun l hl =>
      ⟨emb_ne_zero z₀ ι (hypB_pair_ne_zero _ hf R l hl).1,
        emb_ne_zero z₀ ι (hypB_pair_ne_zero _ hf R l hl).2⟩) hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq]),
    mul_add, mul_add, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_ratCast, map_logDeriv_w ι w hι]
  ring

/-- **A5b-KSR (v2, M-1 (a)).** A5b-KS in the ratio form. -/
theorem hypK_germ_struct_wr {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : RatioBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lam) :
    w * (antiHypKr z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lam)′ =
      ι R.srcVal := by
  have hc : ∀ l ∈ nzK f.logs, ((ι.toRingHom.comp R.evK) (LvlK.const l.c))′ = 0 := fun l _ => by
    exact Risch.deriv_eq_zero_of_isAlgebraic (L := M z₀)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l.c).algHom
        (((ι.toRingHom.comp R.evK).comp LvlK.const).toRatAlgHom))
  rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add, map_add,
    certVal_map_w ι w hι, hι, map_mul, antiHypKr, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, ratioSum_deriv z₀ (nzK f.logs) _ _ _ lam hc (fun l hl =>
      ⟨emb_ne_zero z₀ ι (hypK_pair_ne_zero _ hf R l hl).1,
        emb_ne_zero z₀ ι (hypK_pair_ne_zero _ hf R l hl).2⟩) hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq]),
    mul_add, mul_add, ← List.sum_map_mul_left]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, map_mul, map_sub, map_logDeriv_w ι w hι, AlgHom.toRingHom_eq_coe,
    RingHom.coe_comp, RingHom.coe_coe]
  ring

end Struct

/-- **A5b-DS (v2, review L-3).** A5a's structure form with a scale: for any v1 certificate that
`checkTowerIntegral` accepts on `(T, f)`, any differential field `K` with a scaled embedding
`ι : K →ₐ[ℂ] M z₀` and any `ψ : Lvl n →+* K` commuting with the tower's derivation, and any
branches at `φ = ι ∘ ψ`: `w · (antiGerm …)′ = ι (ψ f)`. -/
theorem integral_germ_struct_w {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) {z₀ : ℂ} {K : Type} [Field K] [Differential K]
    [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
    (ψ : Lvl n →+* K) (hψ : ∀ a, ψ (T.D a) = (ψ a)′) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ (ι.toRingHom.comp ψ) c ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp ψ) c ρ) :
    w * (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = ι (ψ f) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hK : ∀ a : ℂ, (algebraMap ℂ K a)′ = 0 := fun a => by
    apply (map_eq_zero ι).mp
    rw [hι, AlgHom.commutes, const_deriv, mul_zero]
  have h := checkTowerIntegral_sound_gen T c hc ψ hψ (C := ℂ) hK
  rw [show ψ f = certVal ℂ ψ c from h.trans rfl, certVal_map_w ι w hι,
    certVal_eq_antiGerm_deriv z₀ _ c ℓ ρ hℓ hρ]


/-! ## A5b-T: the trig route -/

section Trig

/-- `Scaled L w → L` as a `C`-algebra map (`Scaled.ringEquiv`). -/
def valAlg {L : Type} [Field L] (w : L) {C : Type} [Field C] [Algebra C L] :
    Scaled L w →ₐ[C] L :=
  { (Scaled.ringEquiv w).toRingHom with commutes' := fun _ => rfl }

/-- **A5b-E2.** A realization's field `K' ⊆ Scaled F w` (`F ⊆ M z₀`, the trig meaning's subfields)
embedded in `M z₀`: `ι = F.val ∘ val ∘ K'.val`. -/
def embS {z₀ : ℂ} (F : IntermediateField ℂ (M z₀)) (w : F)
    (K' : IntermediateField ℂ (Scaled F w)) : K' →ₐ[ℂ] M z₀ :=
  F.val.comp ((valAlg w).comp K'.val)

/-- **A5b-E2.** It scales the derivation by `w`. -/
theorem embS_deriv {z₀ : ℂ} (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F) (w : F) :
    let _ := restrictDifferential F hF
    ∀ (K' : IntermediateField ℂ (Scaled F w)) (hK' : ∀ z ∈ K', z′ ∈ K'),
    let _ := restrictDifferential K' hK'
    ∀ a : K', embS F w K' a′ = (w : M z₀) * (embS F w K' a)′ := fun _ _ _ => rfl

/-- **D-T (v2, review L-2).** The germ of `t = tan(qz/2)` at `z₀` in `D`'s structure:
`−i(u − 1)/(u + 1)` with `u = expAn (i·q·z)` (`D.toExpLog`'s `E` is `expAn`). -/
def tGerm {z₀ : ℂ} (D : ExpDomain z₀) (q : ℚ) : M z₀ :=
  tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) q)

/-- **(v2, review L-2.)** Behind a scaled embedding with `w = (t′)⁻¹`, an element with derivative `1`
is mapped to `t` plus a constant: the realization's `x` is read at `t(z) + c`. -/
theorem ev_x_offset {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′) (t : M z₀)
    (hw : w = (t′)⁻¹) (x : K) (hx : x′ = 1) :
    ∃ c : ℂ, ι x = t + algebraMap ℂ (M z₀) c := by
  have h := hι x
  rw [hx, map_one] at h
  have hd : (ι x)′ = t′ := by
    have h1 : (ι x)′ = w⁻¹ := eq_inv_of_mul_eq_one_right h.symm
    rw [h1, hw, inv_inv]
  obtain ⟨c, hc⟩ := constants z₀ (ι x - t) (by rw [map_sub, hd, sub_self])
  exact ⟨c, by rw [hc]; ring⟩

/-- **(v2, L-2.)** In a `D`-stable subfield `F ⊆ M z₀` with the restricted structure, the scale
`wOf` computed in `F` is `(tGerm′)⁻¹`, when `F` holds `u`'s exponential (as `scaled_setup`'s
`σ(i·q)·X ∈ S.A` gives for the restricted structure). -/
theorem coe_wOf {z₀ : ℂ} (D : ExpDomain z₀) (F : IntermediateField ℂ (M z₀))
    (hF : ∀ z ∈ F, z′ ∈ F) (σF : QI →+* F) (hσ : ∀ c, (σF c : M z₀) = σZ z₀ c) (XF : F)
    (hX : (XF : M z₀) = X z₀) (q : ℚ)
    (hmem : D.toExpLog.E ((σF (ι * (q : QI)) * XF : F) : M z₀) ∈ F) :
    let _ := restrictDifferential F hF
    ((wOf σF (restrictExpLog D.toExpLog F hF) XF q : F) : M z₀) = ((tGerm D q)′)⁻¹ := by
  let _ := restrictDifferential F hF
  have hu := restrictExpLog_E D.toExpLog F hF _ hmem
  have ht : F.val (tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q)) = tGerm D q := by
    simp only [tOf, uOf, tGerm, map_div₀, map_mul, map_neg, map_sub, map_add, map_one]
    change -((σF ι : F) : M z₀) * (((restrictExpLog D.toExpLog F hF).E _ : F) - 1) /
      (((restrictExpLog D.toExpLog F hF).E _ : F) + 1) = _
    rw [show σF ι * σF (q : QI) * XF = σF (ι * (q : QI)) * XF by rw [map_mul], hu]
    simp [hσ, hX]
  change F.val ((tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q))′)⁻¹ = _
  rw [map_inv₀, show F.val ((tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q))′) =
    (F.val (tOf σF (uOf σF (restrictExpLog D.toExpLog F hF) XF q)))′ from rfl, ht]

/-- **D-KK.** `kbridge`'s four hypotheses on an `ExprK ℚ(i)` expression (A5a's `KHyps` for `toK e`,
here for `e` itself: the trig integrands are `ExprK`). -/
structure KHypsK (e : ExprK QI) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop where
  hL : ∀ a, ExprK.log a ∈ e.subterms →
    AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z
  hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0
  hexp : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
    mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A
  hlogA : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
    mk z₀ (L a) h.meromorphicAt ∈ D.A

/-- **D-TG0.** The trig G0 headline's conclusion: `e` is defined in `D`'s structure (constants
read by `σZ z₀`) and its reading is analytic at `z₀`; a realization of the routed problem in a
differential field `K` embedded in `M z₀` with a scaled derivation (`ι (a′) = w · (ι a)′`,
`w ≠ 0`) and source value `w ·` `e`'s germ exists (`w = (t′)⁻¹`); and through **every** such
realization, scale and branch choice, the antiderivative germ (read through `φ = ι ∘ R.ρ`, so at
`t(z)`) has derivative `e`'s germ. -/
def TrigG0Reads (e : ExprK QI) (q : ℚ) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : OrigRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TH.** As D-TG0 for a Hyp complete certificate (A7's `antiHyp`). -/
def TrigHypReads (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TB.** As D-TH for a HypB complete certificate (pair branches over the contributing terms). -/
def TrigHypBReads (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm →
          (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TK.** As D-TB over `k` (every realization over `k`). -/
def TrigHypKReads {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI) (q : ℚ)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm →
          (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TBR (v2, M-1 (a)).** D-TB in the ratio form (one branch per term, of `u⁺/u⁻`). -/
def TrigHypBReadsR (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lam →
          (antiHypBr z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lam)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TKR (v2, M-1 (a)).** D-TK in the ratio form. -/
def TrigHypKReadsR {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI) (q : ℚ)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          RatioBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lam →
          (antiHypKr z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lam)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt


/-- **D-TD (v2, review L-3).** The trig `direct` headline's conclusion, for the run's
representation `o` of `e_t` and its v1 certificate `c`: as D-TG0, with the run's map `ψ` of `o`'s
tower (commuting with the derivation) in place of a realization; in the existence half `ψ` reads
`x` as `t` exactly (`ι (ψ x) = tGerm`). -/
def TrigDirectReads (e : ExprK QI) (q : ℚ) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) ∧ ι (ψ (Lvl.x o.n)) = tGerm D q ∧
          ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) →
        ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp ψ) c ℓ → RootBranches z₀ (ι.toRingHom.comp ψ) c ρ →
          (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **A5b-M (the trig model at `z₀`).** Under `KHypsK`, `e` is defined in `D`'s structure; at the
values field `F` (`valFieldK`), the trig route's `true` meaning holds in `Scaled F w` at `t`
(`routeTrig3_integral`), `w ≠ 0`, and `e_t`'s value there is `w ·` `e`'s, whose germ is
`cvalL L e`'s. -/
theorem trig_model (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (hv : (routeExpr3 pr pr2 p.et).verdict = some true) {z₀ : ℂ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    ∃ (F : IntermediateField ℂ (M z₀)) (hFs : ∀ z ∈ F, z′ ∈ F),
      let _ := restrictDifferential F hFs
      ∃ (σF : QI →+* F) (SF : ExpLog F) (XF : F),
        wOf σF SF XF p.q ≠ 0 ∧
        trueReads3 ℂ (SF.scale (wOf σF SF XF p.q)) (Scaled.of (tOf σF (uOf σF SF XF p.q)))
          (routeExpr3 pr pr2 p.et) ∧
        (((p.et.eval (SF.scale (wOf σF SF XF p.q)) (Scaled.of (tOf σF (uOf σF SF XF p.q)))).val :
          F) : M z₀) = ((wOf σF SF XF p.q : F) : M z₀) * mk z₀ (cvalL L e) hF.meromorphicAt ∧
        ((wOf σF SF XF p.q : F) : M z₀) = ((tGerm D p.q)′)⁻¹ := by
  obtain ⟨hdef, hF, hev⟩ := kbridge z₀ L D e hk.hL hk.hnz hk.hexp hk.hlogA
  have hFs := valFieldK_stable (C := ℂ) (const_deriv z₀) (σZ z₀) (σZ_const z₀) D.toExpLog
    (X z₀) (X_deriv z₀) e hdef
  obtain ⟨hcF, hCF, hσF, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldK_model (C := ℂ) (const_deriv z₀) (constants_range z₀) (σZ z₀) (σZ_const z₀)
      D.toExpLog (X z₀) (X_deriv z₀) e hdef
  let _ := restrictDifferential (valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) hFs
  obtain ⟨hw, -, -, hevM, -, hA, -⟩ := scaled_setup hCF _ hσF _ _ hXF e hdefF p hp
  refine ⟨hdef, hF, _, hFs, _, _, _, hw,
    routeTrig3_integral (C := ℂ) pr pr2 e hcF hCF _ hσF _ _ hXF hgenF hdefF p hp hv, ?_, ?_⟩
  · rw [hevM]
    change (((_ : valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) * _ :
      valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) : M z₀) = _
    rw [IntermediateField.coe_mul, hevF, hev]
  · exact coe_wOf D _ hFs _ (fun _ => rfl) _ rfl p.q hA.2

/-- **A5b-TG0 (the trig G0 headline).** If `routeTrig3` routes `e` through `toTrig` (`hp`) and
`routeExpr3` answers G0 `integral` on `e_t`, then at any `z₀` and every `(L, D)` meeting
`kbridge`'s hypotheses on `e`, `TrigG0Reads` holds. -/
theorem trig_g0_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigG0Reads e p.q (pE.toG0 s) ic z₀ L D := by
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · have h := g0_germ_struct_w ι w hι _ c hc hs ic hic R ℓ ρ hℓ hρ
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TH (the trig Hyp headline, `routeExpr3`'s normalized route).** -/
theorem trig_hyp_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypReads e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
      · exact fun h => hw (Subtype.ext (by simpa using h))
      · rw [← hval, ← hR]; rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    have h := hyp_germ_struct_w ι w hι _ _ hf R ℓ ρ hℓ hρ
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- Through `routeExpr3`, HypK's run has empty stage-2a and `ℚ`-log producers, so `rischHypB`
refuses and the answer is never `.base` (it is `False` in `Routed3.Holds`). -/
theorem rischHypK_none_ne_base {k : Type} [Field k] [DecidableEq k] [CharZero k]
    (prodK : HypInput → Option (HypLogCertK k)) (inp : HypInput) (r' : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) prodK inp ≠ .base r' := by
  have hB : rischHypB (fun _ => none) (fun _ => none) inp = .refused .noCertificate .noCertificate := by
    simp [rischHypB, rischHyp]
  unfold rischHypK
  rw [hB]
  dsimp only
  split
  · exact fun h => by cases h
  · split_ifs <;> exact fun h => by cases h

/-- **A5b-TB (the trig HypB headline, normalized route).** -/
theorem trig_hypB_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReads e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (nq.q.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_w ι w hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TK (the trig HypK headline, normalized route).** -/
theorem trig_hypK_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReads e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_w ι w hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TH0 (the trig Hyp headline, unnormalized: `routeExpr3`'s `.base (.base (.hyp …))`).** -/
theorem trig_hyp_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r)))
    {f : HypFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypReads e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 p.et _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr p.et pE hpE hk' hn s r h1
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
      · exact fun h => hw (Subtype.ext (by simpa using h))
      · rw [← hval, ← hR]; rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    have h := hyp_germ_struct_w ι w hι _ _ hf R ℓ ρ hℓ hρ
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TB0 (the trig HypB headline, unnormalized: `.base (.hypB …)`).** -/
theorem trig_hypB_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r))
    {f : HypBFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReads e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (pE.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_w ι w hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TK0 (the trig HypK headline, unnormalized: `.base (.hypK …)`).** -/
theorem trig_hypK_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r))
    {f : HypKFull (QF o.d) (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReads e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_w ι w hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-! ### The ratio headlines (v2, review M-1 (a)) -/

/-- **A5b-TBR.** A5b-TB in the ratio form. -/
theorem trig_hypB_germR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReadsR e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (nq.q.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_wr ι w hι _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TKR.** A5b-TK in the ratio form. -/
theorem trig_hypK_germR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReadsR e p.q (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_wr ι w hι _ _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h
/-- **A5b-TB0R.** A5b-TB0 in the ratio form. -/
theorem trig_hypB_germ_baseR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r))
    {f : HypBFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReadsR e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (pE.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · subst hrc
    have h := hypB_germ_struct_wr ι w hι _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TK0R.** A5b-TK0 in the ratio form. -/
theorem trig_hypK_germ_baseR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r))
    {f : HypKFull (QF o.d) (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReadsR e p.q (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval, hwt⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lam hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, hwt, embS_deriv F hFs _ K' hK', R,
      ev_x_offset (embS F _ K') _ (embS_deriv F hFs _ K' hK') _ hwt _ R.x_deriv, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_wr ι w hι _ _ _ _ hf R ℓ ρ lam hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

/-- **A5b-TD (v2, review L-3; the trig `direct` headline).** If `routeExpr3` answers `integral`
on `e_t` through `integrateExpr` (radical-free inputs, e.g. `sec x`, `cos x`), then at any `z₀` and
every `(L, D)` meeting `kbridge`'s hypotheses on `e`, `TrigDirectReads` holds. The existence half is
the run's own representation in `Scaled (M z₀) w` at `t` (`repOf_sound`, `scaled_setup`). -/
theorem trig_direct_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigDirectReads e p.q o c z₀ L D := by
  have _ := hr
  obtain ⟨hdef, hF, hev⟩ := kbridge z₀ L D e hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨hw, ht1, hdefM, hevM, -⟩ :=
    scaled_setup (C := ℂ) (constants_range z₀) (σZ z₀) (σZ_const z₀) D.toExpLog (X z₀)
      (X_deriv z₀) e hdef p hp
  set w₀ := wOf (σZ z₀) D.toExpLog (X z₀) p.q
  have : CharZero (Scaled (M z₀) w₀) := (Scaled.ringEquiv w₀).toRingHom.charZero
  obtain ⟨φ, hφ, htop⟩ := (repOf_sound p.et rc o h).2.2 (D.toExpLog.scale w₀)
    (Scaled.of (tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) p.q))) ht1 hdefM
  refine ⟨hdef, hF, ⟨Scaled (M z₀) w₀, _, _, _, valAlg w₀, w₀, hw, rfl, fun _ => rfl, φ, hφ.1,
    ?_, ?_⟩, fun K _ _ _ ι w hw' hι ψ hψ hR ℓ ρ hℓ hρ => ?_⟩
  · change (φ (Lvl.x o.n)).val = _
    rw [hφ.2.1]; rfl
  · change (φ o.top).val = _
    rw [htop, hevM, ← hev]
  · have h' := integral_germ_struct_w c hc ι w hι ψ hψ ℓ ρ hℓ hρ
    rw [hR] at h'
    exact mul_left_cancel₀ hw' h'

end Trig

/-! ## A5b-L: the lifts above `routeExpr3` (ADR 0046's review L-6) -/

section Lifts

/-- `routeExpr4`'s `.base` answer is `routeExpr3`'s. -/
theorem routeExpr4_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed3 e)
    (h : routeExpr4 pr pr2 e = .base r) : routeExpr3 pr pr2 e = r := by
  unfold routeExpr4 at h
  split_ifs at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

/-- **A5b-L.** `routeExpr5`'s `.base (.base r)` answer is `routeExpr3`'s (`G0F.base_eq`, then
`routeExpr4_base_eq`): every A7 headline (and every statement about `routeExpr3`'s answers) lifts. -/
theorem routeExpr5_base_base_eq (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF)
    (e : Expr) (r : Routed3 e) (h : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base r)) :
    routeExpr3 pr pr2 e = r :=
  routeExpr4_base_eq pr pr2 e r (G0F.Route.base_eq h).symm

/-- **A5b-L (A7-H lifted).** -/
theorem hyp_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hyp p hp nq hq s r)))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D :=
  hyp_germ3 z₀ pr pr2 e p hp nq hq s r (routeExpr5_base_base_eq pr pr2 prF e _ hr) hf L D hk

/-- **A5b-L (A7-B lifted).** -/
theorem hypB_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hypB p hp nq hq s r)))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D :=
  hypB_germ3 z₀ pr pr2 e p hp nq hq s r (routeExpr5_base_base_eq pr pr2 prF e _ hr) hf L D hk

/-- **A5b-L (A7-K lifted).** -/
theorem hypK_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hypK p hp nq hq s o r)))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D :=
  hypK_germ3 z₀ pr pr2 e p hp nq hq s o r (routeExpr5_base_base_eq pr pr2 prF e _ hr) hf L D hk

/-- **A5b-L (A7-G0-3 lifted).** -/
theorem g0_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : G0F.Route.routeExpr5 pr pr2 prF e =
      .base (.base (.base (.base (.g0 p hp hk' s (.answer c hc hs (.integral ic hic)))))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D :=
  g0_germ3 pr pr2 e p hp hk' s c hc hs ic hic (routeExpr5_base_base_eq pr pr2 prF e _ hr) z₀ L D hk

end Lifts

end Risch.Analytic.A5b
```

### `TestsA5b.lean`

```lean

/-! # ADR 0048 (A5b) draft: tests (compiled appended to `DraftA5b.lean`) -/

namespace Risch.Analytic.TestsA5b

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Analytic.A5b Risch.Build Risch.G0 Risch.Hyp
open Risch.HypK Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## The scale is genuine: `w = 1` is A7's form, and the scale is read -/

/-- With `w = 1`, A5b-HS is A7-H-S (the same conclusion). -/
example {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (hι : ∀ a : K, ι a′ = (ι a)′) (prod : HypInput → Option HypCert) (inp : HypInput)
    {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  have := hyp_germ_struct_w ι 1 (fun a => by rw [one_mul]; exact hι a) prod inp hf R ℓ ρ hℓ hρ
  rwa [one_mul] at this

/-- `map_logDeriv_w` reads the scale: with `ι` scaling by `w`, `logDeriv` is scaled by `w`
(on `K = M z₀` with the derivation `w·d/dz`, `ι = id`): the identity at `a = X`. -/
example (z₀ : ℂ) (w : M z₀) :
    w * Differential.logDeriv (X z₀) = w * (X z₀)⁻¹ := by
  rw [Differential.logDeriv, X_deriv, one_div]

/-! ## Degenerate settings -/

/-- HypK's `.base` answer is unreachable through `routeExpr3` (empty stage-2a and `ℚ`-log
producers), at any input and any `ℚ(√d)` producer. -/
example (o : HypKOffer) (inp : HypInput) (r' : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) (fun _ => some o.c) inp ≠ .base r' :=
  rischHypK_none_ne_base _ inp r'

/-- **`cos(qz₀/2) = 0` is not excluded by the trig layer.** At `z = π` (`q = 1`), `u = e^{iz} = −1`
and `t = −i(u − 1)/(u + 1)` has a pole; `trig_model`'s hypotheses (`KHypsK` and the route's
answer) say nothing about `u + 1`, and its germ `w = (t′)⁻¹` is nonzero (`scaled_setup`): the
germ field holds `t`'s pole. Here, the point is genuinely reached: `exp(iπ) = −1`. -/
example : Complex.exp (Complex.I * Real.pi) + 1 = 0 := by
  rw [mul_comm, Complex.exp_mul_I]
  simp

/-! ## Non-vacuity of the reads' existence halves (consumed) -/

theorem trigG0Reads_realization {e : ExprK QI} {q : ℚ} {inp : G0Input} {g : Lvl inp.m}
    {ic : TowerIntegralCert inp.T g} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : TrigG0Reads e q inp ic z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : OrigRealization inp ℂ K, ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

theorem trigHypReads_realization {e : ExprK QI} {q : ℚ} {inp : HypInput} {f : HypFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypReads e q inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K, ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

theorem trigHypBReads_realization {e : ExprK QI} {q : ℚ} {inp : HypInput} {f : HypBFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypBReads e q inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K, ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

theorem trigHypKReads_realization {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {e : ExprK QI} {q : ℚ} {inp : HypInput} {f : HypKFull k inp} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ}
    {D : ExpDomain z₀} (h : TrigHypKReads e q inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
          ∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, hι, R, hx⟩

/-- **(v2, L-3.)** The `direct` reads' existence half names the pullback exactly: the run's map reads
`x` as `t`, and the scale is `(t′)⁻¹`. -/
theorem trigDirectReads_pullback {e : ExprK QI} {q : ℚ} {o : RepOut}
    {c : TowerIntegralCert o.T o.top} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : TrigDirectReads e q o c z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ ∃ ψ : Lvl o.n →+* K, ι (ψ (Lvl.x o.n)) = tGerm D q := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hwt, -, ψ, -, hx, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hwt, ψ, hx⟩

/-! ## (v2, L-1) `w = 0` admits no realization (the review's probe 10): `w ≠ 0` is derivable -/

theorem no_orig_w0 {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = 0 * (ι a)′) {inp : G0Input}
    (R : OrigRealization inp ℂ K) : False := by
  have h := hι (R.ev (Lvl.x 0))
  rw [R.x_deriv, map_one, zero_mul] at h
  exact one_ne_zero h

theorem no_hyp_w0 {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = 0 * (ι a)′) {inp : HypInput}
    (R : HypRealization inp ℂ K) : False := by
  have h := hι (R.ev (Lvl.x 0))
  rw [R.x_deriv, map_one, zero_mul] at h
  exact one_ne_zero h

theorem no_hypK_w0 {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    {k : Type} [Field k] [DecidableEq k] [CharZero k]
    (ι : K →ₐ[ℂ] M z₀) (hι : ∀ a : K, ι a′ = 0 * (ι a)′) {inp : HypInput}
    (R : HypRealizationK k inp ℂ K) : False := no_hyp_w0 ι hι R.toHypRealization

end Risch.Analytic.TestsA5b

/-! ## M-1 (a): the control at `z₀ = π` (the HypK entry `m:458`, `q = 1`)

The entry's certificate has one log term `⟨i/2, x, −i/2⟩` on `Y² = 2 + 2x⁴` (the normalized
radicand, `ELHypK`'s `PLit`). Read at the pullback (`x ↦ t`, `t = tan(z/2)`), its conjugate arguments
are `t ± β·Y` with `β = −i/2`. At `π`, `t` has a pole: **both arguments have double poles (no pair
branches), while their ratio is analytic with value `−1` (a ratio branch exists).** `S = cot(z/2)`,
written `i(e^{iz} + 1)/(e^{iz} − 1)`, is analytic at `π` with `S(π) = 0`; `t = S⁻¹`. -/

namespace PiControl

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Analytic.A5b
open scoped Differential
open Filter Topology

noncomputable def pt : ℂ := (Real.pi : ℂ)

noncomputable def ef (z : ℂ) : ℂ := Complex.exp (Complex.I * z)
noncomputable def sfun (z : ℂ) : ℂ := Complex.I * (ef z + 1) / (ef z - 1)

theorem exp_pt : ef pt = -1 := by
  rw [ef, pt, mul_comm, Complex.exp_mul_I]; simp

theorem den_ne : ef pt - 1 ≠ 0 := by rw [exp_pt]; norm_num

theorem ef_an : AnalyticAt ℂ ef pt := (analyticAt_const.mul analyticAt_id).cexp

theorem sfun_an : AnalyticAt ℂ sfun pt :=
  (analyticAt_const.mul (ef_an.add analyticAt_const)).div (ef_an.sub analyticAt_const) den_ne

theorem sfun_pt : sfun pt = 0 := by simp [sfun, exp_pt]

/-- `S = cot(z/2)` as a germ at `π`, and `t = S⁻¹ = tan(z/2)`. -/
noncomputable def S : M pt := mk pt sfun sfun_an.meromorphicAt
noncomputable def t : M pt := S⁻¹

/-- A constant as a germ. -/
theorem cst (c : ℂ) : algebraMap ℂ (M pt) c = mk pt (fun _ => c) (MeromorphicAt.const c pt) := rfl

/-- `S ≠ 0`: its derivative at `π` is `−1/2`. -/
theorem S_ne : S ≠ 0 := by
  intro h0
  have hd : (S)′ = 0 := by rw [h0, map_zero]
  have he : HasDerivAt ef (ef pt * Complex.I) pt :=
    ((hasDerivAt_id pt).const_mul Complex.I).cexp.congr_deriv (by simp [ef])
  have hsd : HasDerivAt sfun (-(1 / 2)) pt := by
    have h := ((he.add_const 1).const_mul Complex.I).div (he.sub_const 1) den_ne
    refine h.congr_deriv ?_
    rw [exp_pt]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [S, deriv_mk] at hd
  exact mk_ne_zero pt sfun_an.deriv (by rw [hsd.deriv]; norm_num) hd

/-- The analytic square root of `2·S⁴ + 2` near `π` (value `√2`). -/
noncomputable def gfun (z : ℂ) : ℂ := 2 * sfun z ^ 4 + 2
noncomputable def rfun (z : ℂ) : ℂ := gfun z ^ ((2 : ℂ)⁻¹)

theorem gfun_pt : gfun pt = 2 := by simp [gfun, sfun_pt]

theorem rfun_an : AnalyticAt ℂ rfun pt := by
  have hg : AnalyticAt ℂ gfun pt := (analyticAt_const.mul (sfun_an.pow 4)).add analyticAt_const
  exact hg.cpow analyticAt_const (by rw [gfun_pt]; simp [Complex.slitPlane])

theorem rfun_sq (z : ℂ) : rfun z ^ 2 = gfun z := Complex.cpow_ofNat_inv_pow _ 2

theorem rfun_pt_ne : rfun pt ≠ 0 := by
  intro h; have := rfun_sq pt; rw [h, gfun_pt] at this; norm_num at this

/-- `β = −i/2`, the log term's `b`, read by `σC`. -/
noncomputable def β : ℂ := -Complex.I / 2

theorem β_ne : β ≠ 0 := by simp [β, Complex.I_ne_zero]

/-- The numerators `S ± β·V`, `V = S²·Y = ε·√(2S⁴ + 2)`, as analytic functions. -/
noncomputable def nfun (s ε : ℂ) (z : ℂ) : ℂ := sfun z + s * β * (ε * rfun z)

theorem nfun_an (s ε : ℂ) : AnalyticAt ℂ (nfun s ε) pt :=
  sfun_an.add (analyticAt_const.mul (analyticAt_const.mul rfun_an))

theorem nfun_pt (s ε : ℂ) : nfun s ε pt = s * β * (ε * rfun pt) := by simp [nfun, sfun_pt]

theorem nfun_ne {s ε : ℂ} (hs : s ≠ 0) (hε : ε ≠ 0) : nfun s ε pt ≠ 0 := by
  rw [nfun_pt]; exact mul_ne_zero (mul_ne_zero hs β_ne) (mul_ne_zero hε rfun_pt_ne)

/-- **The control.** For every `Y` with `Y² = 2 + 2t⁴` at `π` (either sign of the curve's branch):
no pair branches of `t ± β·Y`, and a ratio branch of `(t + β·Y)/(t − β·Y)`. -/
theorem pi_control (Y : M pt) (hY : Y ^ 2 = 2 + 2 * t ^ 4) :
    (¬ ∃ lp lm : Unit → M pt, PairBranches pt [()] (fun _ => t + algebraMap ℂ (M pt) β * Y)
      (fun _ => t - algebraMap ℂ (M pt) β * Y) lp lm) ∧
    ∃ lam : Unit → M pt, RatioBranches pt [()] (fun _ => t + algebraMap ℂ (M pt) β * Y)
      (fun _ => t - algebraMap ℂ (M pt) β * Y) lam := by
  have hS := S_ne
  set R := mk pt rfun rfun_an.meromorphicAt with hRdef
  have hR0 : R ≠ 0 := mk_ne_zero pt rfun_an rfun_pt_ne
  -- `(S²·Y)² = R²`
  have hV2 : (S ^ 2 * Y) ^ 2 = R ^ 2 := by
    have h1 : (S ^ 2 * Y) ^ 2 = algebraMap ℂ (M pt) 2 * S ^ 4 + algebraMap ℂ (M pt) 2 := by
      rw [mul_pow, hY, map_ofNat]
      have : t = S⁻¹ := rfl
      rw [this]; field_simp
    rw [h1]
    simp only [cst, S, hRdef, mk_pow, mk_mul, mk_add]
    rw [mk_eq_mk]
    exact Eventually.of_forall fun z => by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, rfun_sq, gfun]
  -- so `S²·Y = ε·R`, `ε = ±1`
  obtain ⟨ε, hε, hVe⟩ : ∃ ε : ℂ, ε ≠ 0 ∧ S ^ 2 * Y = algebraMap ℂ (M pt) ε * R := by
    have hq : (S ^ 2 * Y / R) * (S ^ 2 * Y / R) = 1 := by
      rw [← sq, div_pow, hV2, div_self (pow_ne_zero 2 hR0)]
    rcases mul_self_eq_one_iff.mp hq with h | h
    · exact ⟨1, one_ne_zero, by rw [map_one, one_mul, ← div_eq_one_iff_eq hR0, h]⟩
    · refine ⟨-1, by norm_num, ?_⟩
      rw [div_eq_iff hR0] at h
      rw [h, map_neg, map_one]
  -- `S²·(t ± β·Y)` is the analytic, nonzero-at-`π` germ `mk (nfun (±1) ε)`
  have hN : ∀ s : ℂ, S ^ 2 * (t + algebraMap ℂ (M pt) (s * β) * Y) =
      mk pt (nfun s ε) (nfun_an s ε).meromorphicAt := by
    intro s
    have : t = S⁻¹ := rfl
    have e1 : S ^ 2 * (t + algebraMap ℂ (M pt) (s * β) * Y) =
        S + algebraMap ℂ (M pt) (s * β) * (S ^ 2 * Y) := by
      rw [this]; field_simp
    rw [e1, hVe]
    simp only [cst, S, hRdef, mk_mul, mk_add]
    rw [mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [nfun, mul_assoc]
  have hplus : t + algebraMap ℂ (M pt) β * Y = t + algebraMap ℂ (M pt) (1 * β) * Y := by
    rw [one_mul]
  have hminus : t - algebraMap ℂ (M pt) β * Y = t + algebraMap ℂ (M pt) (-1 * β) * Y := by
    rw [neg_one_mul, map_neg, neg_mul, ← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rintro ⟨lp, lm, h⟩
    obtain ⟨hA, hE, -, -⟩ := h () (List.mem_singleton_self _)
    obtain ⟨G, hG, -, hGe⟩ := (branch_exists_iff pt _).1 ⟨_, hA, hE⟩
    have h2 := hN 1
    have hGe' : t + algebraMap ℂ (M pt) β * Y = mk pt G hG.meromorphicAt := hGe
    rw [← hplus, hGe', S, mk_pow, mk_mul, mk_eq_mk] at h2
    have h3 := eq_of_punctured pt ((sfun_an.pow 2).mul hG).continuousAt
      (nfun_an 1 ε).continuousAt h2
    simp only [Pi.mul_apply, Pi.pow_apply, sfun_pt] at h3
    exact nfun_ne one_ne_zero hε (by rw [← h3]; ring)
  · have hp := hN 1
    have hm := hN (-1)
    rw [← hplus] at hp
    rw [← hminus] at hm
    have hquot : (t + algebraMap ℂ (M pt) β * Y) / (t - algebraMap ℂ (M pt) β * Y) =
        mk pt (fun z => nfun 1 ε z / nfun (-1) ε z)
          ((nfun_an 1 ε).div (nfun_an (-1) ε) (nfun_ne (by norm_num) hε)).meromorphicAt := by
      rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hS), hp, hm, div_eq_mul_inv,
        mk_inv pt (nfun_an (-1) ε) (nfun_ne (by norm_num) hε), mk_mul]
      rfl
    obtain ⟨a, hA, hE⟩ := (branch_exists_iff pt _).2 ⟨_,
      (nfun_an 1 ε).div (nfun_an (-1) ε) (nfun_ne (by norm_num) hε),
      div_ne_zero (nfun_ne one_ne_zero hε) (nfun_ne (by norm_num) hε), hquot⟩
    exact ⟨fun _ => a, fun _ _ => ⟨hA, hE⟩⟩

end PiControl
```

### `KernelA5b.lean`

`notes/research/analytic-model/adr48/KernelA5b.lean`, sha256 `076180f2194998f8c8a29ecd8b27b753e7157fdd27d38016239b237add12ef1c`. A7-b's `Test/Adr46Path.lean` and `Test/Kernel/Adr46{Hyp,HypB,HypK}.lean` (imports removed), each with one A5b path theorem added (`path_trig_g0`, `path_trig_hyp`, `path_trig_hypB`, `path_trig_hypK`; v2: their reads take `p.q`).
