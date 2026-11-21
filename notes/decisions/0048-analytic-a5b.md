# ADR 0048: the analytic model, stage A5b (the trig route's `integral` answers, composed on A5a and A7)

- **Status:** **draft v1, for the lead's review brief.** It is not signed off and not built. Every statement is proved in the draft, which has no `sorry`. The full pre-sign-off checklist was run (below).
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
3. **The points where `cos(qz₀/2) = 0`: no second chart is needed.**
   - At such `z₀`, `u = e^{iqz₀} = −1` and `t` has a pole. But `t` is still a meromorphic germ at `z₀`, and so is `w = (t′)⁻¹` (it has a zero, but it is not the zero germ).
   - The trig model (`trig_model`) has **no hypothesis on `u + 1`**: `scaled_setup` needs only that `e` is defined. So A5b's headlines hold at these points like everywhere else.
   - The only silences there come from the branch layers: an argument `φ uᵢ = uᵢ(t(z))`, read at `t`'s pole, may have a zero or a pole at `z₀`. That is `branch_exists_iff`, as everywhere.
   - So the brief's three options resolve to: **the germ field covers the points itself**. Recording them for A6 is not needed either. A6's gluing still crosses the branch layer's excluded points, which may include some of these.
4. **The lifts above `routeExpr3`** (ADR 0046's L-6):
   - `routeExpr4_base_eq`: `routeExpr4`'s `.base r` is `routeExpr3`'s answer.
   - `routeExpr5_base_base_eq`: `routeExpr5`'s `.base (.base r)` is `routeExpr3`'s answer (`G0F.Route.base_eq`).
   - A7's headlines lifted to `routeExpr5`: `g0_germ5`, `hyp_germ5`, `hypB_germ5`, `hypK_germ5`.
5. **Path tests.** These extend A7's kernel path tests on the same four corpus entries (no new kernel run).
   - The kernel checks the entry point's run on the literal input (A7's).
   - The trig layer adds the run's `toTrig` problem `p` (`hp`, a hypothesis of the path theorem, as the router's own data), and the dispatch of `routeExpr3` on `e_t` (`hr3`, the recorded stand-in, pinned by the corpus `#guard`s on `routeTrig3`'s tag).
   - Compiled all together: exit 0, 87.39 s, 9.13 GB.
6. **Checklist:**
   - the failure-site table has 13 rows, exit 0;
   - mutation `--strict-listings`: 16 of 16 caught (proofs-on), exit 0;
   - axioms: 26 declarations printed, all `[propext, Classical.choice, Quot.sound]`; no `sorry`.
7. **Not covered, and assigned:**
   - **`direct` answers through `routeExpr3`'s `.base (.base (.direct …))`**, where `integrateExpr` answers on `e_t`: **A5b-D**, a later part (A5a's structure form with a scale; see Stages). The corpus has none: all 83 trig `integral` answers come through G0, Hyp, HypB or HypK (the lead's brief; ADR 0041's review command 7).
   - **Sub, G0K, Sq** answers on `e_t`: with A7's later parts.
   - **The integrand layer's per-answer non-vacuity** (some `(z₀, L, D)` with `KHypsK` for each corpus `e`): A4-NG, as for A5a and A7.

## Decisions for the lead

1. **A5b-Q1, the mechanism (recommended: the scale, as drafted).**
   - The alternative is a germ-composition map `M t₀ → M z₀` along `t(z)` (a ring hom with the chain rule), with A7's headlines applied at `t₀ = t(z₀)` with `e_t`'s own branches `(L_t, D_t)`.
   - That costs the map (about 150–250 lines). It also needs a branch transfer `L ↦ L_t` between `e`'s logs and `e_t`'s, and it fails where `t₀ = ∞`.
   - The scale reuses the trig route's signed-off meaning as it stands, and states the result on `e`'s own branches.
2. **A5b-Q2, the `cos(qz₀/2) = 0` points (recommended: as drafted).** No chart, no exclusion; Summary 3. Alternative: exclude them by hypothesis. That would be weaker, and nothing in the proof needs it.
3. **A5b-Q3, the `direct` answers (recommended: assign to A5b-D).** Alternative: include them now (about 80–150 lines: A5a's `integral_germ_struct` with a scale, through `IsRep` in `Scaled F w`).

## Scope

- **In:**
  - the scaled structure forms;
  - the trig model;
  - the seven trig headlines;
  - HypK's unreachable `.base` (`rischHypK_none_ne_base`);
  - the lifts to `routeExpr4` and `routeExpr5`;
  - path tests on the four corpus entries.
- **Out:**
  - `direct`, Sub, G0K and Sq answers through the trig route (Summary 7);
  - `routeTrig` (ADR 0022's `routeExpr2` version). `routeTrig3` supersedes it on the corpus, and the same proofs apply through `trueReads`;
  - discreteness (A6);
  - A4-NG.

## Definitions for sign-off (Lean text: Appendix A)

| id | Lean | what |
|---|---|---|
| D-V | `valAlg w` | `Scaled L w →ₐ[C] L` (`Scaled.ringEquiv`, `commutes'` by `rfl`) |
| D-ES | `embS F w K'` | `F.val ∘ valAlg w ∘ K'.val : K' →ₐ[ℂ] M z₀` |
| D-KK | `KHypsK e z₀ L D` | A5a's four `kbridge` hypotheses on an `ExprK ℚ(i)` integrand `e` itself (A7's `KHyps` is for `toK e`) |
| D-TG0, D-TH, D-TB, D-TK | `TrigG0Reads`, `TrigHypReads`, `TrigHypBReads`, `TrigHypKReads` | the trig headlines' conclusions. `e` is defined in `D`'s structure (constants by `σZ z₀`) and its reading is analytic at `z₀`. **There exists** a realization in a differential field `K` with `ι : K →ₐ[ℂ] M z₀` and `w ≠ 0`, `ι (a′) = w · (ι a)′`, `ι srcVal = w ·` `e`'s germ. **For every** such `(K, ι, w, R)` and every branch choice, A7's antiderivative (`antiGerm`, `antiHyp`, `antiHypB`, `antiHypK`) at `φ = ι ∘ R.ρ` / `ι ∘ R.ev` has derivative `e`'s germ |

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

**Path-test statements:**
- `path_trig_hyp`, `path_trig_hypB`, `path_trig_hypK`: for the run's `p` (`hp`), the dispatch `hr3` and `hlit`, a nondegenerate complete certificate exists (kernel), and A5b-TH/TB/TK holds for it.
- `path_trig_g0`: A5b-TG0 on the G0 entry (the stand-in).

## Stages, estimates, stop triggers

- **A5b-a (this ADR):** draft 581 lines, tests 79, path tests 120 new lines on A7's files. The roadmap's estimate (ADR 0042: 150–300 comp., 300–600 calibrated) fits the draft. The scale saved the composition map.
- **A5b-b (the build), about 1,200–1,700 lines:**
  - library `Risch/Analytic/TrigGerm2.lean`: about 600–700 lines;
  - tests: about 120–200;
  - path theorems added to A7-b's `Test/Adr46Path.lean` and `Test/Kernel/Adr46*.lean`: about 130 (no new kernel files; the kernel files' times are unchanged);
  - statement check and script: 400–600.
- **A5b-D (later; the `direct` answers):** first guess 80–150 (A5a's `integral_germ_struct` with a scale).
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
| `w = 0` | excluded by hypothesis in the `∀` halves; never the trig model's (`scaled_setup`'s `w ≠ 0`) | `trig_model`; mutant T2 |
| `w = 1` | A5b's structure forms are A7's | test (`hyp_germ_struct_w` at `w = 1`) |
| `cos(qz₀/2) = 0` (`u = −1`, `t` a pole) | covered (no exclusion); silent only where a branch argument has a zero or pole | Summary 3; the `exp(iπ) + 1 = 0` test; `trig_model` has no hypothesis on `u + 1` |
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
| `r₃ = .base (.base (.direct (.ran … (.integral …))))` | **A5b-D (later; assigned)** |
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
| the scale is `0` | excluded in the `∀` halves; `w ≠ 0` in the model | `trig_model`, `trig_g0_germ` |
| `cos(qz₀/2) = 0` (`t` a pole) | not silent by itself; only through a branch argument's zero or pole | `trig_model`, `branch_exists_iff` |
| the embedding ignores the scale | not covered: `embS` scales by `w` | `embS_deriv`, `certVal_map_w` |
| a branch argument (G0's, `∫A`'s, a pair's), read at `t(z)`, has a zero or pole at `z₀` | A7's branch layers at `φ = ι ∘ R.ev` | `g0_germ_struct_w`, `hypB_germ_struct_w`, `branch_exists_iff` |
| the pair layer's excluded set depends on the certificate (A7's L-1) | as A7 | `hypB_germ_struct_w`, `hypK_germ_struct_w` |
| HypK's `.base` through `routeExpr3` | unreachable | `rischHypK_none_ne_base`, `trig_hypK_germ` |
| the answer is not `integral` | outside A5b | `trig_hyp_germ` |
| a `direct` answer on `e_t` | not covered (A5b-D, assigned) | `trig_model` |
| Sub / G0K / Sq answers on `e_t` | not covered (A7's later parts, assigned) | `trig_model` |
| a router above `routeExpr3` (`routeExpr4`, `routeExpr5`) | lifted | `routeExpr4_base_eq`, `routeExpr5_base_base_eq`, `hyp_germ5` |
| the realization's `ι (R.ev x)` is `t + c` | covered, read at `t(z) + c` | `hyp_germ_struct_w` |

### 8. Mutation table (the shared harness, `--strict-listings`)

- **Spec:** `notes/research/analytic-model/adr48/mutants-a5b.json`.
  - Draft `DraftA5b.lean`; tests `TestsA5b.lean` and `KernelA5b.lean` (the path theorems and A7's kernel checks are included).
  - 16 proofs-on mutants:
    - **E1–E2:** the scale lemmas;
    - **S1–S2:** the scaled structure forms;
    - **T1–T6:** the trig reads (scale dropped, `w = 0` allowed, existence dropped, source-value hypothesis dropped, root sums dropped);
    - **K1:** `KHypsK`;
    - **M1–M2:** the model's `w·e` and `embS`'s scale;
    - **H1:** a headline without `hf`;
    - **N1:** HypK's `.base` made reachable;
    - **L1:** a false lift.
- **Command:** `nice -n 19 python3 scripts/mutate_common.py ~/scratch/a5b/lean/mutants-a5b.json --strict-listings`, from `~/scratch/wt-a7b`.
- **Output**, verbatim except that T6's label was corrected after the run (the old label described a different mutation; the pattern is unchanged):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (89.8 s)
summary: 0 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (98.7 s)
E1 certVal_map_w: the scale dropped (w = 1 in the conclusion): 0 #guard failures, 7 other errors -> caught (proofs on)
E2 map_logDeriv_w: the scale squared: 0 #guard failures, 5 other errors -> caught (proofs on)
S1 g0_germ_struct_w without the scale on the left: 0 #guard failures, 2 other errors -> caught (proofs on)
S2 hyp_germ_struct_w without hι (any embedding): 0 #guard failures, 8 other errors -> caught (proofs on)
T1 TrigG0Reads: the existence half without the scale (source value = e's germ): 0 #guard failures, 1 other errors -> caught (proofs on)
T2 TrigG0Reads: the for-all half for w = 0 too: 0 #guard failures, 2 other errors -> caught (proofs on)
T3 TrigG0Reads: no existence half: 0 #guard failures, 10 other errors -> caught (proofs on)
T4 TrigHypReads: the for-all half without the source-value hypothesis: 0 #guard failures, 4 other errors -> caught (proofs on)
T5 TrigHypBReads: no existence half: 0 #guard failures, 12 other errors -> caught (proofs on)
T6 TrigHypKReads: the antiderivative without the even part's root sums [renamed after the run; the mutation is unchanged]: 0 #guard failures, 2 other errors -> caught (proofs on)
K1 KHypsK without hlogA: 0 #guard failures, 1 other errors -> caught (proofs on)
M1 trig_model: e_t's value is e's (not w times e's): 0 #guard failures, 8 other errors -> caught (proofs on)
M2 embS through the inclusion only (val dropped: the scale ignored): 0 #guard failures, 8 other errors -> caught (proofs on)
H1 trig_hyp_germ for any Hyp answer (no hf): 0 #guard failures, 6 other errors -> caught (proofs on)
N1 rischHypK_none_ne_base with a log producer (the stage-2b route reachable): 0 #guard failures, 4 other errors -> caught (proofs on)
L1 routeExpr4_base_eq for the g0x answer's base too (a false lift): 0 #guard failures, 4 other errors -> caught (proofs on)
proofs-on summary: 16 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **Result:** 16 caught, 0 survivors, 0 listings, exit 0.
- Every mutant is caught in the proofs-on mode (by the draft's proofs or the tests consuming the definitions); none by a `#guard`.
- The first error of each mutant was **not** classified one by one (A7's review did that for A7). It is a candidate step for this review.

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

## Appendix A: the Lean draft v1 (verbatim; compiled in this order: `DraftA5b.lean`, `TestsA5b.lean`, `KernelA5b.lean`)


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

end Struct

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
def TrigG0Reads (e : ExprK QI) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TH.** As D-TG0 for a Hyp complete certificate (A7's `antiHyp`). -/
def TrigHypReads (e : ExprK QI) (inp : HypInput) (f : HypFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt

/-- **D-TB.** As D-TH for a HypB complete certificate (pair branches over the contributing terms). -/
def TrigHypBReads (e : ExprK QI) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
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
def TrigHypKReads {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    Prop :=
  e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ ∃ R : HypRealizationK k inp ℂ K,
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
          F) : M z₀) = ((wOf σF SF XF p.q : F) : M z₀) * mk z₀ (cvalL L e) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := kbridge z₀ L D e hk.hL hk.hnz hk.hexp hk.hlogA
  have hFs := valFieldK_stable (C := ℂ) (const_deriv z₀) (σZ z₀) (σZ_const z₀) D.toExpLog
    (X z₀) (X_deriv z₀) e hdef
  obtain ⟨hcF, hCF, hσF, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldK_model (C := ℂ) (const_deriv z₀) (constants_range z₀) (σZ z₀) (σZ_const z₀)
      D.toExpLog (X z₀) (X_deriv z₀) e hdef
  let _ := restrictDifferential (valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) hFs
  obtain ⟨hw, -, -, hevM, -⟩ := scaled_setup hCF _ hσF _ _ hXF e hdefF p hp
  refine ⟨hdef, hF, _, hFs, _, _, _, hw,
    routeTrig3_integral (C := ℂ) pr pr2 e hcF hCF _ hσF _ _ hXF hgenF hdefF p hp hv, ?_⟩
  rw [hevM]
  change (((_ : valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) * _ : valFieldK ℂ (σZ z₀) D.toExpLog (X z₀) e) : M z₀) = _
  rw [IntermediateField.coe_mul, hevF, hev]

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
    TrigG0Reads e (pE.toG0 s) ic z₀ L D := by
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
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
    TrigHypReads e (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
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
    TrigHypBReads e (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 p.et pE hpE nq hq s r hr
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (nq.q.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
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
    TrigHypKReads e (nq.q.toHyp s) f z₀ L D := by
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 p.et pE hpE nq hq s o r hr
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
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
    TrigHypReads e (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 p.et _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr p.et pE hpE hk' hn s r h1
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; cases r with
    | integral _ _ _ => rfl
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ hℓ hρ => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
      let _ := restrictDifferential K' hK'
      refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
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
    TrigHypBReads e (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 p.et pE hpE hk' hn s r h2
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by
    rw [hr]; rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      first | rfl | simp [HypBResult.fullCert] at hf
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    have hex : hypBReads ℂ (pE.toHyp s) r (p.et.eval (SF.scale (wOf σF SF XF p.q))
        (Scaled.of (tOf σF (uOf σF SF XF p.q)))) := by
      rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hT | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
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
    TrigHypKReads e (pE.toHyp s) f z₀ L D := by
  have h2 := (routeExpr3_base_eq pr pr2 p.et _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 p.et pE hpE hk' hn s o r h2
  have hint : ∃ c h, r = .integralLogK c h := by
    cases r with
    | integralLogK c h => exact ⟨c, h, rfl⟩
    | base r' => exact absurd hrc.symm (rischHypK_none_ne_base _ _ r')
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  obtain ⟨c0, h0, rfl⟩ := hint
  have hv : (routeExpr3 pr pr2 p.et).verdict = some true := by rw [hr]; rfl
  obtain ⟨hdef, hF, F, hFs, σF, SF, XF, hw, hT, hval⟩ := trig_model pr pr2 e p hp hv L D hk
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι w hw' hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · let _ := restrictDifferential F hFs
    rw [hr] at hT
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hT
    let _ := restrictDifferential K' hK'
    refine ⟨K', _, _, _, embS F _ K', _, ?_, embS_deriv F hFs _ K' hK', R, ?_⟩
    · exact fun h => hw (Subtype.ext (by simpa using h))
    · rw [← hval, ← hR]; rfl
  · rw [hrc] at hf
    have h := hypK_germ_struct_w ι w hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb
    rw [hR] at h
    exact mul_left_cancel₀ hw' h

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

theorem trigG0Reads_realization {e : ExprK QI} {inp : G0Input} {g : Lvl inp.m}
    {ic : TowerIntegralCert inp.T g} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀}
    (h : TrigG0Reads e inp ic z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ Nonempty (OrigRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

theorem trigHypReads_realization {e : ExprK QI} {inp : HypInput} {f : HypFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypReads e inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

theorem trigHypBReads_realization {e : ExprK QI} {inp : HypInput} {f : HypBFull inp} {z₀ : ℂ}
    {L : ExprK QI → ℂ → ℂ} {D : ExpDomain z₀} (h : TrigHypBReads e inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧ Nonempty (HypRealization inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

theorem trigHypKReads_realization {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {e : ExprK QI} {inp : HypInput} {f : HypKFull k inp} {z₀ : ℂ} {L : ExprK QI → ℂ → ℂ}
    {D : ExpDomain z₀} (h : TrigHypKReads e inp f z₀ L D) :
    ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
      (w : M z₀), w ≠ 0 ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        Nonempty (HypRealizationK k inp ℂ K) := by
  obtain ⟨-, -, ⟨K, i1, i2, i3, ι, w, hw, hι, R, -⟩, -⟩ := h
  exact ⟨K, i1, i2, i3, ι, w, hw, hι, ⟨R⟩⟩

end Risch.Analytic.TestsA5b
```

### `KernelA5b.lean`

`notes/research/analytic-model/adr48/KernelA5b.lean`, sha256 `a2b507aeaf6d235e0c8788f5f197c284df71f0fd631a4fdaba9c2d4d99d76630`. It is A7-b's `Test/Adr46Path.lean` and `Test/Kernel/Adr46{Hyp,HypB,HypK}.lean` (imports removed), each with one A5b path theorem added before its namespace's `end`: `path_trig_g0`, `path_trig_hyp`, `path_trig_hypB`, `path_trig_hypK` (statements above).
