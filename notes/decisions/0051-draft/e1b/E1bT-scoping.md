# E1b-T scoping report (read-only sub-agent, 2026-12-02; copied verbatim by extract_subagent_report.py)

# E1b-T scoping: the run over K₀ is total away from cited questions (read-only)

**The harness refused the report file** ("Subagents should return findings as text"), as CLAUDE.md rule 10 says it does. So nothing was written to `~/scratch/e1bt-scope/REPORT.md`, and this message is the report. Per rule 10, the main session should save it with `scripts/extract_subagent_report.py`.

Worktree read: `~/scratch/wt-e1b` (branch `s2b-e1bk2`, HEAD `e3b23823`). No files changed and nothing compiled. Everything below comes from reading files with sed and grep. Paths are relative to the worktree root.

**Overall estimate: 2,570–5,120 raw new lines** if the K₀ log-stage chain is generalized in place, or 3,020–5,720 with copies. Six findings below change the plan.

## 0. Findings that change the plan

1. **The drivers' totality does not need N4.** The ℚ chain uses only `q ≠ 0` from the weak normalizer:
   - `ParamTotal.lean:118-122`, where `paramExpX_isSome` calls `weakNormWitG_fst_ne_zero`;
   - `:367-369` (`paramPrimX_isSome`) and `BaseTotal.lean:117-118` (`baseParamW_isSome`);
   - `viaWeak_isSome` at `ParamTotal.lean:25`, which needs only `hq : q ≠ 0`.

   The weak normalizer's completeness, which needs N4 (`Int.lean`) and `posIntRootsK` complete (`PosIntRoots.lean:86`), matters only for spans, so for the soundness of `no`. That is E2's `hS`. The ADR puts N4 inside `TotalE.rdeE_ok` (ADR 0051 line 314, and `Run.lean:178-180`). Under the current bodies that placement looks wrong. This is unverified until the K₀ port compiles.
2. **`b1CoreK` has no unconditional "some" spec over K₀.** The ℚ joint induction rests on `b1Core_ne_undecided` (`QLog/B1.lean:183`), which uses `b1Target_some_spec` (`QLog/B1.lean:102-107`). That spec is unconditional: `0 < N`, `u ≠ 0` and `Du/u = N(α − mη)`. Over K₀ the only spec is `b1TargetK_some` (`K1/Target.lean:470`). It assumes a solution (`hsol`), and its proof goes through necessity (`b1_systemK`, `Target.lean:361-362`).

   E1b-T therefore needs a new lemma, `b1TargetK_some_spec`, built from sufficiency:
   - `b1_systemK_suff` (`B1System.lean:180`, proved);
   - `logProdK_spec` (`Target.lean:286`) and `sum_eK` (`:307`);
   - `coordsK_spec` (`Basis.lean:279`).

   Without it, `b1CoreK` could answer `undecided` at the `nthRootCK = some z` check (`B1K.lean:195`). It is not in any earlier list. Estimate: 120–250 lines; low mathematical risk.
3. **`TotalE.rdeE_ok` and `LI_ne_fail` cannot hold for `dynOrc` with an arbitrary oracle.**
   - `rdeDynOrcK` reads `undecided` as `err` (`B1K.lean:58-63`).
   - `liNonLogOrcK` reads any non-empty question list as `fail` (`LiNonLog.lean:25-33`).

   So "total away from cited questions" needs a **new stated lemma**, which needs sign-off under checklist item 4. Its natural form: if the oracle is correct and decides every K₀-log question `(T', T'.D b, α)` at levels `< j`, then on towers of level `≤ j` the drivers return `some (_, [])`. Then `runXE (dynOrc F orc)` answers `int` or `no`.
4. **`runXE_int_or_no_aux` (`S2b/Total.lean:251`) quantifies its hypotheses over every level.** For `orc = b1BelowK F j` they hold only below `j`. It needs a level-bounded form, either generalized in place or copied.
5. **B-S7 needs the exp stage's totality for `FactorProducer.dyn` too**, since `RunParamsE.dyn` uses it for `stageE` (`Draft.lean:129-136`). So the port should be proved once for any `DynLikeR` producer and any `f`:
   - `dynLikeR_dynR` (`Roots/Producer.lean:76`) covers `dynR`;
   - `DynLike.toR` (`Producer.lean:66`) covers `dyn`.

   The K₀-log-only shortcut (the rest has degree 0, `K1/Residue.lean:226`) is not enough.
6. **`logStageK_dyn_ok` cannot be reused directly for B-S7.**
   - It takes an unused `hT : IsLogTower` (`Const/TotalK.lean:730-738`) and is pinned (`Test/Adr39Statements.lean:162-171`). B-S7's `stage_ok` on non-log regular towers therefore needs a sibling lemma.
   - The underlying proofs already cover every regular tower: `logStageK_ok_genR` (`Roots/TotalR.lean:476`), `MOK_log_noNewConstants` and `constantsAlgClosed_MOK` (`ModelK.lean:286`, `:270`).

## 1. Exp stage totality (`TotalE.stageE_ok`)

**(a) The ℚ proof.** `Risch/Exp/Spec/ExpStepSpec.lean` is 1,404 lines. About 1,120 of them are totality:

| part | lines |
|---|---|
| `dynGcd_ne_fail_le` | 35–82 |
| PortA: root sums | 83–506 |
| PortB: `xI` | 507–740 |
| PortC/D: `xI_rem_laurent` | 741–996 |
| `expLogStage_ne_err_of` | 1032 |
| `expLogStage_ne_err_any` | 1331–1394 |

**(b) Needs a K₀ version; the ℚ proof cannot be generalized in place.** It is generic over `K` with `[ToRat K]`, but it is about `expLogStage`, which reads through:
- `readMonic` into `Poly ℚ`, then `sqfreeQ`, `restQ` and `factorsOf` (`xI_data`, `:605-666`);
- `Rs` and `RootSumG`.

`expLogStageK` (`S2b/ExpStageK.lean:130`) uses `fp.read`, `fp.sqfree`, `fp.roots`, `factorsOfK` and `RootSumC`, with `tp`-variants of ADR 0039's producers (`:37-115`).

The right base to generalize is the **K₀ log-stage chain**. It is stated with `η₀`, that is, with `Frac.derivation (C η₀)`:
- `Const/DynSpecK.lean` (1,073 lines): the `η₀` lemmas are at lines 95–190 and 714–1073;
- `Const/TotalK.lean` (817 lines): lines 195–353 and 396–640;
- `Roots/TotalR.lean` (520 lines): lines 99–520.

`rootSumOfSK ι η₀` has the same body as `rootSumOfSTK ι (C η₀)` (`StageK.lean:131-141` against `ExpStageK.lean:37-47`). So those lemmas can be restated over `tp`, keeping today's statements as instances, as `Risch/QLog` was. That takes bridges: `rfl` for the non-recursive definitions, and induction on the fuel for `rootSumsBK`. `η₀` appears 48 times in DynSpecK, only through the derivation. ℚ's PortA shows that the same proofs go through for a general `tp`.

**(c) Dependencies.**
- `dynGcd_ne_fail_genK` (`DynSpecK.lean:619`) needs `deg B < deg d`; the exp stage has `≤`. The K₀ form is absent. It is a small change, because the proof uses only a length bound.
- The Laurent remainder over the K₀ model (the port of `xI_rem_laurent:819`, with explicit roots as in `remK_mem_range_genR`, `TotalR.lean:280`) is absent.
- Present: `stageR_ne` and `read_data` (`K1/Residue.lean:176`, `:193`); `logs_ne_zero` (`TotalR:123`); `monic_dvd_cst` (`ModelK:348`); `readMonicK_isSome_of` (`TotalK:75`); `not_isLogDerivRadical_embK` (`S2b/Sound.lean:41`); `sd_denom_eq_X_pow` (`SpecialDenomSpec:49`, generic); `laurentEntryX_isSome_of_den` (`ExpStepSpec:1071`); `checkOkEK_eq` (`S2b/Total.lean:26`).

**(d) Estimate.**

| route | lines |
|---|---|
| generalize in place | 700–1,400 |
| K₀ copy | 1,150–2,000 |

Breakdown for the in-place route:

| piece | lines |
|---|---|
| restating the chain over `tp` | 350–700 |
| `≤` form of `dynGcd_ne_fail_genK` | 5–30 |
| Laurent remainder | 200–400 |
| assembly, fast-path logs, instantiation at `dynR` and `dyn` | 150–300 |

Risks:
- the Laurent remainder in the K₀ model with explicit roots (the main one);
- heartbeats;
- keeping pinned ADR 0039 statements as instances.

**Log-level `stage_ok` and `stage0_ok` on every regular tower.**
- For `dynR` (`dynOrc`) and for `dyn` (B-S7), instantiate `logStageK_ok_genR` as in `TotalK.lean:735-817`.
- Estimate: 60–150 lines.

## 2. The P11b totality chain (drivers never `none`)

The ℚ chain's top is `drvs_total` and `drvs_li_total` (`DrvsTotal.lean:153`, `:180`), for any correct oracle. `drvsK` (`P11b/Exec.lean:723`) is a re-typed copy. Its bodies differ from `drvs` only in four places: `baseParamWK` and `paramPrimXK` (through `weakNormWitGK ops`), `paramExpX0K`/`paramExpXK`, and `logDeriv3K`. `coreG`, `paramPrimX0`, `viaWeak`, `paramExpLI`, `liFromParamK` and `rdeFromParamK` are shared generic bodies.

**Generic, reused as is (no port):**
- `CoreChain` (492 lines);
- `QsCore` (158);
- `coreG_isSome` (`CoreSome.lean:417`; `[ToRat K]`, no lawfulness hypothesis);
- `CoreRounds`, `Rounds`, `SolveConst`;
- in `ParamTotal`: `viaWeak_isSome`, `liFront_back:152`, `intLimFrom_isSome:233`, `paramPrimX0_isSome:286`, `paramPrimX0_ansCheckG:339`;
- `coeffRows_sum` (`BaseTotal:36`);
- `stripG_ne_none` (`BaseDecided:252`);
- `ld_log_check` and `ld_exp_check` (`LogDeriv3Total:49`, `:67`).

**Not needed for totality (soundness, E2's):**
- `ExpLI` (`paramExpLI_spec`);
- `LiReduce`'s `liFront_spec`;
- `PrimLevel`.

**Needs a K₀ copy.** Every file below is stated over `Tower n`/`Lvl n` and ℚ's `drvs`/`expND`/`logDeriv3`.

| ℚ file (lines) | K₀ items needed | reason for a copy | lines |
|---|---|---|---|
| `BaseTotal` (136) | `baseParamXK_isSome`, `baseParamWK_isSome`, `weakNormWitGK_fst_ne_zero` (all absent) | over `Frac ℚ`; `boundBaseParamK` and `weakNormWitGK` (`Exec.lean:121-163`; `BaseLevelSpec:753` is about `weakNormWitG`) | 90–160 |
| `LogDeriv3Total` (178) | `logDeriv3K_ne_none`, the `yes`-spec, and **`lvlToRatK` lawful** (absent; `B1K.lean:35`; `stripG_ne_none` needs `ToRatLawful`) | `Tower` recursion | 140–280 |
| `ExpTotal` (221) | `expNDK_isSome`, `yesOk_of_correctK`, `sdStageK_isSome`, `bdStageK_isSome`, `expFrontK_back` | `expND`/`Tower`; K₀ facts exist (`K1/Front.lean:26`, `:61`, `:99`) | 150–280 |
| `ParamTotal` (exp half `:56-140`) | `paramExpX0K_isSome`, `paramExpXK_isSome`, `paramPrimXK_isSome` | `Tower`; `weakNormWitK`; model `embK` (`ModelK:35`), `hnc_of_regularK` (`K1/Spec:130`) | 120–220 |
| `ExpLevel:141` and `RunWAll:40` | `paramExpX0K_ansCheck`, `drvsK_param_check` | `Tower` | 60–120 |
| `DrvsTotal` (185) | `drvsK_total`, `param_checkedK`, `paramExpLIK_isSome`, `liFromParam_total` generalized | `Tower` induction | 150–280 |
| `RunWAll:93-168` | `rdeFromParamK_sol`, `_qs` and `_ne_err`, generalized in place (generic proofs); structural `sol` lemma for `liFromParamK` (from `LiFromParam.lean:21`, without its model hypothesis) | statements over `BelowP T` | 80–160 |

Subtotal: **790–1,500**. Risks: `lvlToRatK`'s lawfulness (from `lvlToConst_lawful`, `Reader.lean:88`, and `spanToRat_lawful`, `Int.lean:77`); the K₀ exp-level model in `expFrontK_back`; heartbeats.

**Dependency status:**
- N4 and `posIntRootsK` are proved (`Int.lean`; `PosIntRoots.lean:74`, `:86`, `:118`) but **not used** here (finding 1).
- `weakNormWitK` is defined (`OpsCore.lean:139`); it needs only the absent nonzero lemma.

## 3. LimitedIntegrate

**Log towers: done.** ADR 0039 proves `limitedIntegrateXK_ne_fail`, `_LI_ne_fail` and `_LI_sol_ok` (`Const/LIK.lean:228`, `:369`, `:376`), and `logTowerB_iff` (`ParamFront/Sound.lean:127`).

**Non-log towers.** `liNonLogOrcK` is total when the drivers' `li` is total (§2), `liFromParamK_total` holds, and the qs-empty lemma below holds. `LI_sol_ok` comes from the structural `sol` lemma (§2, last row).

**The qs-empty lemma ("away from cited questions").** If every K₀-log question is decided below `j`, the drivers' question lists are `[]`. This is the K₀ analogue of `DrvsQs.lean`'s `AllCited` (315 lines; `drvs_allCited:192`). It can be proved with QLog's generic `coreG_qsK`, `viaWeak_qsK` and `paramPrimX0_qsK` and the predicate "cited". The sites already return the `undecided` fact (`K1/Spec.lean:57`, `:73`, `:91`). It combines with `drvsK_k0log` (`K1/Drv.lean:256`).

Estimate:

| piece | lines |
|---|---|
| qs-empty lemma | 150–300 |
| LI glue | 60–120 |
| `rdeE` glue | 40–80 |
| **total** | **250–500** |

## 4. The run, then the joint induction

**The run.**
- `runXE_int_or_no_aux` with a level bound: 80–180 in place, or about 190 as a copy.
- The stated lemma of finding 3: 80–150.
- The ℚ model `runUW_total` (`RunWAll.lean:438`, about 130 lines) does not port as is. `runUW` has `undecided` and special-cases log and P11a towers (`Exec.lean:1090-1097`); `runXE` is uniform.

**The joint induction (`b1AtK_k0log`, `Draft.lean:241`).**
- The ℚ model is `integrateWith_qlog` and `b1At_qlog` (`QLog/Headline.lean:217`, `:263`, about 85 lines), with `b1Core_ne_undecided` (47 lines).
- It needs K₀ copies, because the types are `Tower`/`IntOut`/`b1Core`. Present over K₀:
  - `runXE_dynOrc_roots_nil` (`K1/RunRoots.lean:118`);
  - `runXE_no_of_soundE`, `notElemK_exit` and `integrateWithK_check` (`K1/B1Correct.lean:27`, `:63`, `:114`);
  - `b1BelowK_correct_of` and `b1FamK_correct` (`:198`, `:218`);
  - `b1AtK_eq` (`:136`);
  - `nthRootCK_sound` (`B1Spec:43`).
- Absent:

| item | lines |
|---|---|
| `b1TargetK_some_spec` | 120–250 |
| `b1CoreK_ne_undecided` | 60–120 |
| `integrateWithK_k0log` (`no` excluded by `hS`) | 60–120 |
| `b1AtK_k0log` | 50–100 |

Estimate, run plus induction: **450–920**. Risks:
- the level-bound bookkeeping;
- the `SoundE.{0}` universe;
- K₀ prefix regularity (no lemma found; probably avoidable by tower induction).

## 5. B-S7 `RunParamsE.dyn_total` (`Draft.lean:209`)

Assembly of the `TotalE` fields:

| field | source |
|---|---|
| `stage_ok` | the non-log sibling of `logStageK_dyn_ok` (§1) |
| `stage0_ok` | `logStageK0_dyn_ok` (`TotalK:768`) |
| `LI_ne_fail`, `LI_sol_ok` | `liDyn`: LIK on log towers, §3 with `combFamK = b1FamK` otherwise; `b1FamK_correct hS` gives correctness, `b1AtK_k0log` decides |
| `stageE_ok` | §1 with `DynLike.toR (dynLike_dyn lvlToConst_lawful)` |
| `rdeE_ok` | §2 and §3 |
| `check_ne_failed` | `checkTowerS_ne_failed` (`CheckSpanK:502`) |

Estimate: **120–250**.

## 6. Overall

| component | in place | with copies |
|---|---|---|
| exp stage + log-stage siblings | 760–1,550 | 1,210–2,150 |
| drivers (P11b chain) | 790–1,500 | 790–1,500 |
| LI and qs-empty lemma | 250–500 | 250–500 |
| run + joint induction | 450–920 | 450–920 |
| B-S7 | 120–250 | 120–250 |
| degenerate rows, guards, statement-check additions and perturbations | 200–400 | 200–400 |
| **total** | **2,570–5,120** | **3,020–5,720** |

This is consistent with the E1b-K2 note's 2,500–5,500 plus 300–700.

**Suggested split, each with its own checkpoint and trigger:**

| stage | content | checkpoint | trigger |
|---|---|---|---|
| **E1b-T1** | the exp stage for any `DynLikeR` (in place), plus the log-stage siblings | ~760 | 1,550 |
| **E1b-T2** | drivers, LI, qs-empty, level-bounded run lemma, and the stated "away from cited questions" lemma (drafted and signed off first) | ~1,200 | 2,350 |
| **E1b-T3** | `b1TargetK_some_spec`, `b1CoreK_ne_undecided`, `integrateWithK_k0log`, `b1AtK_k0log`, B-S7, statement checks | ~600 | 1,250 |

Alternatively, one stage: checkpoint ~2,600, trigger 5,100.

**Order of work.**
1. Prerequisites: `lvlToRatK` lawful, the `≤` form of `dynGcd`, `weakNormWitGK` nonzero.
2. The exp stage. This is the main risk, so it goes first, with a stop if restating it over `tp` in place breaks pinned ADR 0039 statements; in that case, fall back to a copy at about +450–600.
3. Log-stage siblings.
4. The driver chain, bottom up: base, `logDeriv3K`, exp front, `paramX`, `drvsK_total`.
5. The qs-empty lemma.
6. The level-bounded `runXE_int_or_no`.
7. `b1TargetK_some_spec`.
8. The joint induction.
9. B-S7.
10. Degenerate rows and the statement check.

## Unverified

- That nothing in the K₀ drivers needs weak-normalization completeness (finding 1). This is inferred from the ℚ proofs' structure; nothing was compiled.
- That the `η₀` lemmas generalize to `tp` with small proof changes. This is inferred from ℚ's PortA and from the occurrence counts.
- The exact signatures of `ld_log_check`/`ld_exp_check` and of the `logDeriv3_spec` yes-part. Only the first lines were read.
- That `solveSel_eq` needs no reader lawfulness. Inferred from its unconditional use at `RunWAll.lean:111`.
