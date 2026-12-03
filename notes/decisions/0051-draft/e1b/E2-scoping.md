# E2 scoping report (read-only sub-agent, 2026-12-03; copied verbatim)

**E2 scoping report: `hS`, `dyn_agree`, B-S6 `dyn_sound` (read-only)**

I changed no files in any checkout. I worked in `~/scratch/wt-e1b` (branch `s2b-e1bii`, HEAD `eba19ed3`) and read files with cat, grep and sed. I compiled three probes under `~/scratch/e2-scope/` with `lake env lean` from `wt-e1b`, under `systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 nice -n 19`. All three ran clean:
- `Walk.lean` / `Walk2.lean`: a dependency walk over every constant reachable from `drvs_spec` and `rdeFromParam_spec`. For each `Risch` theorem it records whether its type mentions `Tower`, `Lvl`, `MO`, `MD`, `emb`, `ElemOracleFam`, `OracleCorrectAll`, `PLDQ.Holds`, `drvs`, `BelowSpec` or `IsRegularTower`, and its line count from the declaration ranges.
- `Agree.lean`: the checks on `dyn_agree` and on `dyn`'s components, listed in §1.

Line estimates are raw new lines. They are unverified until the code compiles.

## Summary

- **Overall: about 2,450–4,350 raw new lines.**
- **No `SoundE` field looks false as stated** for `dynOrc` with a correct oracle, nor for `dyn`. Each one has a proof route.
- **`dyn_agree` is essentially done.** The 4-line v3.4 proof compiles unchanged with the finder `F`.
- **`dyn_sound.{u}` follows cheaply** from a universe-polymorphic `dynOrc` soundness theorem.
- **The bulk is the `K₀` drivers' soundness.** P11b's polynomial core, LimitedIntegrateReduce and front-end algebra are already generic over a model map `φ` and are reused as they are. What needs porting is the tower-stated wrapper layer: about 1,700 ℚ lines in `P11b/Spec` and about 400 in `Exp/Spec`. On top of that come N4 (the weak normalizer's completeness over `K₀`) and descent from the model to the level over `K₀`.

## 1. The `SoundE` fields, and how `dyn` reduces to `dynOrc`

The fields are at `Risch/S2b/Run.lean:149`; `dynOrc` is at `Risch/S2b/B1K.lean:76` and `dyn` at `Risch/S2b/DynK.lean:54`.

**What the probe checked (`Agree.lean`):**
- `(dyn F).LI = (dynOrc F (combFamK F)).LI` by `rfl`.
- `(dyn F).rdeE = (dynOrc F (combFamK F)).rdeE` by `rfl`.
- `liDyn F = liDynOrcK (combFamK F)` by `rfl`.

**Where `dyn` differs from `dynOrc`:**
- `stage` is `PD`'s, i.e. `ofFP dyn0/dyn` (`Risch/ParamFront/Run.lean:58`). `dynOrc`'s is `ofFP (dynR F)`.
- `stageE` uses the producer `FactorProducer.dyn`, while `dynOrc` uses `dynR F`.

So the `stage_no` and `stageE_no` lemmas must be generic in the factor producer. They can be: the `no` exits do not involve the producer.

| field | route | ℚ source | in place or copy | status | raw |
|---|---|---|---|---|---|
| `stage_no` | sibling of `RunParamsK.ofFP_stage_no` (`Risch/Const/StageNoK.lean:60`) without its unused `IsLogTower` argument (bound as `_`, line 65); any `fp`, so it covers both `dyn` and `dynOrc` | — | copy (the pinned text stays) | trivial | 20–40 |
| `LI_no`, log towers | `logTowerB_iff`, then `limitedIntegrateXK_LI_no` (`Risch/Const/LIK.lean:362`) | — | — | exists | (in E2-e) |
| `LI_no`, off log towers | `liNonLogOrcK` returns `no` only for `some (.no, [])` (`Risch/S2b/LiNonLog.lean:25`). Needs the `K₀` `drvs_li_spec`, then `LI_no_transfer` (`Risch/Const/OfQSoundK.lean:49`) | `Risch/P11b/Spec/Drvs.lean` | copy (§2) | **the bulk** | §2 |
| `stageE_no` | `expLogStageK`'s `no` condition is literally today's (`Risch/S2b/ExpStageK.lean:59`). Steps: (a) a new `expLogStageK_no_cond`, about 25 lines, like `logStageK_no_cond` (`StageNoK.lean:30`); (b) split today's `expLogStage_no_gen` (`Risch/Exp/Spec/ExpStepSpec.lean:1244`) into an `_of_cond` form in place (its body after line 1250 is generic in `φ`); (c) a `K₀` copy of the tower wrapper `expLogStage_no` (`:1298`, 35 lines) using `MOK_constants` (`Risch/Const/ModelK.lean:213`), `constantsAlgClosed_MOK` (`:270`), `MDK_exp_t` (`Risch/S2b/Sound.lean:31`) and `transfer_negativeK` (`Risch/Const/UniqK.lean:279`) | ExpStepSpec | split in place, plus a copied wrapper | moderate | 80–150 |
| `rdeE_no` | `rdeFromParamK` answers `.no` only when `qs = []` (`Risch/P11b/Exec.lean:1050`). Needs the `K₀` `rdeFromParam_spec`, then `rde_no_transfer` (`Risch/S2b/OfQSound.lean:58`, already generic in `K₀`) | `Risch/P11b/Spec/RdeFromParam.lean:28` | §2 | **the bulk** | §2 |
| `check_relation`, `check_regular` | `checkTowerS_relation` / `checkTowerS_regular` (`Risch/Const/CheckSpanK.lean:515, 520`) | — | — | exist | 5 |

**Universe.** E2 should prove a universe-polymorphic core, `RunParamsE.dynOrc_sound F orc (hc : OracleCorrectAllK orc) : (dynOrc F orc).SoundE.{u} checkTowerS`. Then:
- `hS` is the core at `.{0}`.
- **`dyn_sound.{u}`:** take `hc := b1FamK_correct F hS` (`Risch/S2b/K1/B1Correct.lean:218`; it needs no `F.Complete`). Use the core at `.{u}` and `orc = combFamK F` for `LI_no` and `rdeE_no`, and the producer-generic lemmas for `stage_no` and `stageE_no`. About 30–60 lines.
- There is no circularity: `b1FamK_correct` uses `hS` only at `b1BelowK` oracles, which are correct (`B1Correct.lean:237–240`).
- ℚ's model specs are already universe-polymorphic (`C : Type u`).

**`dyn_agree`.** The v3.4 proof (`notes/decisions/0051-draft/v3.4/Draft.lean:540–544`) compiles verbatim as `dyn_agree_probe` with `F`. About 5–10 lines.

## 2. The drivers' soundness, bottom-up

The walk's footprint has three parts:
- **Generic, nothing to port:** these files have no tower-typed theorem in the walk; they are generic over `K`, a map `φ` and a predicate `Good`. They are `CoreChain`, `CoreRounds`, `CoreFinal`, `CoreAgree`, `Rounds`, `NoCancel1`, `HOrder`, `ExpExec`, `ExpFront`, `PrimFront`, `LiReduce`, `SolveConst`, `Weak`, `OrdT` and `NormalDenomParam` in `P11b/Spec`, plus `OracleC`, `LogLevelSpec`, `SpecialDenomSpec` and `BoundSpec` in `Exp/Spec`. For example, `coreG_spans` (`Risch/P11b/Spec/CoreChain.lean:338`) takes `φ`, `hD` and `Good`. `OracleC`'s `stripG_not` and `stripG_of_logDeriv` (`:670`, `:767`) need only `ToRatLawful`, which `lvlToRatK_lawful` provides (`Risch/S2b/K1/BaseTotal.lean:268`).
- **Tower-typed in `P11b/Spec`, about 1,711 lines** in the measured theorems: `BaseLevel.belowBase_spec` 101, `Drvs` 59, `ElemDescent` 102, `ExpFrontExec` 480 (most of it already has `K₀` copies), `ExpLI` 60, `ExpLevel` 184, `LiFromParam` 117, `LogDeriv3Spec` 111, `OracleM` 99, `PrimLevel` 293, `Questions` 9, `RdeFromParam` 96.
- **Tower-typed in `Exp/Spec`, about 380 lines:** `BaseChange` 245, `OracleNo` 114, `WeakNormTotal` 20, `OracleAB` 2. In addition, `WeakNormTotal`'s generic part, about 855 lines, is typed with `r₀ : Poly ℚ`.

`Drv`, `drvsK`, `paramExpXK` and `logDeriv3K` are written separately for `K₀` (`Exec.lean:678–745`); they are pinned to ℚ only for `ExpOps.ofQ` and today's instances (`drvsK_ofQ`, `Risch/S2b/ExecPins.lean:153`). `drvsOrcK` uses `ExpOps.span`, `lvlToRatK` and `genFastRes`. So the tower-stated ℚ lemmas cannot be reused through a pin; they need `K₀` copies, as E1b-T2 did for totality. `FastResultant` is a lawful class (`res_eq`, `Risch/Run/FastResultant.lean:32`), so the change of instance is harmless for soundness.

| component | ℚ proof (location, measured lines) | in place or copy, and why | missing dependencies | raw |
|---|---|---|---|---|
| **Model statement layer:** `PLDQ.HoldsK`, `BelowSpecK`, `LiSpecK`, `LdSpecK` | `PLDQ.Holds` is stated for `Tower` only (`Risch/Run/Question.lean:130`); `BelowSpec` (`Risch/P11b/Spec/ExpLevel.lean:29`) and `LiSpec` (`PrimLevel.lean`) use `MD`/`emb` | new defs over `TowerK` with `MDK C κ`/`embK` (`TowerK.prefix` exists, `Question.lean:28`). Generalizing `Holds` itself would touch signed P11b statements, so I do not recommend it | — | 40–80 |
| **Descent to the level** (oracle `no` into the model): `homog_descent`, `isExpLogDerivElt_emb_iff`, `inR_of_sol`, `sum_functional_eq_zero` and the `Rep`/`InR` helpers | `ElemDescent.lean:22,101` (102); `BaseChange.lean:118,188` (~245) | copy: stated over `Tower`, with a ℚ-linear functional `C → ℚ` and a ℚ-basis `lvlBasis`. Over `K₀` the functional is `K₀`-linear (`C` a `K₀`-module through `κ`) and the basis is a `K₀`-basis. `linearIndependent_constantsK`, `embK_gen` and `adjoin_le_spanK` exist (`Risch/Const/ModelK.lean:126,173,190`) | none blocking | 250–450 |
| **OracleM `K₀`:** `answer_m`, `sdStage_m`, `bdStage_m` | `Risch/P11b/Spec/OracleM.lean:28,61,86` (99) | copy (over `ElemOracleFam`/`OracleCorrectAll`) | the descent above; `not_radical_of_regular_expK` exists (`Risch/S2b/K1/Spec.lean:154`) | 100–150 |
| **Weak normalizer and N4** | `good_and_check` (`Risch/Exp/Spec/WeakNormTotal.lean:320`), `Good` (`:302`), `Good.eval_zero` (`:550`), `weakNorm_total_gen` (`:807`), with `r₀ : Poly ℚ`, `readMonic` and `nsOf`; `wn_model_param`/`wn_model_log` (`ExpLevel.lean:76`, `PrimLevel.lean:55`) via `WeakNormEvX.check_map` (`Risch/Exp/PolyStages.lean:283`) | **in place:** restate for `weakNormWitGK ops` (`Risch/S2b/OpsCore.lean:127`) under hypotheses that `ops` is lawful. ℚ's statement becomes an instance through `weakNormWitGK_ofQ` (`Risch/S2b/WeakNormK.lean:43`) and `ExpOps.ofQ_lawful` (`Risch/S2b/PosIntRoots.lean:130`). `hsome` becomes `ToConstLawful` plus `readMonicK_spec`/`readMonicK_isSome_of` (`Risch/Const/TotalK.lean:32,77`). New: a `WeakNormEvXG.check_map` with `κ`, using `NoPosIntRootEvK.sound` (`Risch/S2b/Int.lean:422`), and `K₀` `wn_model_*` | **`posIntRootsK_complete` is proved** (`PosIntRoots.lean:86`, needs `r₀(0) ≠ 0`), and so is `ExpOps.span_lawful` (`:118`). **Not proved, not drafted:** the signed stated lemma `weakNormEvForGK_r0_eval_zero`; its text is only in the ADR (`notes/decisions/0051-s2b-exp-over-K0.md:3321`), not in `Risch/`, the draft or `Test/S2bStatements.lean`. ℚ's proof idea is `Good.eval_zero` | 400–820 |
| **Base:** `belowBaseK` spec | `belowBase_spec` (`Risch/P11b/Spec/BaseLevel.lean:460`, 101); `baseParamX_spans` (`:221`, typed `Frac ℚ`) | `baseParamX_spans` in place over `Frac K₀` (`baseParamXK_ofQ` is `rfl`, `ExecPins.lean:28`); the bound through the reader (`boundBaseParamK`); `belowBase_spec` copied. Base LI: `limitedIntegrateXK_no`/`_sol` exist (`Risch/Const/LIK.lean:237,301`) | N4 at the base | 200–400 |
| **`logDeriv3K`** | `logDeriv3_spec` (`Risch/P11b/Spec/LogDeriv3Spec.lean:21`, 111); `logDerivO_base_not`/`_yes` (`OracleNo`, 36) | copy | `logDeriv3K_yes` exists (`BaseTotal.lean:133`); oracle transfer via OracleM | 150–250 |
| **Exp front end** (special denominator, degree bound) | `expND_fwd` 106, `expSD_fwd` 97, `expFront_spec` 151, `bdStage_ge` 11 (`Risch/P11b/Spec/ExpFrontExec.lean:70,286,417,228`) | copy. `K₀` copies already exist for `expNDK_eq_some`, `pm_hExecK`, `expNDK_facts`, `expBDK_fields`, `pm_mulXzK` (`Risch/S2b/K1/Front.lean`) and for `sdStageK_le`, `expFrontK_back` (`ExpParamTotal.lean:25,112`) | — | 350–500 |
| **Exp level:** `paramExpXK` spec | `paramExpX_spec` 81, `paramExpX0_spans` 49, `MD_exp_eq` 8 (`ExpLevel.lean:164,91,59`) | copy. `paramExpX0K_ansCheck` exists (`ExpParamTotal.lean:273`) | N4 (`wn_model_param`) | 150–260 |
| **Core chain** | `CoreChain`, `CoreRounds`, `CoreFinal`, `Rounds`, `NoCancel1` | generic: reused with `φ = embK C κ n` | — | 0 (inside the level costs) |
| **Prim level:** `paramPrimXK` spec | `paramPrimX_spec'` 97, `intLimFrom_correct` 69, `paramPrimX0_spans` 50, `ldAns_correct` 22, `coreG_ansCheck_prim` 15 (`PrimLevel.lean:251,81,182,159,233`) | copy. `intLimFrom`'s `none` branch (`Exec.lean:415–420`) now meets constants in `K₀ ∖ ℚ`. Its `no` stays sound by uniqueness of `c`, because `Du/u` is not a derivative in the model (`MOK_log_not_deriv`, `Risch/Const/RunNoK.lean:50`) and the reader reads every rational. The ℚ proof's `hreg' c` step (`PrimLevel.lean:98`) is replaced by that argument | N4 (`wn_model_log`) | 250–400 |
| **LimitedIntegrateReduce, `paramExpLI`** | `LiReduce.lean` (386, generic); `paramExpLI_spec` 60 (`Risch/P11b/Spec/ExpLI.lean:26`) | generic, plus a copied wrapper | — | 60–100 |
| **`liFromParamK`, `rdeFromParamK`** | `liFromParam_spec` 117 (`LiFromParam.lean:21`), `rdeFromParam_spec` 96 (`RdeFromParam.lean:28`) | copy. Alternatively, in place as a spec generic in `(K, φ, Good)`, with ℚ as an instance: about the same lines and no duplication. The proofs use only `emb`'s map and derivation laws plus `BelowSpec` | — | 160–230 |
| **`drvsK_spec`**, the induction (S1 and S6 together) | `drvs_spec` 35, `liX_spec` 11, `drvs_li_exp_eq` 13 (`Drvs.lean:46`) | copy; `logTowerB_iff` replaces `isLogB_iff` | all the rows above | 80–150 |

**The weak normalizer and N4 (confirmed from the code).**
- **Soundness uses the normalizer's completeness.** ℚ's `wn_model_param` and `wn_model_log` get "weakly normalized in the model" from `weakNorm_total_*`, the completeness check.
- **Its `q` is not checked.** `viaWeak` takes the normalizer's `q` and then normalizes (`Exec.lean:657–660`). A spanning claim, i.e. a sound `no`, therefore needs N4 over `K₀`: `posIntRootsK_complete`, which is proved, plus the unproved `r₀(0) ≠ 0` lemma. This matches the ADR's N4 correction (`notes/decisions/0051-s2b-exp-over-K0.md:4374–4378`).
- **The reader's completeness matters only here.** The walk finds `hsome` ("every constant reads as a rational") only in `WeakNormTotal`. Everywhere else the reader needs `ToRatLawful`, i.e. sound and complete on ℚ, which `lvlToRatK` meets.

## 3. Things that look wrong, or that need the lead

1. **None false as stated.** I checked each field's quantifiers: arbitrary `w` in `LI_no`, the call shape `i·Db` in `rdeE_no`, regularity only. The ℚ specs hold at the same generality (`drvs_li_spec` for all `f, w`; `BelowSpec` for any `f`). The one change in reasoning is `intLimFrom`'s `none` branch (§2, prim level), and it is sound.
2. **The signed N4 lemma `weakNormEvForGK_r0_eval_zero` is unproved and drafted nowhere** (ADR line 3321; line 3460 says its estimate waits for E1). Since E1b-T2, its stated use (B-S7's `rdeE_ok`) is wrong: it serves E2's soundness. It should move into the E2 draft and the statement check. I believe it is true, by ℚ's `Good.eval_zero` argument; this is unverified.
3. **New statement for sign-off.** E2 needs a signed theorem discharging `hS`, e.g. `RunParamsE.dynOrc_sound` (universe-polymorphic). Proposed degenerate rows:
   - the `undecided` oracle, which is correct, as a non-vacuity and honest control;
   - an incorrect oracle that answers `.no` falsely, to show `hc` is needed;
   - `f = 0`;
   - the base level.

## 4. Overall estimate and proposed stages

**Total: about 2,450–4,350 raw new lines.** The ℚ tower-typed footprint is about 2,900 lines including the weak normalizer and the base. On precedent, copies run about 0.9–1.4× of that. E1b-T2's driver copies came to 1,519 lines against an estimate of 1,040–2,000.

| stage | content | raw | checkpoint | trigger |
|---|---|---|---|---|
| **E2-0** | draft `dynOrc_sound` (`hS`'s discharge) with its degenerate rows; move `weakNormEvForGK_r0_eval_zero` into the draft; sign-off | 40–80 | — | — |
| **E2-a** | `stage_no` sibling; `stageE_no` (`expLogStageK_no_cond`, the in-place split, the `MOK` wrapper); `dyn_agree`; `HoldsK`/`BelowSpecK`/`LiSpecK`/`LdSpecK` | 200–350 | ~200 | 350 |
| **E2-b** | descent over `K₀` (the BaseChange and ElemDescent copies) and OracleM `K₀` | 350–600 | ~350 | 600 |
| **E2-c** | N4: the signed `r₀` lemma, the weak normalizer's completeness over `ops` in place, `check_map` with `κ`, `wn_model_*` at base, log and exp levels | 400–820 | ~400 | 820 |
| **E2-d1** | base (`belowBaseK` spec), `logDeriv3K`, prim level, `liFromParamK`/`rdeFromParamK` | 760–1,280 | ~760 | 1,280 |
| **E2-d2** | exp front end, exp level, `paramExpLI`, the `drvsK_spec` induction | 640–1,010 | ~640 | 1,010 |
| **E2-e** | assemble `dynOrc_sound` (`LI_no` off log towers, `rdeE_no`), B-S6 `dyn_sound`, statement checks (pins, perturbations dropping `hc`), lemma-map row, degenerate rows | 150–300 | ~150 | 300 |

**Order.** E2-0, then E2-a: it validates the assembly shape and closes `dyn_agree`. Then E2-c, because N4 is the one unproved signed dependency and the largest semantic risk. Then E2-b, then E2-d1 and E2-d2 bottom-up (base, `logDeriv3K`, prim level, LI/RDE wrappers, exp front end, exp level, induction), then E2-e. E2-b and E2-c are independent and can swap.

**Stop conditions:**
- any `SoundE` field needs a hypothesis not in `hS`'s signed text, such as `F.Complete` or `DecidesBelowK`;
- any proof needs a pin of `drvsOrcK` against `drvs`;
- an in-place generalization changes a pinned or signed statement (P11b statements v4, the ADR 0039/0059/S2b checks): fall back to a copy, and stop if that passes the trigger;
- descent over `K₀` needs more than regularity (`IsRegularTowerK`);
- `weakNormEvForGK_r0_eval_zero` is false as signed;
- any `no` turns out to be sound only if every constant reads as a rational; that would be a soundness bug in the `K₀` drivers.

**Unverified:** every line estimate; the exact reuse of the generic `Exp/Spec` and `P11b/Spec` lemmas at `K = LvlK K₀ n` (their signatures are generic, but instantiation was not compiled); and the truth of the `r₀` lemma.
