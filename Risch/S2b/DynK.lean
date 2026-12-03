import Risch.S2b.K1.Joint
import Risch.S2b.ExpTotalK
import Risch.Const.CheckSpanK
import Risch.Roots.FQ.Complete

/-!
# ADR 0051 (S2b), stage E1b-T3: the `K₀` instance `RunParamsE.dyn` and its totality (B-S7)

Moved verbatim from `notes/decisions/0051-draft/e1b/Draft.lean` (signed off by the lead,
2026-12-02):
* Part 2's amended definitions (decision 2, with the finder): `liNonLogK` (B-D8a), `liDyn` (B-D8b),
  `rdeDynK` (B-D8d), `RunParamsE.dyn` (B-D8);
* Part 3's B-S7 `RunParamsE.dyn_total` and `RunParamsE.dyn_total_FQ`, now proved.

`dyn_total` assembles `TotalE`: the log stages from E1b-T1 (`logStageK_dyn_ok_reg`,
`logStageK0_dyn_ok`), the exp stage from E1b-T1 (`expLogStageK_dyn_ok`), LimitedIntegrate and the
coefficient RDE from E1b-T2 (`liDynOrcK_ne_fail`, `liDynOrcK_sol_ok`, `rdeDynOrcK_ok`) with the oracle
`combFamK F = b1FamK F`, correct by `b1FamK_correct` (on `hS`) and deciding at every level by
`b1AtK_k0log` (E1b-T3), and the tower check from `checkTowerS_ne_failed`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

/-! ## Draft Part 2: the amended definitions -/

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **B-D8a (amended, decision 2). Limited integration on a non-log tower over `K₀`.** -/
def liNonLogK (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  liNonLogOrcK (ExpOps.span K₀ K₀ (RingHom.id K₀)) (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n))
    (fun T lc w => limitedIntegrateXK T lc w) (combFamK F) T lc w

/-- **B-D8b (amended).** `dyn`'s limited integration. -/
def liDyn (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (lc w : LvlK K₀ n) : LIAnswer (LvlK K₀ n) :=
  if Risch.PF.logTowerB T then limitedIntegrateXK T lc w else liNonLogK F T lc w

/-- **B-D8d (amended, decision 2). The coefficient RDE over `K₀`.** -/
def rdeDynK (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (b fc g : LvlK K₀ n) : RdeAnsK (LvlK K₀ n) :=
  rdeDynOrcK (combFamK F) T b fc g

/-- **B-D8 (amended, decision 2). The `K₀` instance:** ADR 0044's `PD` on log components (so
`dyn_agree` keeps its signed text), `liDyn` for limited integration, the exp stage with `dyn`'s
producer (decision (B): only B1's internal runs use `dynR`), `rdeDynK` with the finder. -/
def RunParamsE.dyn (F : RootFinder K₀) : RunParamsE K₀ where
  stage0 := (Risch.PF.PD : RunParamsK K₀).stage0
  stage := (Risch.PF.PD : RunParamsK K₀).stage
  LI := liDyn F
  stageE T b f :=
    letI : Differential (LvlK K₀ _) := ⟨T.D⟩
    expLogStageK (LvlK.cst _) (FactorProducer.dyn K₀ (LvlK K₀ _)) (T.D b) f
  rdeE T b fc g := rdeDynK F T b fc g

/-! ## Draft Part 3: B-S7 -/

/-- **B-S7 (amended, decision 2; `hS` by decision (a), 2026-12-02). `dyn` is total**, for a complete
finder, given that the run with a correct oracle is sound (`hS`, discharged by E2's B-S6). -/
theorem RunParamsE.dyn_total (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn F).TotalE checkTowerS := by
  have hc : OracleCorrectAllK (combFamK F) := b1FamK_correct F hS
  have hdec : ∀ j, DecidesBelowK (combFamK F) j := fun _ _ _ T' hreg' b α hα =>
    b1AtK_k0log F hF hS T' hreg' b α hα
  have hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) := lvlToConst_lawful
  exact
    { stage_ok := fun T u hu f hreg => logStageK_dyn_ok_reg hlaw T u hu f hreg
      stage0_ok := fun f => logStageK0_dyn_ok f
      LI_ne_fail := fun T u hu lc hreg =>
        liDynOrcK_ne_fail (combFamK F) hc _ (hdec _) (Nat.lt_succ_self _) T u hu hreg lc _
      LI_sol_ok := fun T u hu p b c hreg h =>
        liDynOrcK_sol_ok (combFamK F) hc _ (hdec _) (Nat.lt_succ_self _) T u hu hreg p b c h
      stageE_ok := fun T b f hreg => expLogStageK_dyn_ok hlaw T b f hreg
      rdeE_ok := fun T b i g _ hreg =>
        rdeDynOrcK_ok (combFamK F) hc _ (hdec _) (Nat.lt_succ_self _) T b i g hreg
      check_ne_failed := fun T => checkTowerS_ne_failed T }

/-- **B-S7 at `FQ k`:** with the finder of a lawful representative (ADR 0059 R-S14). -/
theorem RunParamsE.dyn_total_FQ {k : ℕ} (rep : Risch.TB.FQRep)
    (hrep : RepLawful rep)
    (hS : ∀ orc : ElemOracleFamK (Risch.FF.FQ k), OracleCorrectAllK orc →
      (RunParamsE.dynOrc (rootFinderFQ rep) orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn (rootFinderFQ (k := k) rep)).TotalE checkTowerS :=
  RunParamsE.dyn_total _ (rootFinderFQ_complete rep hrep) hS

/-- **`dyn_agree` (restated, review M-3): for every finder**, `dyn` agrees with ADR 0044's `PD` on
log towers (on a log tower `liDyn F` is `limitedIntegrateXK`). -/
theorem dyn_agree (F : RootFinder K₀) : AgreeOnLog (RunParamsE.dyn F) (Risch.PF.PD : RunParamsK K₀) := by
  refine ⟨rfl, fun T hT => ⟨fun _ _ => rfl, fun lc w => ?_⟩⟩
  show liDyn F T lc w = limitedIntegrateXK T lc w
  unfold liDyn
  rw [ite_eq_left_iff.mpr (fun h => absurd ((Risch.PF.logTowerB_iff T).mpr hT) h)]

end Risch.S2b.E1b
