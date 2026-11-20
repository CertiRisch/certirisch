import Risch.Const.StatementsK
import Risch.Const.LIK
import Risch.Const.CheckSpanK

/-!
# ADR 0039 M5: `Sound.stage_no` for the stage over `K₀` (the lead, 2026-11-19)

The log stage over `K₀` (`logStageK`) answers `no` only at its residue exit: Rothstein–Trager's
resultant, made monic, does not have constant coefficients (`logStageK_no_cond`; the fast path and
the tail answer only `ok`/`err`). The exit's soundness in a model is today's, from the condition
alone (`logStage_no_of_cond`, split out of `logStage_no`), applied in M1's model over `K₀` (the
embedding `embK` at `ρ.κ`, its constants by `MOK_log_noNewConstants` and `constantsAlgClosed_MOK`)
and transferred to every realization by `transfer_negativeK` (M2). The factor producers play no
part, so **every** `ofFP` parameter set satisfies `stage_no` (`RunParamsK.ofFP_stage_no`), and
`dyn`'s parameters with `limitedIntegrateXK` and `checkTowerS` satisfy `Sound`
(`RunParamsK.dyn_sound`): S10a then covers their `notElementary` answers over `K₀ ≠ ℚ` (§16.3's
condition for M5 to report them).
-/

namespace Risch.S2

universe u

open Risch Risch.Run CompPoly
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

omit [CharZero K₀] in
/-- **`logStageK` answers `no` only at its residue exit.** -/
theorem logStageK_no_cond {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K)
    (h : logStageK ι fp η₀ f = .no) :
    0 < (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2.natDegree ∧
    monicConstB (rtResultantM
      (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.1
      (Poly.polyDM (CPolynomial.C η₀)
        (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2)
      (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀) f.1).2.1).2.2) = false := by
  unfold logStageK at h
  dsimp only at h
  split_ifs at h with hc
  · exact hc
  · exfalso
    split at h
    · rename_i r hF
      unfold logStageFastK at hF
      split at hF
      · cases hF
      · split at hF
        · cases hF
        · cases hF; cases h
    · unfold logStageTailK at h
      split at h
      · cases h
      · split at h <;> cases h

/-- **`Sound.stage_no` for every `ofFP` parameter set** (whatever the factor producers and `LI`):
on a regular log level, the stage's `no` holds in every realization over `K₀`. -/
theorem RunParamsK.ofFP_stage_no (fp0 : FactorProducer K₀ K₀)
    (fp : (n : ℕ) → FactorProducer K₀ (LvlK K₀ n))
    (LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
    {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (_ : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu)))
    (hs : (RunParamsK.ofFP fp0 fp LI).stage T u f = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK (T.snoc (.log u hu)) C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  have hs' : logStageK (LvlK.cst n) (fp n) (T.D u / u) f = .no := by
    simp only [RunParamsK.ofFP] at hs; exact hs
  obtain ⟨hd0, hm⟩ := logStageK_no_cond _ _ _ _ hs'
  apply transfer_negativeK hreg ρ f
  let _ : Differential (MO C n) := ⟨MDK C ρ.κ T⟩
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  exact logStage_no_of_cond (embK C ρ.κ n) (embK_D C ρ.κ T) (T.D u / u)
    (MOK_log_noNewConstants C ρ.κ hreg) (constantsAlgClosed_MOK C ρ.κ hreg.of_snoc)
    (constantsAlgClosed_MOK C ρ.κ hreg) f hd0 hm

/-- **`dyn`'s parameters are sound** (`Sound`, all four fields): the stage (`ofFP_stage_no`),
`limitedIntegrateXK`'s `no` (M2) and `checkTowerS`'s answers (M2). So S10a covers every answer of
`rischK₀` with them, `notElementary` included, over any `ConstSpan` field `K₀` with a `ToConst`
reader. -/
theorem RunParamsK.dyn_sound [ConstSpan K₀] [∀ n, ToConst K₀ (LvlK K₀ n)] :
    RunParamsK.Sound.{u}
      (RunParamsK.ofFP (FactorProducer.dyn0 K₀) (fun n => FactorProducer.dyn K₀ (LvlK K₀ n))
        (fun T lc w => limitedIntegrateXK T lc w)) checkTowerS :=
  ⟨fun T u hu f hT hreg hs C L _ _ _ _ _ _ ρ =>
      RunParamsK.ofFP_stage_no _ _ _ T u hu f hT hreg hs C L ρ,
    fun T lc w hT hreg hl C L _ _ _ _ _ _ ρ => limitedIntegrateXK_LI_no T lc w hT hreg hl C L ρ,
    fun T w hc => checkTowerS_relation T w hc,
    fun T hc => checkTowerS_regular T hc⟩

end Risch.S2
