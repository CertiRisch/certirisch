import Risch.Const.StageNoK
import Risch.S2b.Sound
import Risch.S2b.ExpStageK
import Risch.Exp.Spec.ExpStepSpec
import Risch.S2b.DynK

/-!
# ADR 0051 (S2b), stage E2-a: the stages' `no` on every regular tower, any factor producer

`SoundE.stage_no` and `SoundE.stageE_no` for both `RunParamsE.dyn F` (producer `dyn`) and
`RunParamsE.dynOrc F orc` (producer `dynR F`): the stages answer `no` only at their residue exits,
which do not involve the factor producer.

* `RunParamsK.ofFP_stage_no_reg`: `RunParamsK.ofFP_stage_no` (`Const/StageNoK`, pinned, unchanged)
  without its unused `IsLogTower` argument.
* `expLogStageK_no_cond`: `expLogStageK` answers `no` only at its residue exit (as
  `logStageK_no_cond`).
* `expLogStageK_no_model`: that exit is sound in the model over `K₀` (a copy of
  `Risch.Exp.expLogStage_no`, with `MOK_constants`, `constantsAlgClosed_MOK`, `MDK`, `embK`), from
  `Risch.Exp.expLogStage_no_of_cond` (split out of `expLogStage_no_gen` in place).
* `expLogStageK_stageE_no`: transferred to every realization (`transfer_negativeK`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.Run Risch.Exp Polynomial CompPoly
open scoped Differential

universe u

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **`Sound.stage_no` for every `ofFP` parameter set on every regular tower**
(`RunParamsK.ofFP_stage_no` without its unused `IsLogTower` argument). -/
theorem RunParamsK.ofFP_stage_no_reg (fp0 : FactorProducer K₀ K₀)
    (fp : (n : ℕ) → FactorProducer K₀ (LvlK K₀ n))
    (LI : {n : ℕ} → (T : TowerK K₀ n) → LvlK K₀ n → LvlK K₀ n → LIAnswer (LvlK K₀ n))
    {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.log u hu)))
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

omit [CharZero K₀] in
/-- **`expLogStageK` answers `no` only at its residue exit** (`logStageK_no_cond` for the exp
stage; the producers play no part). -/
theorem expLogStageK_no_cond {K : Type} [Field K] [DecidableEq K] [CharZero K] [Differential K]
    (ι : K₀ →+* K) (fp : FactorProducer K₀ K) (η₀ : K) (f : Frac K)
    (h : expLogStageK ι fp η₀ f = .no) :
    0 < (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀ * CPolynomial.X) f.1).2.1).2.2.natDegree ∧
    monicConstB (rtResultantM
      (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀ * CPolynomial.X) f.1).2.1).2.1
      (Poly.polyDM (CPolynomial.C η₀ * CPolynomial.X)
        (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀ * CPolynomial.X) f.1).2.1).2.2)
      (residueInputsX (RatFn.hermiteReduceM (CPolynomial.C η₀ * CPolynomial.X) f.1).2.1).2.2) =
      false := by
  have htail : ∀ v₀ lr (r : ExpResC K₀ K), expLogTailK ι η₀ f v₀ lr = some r → r ≠ .no := by
    intro v₀ lr r hr
    unfold expLogTailK at hr
    split at hr
    · cases hr
    · split at hr
      · cases hr
      · cases hr; exact fun h => nomatch h
  unfold expLogStageK at h
  dsimp only at h
  split_ifs at h with hc
  · exact hc
  · exfalso
    split at h
    · rename_i r hr; exact htail _ _ _ hr h
    · split at h
      · rename_i r hr; exact htail _ _ _ hr h
      · cases h

/-- **The exp stage's residue exit is sound in the model over `K₀`** (`Risch.Exp.expLogStage_no`
with `MO_constants ↦ MOK_constants`, `MD ↦ MDK`, `emb ↦ embK`). -/
theorem expLogStageK_no_model {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (hreg' : IsRegularTowerK (T.snoc (.exp b))) (f : LvlK K₀ (n + 1)) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) (fp : FactorProducer K₀ (LvlK K₀ n))
    (h : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      expLogStageK (LvlK.cst n) fp (T.D b) f) = .no) :
    letI : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
    ¬ HasElementaryIntegralAnyConstants (MO C (n + 1)) (embK C κ (n + 1) f) := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  let _ : Differential (MO C n) := ⟨MDK C κ T⟩
  let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
  obtain ⟨hd0, hm⟩ := expLogStageK_no_cond _ _ _ _ h
  have : CharZero (MO C n) := charZero_of_injective_algebraMap (algebraMap C (MO C n)).injective
  have : CharZero (MO C (n + 1)) :=
    charZero_of_injective_algebraMap (algebraMap C (MO C (n + 1))).injective
  set η : (MO C n)[X] := Polynomial.C (embK C κ n (T.D b)) * X with hη
  have hDeq : ∀ x : MO C (n + 1), MDK C κ (T.snoc (.exp b)) x =
      monomialDerivation (algebraMap (MO C n)[X] (RatFunc (MO C n)) η) x := fun x => by
    change monomialDerivation (RatFunc.C (embK C κ n (T.D b)) * RatFunc.X) x = _
    rw [hη, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hnc : ModelNoNewConstants η := fun y hy => by
    obtain ⟨γ, hγ⟩ := MOK_constants C κ (T.snoc (.exp b)) hreg' y ((hDeq y).trans hy)
    exact ⟨algC C n γ, by rw [← hγ, algebraMap_MO]; rfl⟩
  let e : MO C (n + 1) ≃+* MonomialExt (MO C n) η := RingEquiv.refl (RatFunc (MO C n))
  have he : ∀ x, e (x′) = (e x)′ := hDeq
  intro hint
  have h2 := (hasElementaryIntegralAnyConstants_congr e he
    (constantsAlgClosed_MOK C κ hreg') _).mp hint
  exact expLogStage_no_of_cond (embK C κ n) (fun x => embK_D C κ T x) (T.D b) hnc
    (constantsAlgClosed_MOK C κ hreg'.of_snoc) f hd0 hm h2

/-- **`SoundE.stageE_no` for the exp stage with any factor producer:** on a regular exp level, the
stage's `no` holds in every realization over `K₀` (covers `dyn`'s `FactorProducer.dyn` and
`dynOrc`'s `dynR F`). -/
theorem expLogStageK_stageE_no (fp : (n : ℕ) → FactorProducer K₀ (LvlK K₀ n)) {n : ℕ}
    (T : TowerK K₀ n) (b : LvlK K₀ n) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.exp b)))
    (hs : (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
      expLogStageK (LvlK.cst n) (fp n) (T.D b) f) = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK (T.snoc (.exp b)) C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) := by
  exact transfer_negativeK hreg ρ f (expLogStageK_no_model T b hreg f C ρ.κ (fp n) hs)

/-! ## The shapes of `SoundE.stage_no` and `SoundE.stageE_no` for `dyn` and `dynOrc` -/

namespace E1b

open Risch.Roots Risch.P11b

variable [ConstSpan K₀]

/-- `SoundE.stage_no` for `dyn F` (its stage is `PD`'s, producer `dyn`). -/
theorem dyn_stage_no (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0)
    (f : LvlK K₀ (n + 1)) (hreg : IsRegularTowerK (T.snoc (.log u hu)))
    (hs : (RunParamsE.dyn F).stage T u f = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK (T.snoc (.log u hu)) C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  RunParamsK.ofFP_stage_no_reg _ _ _ T u hu f hreg hs C L ρ

/-- `SoundE.stage_no` for `dynOrc F orc` (producer `dynR F`). -/
theorem dynOrc_stage_no (F : RootFinder K₀) (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n)
    (u : LvlK K₀ n) (hu : u ≠ 0) (f : LvlK K₀ (n + 1))
    (hreg : IsRegularTowerK (T.snoc (.log u hu))) (hs : (RunParamsE.dynOrc F orc).stage T u f = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK (T.snoc (.log u hu)) C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  RunParamsK.ofFP_stage_no_reg _ _ _ T u hu f hreg hs C L ρ

/-- `SoundE.stageE_no` for `dyn F` (producer `dyn`). -/
theorem dyn_stageE_no (F : RootFinder K₀) {n : ℕ} (T : TowerK K₀ n) (b : LvlK K₀ n)
    (f : LvlK K₀ (n + 1)) (hreg : IsRegularTowerK (T.snoc (.exp b)))
    (hs : (RunParamsE.dyn F).stageE T b f = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK (T.snoc (.exp b)) C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  expLogStageK_stageE_no (fun n => FactorProducer.dyn K₀ (LvlK K₀ n)) T b f hreg hs C L ρ

/-- `SoundE.stageE_no` for `dynOrc F orc` (producer `dynR F`). -/
theorem dynOrc_stageE_no (F : RootFinder K₀) (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n)
    (b : LvlK K₀ n) (f : LvlK K₀ (n + 1)) (hreg : IsRegularTowerK (T.snoc (.exp b)))
    (hs : (RunParamsE.dynOrc F orc).stageE T b f = .no)
    (C L : Type u) [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (ρ : RealizationK (T.snoc (.exp b)) C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ f) :=
  expLogStageK_stageE_no (fun n => FactorProducer.dynR K₀ (LvlK K₀ n) F) T b f hreg hs C L ρ

end E1b

end Risch.S2b
