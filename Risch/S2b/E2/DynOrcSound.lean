import Risch.S2b.E2.StageNo
import Risch.S2b.E2.DrvsK
import Risch.S2b.E2.LiRdeK
import Risch.S2b.OfQSound
import Risch.S2b.K1.B1Correct

/-!
# ADR 0051 (S2b), stage E2-e: the run with a correct oracle is sound (E2-S1), and `dyn` (B-S6)

Moved verbatim from `notes/decisions/0051-draft/e1b/Draft.lean` (signed by the lead):
* Part 6's E2-S1 `RunParamsE.dynOrc_sound`, now proved: the stages' `no` from E2-a
  (`dynOrc_stage_no`, `dynOrc_stageE_no`); limited integration's and the coefficient RDE's `no` from
  the drivers' model specs (`liXK_spec` on log towers, `drvsK_spec` with `rdeFromParamK_spec`
  elsewhere; a `no` arises only with no cited question), carried to every realization by
  `LI_no_transfer` and `rde_no_transfer`; the tower check from `checkTowerS_relation` and
  `checkTowerS_regular`.
* Part 3's B-S6 `RunParamsE.dyn_sound`, now proved: `dyn F` agrees with `dynOrc F (combFamK F)` on
  limited integration and the RDE (by definition), `combFamK F` is correct by `b1FamK_correct` with
  `hS` discharged by `dynOrc_sound` at `.{0}`, and the stages' `no` from E2-a (`dyn_stage_no`,
  `dyn_stageE_no`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section E2
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **E2-S1. The run with a correct oracle is sound** (any finder; discharges decision (a)'s `hS`
at `.{0}`, and B-S6 through `combFamK`). -/
theorem RunParamsE.dynOrc_sound (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) : (RunParamsE.dynOrc F orc).SoundE.{u} checkTowerS := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n T u hu f hreg hs C L _ _ _ _ _ _ ρ
    exact dynOrc_stage_no F orc T u hu f hreg hs C L ρ
  · intro n T lc w hreg hl C L _ _ _ _ _ _ ρ
    apply LI_no_transfer hreg ρ lc w
    change liDynOrcK orc T lc w = .no at hl
    unfold liDynOrcK at hl
    by_cases hL : Risch.PF.logTowerB T = true
    · rw [if_pos hL] at hl
      have hsp := liXK_spec C ρ.κ T ((Risch.PF.logTowerB_iff T).mp hL) hreg lc w
      revert hsp
      dsimp only
      rw [hl]
      intro hsp
      exact hsp (fun q hq => nomatch hq)
    · rw [if_neg hL] at hl
      have hsp := (drvsK_spec orc hc C ρ.κ T hreg).2 lc w
      change (match (drvsOrcK orc T).li lc w with
        | some (a, []) => a
        | _ => .fail) = .no at hl
      revert hsp hl
      cases (drvsOrcK orc T).li lc w with
      | none => intro _ hl; exact nomatch hl
      | some aq =>
        obtain ⟨a, qs⟩ := aq
        cases qs with
        | cons q qs => intro _ hl; exact nomatch hl
        | nil =>
          intro hsp hl
          simp only at hl
          subst hl
          exact hsp (fun q hq => nomatch hq)
  · intro n T b f hreg hs C L _ _ _ _ _ _ ρ
    exact dynOrc_stageE_no F orc T b f hreg hs C L ρ
  · intro n T b i g _ hreg hr C L _ _ _ _ _ _ ρ
    apply rde_no_transfer hreg.of_snoc ρ
    have hP := (drvsK_spec orc hc C ρ.κ T hreg.of_snoc).1
    have hsp := rdeFromParamK_spec T C ρ.κ (ToRat.toRat? (K := LvlK K₀ n)) _ hP
      ((i : LvlK K₀ n) * T.D b) g
    change (match rdeFromParamK (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param
      ((i : LvlK K₀ n) * T.D b) g with
      | .sol y => RdeAnsK.sol y
      | .no => RdeAnsK.no
      | _ => RdeAnsK.err) = RdeAnsK.no at hr
    revert hsp hr
    cases rdeFromParamK (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param
      ((i : LvlK K₀ n) * T.D b) g <;>
      intro hsp hr <;> first | (simp at hr; done) | exact hsp
  · exact fun T w hc => checkTowerS_relation T w hc
  · exact fun T hc => checkTowerS_regular T hc

end E2

attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **B-S6 (restated, review M-3): `dyn` is sound, for every finder.** -/
theorem RunParamsE.dyn_sound (F : RootFinder K₀) : (RunParamsE.dyn F).SoundE.{u} checkTowerS := by
  have hc : OracleCorrectAllK (combFamK F) :=
    b1FamK_correct F (fun orc hc => RunParamsE.dynOrc_sound.{0} F orc hc)
  have h := RunParamsE.dynOrc_sound.{u} F (combFamK F) hc
  exact
    { stage_no := fun T u hu f hreg hs C L _ _ _ _ _ _ ρ =>
        dyn_stage_no F T u hu f hreg hs C L ρ
      LI_no := fun T lc w hreg hl => h.LI_no T lc w hreg hl
      stageE_no := fun T b f hreg hs C L _ _ _ _ _ _ ρ =>
        dyn_stageE_no F T b f hreg hs C L ρ
      rdeE_no := fun T b i g hi hreg hr => h.rdeE_no T b i g hi hreg hr
      check_relation := h.check_relation
      check_regular := h.check_regular }

end Risch.S2b.E1b
