import Risch.S2b.E2.ExpLevelK
import Risch.S2b.E2.PrimLevelK
import Risch.S2b.E2.BaseK
import Risch.S2b.E2.LiRdeK
import Risch.S2b.K1.BaseTotal

/-!
# ADR 0051 (S2b), stage E2-d2: `drvsOrcK`'s drivers on every regular tower over `K₀`

The `K₀` copy of `Risch.P11b`'s induction (`liX_spec`, `drvs_li_exp_eq`, `drvs_spec`;
`Risch/P11b/Spec/Drvs.lean`), for the drivers B1 runs with (`drvsOrcK`: `ExpOps.span`, the level
reader `lvlToRatK`, `genFastRes`, ADR 0039's `limitedIntegrateXK` on log towers). One induction
proves both contracts: a log level's parametric driver uses the level below's LimitedIntegrate
(`paramPrimXK_spec`), and LimitedIntegrate above a non-log level is read off the same level's
parametric driver (`liFromParamK_spec`, `paramExpLIK_spec`). `logTowerB_iff` replaces
`isLogB_iff`. Regularity (`IsRegularTowerK`) and a correct oracle (`OracleCorrectAllK`) are the
only hypotheses; no `no` depends on every constant reading as a rational.

* `drvsK_spec`: for a correct oracle, on every regular `TowerK`, `(drvsOrcK orc T).param` meets
  `BelowSpecK` and `(drvsOrcK orc T).li` meets `LiSpecK`, in every model `MO C n` (`κ : K₀ →+* C`).
-/

namespace Risch.S2b

open Polynomial Risch Risch.S2 Risch.Exp Risch.Run Risch.Rde Risch.P11b Risch.S2b.E1b
open scoped Differential

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u

section LiLog

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **ADR 0039's LimitedIntegrate on a log tower meets `LiSpecK`**, with no question
(`liX_spec` over `K₀`). -/
theorem liXK_spec (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) {n : ℕ}
    (T : TowerK K₀ n) (hT : T.IsLogTower) (hreg : IsRegularTowerK T) :
    LiSpecK T C κ (fun f w => some (limitedIntegrateXK T f w, [])) := by
  intro f w
  letI : Differential (LvlK K₀ n) := ⟨T.D⟩
  letI : Differential (MO C n) := ⟨MDK C κ T⟩
  dsimp only
  rcases hl : limitedIntegrateXK T f w with ⟨b, c⟩ | _ | _
  · exact limitedIntegrateXK_sol T hT hreg f w b c hl
  · exact fun _ => limitedIntegrateXK_no T hT hreg f w hl C κ
  · exact trivial

end LiLog

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

attribute [local instance] spanToRatInst lvlToRatK genFastRes

/-- The exp level's LimitedIntegrate is `liFromParamK` of `paramExpLIK_spec`'s driver at `f = 0`
(`drvs_li_exp_eq` over `K₀`). -/
theorem drvsOrcK_li_exp_eq (orc : ElemOracleFamK K₀) {n : ℕ} (T' : TowerK K₀ n) (b0 : LvlK K₀ n)
    (f w : LvlK K₀ (n + 1)) :
    letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
    (drvsOrcK orc (T'.snoc (.exp b0))).li f w =
      liFromParamK ToRat.toRat? ((show BelowP (T'.snoc (.exp b0)) from fun f _ g =>
        if f = 0 then (paramExpLI (T'.D b0) (drvsOrcK orc T').param (fun i => ofLK (g i))).map
          fun r => (r.1, r.2.map (PLDQ.liftK (.exp b0))) else none) 0 2 ![f, -w]) := by
  letI : Differential (LvlK K₀ n) := ⟨T'.D⟩
  have hg : (fun i => ofLK (![f, -w] i)) = (![ofLK f, -ofLK w] : Fin 2 → Frac (LvlK K₀ n)) := by
    funext i; fin_cases i <;> rfl
  simp only [↓reduceIte, hg]
  rfl

/-- **`drvsOrcK`'s drivers on every regular tower over `K₀`** (S1 and S6 together, by induction
on the tower; `drvs_spec` over `K₀`): for a correct oracle, the parametric driver meets
`BelowSpecK` and LimitedIntegrate meets `LiSpecK`, in every model `MO C n`. -/
theorem drvsK_spec (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T →
      BelowSpecK T C κ (drvsOrcK orc T).param ∧ LiSpecK T C κ (drvsOrcK orc T).li
  | 0, .base, hreg =>
    ⟨belowBaseK_spec _ opsLawful_span_base (fun q => spanToRat_lawful'.2 q) C κ,
      liXK_spec C κ TowerK.base trivial hreg⟩
  | _, .snoc T' (.log u hu), hreg => by
    have hreg' := IsRegularTowerK.of_snoc hreg
    obtain ⟨hb, hli⟩ := drvsK_spec orc hc C κ T' hreg'
    have hP : BelowSpecK (T'.snoc (.log u hu)) C κ (drvsOrcK orc (T'.snoc (.log u hu))).param :=
      paramPrimXK_spec T' u hu C κ spanToRat_lawful' lvlToRatK_lawful orc hc hreg _
        (opsLawful_span_lvl T' hreg') _ hli _ hb
    refine ⟨hP, ?_⟩
    by_cases hL : Risch.PF.logTowerB T' = true
    · have hT : (T'.snoc (.log u hu)).IsLogTower := (Risch.PF.logTowerB_iff T').mp hL
      intro f w
      have e : (drvsOrcK orc (T'.snoc (.log u hu))).li f w =
          some (limitedIntegrateXK (T'.snoc (.log u hu)) f w, []) := by
        show (if Risch.PF.logTowerB T' then _ else _) = _
        rw [if_pos hL]
      rw [e]
      exact liXK_spec C κ _ hT hreg f w
    · intro f w
      have e : (drvsOrcK orc (T'.snoc (.log u hu))).li f w =
          liFromParamK ToRat.toRat? ((drvsOrcK orc (T'.snoc (.log u hu))).param 0 2 ![f, -w]) := by
        show (if Risch.PF.logTowerB T' then _ else _) = _
        rw [if_neg hL]
        rfl
      rw [e]
      exact liFromParamK_spec _ C κ _ _ hP f w
  | _, .snoc T' (.exp b0), hreg => by
    have hreg' := IsRegularTowerK.of_snoc hreg
    obtain ⟨hb, -⟩ := drvsK_spec orc hc C κ T' hreg'
    refine ⟨paramExpXK_spec T' b0 C κ orc hc hreg _ (opsLawful_span_lvl T' hreg')
      (drvsOrcK orc T').param hb, fun f w => ?_⟩
    rw [drvsOrcK_li_exp_eq]
    exact liFromParamK_spec _ C κ _ _ (paramExpLIK_spec T' b0 C κ hreg (drvsOrcK orc T').param hb)
      f w

end Risch.S2b
