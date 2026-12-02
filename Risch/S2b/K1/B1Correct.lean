import Risch.S2b.K1.B1Spec
import Risch.S2b.K1.Target
import Risch.S2b.Sound
import Risch.B1.Integrate

/-!
# E1b-K2: B1 over `K₀` is correct (E1b-S6, E1b-S7), conditionally on `SoundE`

The not-elementary exit over `K₀` (`notElemK_exit`, as `notElem_exit`): a run's `no` on `α` with a
checked integral of `η` excludes `α = m·η + Dz/z`, given the run's `SoundE` (decision 4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b

open Risch Risch.Run Risch.Exp Risch.S2
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **The run's `no` is true in the model**, from `SoundE` (the four obligations `runXE_no_model`
needs, as in `rischK₀E_sound`). -/
theorem runXE_no_of_soundE (P : RunParamsE K₀) (check : {n : ℕ} → (T : TowerK K₀ n) → TowerCheckK T)
    (hP : P.SoundE.{u} check) {n : ℕ} (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n)
    (h : runXE P T f = .no) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (κ : K₀ →+* C) :
    letI : Differential (MO C n) := ⟨MDK C κ T⟩
    ¬ HasElementaryIntegralAnyConstants (MO C n) (embK C κ n f) := by
  let mR : ∀ {m} (T : TowerK K₀ m), IsRegularTowerK T → ∀ (C : Type u) [Field C] [IsAlgClosed C]
      [CharZero C] (κ : K₀ →+* C),
      letI : Differential (MO C m) := ⟨MDK C κ T⟩
      RealizationK T C (MO C m) := fun {m} T hreg C _ _ _ κ =>
    letI : Differential (MO C m) := ⟨MDK C κ T⟩
    { ρ := embK C κ m, κ := κ, cst := embK_cst C κ m, deriv := embK_D C κ T,
      const := MDK_algC C κ T, constants := fun y hy => MOK_constants C κ T hreg y hy,
      gen := embK_gen C κ m }
  refine runXE_no_model P ?_ ?_ ?_ ?_ T hreg f h C κ
  · intro n T u hu f hreg hs C _ _ _ κ
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.log u hu))⟩
    exact hP.stage_no T u hu f hreg hs C (MO C (n + 1)) (mR _ hreg C κ)
  · intro n T lc w hreg hl C _ _ _ κ
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    exact hP.LI_no T lc w hreg hl C (MO C n) (mR _ hreg C κ)
  · intro n T b f hreg hs C _ _ _ κ
    let _ : Differential (MO C (n + 1)) := ⟨MDK C κ (T.snoc (.exp b))⟩
    exact hP.stageE_no T b f hreg hs C (MO C (n + 1)) (mR _ hreg C κ)
  · intro n T b i g hi hreg hr C _ _ _ κ
    let _ : Differential (MO C n) := ⟨MDK C κ T⟩
    exact hP.rdeE_no T b i g hi hreg hr C (MO C n) (mR _ hreg.of_snoc C κ)

end Risch.S2b

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section Correct
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst

/-- **The not-elementary exit over `K₀`** (`notElem_exit`): with the run sound (`hS`), a run's `no`
on `α` and a checked integral of `η` exclude `α = m·η + Dz/z`. -/
theorem notElemK_exit (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j) (cη : TowerIntegralCertK T η)
    (hη : integrateWithK F orc T η = .int cη) (hα : integrateWithK F orc T α = .no) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m, z, hz, hsol⟩
  letI : Differential (LvlK K₀ j) := ⟨T.D⟩
  have hcη : checkTowerIntegralK T η cη = true := by
    unfold integrateWithK at hη
    split at hη
    · split_ifs at hη with hc
      cases hη; exact hc
    · cases hη
    · cases hη
  have hrun : runXE (RunParamsE.dynOrc F orc) T α = .no := by
    unfold integrateWithK at hα
    split at hα
    · split_ifs at hα
    · assumption
    · cases hα
  let C := AlgebraicClosure K₀
  let κ : K₀ →+* C := algebraMap K₀ C
  letI : Differential (MO C j) := ⟨MDK C κ T⟩
  have : CharZero (MO C j) := charZero_of_injective_algebraMap (algebraMap C (MO C j)).injective
  have hne := runXE_no_of_soundE _ checkTowerS hS T hreg α hrun C κ
  apply hne
  let ρ : RealizationK T C (MO C j) :=
    { ρ := embK C κ j, κ := κ, cst := embK_cst C κ j, deriv := embK_D C κ T,
      const := MDK_algC C κ T, constants := fun y hy => MOK_constants C κ T hreg y hy,
      gen := embK_gen C κ j }
  have hη' : HasElementaryIntegralAnyConstants (MO C j) (embK C κ j η) :=
    (integralK_holds cη hcη ρ).anyConstants
  have hαe : embK C κ j α = (m : MO C j) * embK C κ j η + 1 * Differential.logDeriv (embK C κ j z) := by
    rw [hsol, map_add, map_mul, map_div₀, map_intCast,
      show embK C κ j (z′) = MDK C κ T (embK C κ j z) from embK_D C κ T z, one_mul]
    rfl
  rw [hαe, ← hasElemAny_sub_logDeriv' _ 1 (embK C κ j z) (by
    rw [show (1 : MO C j) = ((1 : ℚ) : MO C j) by norm_num]; exact Run.deriv_ratCast _),
    add_sub_cancel_right]
  exact Risch.B1.hasElemAny_intMul m hη'

theorem integrateWithK_check {F : RootFinder K₀} {orc : ElemOracleFamK K₀} {j : ℕ}
    {T : TowerK K₀ j} {f : LvlK K₀ j} {c : TowerIntegralCertK T f}
    (h : integrateWithK F orc T f = .int c) : checkTowerIntegralK T f c = true := by
  unfold integrateWithK at h
  split at h
  · split_ifs at h with hc
    cases h; exact hc
  · cases h
  · cases h

/-- **No root found answers a correct `no`** (`noRoot_no` over `K₀`, from E1b-S2 and E1b-S5). -/
theorem noRootK_no {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)
    (ht : b1TargetK T cη cα = some (m, N, u)) (hz : nthRootCK j N u = none) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  rintro ⟨m', z, hz0, hsol⟩
  obtain ⟨-, hN, hu, c, hc, hzN⟩ :=
    b1TargetK_some T hreg η α hηr cη cα hcη hcα hrη hrα m N u ht m' z hz0 hsol
  obtain ⟨w, hw⟩ := nthRootCK_complete j N u hN hu ⟨z, c, hc, hzN⟩
  rw [hz] at hw
  cases hw

theorem b1AtK_eq (F : RootFinder K₀) (j : ℕ) (T : TowerK K₀ j) (η α : LvlK K₀ j) :
    b1AtK F j T η α = if α = 0 then .yes 0 1 else
      b1CoreK T η α (integrateWithK F (b1BelowK F j) T η) (integrateWithK F (b1BelowK F j) T α) := by
  rw [b1AtK]
  simp only [dite_eq_ite]
  rfl

/-- **E1b-S6. `b1CoreK` is correct** given an oracle `orc` correct one level down whose run is sound
(the hypothesis E2 discharges, decision 4): a `yes` solves, a `no` is correct. Any finder (an
incomplete one only leaves root sums, so more `undecided`). -/
theorem b1CoreK_correct (F : RootFinder K₀) (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc)
    (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match b1CoreK T η α (integrateWithK F orc T η) (integrateWithK F orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  letI : Differential (LvlK K₀ j) := ⟨T.D⟩
  generalize hiη : integrateWithK F orc T η = iη
  generalize hiα : integrateWithK F orc T α = iα
  unfold b1CoreK
  by_cases h0 : α = 0
  · rw [if_pos h0]
    refine ⟨one_ne_zero, ?_⟩
    rw [h0, T.D.map_one_eq_zero]; simp
  rw [if_neg h0]
  cases iη with
  | no => trivial
  | other => trivial
  | int cη =>
    by_cases hrη : cη.roots = []
    swap
    · simp only [ne_eq, hrη, not_false_eq_true, if_true]
    simp only [hrη, ne_eq, not_true_eq_false, if_false]
    cases iα with
    | no => exact notElemK_exit F orc hS T hreg η α cη hiη hiα
    | other => trivial
    | int cα =>
      by_cases hrα : cα.roots = []
      swap
      · simp only [ne_eq, hrα, not_false_eq_true, if_true]
      simp only [hrα, ne_eq, not_true_eq_false, if_false]
      cases ht : b1TargetK T cη cα with
      | none =>
        exact b1TargetK_none T hreg η α hηr cη cα (integrateWithK_check hiη)
          (integrateWithK_check hiα) hrη hrα ht
      | some t =>
        obtain ⟨m, N, u⟩ := t
        simp only
        cases hz : nthRootCK j N u with
        | none =>
          exact noRootK_no T hreg η α hηr cη cα (integrateWithK_check hiη)
            (integrateWithK_check hiα) hrη hrα m N u ht hz
        | some z =>
          simp only
          split_ifs with hchk
          · exact hchk
          · trivial

/-- `b1BelowK F j` is correct, given the family's correctness below `j`. -/
theorem b1BelowK_correct_of (F : RootFinder K₀) (j : ℕ)
    (IH : ∀ i < j, ∀ (T : TowerK K₀ i), IsRegularTowerK T → ∀ η α : LvlK K₀ i,
      (letI : Differential (LvlK K₀ i) := ⟨T.D⟩; ¬ IsLogDerivRadical η) →
      letI : Differential (LvlK K₀ i) := ⟨T.D⟩
      match b1AtK F i T η α with
      | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ i) * η + T.D z / z
      | .no => ¬ IsExpLogDerivElt η α
      | .undecided => True) :
    OracleCorrectAllK (b1BelowK F j) := by
  intro i T' hreg' η' α' hη'
  dsimp only
  by_cases hij : i < j
  · rw [show b1BelowK F j T' η' α' = b1AtK F i T' η' α' from if_pos hij]
    exact IH i hij T' hreg' η' α' hη'
  · rw [show b1BelowK F j T' η' α' = .undecided from if_neg hij]
    trivial

/-- **E1b-S7 (decision 4). B1 over `K₀` is correct on every regular tower, conditionally:** if the
run with every correct oracle is sound (`SoundE`; E2's B-S6), then `b1FamK F` is correct, for any
finder. -/
theorem b1FamK_correct (F : RootFinder K₀)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    OracleCorrectAllK (b1FamK F) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hbelow : OracleCorrectAllK (b1BelowK F j) := b1BelowK_correct_of F j fun i hi T hreg η α hη =>
    IH i hi T hreg η α hη
  intro T hreg η α hηr
  show (letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match b1AtK F j T η α with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True)
  rw [b1AtK_eq]
  split_ifs with h0
  · refine ⟨one_ne_zero, ?_⟩
    rw [h0, T.D.map_one_eq_zero]; simp
  · exact b1CoreK_correct F (b1BelowK F j) hbelow (hS _ hbelow) T hreg η α hηr

end Correct

end Risch.S2b.E1b
