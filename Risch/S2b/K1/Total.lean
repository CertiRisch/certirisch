import Risch.S2b.K1.DrvsTotal
import Risch.S2b.K1.DrvsNil
import Risch.S2b.ExpTotalK
import Risch.S2b.Total

/-!
# ADR 0051 (S2b), stage E1b-T2: the run over `K₀` is total away from cited questions

Moved verbatim from `notes/decisions/0051-draft/e1b/Draft.lean` Part 5 (signed off by the lead,
2026-12-02): `DecidesBelowK` (E1b-T-D1), `drvsK_total_k0` (E1b-T-S1), `runXE_dynOrc_int_or_no`
(E1b-T-S2), now proved.

* `drvsK_total_k0`: the drivers' totality over `K₀` (`K1.drvsK_total_gen`) and their empty question
  lists when the oracle decides below `j` (`K1.drvsK_nil_gen`).
* `runXE_dynOrc_int_or_no`: `runXE_int_or_no_le` (the level-bounded `runXE_int_or_no_aux`) with E1b-T1's
  stages, ADR 0039's LimitedIntegrate on log towers, and the drivers elsewhere (`liDynOrcK_ne_fail`,
  `liDynOrcK_sol_ok`, `rdeDynOrcK_ok`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

section T2
attribute [local instance] spanToRatInst lvlToRatK genFastRes selfConst
open Risch.QLog

/-- **E1b-T-D1. `orc` decides every `K₀`-log-form question below level `j`** (on regular towers, at
`η = Db`). -/
def DecidesBelowK (orc : ElemOracleFamK K₀) (j : ℕ) : Prop :=
  ∀ i < j, ∀ (T' : TowerK K₀ i), IsRegularTowerK T' → ∀ b α : LvlK K₀ i,
    (letI : Differential (LvlK K₀ i) := ⟨T'.D⟩; IsK₀LogForm (LvlK.cst i) α) →
    orc T' (T'.D b) α ≠ .undecided

/-- **E1b-T-S1. The drivers cite nothing and answer**, at a regular `T` of level `n ≤ j`: the
parametric RDE on a `K₀`-log-form coefficient, and LimitedIntegrate. -/
theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)
    (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j) (T : TowerK K₀ n)
    (hreg : IsRegularTowerK T) :
    (∀ f M g, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      ∃ a, (drvsOrcK orc T).param f M g = some (a, [])) ∧
    (∀ f w, ∃ r, (drvsOrcK orc T).li f w = some (r, []) ∧ r ≠ .fail) := by
  have hliB : ∀ f w, limitedIntegrateXK (TowerK.base : TowerK K₀ 0) f w ≠ .fail := fun f w =>
    limitedIntegrateXK_ne_fail TowerK.base ((Risch.PF.logTowerB_iff TowerK.base).mp rfl) IsRegularTowerK.base f w
  have hliL : ∀ {n : ℕ} (T' : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0),
      Risch.PF.logTowerB T' = true → IsRegularTowerK (T'.snoc (.log u hu)) →
      ∀ f w, limitedIntegrateXK (T'.snoc (.log u hu)) f w ≠ .fail := fun T' u hu hL hr f w =>
    limitedIntegrateXK_ne_fail (T'.snoc (.log u hu)) ((Risch.PF.logTowerB_iff T').mp hL) hr f w
  obtain ⟨htp, htl⟩ := K1.drvsK_total_gen (ExpOps.span K₀ K₀ (RingHom.id K₀))
    (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T => Risch.PF.logTowerB T)
    (fun T lc w => limitedIntegrateXK T lc w) orc hc spanToRat_lawful' lvlToRatK_lawful hliB hliL
    T hreg
  obtain ⟨hn1, hn2, -⟩ := K1.drvsK_nil_gen (ExpOps.span K₀ K₀ (RingHom.id K₀))
    (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T => Risch.PF.logTowerB T)
    (fun T lc w => limitedIntegrateXK T lc w) orc hdec T hn hreg
  refine ⟨fun f M g hf => ?_, fun f w => ?_⟩
  · obtain ⟨⟨a, qs⟩, ha⟩ := Option.ne_none_iff_exists'.mp (htp f M g)
    refine ⟨a, ?_⟩
    have hq := K1.nil_of_forall_false (hn1 f M g a qs hf ha)
    subst hq
    exact ha
  · obtain ⟨r, qs, hr, hf⟩ := htl f w
    have hq := K1.nil_of_forall_false (hn2 f w r qs hr)
    subst hq
    exact ⟨r, hr, hf⟩

/-- LimitedIntegrate for `dynOrc` never fails at a regular log step `T.snoc (.log u hu)` of level
`≤ j` (`TotalE.LI_ne_fail` below `j`). -/
theorem liDynOrcK_ne_fail (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)
    (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n < j) (T : TowerK K₀ n) (u : LvlK K₀ n)
    (hu : u ≠ 0) (hreg : IsRegularTowerK (T.snoc (.log u hu))) (lc w : LvlK K₀ n) :
    liDynOrcK orc T lc w ≠ .fail := by
  unfold liDynOrcK
  by_cases hL : Risch.PF.logTowerB T = true
  · simp only [hL, ↓reduceIte]
    exact limitedIntegrateXK_ne_fail T ((Risch.PF.logTowerB_iff T).mp hL) hreg.of_snoc lc w
  · simp only [Bool.eq_false_iff.mpr hL, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hf⟩ := (drvsK_total_k0 orc hc j hdec hn.le T hreg.of_snoc).2 lc w
    unfold liNonLogOrcK
    have hr' : (drvsK (ExpOps.span K₀ K₀ (RingHom.id K₀))
        (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T => Risch.PF.logTowerB T)
        (fun T lc w => limitedIntegrateXK T lc w) orc T).li lc w = some (r, []) := hr
    rw [hr']
    exact hf

/-- LimitedIntegrate's `sol` for `dynOrc` passes `ippCheckX` at a regular log step of level `≤ j`
(`TotalE.LI_sol_ok` below `j`). -/
theorem liDynOrcK_sol_ok (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)
    (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n < j) (T : TowerK K₀ n) (u : LvlK K₀ n)
    (hu : u ≠ 0) (hreg : IsRegularTowerK (T.snoc (.log u hu))) (p : Poly (LvlK K₀ n))
    (b c : LvlK K₀ n) (h : liDynOrcK orc T p.leadingCoeff (T.D u / u) = .sol b c) :
    (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  unfold liDynOrcK at h
  by_cases hL : Risch.PF.logTowerB T = true
  · simp only [hL, ↓reduceIte] at h
    exact limitedIntegrateXK_LI_sol_ok T u hu p b c ((Risch.PF.logTowerB_iff T).mp hL) hreg h
  · simp only [Bool.eq_false_iff.mpr hL, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, hr, -⟩ :=
      (drvsK_total_k0 orc hc j hdec hn.le T hreg.of_snoc).2 p.leadingCoeff (T.D u / u)
    have hr' : (drvsK (ExpOps.span K₀ K₀ (RingHom.id K₀))
        (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T => Risch.PF.logTowerB T)
        (fun T lc w => limitedIntegrateXK T lc w) orc T).li p.leadingCoeff (T.D u / u) =
          some (r, []) := hr
    unfold liNonLogOrcK at h
    rw [hr'] at h
    dsimp only at h
    subst h
    obtain ⟨hc0, he⟩ := K1.drvsK_li_sol (ExpOps.span K₀ K₀ (RingHom.id K₀))
      (fun n => ExpOps.span K₀ (LvlK K₀ n) (LvlK.cst n)) (fun T => Risch.PF.logTowerB T)
      (fun T lc w => limitedIntegrateXK T lc w) orc
      (fun f w b c h => limitedIntegrateXK_sol TowerK.base ((Risch.PF.logTowerB_iff TowerK.base).mp rfl) IsRegularTowerK.base f w b c h)
      (fun T' u hu hL hr f w b c h =>
        limitedIntegrateXK_sol (T'.snoc (.log u hu)) ((Risch.PF.logTowerB_iff T').mp hL) hr f w b c h)
      T hreg.of_snoc _ _ b c [] hr'
    simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨he, hc0⟩

/-- The coefficient RDE for `dynOrc` at the run's call shape (`fc = i·Db`) on a regular exp step of
level `≤ j`: never `err`, and its `sol` passes `rdeCheckK` (`TotalE.rdeE_ok` below `j`). -/
theorem rdeDynOrcK_ok (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)
    (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n < j) (T : TowerK K₀ n) (b : LvlK K₀ n) (i : ℤ)
    (g : LvlK K₀ n) (hreg : IsRegularTowerK (T.snoc (.exp b))) :
    rdeDynOrcK orc T b ((i : LvlK K₀ n) * T.D b) g ≠ .err ∧
      ∀ y, rdeDynOrcK orc T b ((i : LvlK K₀ n) * T.D b) g = .sol y →
        (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
          rdeCheckK ((i : LvlK K₀ n) * T.D b) g y) = true := by
  let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
  have hfc : IsK₀LogForm (LvlK.cst n) ((i : LvlK K₀ n) * T.D b) :=
    (IsK₀LogForm.deriv (ι := LvlK.cst n) b).zsmul i
  obtain ⟨a, ha⟩ := (drvsK_total_k0 orc hc j hdec hn.le T hreg.of_snoc).1 _ 1 ![g] hfc
  have hck : ∀ f M g a qs, (drvsOrcK orc T).param f M g = some (a, qs) → ansCheckX f g a = true :=
    fun f M g a qs h => K1.drvsK_param_check _ _ _ _ orc T f M g a qs h
  unfold rdeDynOrcK
  have hne := K1.rdeFromParamK_ne_err (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param
    ((i : LvlK K₀ n) * T.D b) g (by rw [ha]; simp)
  have hnu := K1.rdeFromParamK_ne_undecided (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param
    ((i : LvlK K₀ n) * T.D b) g a ha
  rcases hr : rdeFromParamK (ToRat.toRat? (K := LvlK K₀ n)) (drvsOrcK orc T).param
      ((i : LvlK K₀ n) * T.D b) g with y | _ | qs | _
  · dsimp only
    refine ⟨(fun h => nomatch h), fun y' hy => ?_⟩
    cases hy
    have := K1.rdeFromParamK_sol _ _ hck _ g y hr
    simp only [rdeCheckK, decide_eq_true_eq]
    exact this
  · dsimp only
    exact ⟨(fun h => nomatch h), fun y' hy => nomatch hy⟩
  · exact absurd hr (hnu qs)
  · exact absurd hr hne

/-- The run with an oracle correct and deciding below `j` answers `int` with a checked certificate,
or `no` (`runXE_dynOrc_int_or_no` with the check kept). -/
theorem runXE_dynOrc_int_check (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) (j : ℕ) (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j)
    (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n) :
    (∃ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots ∧
        checkTowerIntegralK T f ⟨v, logs, roots⟩ = true) ∨
      runXE (RunParamsE.dynOrc F orc) T f = .no := by
  have hlaw : ∀ n, ToConstLawful K₀ (LvlK K₀ n) (LvlK.cst n) := lvlToConst_lawful
  have hipp : ∀ {n} (T : TowerK K₀ n) (u : LvlK K₀ n) (hu : u ≠ 0) (p : Poly (LvlK K₀ n)), n < j →
      IsRegularTowerK (T.snoc (.log u hu)) →
      (letI : Differential (LvlK K₀ n) := ⟨T.D⟩;
        ippLoop (T.D u / u) (fun lc => (RunParamsE.dynOrc F orc).LI T lc (T.D u / u))
          (p.natDegree + 1) p 0) ≠ .err := by
    intro n T u hu p hlt hr
    let _ : Differential (LvlK K₀ n) := ⟨T.D⟩
    exact ippLoop_ne_err_chk _ _ (fun a => liDynOrcK_ne_fail orc hc j hdec hlt T u hu hr a _)
      (fun q b c h => liDynOrcK_sol_ok orc hc j hdec hlt T u hu hr q b c h) _ _ _
      (Nat.lt_succ_self _)
  exact runXE_int_or_no_le (RunParamsE.dynOrc F orc) j
      (fun T u hu f _ hr => logStageK_dynR_ok hlaw F T u hu f hr) (fun f => logStageK0_dynR_ok F f)
      hipp (fun T b f _ hr => expLogStageK_dynR_ok hlaw F T b f hr)
      (fun T b i g _ hlt hr => rdeDynOrcK_ok orc hc j hdec hlt T b i g hr) T f hn hreg

/-- **E1b-T-S2. The run answers `int` or `no`** with an oracle correct and deciding below `j`, on a
regular tower of level `n ≤ j`, any finder. -/
theorem runXE_dynOrc_int_or_no (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) (j : ℕ) (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j)
    (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n) :
    (∃ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots) ∨
      runXE (RunParamsE.dynOrc F orc) T f = .no := by
  rcases runXE_dynOrc_int_check F orc hc j hdec hn T hreg f with ⟨v, logs, roots, h, -⟩ | h
  · exact Or.inl ⟨v, logs, roots, h⟩
  · exact Or.inr h

end T2

end Risch.S2b.E1b
