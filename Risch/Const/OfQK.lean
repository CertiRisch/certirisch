import Risch.Const.IntCheckK

/-!
# ADR 0039 M2: the `ℚ` instance (S10c's dispatch, `ofQ_sound`, `ofQ_total`)

On a log tower `risch`'s run (`runUW`) is `runX` (`runUW_logTower`), so with `runXK_ofQ` and
`checkTowerIntegralK_ofQ` (proved, Part 2) `rischK₀` at `ℚ` is `risch` (S10c).
-/

namespace Risch.S2

open Risch Risch.Run Risch.Exp Risch.P11b Risch.B1

/-- On a log tower, the run with any family is `runX` (the `isLogB` branch of `runUW`). -/
theorem runUW_logTower (orc : ElemOracleFam) : {n : ℕ} → (T : Tower n) → T.IsLogTower →
    (f : Lvl n) → runUW orc T f = ofRunResG (runX T f)
  | 0, .base, _, _ => rfl
  | _, .snoc T' (.log u hu), hT, f => by
    have hb : T'.isLogB = true := (Tower.isLogB_iff T').mpr hT
    simp only [runUW, hb, ↓reduceIte]
  | _, .snoc _ (.exp _), hT, _ => absurd hT (by simp [Tower.IsLogTower, TowerK.IsLogTower])

/-- **`Total.stage_ok` at `ℚ`:** today's stage never errs on a regular log level, and its `ok`
passes the run's check (`logStage_ne_err`, `logStage_ok_cond`, `checkOkK_ofQ`), with nonzero logs. -/
theorem ofQ_stage_ok {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) (f : Lvl (n + 1))
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu))) :
    RunParamsK.ofQ.stage T u f = .no ∨ ∃ v₀ logs roots p, RunParamsK.ofQ.stage T u f = .ok v₀ logs roots ∧
      (letI : Differential (LvlK ℚ n) := ⟨T.D⟩;
        checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs roots) = some p ∧
      ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hreg' : IsRegularTower (T.snoc (.log u hu)) := (isRegularTowerK_rat_iff _).mp hreg
  have hT' : T.IsLogTower := hT
  have hst : RunParamsK.ofQ.stage T u f = (logStage (T.D u / u) f).toC := rfl
  cases h : logStage (T.D u / u) f with
  | no => left; rw [hst, h]; rfl
  | err => exact absurd h (logStage_ne_err T hT' hreg'.of_snoc u hu hreg' f (fun R => [R]))
  | ok v₀ logs roots p =>
    right
    refine ⟨v₀, logs, roots.map RootSumC.ofQ, p, by rw [hst, h]; rfl, ?_,
      logStage_ok_logs_ne_zero (fun x q hx => lvlToRat_sound _ x q hx) _ f h⟩
    let _ : Differential (Frac (Lvl n)) := ⟨Frac.derivation (CompPoly.CPolynomial.C (T.D u / u))⟩
    obtain ⟨hr, hp⟩ := logStage_ok_cond (T.D u / u) f h
    have hk := checkOkK_ofQ (K := Lvl n) (T.D u / u) (show Frac (Lvl n) from f) v₀ logs roots
    have : roots.all rootOkG = true := List.all_eq_true.mpr hr
    simp only [this, ↓reduceIte] at hk
    show checkOkK (LvlK.cst n) (T.D u / u) f v₀ logs (roots.map RootSumC.ofQ) = some p
    rw [cst_eq_castHom]
    exact hk.trans hp

/-- **`Total.stage0_ok` at `ℚ`:** today's base stage answers `ok`, which passes the check. -/
theorem ofQ_stage0_ok (f : Frac ℚ) : ∃ v₀ logs roots p, RunParamsK.ofQ.stage0 f = .ok v₀ logs roots ∧
    (letI : Differential ℚ := ⟨0⟩; checkOkK (RingHom.id ℚ) 1 f v₀ logs roots) = some p ∧
    ∀ cu ∈ logs, cu.1 ≠ 0 ∧ cu.2 ≠ 0 := by
  let _ : Differential ℚ := ⟨0⟩
  have hst : RunParamsK.ofQ.stage0 f = (logStage (1 : ℚ) f).toC := rfl
  obtain ⟨herr, hno⟩ := logStage_base_ok f (fun R => [R])
  cases h : logStage (1 : ℚ) f with
  | no => exact absurd h hno
  | err => exact absurd h herr
  | ok v₀ logs roots p =>
    refine ⟨v₀, logs, roots.map RootSumC.ofQ, p, by rw [hst, h]; rfl, ?_,
      logStage_ok_logs_ne_zero toRat_rat_sound (1 : ℚ) f h⟩
    let _ : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C (1 : ℚ))⟩
    obtain ⟨hr, hp⟩ := logStage_ok_cond (1 : ℚ) f h
    have hk := checkOkK_ofQ (K := ℚ) (1 : ℚ) (show Frac ℚ from f) v₀ logs roots
    have : roots.all rootOkG = true := List.all_eq_true.mpr hr
    simp only [this, ↓reduceIte] at hk
    show checkOkK (RingHom.id ℚ) 1 f v₀ logs (roots.map RootSumC.ofQ) = some p
    rw [show RingHom.id ℚ = Rat.castHom ℚ from Subsingleton.elim _ _]
    exact hk.trans hp

/-- **`Total.LI_sol_ok` at `ℚ`:** today's `LI` answers pass `ippCheckX` (`limitedIntegrateX_sol`). -/
theorem ofQ_LI_sol_ok {n : ℕ} (T : Tower n) (u : Lvl n) (hu : u ≠ 0) (p : Poly (Lvl n)) (b c : Lvl n)
    (hT : (T.snoc (.log u hu)).IsLogTower) (hreg : IsRegularTowerK (T.snoc (.log u hu)))
    (h : RunParamsK.ofQ.LI T p.leadingCoeff (T.D u / u) = .sol b c) :
    (letI : Differential (LvlK ℚ n) := ⟨T.D⟩; ippCheckX (T.D u / u) p b c) = true := by
  let _ : Differential (Lvl n) := ⟨T.D⟩
  have hreg' : IsRegularTower (T.snoc (.log u hu)) := (isRegularTowerK_rat_iff _).mp hreg
  obtain ⟨hc, he⟩ := limitedIntegrateX_sol T hT hreg'.of_snoc _ _ b c h
  simp only [ippCheckX, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨he, hc⟩

/-- `checkQ` never fails (`checkTower_ne_failed`). -/
theorem checkQ_ne_failed {n : ℕ} (T : Tower n) : checkQ T ≠ .failed := by
  unfold checkQ
  cases h : checkTower T with
  | regular => exact fun e => nomatch e
  | relation w => exact fun e => nomatch e
  | failed => exact absurd h (checkTower_ne_failed T)

end Risch.S2
