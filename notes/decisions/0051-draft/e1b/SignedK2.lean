/-!
# ADR 0051, S2b-E1b: the signed texts of stage E1b-K2's theorems (not compiled)

Verbatim from `Draft.lean` at `9fd5f588` (E1b-S1, S5, S6, S7, signed off in the E1b-i draft's sign-off,
2026-12-02; moved into E1b-K by the lead's decisions (a) and at the checkpoint), kept here because the
draft dropped each text when its proof landed in `Risch/`. `scripts/gen_s2b_statements.py` reads them
for the statement check (`Test/S2bStatements.lean`, section E1b-K2). Proofs are elided.
-/

theorem b1TargetK_none {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (h : b1TargetK T cη cα = none) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    ¬ IsExpLogDerivElt η α := by
  sorry

theorem nthRootCK_complete (k N : ℕ) (u : LvlK K₀ k) (hN : 0 < N) (hu : u ≠ 0)
    (h : ∃ (z : LvlK K₀ k) (c : K₀), c ≠ 0 ∧ z ^ N = LvlK.cst k c * u) :
    ∃ z, nthRootCK k N u = some z := by
  sorry

theorem b1CoreK_correct (F : RootFinder K₀) (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc)
    (hS : (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η) :
    letI : Differential (LvlK K₀ j) := ⟨T.D⟩
    match b1CoreK T η α (integrateWithK F orc T η) (integrateWithK F orc T α) with
    | .yes m z => z ≠ 0 ∧ α = (m : LvlK K₀ j) * η + T.D z / z
    | .no => ¬ IsExpLogDerivElt η α
    | .undecided => True := by
  sorry

theorem b1FamK_correct (F : RootFinder K₀)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    OracleCorrectAllK (b1FamK F) := by
  sorry
