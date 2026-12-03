/-!
# ADR 0051, S2b-E1b: the signed texts of stage E1b-T3's theorems (not compiled)

Verbatim from `Draft.lean` at `9fd5f588` (E1b-K-S2 `b1AtK_k0log` and B-S7 as amended by decision (a),
signed off 2026-12-02), kept here because the draft dropped each text when it landed in `Risch/`.
`scripts/gen_s2b_statements.py` reads them for the statement check (section E1b-T3). Proofs elided.
-/

theorem b1AtK_k0log (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) {j : ℕ} (T : TowerK K₀ j)
    (hreg : IsRegularTowerK T) (b α : LvlK K₀ j)
    (hα : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst j) α) :
    b1FamK F T (T.D b) α ≠ .undecided := by
  sorry

theorem RunParamsE.dyn_total (F : RootFinder K₀) (hF : F.Complete)
    (hS : ∀ orc : ElemOracleFamK K₀, OracleCorrectAllK orc →
      (RunParamsE.dynOrc F orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn F).TotalE checkTowerS := by
  sorry

theorem RunParamsE.dyn_total_FQ {k : ℕ} (rep : Risch.TB.FQRep)
    (hrep : RepLawful rep)
    (hS : ∀ orc : ElemOracleFamK (Risch.FF.FQ k), OracleCorrectAllK orc →
      (RunParamsE.dynOrc (rootFinderFQ rep) orc).SoundE.{0} checkTowerS) :
    (RunParamsE.dyn (rootFinderFQ (k := k) rep)).TotalE checkTowerS :=
  RunParamsE.dyn_total _ (rootFinderFQ_complete rep hrep) hS
