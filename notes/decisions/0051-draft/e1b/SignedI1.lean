/-!
# ADR 0051, S2b-E1b: the signed texts of stage E1b-i′'s theorems (not compiled)

E1b-S3 `b1TargetK_ofQ` verbatim from the E1b draft at `29e93142`; `isK₀LogForm_not_c1` verbatim from
`notes/decisions/0051-draft/v3.4/Draft.lean` (v3.4, signed 2026-12-01; identical to v3.3's), where
`IsK₀LogForm` is the draft's definition, now `Risch.QLog.IsK₀LogForm` (same body; the statement check
opens `Risch.QLog`). `scripts/gen_s2b_statements.py` reads them (section E1b-i′). Proofs elided.
-/

theorem b1TargetK_ofQ {j : ℕ} (T : Tower j) (hreg : IsRegularTower T) (η α : Lvl j)
    (hηr : letI : Differential (Lvl j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCert T η) (cα : TowerIntegralCert T α)
    (hcη : checkTowerIntegral T η cη = true) (hcα : checkTowerIntegral T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) :
    (b1TargetK (K₀ := ℚ) T cη.toK cα.toK).isNone = (Risch.B1.b1Target T cη cα).isNone ∧
      ((b1TargetK (K₀ := ℚ) T cη.toK cα.toK).map (·.1)) = ((Risch.B1.b1Target T cη cα).map (·.1)) := by
  sorry

theorem isK₀LogForm_not_c1 [Differential (FQ 1)] [Fact (∀ c : FQ 1, c′ = 0)] :
    ¬ IsK₀LogForm ((algebraMap (FQ 1) (RatFunc (FQ 1))).comp (Risch.TB.liftHom 0 1))
      (algebraMap (FQ 1) (RatFunc (FQ 1)) (FQ.fvar 1 1) / RatFunc.X) := by
  sorry
