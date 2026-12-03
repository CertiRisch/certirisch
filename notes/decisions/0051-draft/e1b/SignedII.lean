/-!
# ADR 0051, S2b-E1b: the signed texts of stage E1b-ii′'s theorems (not compiled)

B-S5d `liNonLogK_ofQ` and B-S5e `rdeDynK_ofQ` verbatim from the E1b draft at `29e93142` (as amended by the
lead's decision (i), 2026-12-03: `hS` at `ℚ` first). `scripts/gen_s2b_statements.py` reads them (section
E1b-ii′). Proofs elided.
-/

theorem liNonLogK_ofQ
    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →
      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)
    {n : ℕ} (T : Tower n) (hreg : IsRegularTower T)
    (hT : Risch.PF.logTowerB T = false) (lc w : Lvl n) (a : LIAnswer (Lvl n))
    (h : (Risch.P11b.drvs Risch.B1.b1Fam T).li lc w = some (a, [])) :
    liKind (liNonLogK (K₀ := ℚ) rootFinderQ T lc w) = liKind a := by
  sorry

theorem rdeDynK_ofQ
    (hS : ∀ orc : ElemOracleFamK ℚ, OracleCorrectAllK orc →
      (RunParamsE.dynOrc rootFinderQ orc).SoundE.{0} checkTowerS)
    {n : ℕ} (T : Tower n) (b g : Lvl n) (hreg : IsRegularTower (T.snoc (.exp b)))
    (i : ℤ) (hi : i ≠ 0) :
    (∀ y, Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .sol y → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .sol y) ∧
    (Risch.P11b.rdeFromParam (Risch.P11b.drvs Risch.B1.b1Fam T).param ((i : Lvl n) * T.D b) g =
        .no → rdeDynK (K₀ := ℚ) rootFinderQ T b ((i : Lvl n) * T.D b) g = .no) := by
  sorry
