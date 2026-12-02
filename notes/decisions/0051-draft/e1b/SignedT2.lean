/-!
# ADR 0051, S2b-E1b: the signed texts of stage E1b-T2's statements (not compiled)

Verbatim from `Draft.lean` at `1b5df203` (signed off by the lead 2026-12-02 with rows T-1–T-11), kept
here because the draft dropped each text when it landed in `Risch/`. `scripts/gen_s2b_statements.py`
reads the theorems for the statement check (`Test/S2bStatements.lean`, section E1b-T2). Proofs elided.
-/

def DecidesBelowK (orc : ElemOracleFamK K₀) (j : ℕ) : Prop :=
  ∀ i < j, ∀ (T' : TowerK K₀ i), IsRegularTowerK T' → ∀ b α : LvlK K₀ i,
    (letI : Differential (LvlK K₀ i) := ⟨T'.D⟩; IsK₀LogForm (LvlK.cst i) α) →
    orc T' (T'.D b) α ≠ .undecided

theorem drvsK_total_k0 (orc : ElemOracleFamK K₀) (hc : OracleCorrectAllK orc) (j : ℕ)
    (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j) (T : TowerK K₀ n)
    (hreg : IsRegularTowerK T) :
    (∀ f M g, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      ∃ a, (drvsOrcK orc T).param f M g = some (a, [])) ∧
    (∀ f w, ∃ r, (drvsOrcK orc T).li f w = some (r, []) ∧ r ≠ .fail) := by
  sorry

theorem runXE_dynOrc_int_or_no (F : RootFinder K₀) (orc : ElemOracleFamK K₀)
    (hc : OracleCorrectAllK orc) (j : ℕ) (hdec : DecidesBelowK orc j) {n : ℕ} (hn : n ≤ j)
    (T : TowerK K₀ n) (hreg : IsRegularTowerK T) (f : LvlK K₀ n) :
    (∃ v logs roots, runXE (RunParamsE.dynOrc F orc) T f = .int v logs roots) ∨
      runXE (RunParamsE.dynOrc F orc) T f = .no := by
  sorry
