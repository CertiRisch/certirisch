/-!
# ADR 0051, S2b-E1b: the signed texts of stage E1b-K1's theorems (not compiled)

Verbatim from `Draft.lean` at `9fd5f588` (signed off by the lead 2026-12-02: E1b-K's M-1 decisions and
decision (a); E1b-S2 and E1b-S4 in the E1b-i draft's sign-off), kept here because the draft dropped
each text when its proof landed in `Risch/`. `scripts/gen_s2b_statements.py` reads them for the
statement check (`Test/S2bStatements.lean`, section E1b-K1). Proofs are elided (`sorry` in the text).
-/

def _root_.Risch.PLDQ.K0Log {n : ℕ} {T : TowerK K₀ n} (q : PLDQ T) : Prop :=
  letI : Differential (LvlK K₀ q.j) := ⟨(T.prefix q.j (by have := q.hj; omega)).D⟩
  IsK₀LogForm (LvlK.cst q.j) q.α

def DrvQK (orc : ElemOracleFamK K₀) {n : ℕ} (T : TowerK K₀ n) : Prop :=
  (∀ f M g a qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) f) →
      (drvsOrcK orc T).param f M g = some (a, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ f w r qs, (drvsOrcK orc T).li f w = some (r, qs) → ∀ q ∈ qs, q.K0Log) ∧
  (∀ α r qs, (letI : Differential (LvlK K₀ n) := ⟨T.D⟩; IsK₀LogForm (LvlK.cst n) α) →
      logDeriv3K orc T α = some (r, qs) → ∀ q ∈ qs, q.K0Log)

theorem drvsK_k0log (orc : ElemOracleFamK K₀) :
    ∀ {n : ℕ} (T : TowerK K₀ n), IsRegularTowerK T → DrvQK orc T := by
  sorry

theorem nthRootCK_sound (k N : ℕ) (u z : LvlK K₀ k) (h : nthRootCK k N u = some z) :
    ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst k c * u := by
  sorry

theorem b1TargetK_some {j : ℕ} (T : TowerK K₀ j) (hreg : IsRegularTowerK T) (η α : LvlK K₀ j)
    (hηr : letI : Differential (LvlK K₀ j) := ⟨T.D⟩; ¬ IsLogDerivRadical η)
    (cη : TowerIntegralCertK T η) (cα : TowerIntegralCertK T α)
    (hcη : checkTowerIntegralK T η cη = true) (hcα : checkTowerIntegralK T α cα = true)
    (hrη : cη.roots = []) (hrα : cα.roots = []) (m : ℤ) (N : ℕ) (u : LvlK K₀ j)
    (h : b1TargetK T cη cα = some (m, N, u)) (m' : ℤ) (z : LvlK K₀ j) (hz : z ≠ 0)
    (hsol : α = (m' : LvlK K₀ j) * η + T.D z / z) :
    m' = m ∧ 0 < N ∧ u ≠ 0 ∧ ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst j c * u := by
  sorry
