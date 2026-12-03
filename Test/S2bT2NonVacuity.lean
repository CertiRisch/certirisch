import Risch.S2b.K1.Total

/-!
# ADR 0051 E1b-T2: non-vacuity of `DecidesBelowK` (row T-11; the lead, 2026-12-02)

The classical oracle (`yes` with a chosen witness when `α = m·η + Dz/z` holds, else `no`) is correct
(`OracleCorrectAllK`) and never `undecided`, so it satisfies `DecidesBelowK _ j` at every level `j`;
an instance on a real tower: at `ℚ(x)` (`TowerK.base`), `1/x` against `η = Dx = 1`. So the hypotheses
of `drvsK_total_k0` and `runXE_dynOrc_int_or_no` are jointly satisfiable.
-/

set_option autoImplicit false

namespace Risch.S2b.E1b.NonVacuity

open Risch Risch.Run Risch.S2 Risch.QLog Risch.Exp Risch.P11b Risch.S2b Risch.S2b.E1b
open scoped Differential

noncomputable def orcClassical {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] :
    ElemOracleFamK K₀ := fun {j} T η α => by
  classical
  letI : Differential (LvlK K₀ j) := ⟨T.D⟩
  exact if h : IsExpLogDerivElt η α then .yes h.choose h.choose_spec.choose else .no

theorem orcClassical_correct {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] :
    OracleCorrectAllK (orcClassical (K₀ := K₀)) := by
  intro j T _ η α _
  classical
  letI : Differential (LvlK K₀ j) := ⟨T.D⟩
  unfold orcClassical
  by_cases h : IsExpLogDerivElt η α
  · simp only [dif_pos h]
    exact h.choose_spec.choose_spec
  · simp only [dif_neg h]
    exact h

theorem orcClassical_decides {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    (j : ℕ) : DecidesBelowK (orcClassical (K₀ := K₀)) j := by
  intro i _ T _ b α _
  classical
  unfold orcClassical
  dsimp only
  split <;> exact fun h => by cases h

/-- On a real tower: `ℚ(x)`, `η = Dx = 1`, `α = 1/x`. -/
example : orcClassical (K₀ := ℚ) (TowerK.base : TowerK ℚ 0) ((TowerK.base : TowerK ℚ 0).D (LvlK.x 0))
    (1 / LvlK.x 0) ≠ .undecided :=
  orcClassical_decides 1 0 (by omega) TowerK.base IsRegularTowerK.base (LvlK.x 0) (1 / LvlK.x 0) (by
    have hD : (TowerK.base : TowerK ℚ 0).D (LvlK.x 0) = 1 := Tower.D_base_x
    refine ⟨0, [(1, LvlK.x 0)], fun p hp => by
      rw [List.mem_singleton] at hp; subst hp; exact LvlK.x_ne_zero (K := ℚ) 0, ?_⟩
    show 1 / LvlK.x 0 = (TowerK.base : TowerK ℚ 0).D 0 + _
    simp [hD])

/-- Jointly satisfiable: both hypotheses of `runXE_dynOrc_int_or_no` hold for `orcClassical`. -/
theorem t2_hyps_nonvacuous {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    (j : ℕ) : OracleCorrectAllK (orcClassical (K₀ := K₀)) ∧ DecidesBelowK (orcClassical (K₀ := K₀)) j :=
  ⟨orcClassical_correct, orcClassical_decides j⟩

end Risch.S2b.E1b.NonVacuity
