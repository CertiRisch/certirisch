import Risch.Const.RunNoK

/-!
# ADR 0039 M2: today's parameters satisfy `Sound` (`ofQ_sound`'s components)

At `K₀ = ℚ` the model over `K₀` is today's (`embK_ofQ`, `MDK_ofQ`), so today's model lemmas
(`logStage_no`, `limitedIntegrateX_no`) give the parameters' `no` obligations in the model, and
`transfer_negativeK` / `LI_no_transfer` carry them to every realization over `ℚ`.
-/

namespace Risch.S2

open Risch Risch.Run Polynomial
open scoped Differential

universe u

set_option linter.unusedSectionVars false

/-- At `ℚ` the model embedding over `K₀` is today's. -/
theorem embK_ofQ (C : Type u) [Field C] [CharZero C] :
    ∀ n, embK C (algebraMap ℚ C) n = emb C n
  | 0 => rfl
  | n + 1 => by
    show (ratFuncMap (embK C (algebraMap ℚ C) n)).comp _ = (ratFuncMap (emb C n)).comp _
    rw [embK_ofQ C n]

/-- At `ℚ` the model derivation over `K₀` is today's. -/
theorem MDK_ofQ (C : Type u) [Field C] [CharZero C] :
    ∀ {n} (T : Tower n), MDK C (algebraMap ℚ C) T = MD C T
  | 0, .base => rfl
  | n + 1, .snoc T (.log u hu) => by
    show (letI : Differential (MO C n) := ⟨MDK C (algebraMap ℚ C) T⟩;
        monomialDerivation (RatFunc.C (embK C (algebraMap ℚ C) n (T.D u / u)))) =
      (letI : Differential (MO C n) := ⟨MD C T⟩;
        monomialDerivation (RatFunc.C (emb C n (T.D u / u))))
    rw [MDK_ofQ C T, embK_ofQ]
  | n + 1, .snoc T (.exp b) => by
    show (letI : Differential (MO C n) := ⟨MDK C (algebraMap ℚ C) T⟩;
        monomialDerivation (RatFunc.C (embK C (algebraMap ℚ C) n (T.D b)) * RatFunc.X)) =
      (letI : Differential (MO C n) := ⟨MD C T⟩;
        monomialDerivation (RatFunc.C (emb C n (T.D b)) * RatFunc.X))
    rw [MDK_ofQ C T, embK_ofQ]

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀]

/-- **`LI`'s `no` carried from the model to every realization over `K₀`** (through
`RealizationK.equivModel`). -/
theorem LI_no_transfer {n : ℕ} {T : TowerK K₀ n} {C L : Type u} [Field C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (hreg : IsRegularTowerK T) (ρ : RealizationK T C L)
    (lc w : LvlK K₀ n)
    (hmodel : letI : Differential (MO C n) := ⟨MDK C ρ.κ T⟩;
      ¬ ∃ b c : MO C n, c′ = 0 ∧ embK C ρ.κ n lc = b′ + c * embK C ρ.κ n w) :
    ¬ ∃ b c : L, c′ = 0 ∧ ρ.ρ lc = b′ + c * ρ.ρ w := by
  let _ : Differential (MO C n) := ⟨MDK C ρ.κ T⟩
  rintro ⟨b, c, hc, he⟩
  set Φ := ρ.equivModel hreg
  have hΦ : ∀ y : L, (Φ.symm y)′ = Φ.symm y′ := fun y => by
    apply Φ.injective
    change Φ (MDK C ρ.κ T (Φ.symm y)) = _
    rw [ρ.equivModel_MD hreg, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hemb : ∀ a, embK C ρ.κ n a = Φ.symm (ρ.ρ a) := fun a => by
    apply Φ.injective
    rw [AlgEquiv.apply_symm_apply, ρ.equivModel_emb hreg]
  refine hmodel ⟨Φ.symm b, Φ.symm c, by rw [hΦ, hc, map_zero], ?_⟩
  rw [hemb, hemb, he, map_add, map_mul, hΦ]

end Risch.S2
