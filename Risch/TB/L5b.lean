import Risch.TB.SatW

/-!
# ADR 0055 stage 2b-ii-a′: L5 at an exp node

In class, at a pass state of the walk, an exp node whose argument's derivative is in the span with
coordinates `r` has every `r` integral as soon as its unsplit coordinates are (`l5`): otherwise the
exp value would be algebraic over `F_p` (a radical product), hence in `F_p` (`ChainTrans`), hence in
the model, where purity (`l5_model`) and (Sat) make every coordinate integral.
-/

namespace Risch.TB.L5

open Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.PM Risch.TB.Sat Risch.TB.SF CompPoly Polynomial
open Risch.M2I Risch.PF Risch.Run Risch.FF Risch.Analytic

local notation "tp" => CPolynomial.toPoly

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K}

/-- A level element whose image is a constant is a constant. -/
theorem const_desc : ∀ (n : ℕ) (z : LvlK K₀ n) (e : K), LvlK.mapRH φ n z = LvlK.cst n e →
    ∃ d, z = LvlK.cst n d
  | 0, z, e, h => by
    by_cases he : e = 0
    · subst he; rw [map_zero] at h
      exact ⟨0, by rw [map_zero]; exact (map_eq_zero_iff _ (LvlK.mapRH φ 0).injective).mp h⟩
    obtain ⟨a₀, hz, -⟩ := frac_desc (ψ := φ) (show Frac K₀ from z) he (k := 0)
      (by rw [zpow_zero, mul_one]; exact h)
    exact ⟨a₀, by rw [hz, zpow_zero, mul_one]; rfl⟩
  | n + 1, z, e, h => by
    by_cases he : e = 0
    · subst he; rw [map_zero] at h
      exact ⟨0, by rw [map_zero]; exact (map_eq_zero_iff _ (LvlK.mapRH φ (n + 1)).injective).mp h⟩
    have he' : LvlK.cst n e ≠ 0 := (_root_.map_ne_zero _).mpr he
    obtain ⟨z', hz, hz'⟩ := frac_desc (ψ := LvlK.mapRH φ n) (show Frac (LvlK K₀ n) from z) he' (k := 0)
      (by rw [zpow_zero, mul_one]; exact h)
    obtain ⟨d, rfl⟩ := const_desc n z' e hz'
    exact ⟨d, by rw [hz, zpow_zero, mul_one]; rfl⟩

theorem embK_ofP (κ : K₀ →+* ℂ) (p : Poly K₀) :
    embK ℂ κ 0 (Frac.ofP p) = algebraMap ℂ[X] (RatFunc ℂ) ((tp p).map κ) := by
  change ratFuncMap κ (Frac.toRF (Frac.ofP p)) = _
  rw [Frac.toRF_ofP, RatFn.toRatFunc_ofPoly, ratFuncMap_algebraMap]

theorem isExpAt_unlift : ∀ {n : ℕ} {T₀ : TowerK K₀ n} {T : TowerK K n}, TLift φ T₀ T →
    ∀ {j : ℕ}, IsExpAt T j → IsExpAt T₀ j
  | _, _, _, .base, _, h => h
  | _, _, _, .log _ _ _ hT _, _, h => isExpAt_unlift hT h
  | _, _, _, .exp _ hT _, _, h => by
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (isExpAt_unlift hT h)

end Risch.TB.L5
