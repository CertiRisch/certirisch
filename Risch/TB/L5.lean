import Risch.TB.SatK
import Risch.TB.PureM
import Risch.Const.UniqK

/-!
# ADR 0055 stage 2b-ii-a′: L5 in the model

The model images of the descended tower's radicals (`embK`): an exp radical is its level variable
(`embK_rad_exp`); a monomial is a level-0 element times powers of exp variables (`embK_monL`); a
constant is `ιM` of a constant (`algebraMap_eq_ιM`). With `mo_pure` and `ord_dvd_of_pow` this gives
L5's two conclusions in the model (`l5_model`): every exp coordinate is integral, and at every root
the split radicals' coordinates sum to an integer, the unsplit radicals' and the constant's
contributions written out (review P3).
-/

namespace Risch.TB.L5

open Polynomial Risch Risch.S2 Risch.TB.AI Risch.TB.R3 Risch.TB.PM

set_option linter.unusedSectionVars false

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] (κ : K₀ →+* ℂ)

theorem algebraMap_eq_ιM : ∀ (n : ℕ) (c : ℂ), algebraMap ℂ (MO ℂ n) c = ιM n (RatFunc.C c)
  | 0, _ => rfl
  | n + 1, c => by
    rw [algebraMap_MO]
    show RatFunc.C (algC ℂ n c) = RatFunc.C (ιM n (RatFunc.C c))
    rw [← algebraMap_MO, algebraMap_eq_ιM n c]

theorem embK_upZ : ∀ (n : ℕ) (R : LvlK K₀ 0), embK ℂ κ n (upZ n R) = ιM n (embK ℂ κ 0 R)
  | 0, _ => rfl
  | n + 1, R => by rw [upZ_succ, embK_up, embK_upZ n]; rfl

theorem embK_rad_exp : ∀ {n : ℕ} (T : TowerK K₀ n) (j : Fin n), IsExpAt T j →
    embK ℂ κ n (T.rad j) = genM n j
  | _, .base, j, _ => Fin.elim0 j
  | m + 1, .snoc T st, j, hj => by
    refine Fin.lastCases (motive := fun j => IsExpAt (T.snoc st) j → embK ℂ κ (m + 1)
      ((T.snoc st).rad j) = genM (m + 1) j) (fun h => ?_) (fun i h => ?_) j hj
    · cases st with
      | log u hu => exact absurd h (not_isExpAt_log T u hu)
      | exp b =>
        rw [genM_last]
        simp only [TowerK.rad, Fin.lastCases_last]
        exact embK_t ℂ κ m
    · rw [rad_snoc_cs, embK_up, embK_rad_exp T i (isExpAt_of_snoc i.2 h), genM_castSucc]

/-- A monomial's model image: a level-0 element times powers of the exp variables. -/
theorem embK_monL {n : ℕ} {T : TowerK K₀ n} {v : LvlK K₀ n} (h : MonL T v) :
    ∃ R : RatFunc ℂ, R ≠ 0 ∧ ∃ k : Fin n → ℤ, embK ℂ κ n v = ιM n R * ∏ i, genM n i ^ k i := by
  obtain ⟨R₀, hR₀, k, hk, rfl, -⟩ := monL_decomp h
  refine ⟨embK ℂ κ 0 R₀, (_root_.map_ne_zero _).mpr hR₀, k, ?_⟩
  rw [map_mul, embK_upZ]
  congr 1
  unfold radProdK
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀]
  by_cases hi : k i = 0
  · rw [hi, zpow_zero, zpow_zero]
  · rw [embK_rad_exp κ T i (hk i hi)]

end Risch.TB.L5
