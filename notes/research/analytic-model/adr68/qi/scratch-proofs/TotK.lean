
/-! scratch: ADR 0008 S5's totality (`Risch/Build/Totality.lean`) ported to `buildK` over any `ConstCoords` field,
without the report checks (QI-T `runQ_ne_buildFailed` needs only: never `failed`, and a `.rep` passes `repOfK`). -/

namespace Risch.M2I

open Risch Risch.Run Risch.Exp Risch.P11b Risch.S2 Risch.TB
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]

/-- The builder's exponent list `kⱼ = N·rⱼ`, `N = denL r`. -/
def kListK {n : ℕ} (r : Fin n → ℚ) : List ℤ :=
  (List.finRange n).map fun j => ((denL r : ℚ) * r j).num

theorem kListK_length {n : ℕ} (r : Fin n → ℚ) : (kListK r).length = n := by simp [kListK]

theorem vecOf_kListK {n : ℕ} (r : Fin n → ℚ) (j : Fin n) :
    vecOf (kListK r) n j = ((denL r : ℚ) * r j).num := by
  simp [vecOf, kListK, List.getD_eq_getElem?_getD]

theorem combZ_kListK {n : ℕ} (r : Fin n → ℚ) (g : Fin n → LvlK K n) :
    combZ (vecOf (kListK r) n) g = (denL r : LvlK K n) * combQK r g := by
  unfold combZ combQK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vecOf_kListK, denL_mul_num]
  push_cast
  ring

theorem constOfK_of_const {n : ℕ} {T : TowerK K n} (hT : IsRegularTowerK T) {a : LvlK K n}
    (h : T.D a = 0) : ∃ q, constOfK a = some q := by
  obtain ⟨q, rfl⟩ := hT a h
  exact ⟨q, constOfK_cst n q⟩

theorem D_combZK {n : ℕ} (T : TowerK K n) (k : Fin n → ℤ) :
    T.D (combZ k T.theta) = combZ k T.w := by
  unfold combZ
  rw [D_combQKS]
  exact congrArg _ (funext fun i => D_thetaK T i)

theorem D_natCast_mulK {n : ℕ} (T : TowerK K n) (N : ℕ) (v : LvlK K n) :
    T.D ((N : LvlK K n) * v) = (N : LvlK K n) * T.D v := by
  rw [Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

theorem D_expConstK {n : ℕ} (T : TowerK K n) (v : LvlK K n) (r : Fin n → ℚ)
    (hr : combQK r T.w = T.D v) :
    T.D ((denL r : LvlK K n) * v - combZ (vecOf (kListK r) n) T.theta) = 0 := by
  rw [map_sub, D_natCast_mulK, D_combZK, combZ_kListK, hr, sub_self]

theorem D_logConstK {n : ℕ} (T : TowerK K n) (v : LvlK K n) (hv : v ≠ 0) (r : Fin n → ℚ)
    (hr : combQK r T.w = T.D v / v) :
    T.D (v ^ denL r / radProdK (vecOf (kListK r) n) T.rad) = 0 := by
  have hρ : ∀ i, T.rad i ≠ 0 := fun i => (TowerK.rad_specS T i).1
  obtain ⟨hR, hlog⟩ := logDeriv_radProdKS T (vecOf (kListK r) n) T.rad hρ
  have hw : ∀ i, T.D (T.rad i) / T.rad i = T.w i := fun i => by
    rw [(TowerK.rad_specS T i).2, mul_div_cancel_right₀ _ (hρ i)]
  have hR' : T.D (radProdK (vecOf (kListK r) n) T.rad) =
      combZ (vecOf (kListK r) n) T.w * radProdK (vecOf (kListK r) n) T.rad := by
    rw [← div_mul_cancel₀ (T.D _) hR, hlog]
    congr 1
    unfold combZ combQK
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hw]; push_cast; ring
  have hN := denL_pos r
  rw [Derivation.leibniz_div, hR', combZ_kListK, hr, Derivation.leibniz_pow]
  obtain ⟨N', hN'⟩ : ∃ N', denL r = N' + 1 := ⟨denL r - 1, by omega⟩
  rw [hN', Nat.add_sub_cancel, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
  apply mul_eq_zero_of_right
  simp only [smul_eq_mul, div_eq_mul_inv]
  rw [pow_succ]
  have hv' : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  linear_combination (-(radProdK (vecOf (kListK r) n) T.rad * ((N' + 1 : ℕ) : LvlK K n) * v ^ N' *
    T.D v)) * hv'

/-- What one `decideK` result must satisfy (reports: no claim here). -/
def DecideGoodK (sub : List (ExprK K)) (s : St K) (p : ℕ) : Except (Option (ReportK K)) Ann → Prop
  | .ok a => ∃ s', visitOne sub s p a = .ok s' ∧ IsRegularTowerK s'.T
  | .error (some _) => True
  | .error none => False

end Risch.M2I
