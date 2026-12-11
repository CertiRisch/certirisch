import Risch.TB.NL.RXPush

/-!
# ADR 0063 step 2: exp and log rewrites are exact (`rwE`, `rwL`)

With an empty ledger and zero shifts, an exp rewrite's value is `Π ρⱼ^{kⱼ}` and a log rewrite's is
`Σ (kⱼ/N) θⱼ`, exactly: `cS`'s `E` and `Lg` are inverse homomorphisms between `A` and `P`.
-/

namespace Risch.TB.NL

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I CompPoly Risch.TB.SF Risch.TB.R3 Risch.Analytic
open Risch.Build (ExpLog)
open scoped Differential

set_option linter.unusedSectionVars false

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀] [Field K] [DecidableEq K]
  [CharZero K] [ConstSpan K] {φ : K₀ →+* K} {z₀ : ℂ} {κ'' : K₀ →+* M z₀} {S : ExpLog (M z₀)}
  {e₀ : ExprK K₀}

theorem RX.combQK_lift {s : StC K} (I : RX φ κ'' S e₀ s) (r : Fin s.n → ℚ) :
    combQK r s.T.theta = LvlK.mapRH φ s.n (combQK r I.T₀.theta) := by
  unfold combQK
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_ratCast, I.hθl]

theorem RX.radProdK_lift {s : StC K} (I : RX φ κ'' S e₀ s) (k : Fin s.n → ℤ) :
    radProdK k s.T.rad = LvlK.mapRH φ s.n (radProdK k I.T₀.rad) := by
  unfold radProdK
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zpow₀, I.hrl]

theorem RX.φ₀_combQK {s : StC K} (I : RX φ κ'' S e₀ s) (r : Fin s.n → ℚ) :
    I.φ₀ (combQK r I.T₀.theta) = ∑ j, (r j : M z₀) * I.φ₀ (I.T₀.theta j) := by
  unfold combQK
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_ratCast]

theorem RX.φ₀_radProdK {s : StC K} (I : RX φ κ'' S e₀ s) (k : Fin s.n → ℤ) :
    I.φ₀ (radProdK k I.T₀.rad) = ∏ j, S.E (I.φ₀ (I.T₀.theta j)) ^ k j := by
  unfold radProdK
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_zpow₀, (I.hthr j).2.2]

/-- **An exp rewrite is exact.** -/
theorem RX.act_rwE (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {b₀ : ExprK K₀}
    (hdA : b₀.eval κ'' S (X z₀) ∈ S.A) {vb : LvlK K s.n} (h₁ : ActX φ κ'' S b₀ I.φ₀ vb)
    {k : List ℤ} (hvb : vb = combZ (vecOf k s.n) s.T.theta + LvlK.cst s.n 0) :
    ActX φ κ'' S (.exp b₀) I.φ₀ (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n 1) := by
  obtain ⟨v₀, rfl, he⟩ := h₁
  have hv₀ : v₀ = combQK (fun j => (vecOf k s.n j : ℚ)) I.T₀.theta := by
    apply (LvlK.mapRH φ s.n).injective
    rw [hvb, ← I.combQK_lift]; simp [combZ]
  refine ⟨radProdK (vecOf k s.n) I.T₀.rad, by rw [I.radProdK_lift]; simp, ?_⟩
  show S.E (b₀.eval κ'' S (X z₀)) = _
  rw [he, hv₀, I.φ₀_combQK, I.φ₀_radProdK, ← E_zsum S Finset.univ _ _ (fun j _ => (I.hthr j).1)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul]; push_cast; ring

/-- **A log rewrite is exact.** -/
theorem RX.act_rwL (hι : Function.Injective φ) {s : StC K} (I : RX φ κ'' S e₀ s) {b₀ : ExprK K₀}
    (hdP : b₀.eval κ'' S (X z₀) ∈ S.P) {vb : LvlK K s.n} (h₁ : ActX φ κ'' S b₀ I.φ₀ vb)
    {N : ℕ} (hN : N ≠ 0) {k : List ℤ}
    (hpow : vb ^ N = LvlK.cst s.n 1 * radProdK (vecOf k s.n) s.T.rad) :
    ActX φ κ'' S (.log b₀) I.φ₀
      (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n 0) := by
  obtain ⟨v₀, rfl, he⟩ := h₁
  have hp₀ : v₀ ^ N = radProdK (vecOf k s.n) I.T₀.rad := by
    apply (LvlK.mapRH φ s.n).injective
    rw [map_pow, hpow, I.radProdK_lift]; simp
  refine ⟨combQK (fun j => (vecOf k s.n j : ℚ) / N) I.T₀.theta, by rw [I.combQK_lift]; simp, ?_⟩
  show S.Lg (b₀.eval κ'' S (X z₀)) = _
  have hNL : ((N : ℤ) : M z₀) ≠ 0 := by exact_mod_cast hN
  have h1 := Lg_pow S hdP N
  rw [he, ← map_pow, hp₀, I.φ₀_radProdK, Lg_zprod S Finset.univ _ _ (fun j _ => (I.hthr j).1)] at h1
  rw [he, I.φ₀_combQK]
  apply mul_left_cancel₀ hNL
  rw [← zsmul_eq_mul, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul]; push_cast
  field_simp

end Risch.TB.NL
