import Risch.JacK.LamPow
import Risch.JacK.LogCongr

/-!
# ADR 0027 K5 (Step 6): the log congruence for a pair of distinguished polynomials

`ell W V = Σ_{n≥1} (Sₙ(W) − Sₙ(V)) zⁿ/n` solves T1's equation with `P = W*`, `Q = V*` (`ell_eq`,
from T3 `psum_gen`), so T1 (`log_congr`) gives `ell_congr`: `W* ≡ V* (mod p^μ)` ⇒
`ell ≡ −(W* − V*) (mod p^{μ+1})` (THEOREM-K Step 6).
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

/-- `ℓ(W, V) = Σ_{n ≥ 1} (Sₙ(W) − Sₙ(V)) zⁿ / n` (`= −log(W*/V*)`). -/
noncomputable def ell (W V : Polynomial ℤ_[p]) : PSQ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (psumZ W n - psumZ V n) / n

lemma X_mul_derivative_ell (W V : Polynomial ℤ_[p]) :
    PowerSeries.X * ∂ (ell W V) =
      PowerSeries.mk (fun n => if n = 0 then 0 else psumZ W n) -
        PowerSeries.mk (fun n => if n = 0 then 0 else psumZ V n) := by
  ext n
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, ell, map_sub,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero n),
      if_neg (Nat.succ_ne_zero n), if_neg (Nat.succ_ne_zero n)]
    have : ((n : ℚ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; field_simp

/-- **`ℓ` solves T1's equation**: `W* V* ℓ′ = −((W*)′ V* − W* (V*)′)`. -/
theorem ell_eq {W V : Polynomial ℤ_[p]} (hW : W.Monic) (hV : V.Monic) :
    revPS W * revPS V * ∂ (ell W V) = -(∂ (revPS W) * revPS V - revPS W * ∂ (revPS V)) := by
  have hX : (PowerSeries.X : PSQ) ≠ 0 := PowerSeries.X_ne_zero
  apply mul_left_cancel₀ hX
  have h1 := psum_gen hW
  have h2 := psum_gen hV
  have e := X_mul_derivative_ell W V
  linear_combination (revPS W * revPS V) * e + revPS V * h1 - revPS W * h2

lemma constantCoeff_ell (W V : Polynomial ℤ_[p]) : PowerSeries.constantCoeff (ell W V) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ell, PowerSeries.coeff_mk, if_pos rfl]

lemma constantCoeff_revPS {W : Polynomial ℤ_[p]} (hW : W.Monic) :
    PowerSeries.constantCoeff (revPS W) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, revPS, Risch.Jac.Padic.coeff_ps,
    coeff_zero_reverse, hW.leadingCoeff]; simp

lemma bdd_revPS_sub_one {V : Polynomial ℤ_[p]} (hV : Risch.Jac.Padic.Dist V) :
    Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (revPS V - 1) := fun n => by
  rw [map_sub, revPS, Risch.Jac.Padic.coeff_ps, PowerSeries.coeff_one]
  have h2 := hV.2
  rw [Ideal.mem_map_C_iff] at h2
  rcases n with _ | n
  · rw [coeff_zero_reverse, hV.1.leadingCoeff, if_pos rfl]; simp
  rw [if_neg (Nat.succ_ne_zero n), sub_zero, coeff_reverse]
  by_cases hn : n + 1 ≤ V.natDegree
  · rw [revAt_le hn]
    have hm := h2 (V.natDegree - (n + 1))
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), sub_zero] at hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm
    rw [← hc, PadicInt.coe_mul, norm_mul, PadicInt.norm_coe, PadicInt.norm_coe, PadicInt.norm_p]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one c)
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]; simp

/-- **T1 applied to a pair of distinguished polynomials**: if `W* ≡ V* (mod p^μ)`, `μ ≥ 1`, then
`ℓ(W, V) ≡ −(W* − V*) (mod p^{μ+1})`. -/
theorem ell_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {W V : Polynomial ℤ_[p]}
    (hW : Risch.Jac.Padic.Dist W) (hV : Risch.Jac.Padic.Dist V)
    (hδ : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (revPS W - revPS V)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ell W V + (revPS W - revPS V)) :=
  log_congr hp2 hμ (constantCoeff_revPS hW.1) (constantCoeff_revPS hV.1) (bdd_revPS_sub_one hV) hδ
    (constantCoeff_ell W V) (ell_eq hW.1 hV.1)

end Risch.JacK
