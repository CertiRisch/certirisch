import Risch.JacK.EvAt
import Risch.Jac.Disc.DerivRec

/-!
# ADR 0027 K3 (M-1): the zeros of `A + B·y` in a pair disc (rational centre)

In the disc of `x = c` (`c ∈ ℤ_p`) with the branch `Y ∈ ℤ_p⟦t⟧` (`Y² = f(c + t)`, `Y(0)` a unit),
`G = A(c + t) + B(c + t)·Y` has a Weierstrass factorization `G = Z·h`. If `A² − B²f = κ·U^N` over
`ℚ̄_p`, `A + B·V` vanishes at the roots of `U`, and `A`, `B` have no common root where `V ≠ 0`, then
`Z`'s roots are exactly the roots `α` of `U` in the disc on the `+` branch (`V(α) ≡ Y(0)`), shifted
by `c`, each `N` times (`pair_roots`). The `−` branch's roots are the zeros of `A − B·Y`.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma aeval_sh (β : 𝕂) (c : ℤ_[p]) (A : ℤ_[p][X]) :
    aeval β (A.comp (X + C c)) = (A.map ψ).eval (β + ψ c) := by
  rw [aeval_comp, eval_map_algebraMap]
  simp

lemma evAt_sh {m : ℤ_[p][X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {β : 𝕂}
    (hβ : aeval β m = 0) (c : ℤ_[p]) (A : ℤ_[p][X]) :
    evAt m hm β hβ (sh c A) = (A.map ψ).eval (β + ψ c) := by
  rw [sh, evAt_coe, aeval_sh]

lemma norm_lt_one_of_aeval_dist {m : ℤ_[p][X]}
    (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {β : 𝕂} (hβ : aeval β m = 0) :
    ‖β‖ < 1 :=
  norm_lt_one_of_root_dist hm (by rw [eval_map_algebraMap]; exact hβ)

/-- **The branch at a zero of `A + B·Y`**: at a root `β` of a distinguished divisor of
`A(c + t) + B(c + t)·Y`, the value `V(α)` (`α = c + β`, `V(α)² = f(α)`, `A(α) + B(α)V(α) = 0`,
`A`, `B` not both zero at `α`) is on `Y`'s branch: `V(α) ≡ Y(0)`. -/
theorem branch_of_root {f A B : ℤ_[p][X]} {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : ℤ_[p][X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hdeg : 1 ≤ m.natDegree) {β : 𝕂} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries ℤ_[p]) ∣ sh c A + sh c B * Y) {Vα : 𝕂}
    (hV : Vα ^ 2 = (f.map ψ).eval (β + ψ c))
    (hF2 : (A.map ψ).eval (β + ψ c) + (B.map ψ).eval (β + ψ c) * Vα = 0)
    (hF3 : ¬((A.map ψ).eval (β + ψ c) = 0 ∧ (B.map ψ).eval (β + ψ c) = 0)) :
    ‖Vα - ψ (PowerSeries.constantCoeff Y)‖ < 1 := by
  have hβ1 := norm_lt_one_of_aeval_dist hm hβ
  set y := evAt m hm β hβ Y with hydef
  have hy2 : y ^ 2 = (f.map ψ).eval (β + ψ c) := by
    rw [hydef, ← map_pow, hY, evAt_sh]
  obtain ⟨hy1, hyr⟩ := evAt_integral hm hβ hβ1 hdeg Y
  rw [← hydef] at hy1 hyr
  have hG : (A.map ψ).eval (β + ψ c) + (B.map ψ).eval (β + ψ c) * y = 0 := by
    have := evAt_eq_zero_of_dvd hm hβ hdvd
    rwa [map_add, map_mul, evAt_sh, evAt_sh] at this
  have hY0n : ‖ψ (PowerSeries.constantCoeff Y)‖ = 1 := by
    rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hY0
  have hy0 : y ≠ 0 := by
    intro h0
    have : rd (ψ (PowerSeries.constantCoeff Y)) = 0 := by
      rw [← hyr, h0]; exact (rd_eq_zero_iff (by simp)).2 (by simp)
    rw [rd_eq_zero_iff hY0n.le, hY0n] at this
    exact lt_irrefl _ this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hV.trans hy2.symm) with h | h
  · rw [h]
    exact (rd_eq_iff hy1 hY0n.le).1 hyr
  · exfalso
    apply hF3
    have hB : (B.map ψ).eval (β + ψ c) = 0 := by
      have h2 : (2 : 𝕂) * ((B.map ψ).eval (β + ψ c) * Vα) = 0 := by
        linear_combination hF2 - hG + (B.map ψ).eval (β + ψ c) * h
      have hVne : Vα ≠ 0 := by rw [h]; exact neg_ne_zero.2 hy0
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_right hVne
    refine ⟨?_, hB⟩
    rw [hB, zero_mul, add_zero] at hF2; exact hF2

/-- The same on the other branch: a root of a distinguished divisor of `A − B·Y` has `V(α) ≡ −Y(0)`. -/
theorem branch_of_root' {f A B : ℤ_[p][X]} {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : ℤ_[p][X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hdeg : 1 ≤ m.natDegree) {β : 𝕂} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries ℤ_[p]) ∣ sh c A - sh c B * Y) {Vα : 𝕂}
    (hV : Vα ^ 2 = (f.map ψ).eval (β + ψ c))
    (hF2 : (A.map ψ).eval (β + ψ c) + (B.map ψ).eval (β + ψ c) * Vα = 0)
    (hF3 : ¬((A.map ψ).eval (β + ψ c) = 0 ∧ (B.map ψ).eval (β + ψ c) = 0)) :
    ‖Vα + ψ (PowerSeries.constantCoeff Y)‖ < 1 := by
  have h := branch_of_root (Y := -Y) (by rw [neg_sq, hY])
    (by rw [map_neg]; exact hY0.neg) hm hdeg hβ (by rwa [mul_neg, ← sub_eq_add_neg]) hV hF2 hF3
  rwa [map_neg, map_neg, sub_neg_eq_add] at h

end Risch.JacK
