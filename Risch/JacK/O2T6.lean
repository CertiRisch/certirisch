import Risch.JacK.O2Lam
import Risch.JacK.Phase1

/-!
# ADR 0027 K5 (T8): a conjugate pair's T6 data

`Δ = 2B` (`B` the `√a`-coordinate of `W*`), `ℓ = L₀`: support on the columns `1..k` (`hsupp_conj`),
`Δ ≡ 0 (mod p)` (`bdd_conj`), and the congruence from T2 (`cong_conj`).
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "PSQ" => PowerSeries ℚ_[p]

lemma norm_two_q (hp2 : p ≠ 2) : ‖(2 : ℚ_[p])‖ = 1 := by
  have h := Risch.JacK.two_norm_one (p := p) hp2
  rwa [show (2 : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) 2 by rw [map_ofNat],
    norm_algebraMap'] at h

/-- Support of a conjugate pair's `Δ = 2B`: the columns `1, …, k`. -/
lemma hsupp_conj {W : Polynomial Q.R} (hW : W.Monic) {k : ℕ} (hWk : W.natDegree = k) {n : ℕ}
    (hn : n ∉ (Finset.range k).image (· + 1)) :
    PowerSeries.coeff n (2 * coordB W) = 0 := by
  rw [show (2 : PSQ) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul, coordB,
    PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [coeff_zero_reverse, hW.leadingCoeff, (cu_cv_of (x := (1 : Q.R)) (u := 1) (v := 0) (by simp)).2]
    simp
  · have hk : k < n := by
      by_contra h
      exact hn (Finset.mem_image.2 ⟨n - 1, Finset.mem_range.2 (by omega), by omega⟩)
    rw [coeff_reverse, revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      (cu_cv_of (x := (0 : Q.R)) (u := 0) (v := 0) (by simp)).2]
    simp

lemma bdd_conj (hp2 : p ≠ 2) {W : Polynomial Q.R} (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) :
    Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (2 * coordB W) := fun n => by
  rw [show (2 : PSQ) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul, norm_mul,
    norm_two_q hp2, one_mul, coordB, PowerSeries.coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [coeff_zero_reverse, hW.monic.leadingCoeff, (cu_cv_of (x := (1 : Q.R)) (u := 1) (v := 0) (by simp)).2]
    simp
  · exact (norm_coord_le_of_mem_max (coord_lower_mem hW hn)).2

lemma cong_conj (hp2 : p ≠ 2) {W : Polynomial Q.R}
    (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {μ : ℕ} (hμ : 1 ≤ μ)
    (h : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (2 * coordB W)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ell0 W + 2 * coordB W) := by
  refine conj_ell_congr hp2 hμ hW fun n => ?_
  have := h n
  rwa [show (2 : PSQ) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul, norm_mul,
    norm_two_q hp2, one_mul] at this

end Risch.JacK.O2
