import Risch.AlgC.M3.ResInfSer
import Risch.AlgC.M2.Scale
import Risch.G5.K.PowSer

/-!
# ADR 0060 stage S3: `powSer` over ℚ reads `F^{m/g}` and `F⁻¹` (for `infCoef`)

G5's `powSer_specσ` (over `K = ℚ`, `σ = id`) with:
* `F = Qᵍ`, `Q = mk (rootC g 1 F)` (milestone 1's `rootC_pow`): `powSer (m/g) F` lists `Q^m`;
* `G = F⁻¹`: `powSer (−1) F` lists `F⁻¹`.
-/

namespace Risch.AlgC.M3

open Polynomial Risch.G5 Risch.AlgC.M1

/-- A coefficient list as a power series. -/
noncomputable def psL (l : List ℚ) : PowerSeries ℚ := PowerSeries.mk (sget l)

lemma powSer_eq_K (α : ℚ) (F : List ℚ) (N : ℕ) : Risch.GC.K.powSerK α F N = powSer α F N := by
  have h := Risch.AlgC.M2.powSerK_map (K := ℚ) (RingHom.id ℚ) α F N
  simpa using h

/-- `powSer` reads `G` when `F(0) = 1`, `G(0) = 1`, `F·G′ = α·F′·G`. -/
lemma powSer_read (α : ℚ) (F : List ℚ) (hF0 : sget F 0 = 1) (G : PowerSeries ℚ)
    (hG0 : PowerSeries.coeff 0 G = 1)
    (hode : psL F * PowerSeries.derivative G = PowerSeries.C α * PowerSeries.derivative (psL F) * G)
    (N k : ℕ) (hk : k < N) : sget (powSer α F N) k = PowerSeries.coeff k G := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h := Risch.G5.K.powSer_specσ (K := ℚ) (RingHom.id ℚ) α F (psL F) G m
    (fun i _ => by simp [psL, PowerSeries.coeff_mk, Risch.GC.K.sgetK, sget])
    (by rw [psL, PowerSeries.coeff_mk]; exact hF0) hG0 (by simpa using hode) k (by omega)
  rw [powSer_eq_K] at h
  simpa [Risch.GC.K.sgetK, sget] using h

/-- **`powSer (m/g) F` lists `Q^m`**, `Qᵍ = F`, `Q(0) = 1`. -/
lemma powSer_root (g : ℕ) (hg : 1 ≤ g) (F : List ℚ) (hF0 : sget F 0 = 1) (m N k : ℕ) (hk : k < N) :
    sget (powSer ((m : ℚ) / g) F N) k =
      PowerSeries.coeff k ((PowerSeries.mk (rootC g 1 (sget F))) ^ m) := by
  set Q := PowerSeries.mk (rootC g 1 (sget F)) with hQ
  have hQg : Q ^ g = psL F := rootC_pow g 1 (sget F) (by rw [one_pow, hF0]) (by
    rw [one_pow, mul_one]; exact_mod_cast (show g ≠ 0 by omega))
  have hQ0 : PowerSeries.coeff 0 Q = 1 := by rw [hQ, PowerSeries.coeff_mk, rootC_zero]
  refine powSer_read _ F hF0 _ ?_ ?_ N k hk
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ0,
      one_pow]
  · rw [← hQg]
    simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hg' : (g : PowerSeries ℚ) = PowerSeries.C (g : ℚ) := by simp
    have hgc : (g : ℚ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have e1 : Q ^ g * Q ^ (m - 1) = Q ^ (g - 1) * Q ^ m := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hC : PowerSeries.C ((m : ℚ) / g) * (g : PowerSeries ℚ) = (m : PowerSeries ℚ) := by
      rw [hg', ← map_mul, div_mul_cancel₀ _ hgc]; simp
    calc Q ^ g * ((m : PowerSeries ℚ) * (Q ^ (m - 1) * PowerSeries.derivative Q))
        = (m : PowerSeries ℚ) * (Q ^ g * Q ^ (m - 1)) * PowerSeries.derivative Q := by ring
      _ = (m : PowerSeries ℚ) * (Q ^ (g - 1) * Q ^ m) * PowerSeries.derivative Q := by rw [e1]
      _ = (PowerSeries.C ((m : ℚ) / g) * (g : PowerSeries ℚ)) * (Q ^ (g - 1) * Q ^ m) * PowerSeries.derivative Q := by
        rw [hC]
      _ = PowerSeries.C ((m : ℚ) / g) * ((g : PowerSeries ℚ) * (Q ^ (g - 1) * PowerSeries.derivative Q)) * Q ^ m := by
        ring

/-- **`powSer (−1) F` lists `F⁻¹`** (`F(0) = 1`). -/
lemma powSer_inv (F : List ℚ) (hF0 : sget F 0 = 1) (N k : ℕ) (hk : k < N) :
    sget (powSer (-1) F N) k = PowerSeries.coeff k (psL F)⁻¹ := by
  have hc : PowerSeries.constantCoeff (psL F) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, psL, PowerSeries.coeff_mk, hF0]; exact one_ne_zero
  refine powSer_read _ F hF0 _ ?_ ?_ N k hk
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, psL, PowerSeries.coeff_mk, hF0, inv_one]
  · have h1 : psL F * (psL F)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
    have h2 := congrArg (PowerSeries.derivative) h1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h2
    rw [map_neg, map_one, neg_one_mul]
    linear_combination h2
