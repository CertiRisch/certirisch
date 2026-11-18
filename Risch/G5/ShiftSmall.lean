import Risch.G5.SheetSep

/-!
# ADR 0038 P4, part 16: all sheets small ⇒ every coordinate small

`shift_small`: if on every sheet `ζʳ·Y₀` (`r < n`) the expansion `Σ_j b_j(x_A + t)(ζʳY₀)ʲ` has its
first `K` coefficients in `p·ℤ_p`, then so does every `b_j(x_A + t)` (`sheets_sep` over `ℤ_p`, then
divide by the unit `Y₀ʲ`).
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

lemma norm_ι (z : ℤ_[p]) : ‖ι z‖ = ‖z‖ := PadicInt.norm_coe z

lemma mem_max_iff (z : ℤ_[p]) : z ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ ‖z‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

/-- **All sheets small ⇒ every coordinate small.** -/
theorem shift_small (n : ℕ) (hn : IsUnit ((n : ℕ) : ℤ_[p])) (ζ : ℤ_[p]) (hζ : IsPrimitiveRoot ζ n)
    (xA : ℚ) (hx : ‖((xA : ℚ) : ℚ_[p])‖ ≤ 1) (Y₀ : PowerSeries ℚ_[p]) (hY₀ : IntPS Y₀)
    (hYu : ‖PowerSeries.constantCoeff Y₀‖ = 1) (b : Fin n → Polynomial ℚ)
    (hb : ∀ j i, ‖(((b j).coeff i : ℚ) : ℚ_[p])‖ ≤ 1) (K : ℕ)
    (hS : ∀ r < n, ∀ i < K,
      ‖PowerSeries.coeff i (sheetExp xA (PowerSeries.C (ι ζ ^ r) * Y₀) b)‖ < 1) :
    ∀ j : Fin n, ∀ i < K,
      ‖(((b j).map (algebraMap ℚ ℚ_[p])).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).coeff i‖ < 1 := by
  classical
  set Bp : Fin n → ℚ_[p][X] := fun j =>
    ((b j).map (algebraMap ℚ ℚ_[p])).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p])) with hBp
  have hBi : ∀ j, IntPS (Bp j : PowerSeries ℚ_[p]) := fun j =>
    intPS_coe _ (intP_shift _ (fun i => by rw [coeff_map, eq_ratCast]; exact hb j i) _ hx)
  set Bz : Fin n → PowerSeries ℤ_[p] := fun j => liftZ _ (hBi j) with hBz
  set U : PowerSeries ℤ_[p] := liftZ Y₀ hY₀ with hU
  set F : Fin n → PowerSeries ℤ_[p] := fun j => Bz j * U ^ (j : ℕ) with hF
  -- the sheets over `ℤ_p`
  have hsheet : ∀ r : ℕ, PowerSeries.map ι (∑ j : Fin n, PowerSeries.C (ζ ^ (r * (j : ℕ))) * F j) =
      sheetExp xA (PowerSeries.C (ι ζ ^ r) * Y₀) b := by
    intro r
    rw [map_sum, sheetExp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF, hBz, hU, map_mul, map_pow, map_liftZ, PowerSeries.map_C]
    rw [mul_pow]
    simp only [hBp]
    ring
  have hmem : ∀ r < n, ∀ i < K, PowerSeries.coeff i
      (∑ j : Fin n, PowerSeries.C (ζ ^ (r * (j : ℕ))) * F j) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro r hr i hi
    rw [mem_max_iff, ← norm_ι, ← PowerSeries.coeff_map, hsheet]
    exact hS r hr i hi
  have hFj := sheets_sep _ hn hζ F K hmem
  -- divide by the unit `Y₀ʲ`
  have hUu : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU,
      liftZ, PowerSeries.coeff_mk, PadicInt.isUnit_iff]
    change ‖((toZp _ _ : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [coe_toZp, PowerSeries.coeff_zero_eq_constantCoeff_apply, hYu]
  intro j i hi
  have hB : Bz j = F j * (↑hUu.unit⁻¹ : PowerSeries ℤ_[p]) ^ (j : ℕ) := by
    rw [hF, mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, mul_one]
  have h1 := coeff_mul_mem _ (F j) ((↑hUu.unit⁻¹ : PowerSeries ℤ_[p]) ^ (j : ℕ)) K (hFj j) i hi
  rw [← hB, mem_max_iff, ← norm_ι, ← PowerSeries.coeff_map, hBz, map_liftZ,
    Polynomial.coeff_coe] at h1
  exact h1

end Risch.G5
