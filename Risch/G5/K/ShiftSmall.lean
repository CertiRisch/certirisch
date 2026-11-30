import Risch.G5.K.SheetInt
import Risch.G5.Base.ShiftSmall

/-!
# K0-3: ADR 0038 P4, part 16 over `K`: all sheets small ⇒ every coordinate small

`shift_smallσ`: `main`'s `shift_small` with `algebraMap ℚ ℚ_[p]` replaced by `σ₀ : K →+* ℚ_[p]`
(class σ (kind 1), for every `σ₀`): `sheets_sep` over `ℤ_p`, then divide by the unit `Y₀ʲ`. `main`'s
`norm_ι`, `mem_max_iff` (over `ℤ_[p]`), `sheets_sep`, `coeff_mul_mem` and the `IntP` lemmas are reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

/-- **All sheets small ⇒ every coordinate small.** -/
theorem shift_smallσ (σ₀ : K →+* ℚ_[p]) (n : ℕ) (hn : IsUnit ((n : ℕ) : ℤ_[p])) (ζ : ℤ_[p])
    (hζ : IsPrimitiveRoot ζ n)
    (xA : K) (hx : ‖σ₀ xA‖ ≤ 1) (Y₀ : PowerSeries ℚ_[p]) (hY₀ : G5.IntPS Y₀)
    (hYu : ‖PowerSeries.constantCoeff Y₀‖ = 1) (b : Fin n → Polynomial K)
    (hb : ∀ j i, ‖σ₀ ((b j).coeff i)‖ ≤ 1) (K' : ℕ)
    (hS : ∀ r < n, ∀ i < K',
      ‖PowerSeries.coeff i (sheetExpσ σ₀ xA (PowerSeries.C (ι ζ ^ r) * Y₀) b)‖ < 1) :
    ∀ j : Fin n, ∀ i < K',
      ‖(((b j).map σ₀).comp (X + Polynomial.C (σ₀ xA))).coeff i‖ < 1 := by
  classical
  set Bp : Fin n → ℚ_[p][X] := fun j => ((b j).map σ₀).comp (X + Polynomial.C (σ₀ xA)) with hBp
  have hBi : ∀ j, G5.IntPS (Bp j : PowerSeries ℚ_[p]) := fun j =>
    G5.intPS_coe _ (G5.intP_shift _ (fun i => by rw [coeff_map]; exact hb j i) _ hx)
  set Bz : Fin n → PowerSeries ℤ_[p] := fun j => G5.liftZ _ (hBi j) with hBz
  set U : PowerSeries ℤ_[p] := G5.liftZ Y₀ hY₀ with hU
  set F : Fin n → PowerSeries ℤ_[p] := fun j => Bz j * U ^ (j : ℕ) with hF
  have hsheet : ∀ r : ℕ, PowerSeries.map ι (∑ j : Fin n, PowerSeries.C (ζ ^ (r * (j : ℕ))) * F j) =
      sheetExpσ σ₀ xA (PowerSeries.C (ι ζ ^ r) * Y₀) b := by
    intro r
    rw [map_sum, sheetExpσ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hF, hBz, hU, map_mul, map_pow, G5.map_liftZ, PowerSeries.map_C]
    rw [mul_pow]
    simp only [hBp]
    ring
  have hmem : ∀ r < n, ∀ i < K', PowerSeries.coeff i
      (∑ j : Fin n, PowerSeries.C (ζ ^ (r * (j : ℕ))) * F j) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro r hr i hi
    rw [G5.mem_max_iff, ← G5.norm_ι, ← PowerSeries.coeff_map, hsheet]
    exact hS r hr i hi
  have hFj := G5.sheets_sep _ hn hζ F K' hmem
  have hUu : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU,
      G5.liftZ, PowerSeries.coeff_mk, PadicInt.isUnit_iff]
    change ‖((G5.toZp _ _ : ℤ_[p]) : ℚ_[p])‖ = 1
    rw [G5.coe_toZp, PowerSeries.coeff_zero_eq_constantCoeff_apply, hYu]
  intro j i hi
  have hB : Bz j = F j * (↑hUu.unit⁻¹ : PowerSeries ℤ_[p]) ^ (j : ℕ) := by
    rw [hF, mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, mul_one]
  have h1 := G5.coeff_mul_mem _ (F j) ((↑hUu.unit⁻¹ : PowerSeries ℤ_[p]) ^ (j : ℕ)) K' (hFj j) i hi
  rw [← hB, G5.mem_max_iff, ← G5.norm_ι, ← PowerSeries.coeff_map, hBz, G5.map_liftZ,
    Polynomial.coeff_coe] at h1
  exact h1

end Risch.G5.K
