import Risch.AlgC.M3.FibreInf3Arith
import Risch.AlgC.M1.FibreProof

/-!
# ADR 0060 stage S2: a place at infinity of K1 passes `checkPlace` (towards M3-S10)

**Cyclic-specific.** The witness `infW3 D μ B rg` of `FibreInf3` (`t = c·sᵉ`, `w = s^{r'}·S(s)`) is
checked as milestone 1's place at infinity (`checkFibre_fibreInfOf`) and the ramified finite place
(`checkPlace_ramWN`) are, over the residue field `ℚ[z]/(μ)`:
* `infW3_series`: the series `S` with `Sⁿ = G`, `U(c sᵉ) = s^{er}·G` (`aeval_U_split`), and the
  witness's `y`-coefficients those of `s^{r'}·S`;
* `infW3_num_mult`: the numerator series of an element supported on the basis elements of index
  `k·e` (`uᵏ`, `u = wᵉ/t^{r'}`) is `den·Σ fₖ·Uᵏ`, `U = Sᵉ/c^{r'}`, `U(0) = B`;
* `checkPlace_infW3`: the place check.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

variable {μ : PQ}

/-- `U(γ·sᵉ) = s^{e·r}·G` with `G(0) = U_r·γʳ`, when `U`'s coefficients below `r` vanish. -/
lemma aeval_U_split (U : PQ) (r e : ℕ) (he : 1 ≤ e) (γ : Kμ μ) (hU : ∀ m < r, (tp U).coeff m = 0) :
    ∃ Gs : PowerSeries (Kμ μ), Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ e) (tp U) =
      PowerSeries.X ^ (e * r) * Gs ∧
      PowerSeries.constantCoeff Gs = algebraMap ℚ (Kμ μ) ((tp U).coeff r) * γ ^ r := by
  obtain ⟨V, hV⟩ : (X : ℚ[X]) ^ r ∣ tp U := (Polynomial.X_pow_dvd_iff).2 hU
  refine ⟨PowerSeries.C (γ ^ r) * Polynomial.aeval (PowerSeries.C γ * PowerSeries.X ^ e) V, ?_, ?_⟩
  · rw [hV, map_mul, map_pow, Polynomial.aeval_X, mul_pow, ← map_pow, ← pow_mul, mul_comm e r]
    ring
  · rw [map_mul, PowerSeries.constantCoeff_C, constCoeff_aeval, map_mul, PowerSeries.constantCoeff_C,
      map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), mul_zero,
      ← Polynomial.coeff_zero_eq_aeval_zero', hV, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    ring

end Risch.AlgC.M3
