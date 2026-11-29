import Risch.G5.EvQ
import Risch.JacK.DistRoots
import Risch.G5.K.NilDisc
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P3c, part 2 (P8): `nilP` puts every conjugate in the open unit disc

For `μ` monic with `p`-integral coefficients and `θ ∈ ℚ̄_p` a root of `μ`: `‖θ‖ ≤ 1`; a polynomial
with `p`-integral coefficients takes values of norm `≤ 1` at `θ`; and `nilP p μ a` (G5-D5) gives
`‖a(θ)‖ < 1` (`norm_lt_one_of_nilP`): `(a mod μ)^{deg μ} ≡ 0 (mod p, μ)`.
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

lemma norm_algebraMap_rat (q : ℚ) : ‖algebraMap ℚ 𝕂 q‖ = ‖(q : ℚ_[p])‖ := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ_[p] 𝕂, norm_algebraMap', eq_ratCast]

lemma norm_le_one_of_pInt (q : ℚ) (h : pInt p q = true) : ‖algebraMap ℚ 𝕂 q‖ ≤ 1 := by
  have h2 : ‖Risch.G5.K.embσ (algebraMap ℚ ℚ_[p]) q‖ ≤ 1 :=
    Risch.G5.K.norm_le_one_of_pIntσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) q ((Risch.K0.G5C.pIntK_eq q).trans h)
  erw [Risch.K0.G5C.embσ_alg] at h2; exact h2

/-- A polynomial with `p`-integral coefficients is `≤ 1` on the closed unit disc. -/
lemma norm_aeval_le_one (a : PQ) (ha : polyInt p a = true) (θ : 𝕂) (hθ : ‖θ‖ ≤ 1) :
    ‖aeval θ (CPolynomial.toPoly a)‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  have hc : pInt p (a.coeff i) = true := by
    simp only [polyInt, List.all_eq_true, List.mem_range] at ha
    exact ha i (by rw [CPolynomial.natDegree_toPoly]; exact Finset.mem_range.1 hi)
  rw [← CPolynomial.coeff_toPoly]
  calc ‖algebraMap ℚ 𝕂 (a.coeff i)‖ * ‖θ‖ ^ i ≤ 1 * 1 :=
        mul_le_mul (norm_le_one_of_pInt _ hc) (pow_le_one₀ (norm_nonneg _) hθ) (by positivity)
          zero_le_one
    _ = 1 := one_mul 1

/-- A root of a monic `p`-integral polynomial is integral. -/
lemma norm_le_one_of_root (μ : PQ) (hm : (CPolynomial.toPoly μ).Monic) (hμ : polyInt p μ = true)
    (θ : 𝕂) (hθ : aeval θ (CPolynomial.toPoly μ) = 0) : ‖θ‖ ≤ 1 :=
  Risch.G5.K.norm_le_one_of_rootσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) μ hm ((Risch.K0.G5C.polyIntK_eq μ).trans hμ) θ
    (by erw [Risch.K0.G5C.embσ_alg, ← aeval_def]; exact hθ)

/-- **`nilP` puts every conjugate in the open disc.** -/
theorem norm_lt_one_of_nilP (μ a : PQ) (h : nilP p μ a = true) (θ : 𝕂)
    (hθ : aeval θ (CPolynomial.toPoly μ) = 0) : ‖aeval θ (CPolynomial.toPoly a)‖ < 1 := by
  have h2 : ‖(CPolynomial.toPoly a).eval₂ (Risch.G5.K.embσ (algebraMap ℚ ℚ_[p])) θ‖ < 1 :=
    Risch.G5.K.norm_lt_one_of_nilPσ (Risch.K0.G5C.Rp p) (Risch.K0.G5C.realizes_alg (p := p)) μ a ((Risch.K0.G5C.nilPK_eq μ a).trans h) θ
      (by erw [Risch.K0.G5C.embσ_alg, ← aeval_def]; exact hθ)
  erw [Risch.K0.G5C.embσ_alg, ← aeval_def] at h2; exact h2

end Risch.G5
