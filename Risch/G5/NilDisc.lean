import Risch.G5.EvQ
import Risch.JacK.DistRoots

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
  rw [norm_algebraMap_rat]
  refine Padic.norm_rat_le_one fun hd => ?_
  simp only [pInt, bne_iff_ne, ne_eq] at h
  exact h (Nat.mod_eq_zero_of_dvd hd)

lemma norm_lt_one_of_pZero (q : ℚ) (h : pZero p q = true) : ‖algebraMap ℚ 𝕂 q‖ < 1 := by
  simp only [pZero, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hi, hz⟩ := h
  rw [norm_algebraMap_rat]
  have hden : ‖((q.den : ℤ) : ℚ_[p])‖ = 1 := by
    refine le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun hlt => ?_)
    rw [Padic.norm_intCast_lt_one_iff] at hlt
    simp only [pInt, bne_iff_ne, ne_eq] at hi
    exact hi (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hlt))
  have hnum : ‖((q.num : ℤ) : ℚ_[p])‖ < 1 :=
    Padic.norm_intCast_lt_one_iff.2 (Int.dvd_of_emod_eq_zero hz)
  have hq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / ((q.den : ℤ) : ℚ_[p]) := by
    rw [← Rat.num_div_den q]; push_cast; rw [Rat.num_div_den]
  rw [hq, norm_div, hden, div_one]
  exact hnum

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

/-- A polynomial with coefficients in `p·ℤ_(p)` is `< 1` on the closed unit disc. -/
lemma norm_aeval_lt_one (a : PQ) (ha : polyZero p a = true) (θ : 𝕂) (hθ : ‖θ‖ ≤ 1) :
    ‖aeval θ (CPolynomial.toPoly a)‖ < 1 := by
  rw [aeval_eq_sum_range]
  rcases (Finset.range ((CPolynomial.toPoly a).natDegree + 1)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]; exact zero_lt_one
  obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun i => (CPolynomial.toPoly a).coeff i • θ ^ i)
  refine lt_of_le_of_lt hmax ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  have hc : pZero p (a.coeff i) = true := by
    simp only [polyZero, List.all_eq_true, List.mem_range] at ha
    exact ha i (by rw [CPolynomial.natDegree_toPoly]; exact Finset.mem_range.1 hi)
  rw [← CPolynomial.coeff_toPoly]
  calc ‖algebraMap ℚ 𝕂 (a.coeff i)‖ * ‖θ‖ ^ i ≤ ‖algebraMap ℚ 𝕂 (a.coeff i)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hθ) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact norm_lt_one_of_pZero _ hc

/-- A root of a monic `p`-integral polynomial is integral. -/
lemma norm_le_one_of_root (μ : PQ) (hm : (CPolynomial.toPoly μ).Monic) (hμ : polyInt p μ = true)
    (θ : 𝕂) (hθ : aeval θ (CPolynomial.toPoly μ) = 0) : ‖θ‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set M := CPolynomial.toPoly μ with hMdef
  set d := M.natDegree with hddef
  have hev : aeval θ M = θ ^ d + ∑ i ∈ Finset.range d, M.coeff i • θ ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range d, M.coeff i • θ ^ i‖ < ‖θ ^ d‖ := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [hd, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range d) ⟨0, Finset.mem_range.2 hd⟩ (fun i => M.coeff i • θ ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [Algebra.smul_def, norm_mul, norm_pow, norm_pow]
    have hc : pInt p (μ.coeff i) = true := by
      simp only [polyInt, List.all_eq_true, List.mem_range] at hμ
      have hi' := Finset.mem_range.1 hi
      have : μ.natDegree = d := by rw [hddef, hMdef, CPolynomial.natDegree_toPoly]
      exact hμ i (by omega)
    have h1 : ‖algebraMap ℚ 𝕂 (M.coeff i)‖ ≤ 1 := by
      rw [← CPolynomial.coeff_toPoly]; exact norm_le_one_of_pInt _ hc
    calc ‖algebraMap ℚ 𝕂 (M.coeff i)‖ * ‖θ‖ ^ i ≤ 1 * ‖θ‖ ^ i :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ < ‖θ‖ ^ d := by
          rw [one_mul]; exact pow_lt_pow_right₀ hgt (Finset.mem_range.1 hi)
  have heq : ‖aeval θ M‖ = ‖θ ^ d‖ :=
    Risch.JacK.norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hθ, norm_zero, norm_pow] at heq
  exact absurd heq.symm (pow_ne_zero _ (by linarith))

lemma aeval_nred (μ a : PQ) (hm : (CPolynomial.toPoly μ).Monic) (θ : 𝕂)
    (hθ : aeval θ (CPolynomial.toPoly μ) = 0) :
    aeval θ (CPolynomial.toPoly (nred μ a)) = aeval θ (CPolynomial.toPoly a) := by
  rw [nred, toPoly_mod_monic hm, ← modByMonic_eq_mod _ hm, aeval_modByMonic_eq_self_of_root hθ]

lemma aeval_powMod (μ a : PQ) (hm : (CPolynomial.toPoly μ).Monic) (θ : 𝕂)
    (hθ : aeval θ (CPolynomial.toPoly μ) = 0) :
    ∀ k, aeval θ (CPolynomial.toPoly (powMod μ a k)) = aeval θ (CPolynomial.toPoly a) ^ k
  | 0 => by rw [powMod, aeval_nred μ 1 hm θ hθ, CPolynomial.toPoly_one, map_one, pow_zero]
  | k + 1 => by
    rw [powMod, aeval_nred _ _ hm θ hθ, CPolynomial.toPoly_mul, map_mul, aeval_powMod μ a hm θ hθ k,
      pow_succ]

/-- **`nilP` puts every conjugate in the open disc.** -/
theorem norm_lt_one_of_nilP (μ a : PQ) (h : nilP p μ a = true) (θ : 𝕂)
    (hθ : aeval θ (CPolynomial.toPoly μ) = 0) : ‖aeval θ (CPolynomial.toPoly a)‖ < 1 := by
  simp only [nilP, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hlc, hμ⟩, ha⟩, hz⟩ := h
  have hm : (CPolynomial.toPoly μ).Monic := by
    rw [Monic, leadingCoeff, ← CPolynomial.natDegree_toPoly, ← CPolynomial.coeff_toPoly]; exact hlc
  have hθ1 := norm_le_one_of_root μ hm hμ θ hθ
  have hd : 1 ≤ μ.natDegree := by
    by_contra h0
    have h0' : (CPolynomial.toPoly μ).natDegree = 0 := by rw [← CPolynomial.natDegree_toPoly]; omega
    rw [Polynomial.eq_one_of_monic_natDegree_zero hm h0', map_one] at hθ
    exact one_ne_zero hθ
  have hpow := norm_aeval_lt_one _ hz θ hθ1
  rw [aeval_powMod μ _ hm θ hθ, aeval_nred μ a hm θ hθ, norm_pow] at hpow
  by_contra hge
  push Not at hge
  exact absurd hpow (not_lt.2 (one_le_pow₀ hge))

end Risch.G5
