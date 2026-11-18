import Risch.G5.S1Prep

/-!
# ADR 0038 S1, part 2: the disc data on sheet `0`

`unit_split`: if a distinguished `W^N` divides `S ∈ ℤ_p⟦t⟧` and `S ≡ t^{N·deg W} (mod p)`, then
`S = W^N·h` with `h` a unit and `S − t^{N deg W} = p·G₁`. `disc5` packages a differential `ω` with
these as ADR 0023's `Disc` (zeros `W^N`, poles `t^{N deg W}`, `u = h`, `B = G₁`); `disc5_hyp` is its
`Hyp`.
-/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])
local notation "𝔪" => IsLocalRing.maximalIdeal ℤ_[p]

/-- **`S = W^N·h`, `h` a unit, `S − t^K = p·G₁`.** -/
theorem unit_split (S : PowerSeries ℤ_[p]) (W : ℤ_[p][X]) (hW : W.IsDistinguishedAt 𝔪) (N : ℕ)
    (hdiv : ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣ S)
    (hsmall : ∀ k, PowerSeries.coeff k (S - PowerSeries.X ^ (N * W.natDegree)) ∈ 𝔪) :
    ∃ h hinv G₁ : PowerSeries ℤ_[p], h * hinv = 1 ∧ S = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h ∧
      S - PowerSeries.X ^ (N * W.natDegree) = PowerSeries.C (p : ℤ_[p]) * G₁ := by
  classical
  obtain ⟨h, hh⟩ := hdiv
  -- `S − t^K = p·G₁`
  have hex : ∀ k, ∃ w : ℤ_[p], w * (p : ℤ_[p]) =
      PowerSeries.coeff k (S - PowerSeries.X ^ (N * W.natDegree)) := fun k => by
    have := hsmall k
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at this
    exact this
  choose w hw using hex
  set G₁ := PowerSeries.mk w
  have hG : S - PowerSeries.X ^ (N * W.natDegree) = PowerSeries.C (p : ℤ_[p]) * G₁ := by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← hw k, mul_comm]
  -- `h` is a unit: compare the coefficients `K = N·deg W`
  set K := N * W.natDegree
  have hWN : (W ^ N).IsDistinguishedAt 𝔪 := isDistinguishedAt_pow hW N
  have hdegWN : (W ^ N).natDegree = K := by rw [hW.monic.natDegree_pow]
  have hcK : PowerSeries.coeff K S - PowerSeries.constantCoeff h ∈ 𝔪 := by
    rw [hh, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, ← hdegWN, hWN.monic.coeff_natDegree, one_mul, add_sub_cancel_right]
    refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_right _ _ ?_
    rw [Polynomial.coeff_coe]
    exact hWN.mem (Finset.mem_range.1 ha)
  have hK1 : PowerSeries.coeff K S - 1 ∈ 𝔪 := by
    have := hsmall K
    rwa [map_sub, PowerSeries.coeff_X_pow_self] at this
  have hu : IsUnit (PowerSeries.constantCoeff h) := by
    by_contra hnu
    have h0 : PowerSeries.constantCoeff h ∈ 𝔪 := (IsLocalRing.mem_maximalIdeal _).2 hnu
    have : (1 : ℤ_[p]) ∈ 𝔪 := by
      have := Ideal.sub_mem _ (Ideal.add_mem _ hcK h0) hK1
      convert this using 1; ring
    exact ((IsLocalRing.mem_maximalIdeal _).1 this) isUnit_one
  obtain ⟨u, hu'⟩ := (PowerSeries.isUnit_iff_constantCoeff.2 hu)
  refine ⟨h, ↑u⁻¹, G₁, ?_, hh, hG⟩
  rw [← hu', Units.mul_inv]

/-- **The disc datum.** -/
noncomputable def disc5 (ω : PowerSeries ℚ_[p]) (W : ℤ_[p][X]) (N : ℕ)
    (h hinv G₁ : PowerSeries ℤ_[p]) : Risch.Jac.Padic.Disc p :=
  ⟨ω, Risch.Jac.Padic.integ ω, W ^ N, (X ^ W.natDegree) ^ N, PowerSeries.map ι h,
    PowerSeries.map ι hinv, PowerSeries.map ι G₁⟩

theorem disc5_hyp (ω : PowerSeries ℚ_[p]) (hω : IntPS ω) (W : ℤ_[p][X]) (hW : W.IsDistinguishedAt 𝔪)
    (N : ℕ) (S h hinv G₁ : PowerSeries ℤ_[p]) (hh : h * hinv = 1)
    (hS : S = ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h)
    (hG : S - PowerSeries.X ^ (N * W.natDegree) = PowerSeries.C (p : ℤ_[p]) * G₁) :
    (disc5 ω W N h hinv G₁).Hyp := by
  refine ⟨hω, Risch.Jac.Padic.derivative_integ ω, dist_of_isDist (isDistinguishedAt_pow hW N),
    ?_, intPS_map _, intPS_map _, ?_, intPS_map _, ?_⟩
  · show Risch.Jac.Padic.Dist ((X ^ W.natDegree) ^ N)
    rw [← pow_mul]; exact dist_X_pow _
  · show PowerSeries.map ι h * PowerSeries.map ι hinv = 1
    rw [← map_mul, hh, map_one]
  · show PowerSeries.map ι h * Risch.Jac.Padic.ps (W ^ N) =
      Risch.Jac.Padic.ps ((X ^ W.natDegree) ^ N) + (p : ℚ_[p]) • PowerSeries.map ι G₁
    rw [ps_eq_map, ps_eq_map, PowerSeries.smul_eq_C_mul, mul_comm, ← map_mul, ← hS,
      show (p : ℚ_[p]) = ι (p : ℤ_[p]) by simp, ← PowerSeries.map_C, ← map_mul, ← hG, ← pow_mul,
      Polynomial.coe_pow, Polynomial.coe_X, mul_comm W.natDegree N, ← map_add, add_sub_cancel]

end Risch.G5
