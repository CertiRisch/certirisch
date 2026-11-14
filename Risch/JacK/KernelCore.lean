import Risch.JacK.LogCongr

/-!
# ADR 0027 T6: the linear-algebraic core of Theorem K (Steps 6–8; stage K1)

T6 (signed off 2026-11-14 with K0–K5; ADR 0027 Appendix A, v2, verbatim statement). Discs `i` carry
unit weights `κ i`, integral Taylor coefficients `c i j n`, "logarithms" `ℓ i` and differences `Δ i`
supported on finite column sets; the log congruence holds at every level `μ ≥ 1`; every `Λ_j`
vanishes; the reduced column matrix has full rank. Then every `Δ i = 0`.

Proof: if some `Δ i ≠ 0`, let `p^{−μ}` (`μ ≥ 1`) be the largest norm of a coefficient. The
congruence at `μ` gives `‖ℓ + Δ‖ ≤ p^{−(μ+1)}`, so `Λ_j = 0` makes
`‖Σ_cols κ c Δ‖ ≤ p^{−(μ+1)}` for every `j`; but `x = p^μ Δ` (the column vector) is integral with a
unit entry, so the rank hypothesis gives some `j` with `‖Σ_cols κ c Δ‖ = p^{−μ}`.
-/

open PowerSeries Risch.Jac.Padic

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]

/-- **T6 (Steps 6–8, the linear-algebraic core).** Discs `i` with unit weights `κ i`, integral
Taylor coefficients `c i j n`, "logarithms" `ℓ i` and differences `Δ i` (supported on the finite
column sets `cols i`) satisfying the log congruence at every level `μ ≥ 1`; if every `Λ_j` vanishes
and the reduced column matrix has full rank (an integral vector with a unit entry is sent to a
vector with a unit entry), then every `Δ i = 0`. -/
theorem kernel_core {ι : Type*} [Fintype ι] {g : ℕ} (κ : ι → ℚ_[p]) (hκ : ∀ i, ‖κ i‖ = 1)
    (c : ι → Fin g → ℕ → ℚ_[p]) (hc : ∀ i j n, ‖c i j n‖ ≤ 1)
    (ℓ Δ : ι → PSQ) (cols : ι → Finset ℕ)
    (hsupp : ∀ i n, n ∉ cols i → PowerSeries.coeff n (Δ i) = 0)
    (hΔ1 : ∀ i, Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Δ i))
    (hcong : ∀ μ : ℕ, 1 ≤ μ → (∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (Δ i)) →
      ∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ℓ i + Δ i))
    (hsum : ∀ i j, Summable (fun n => c i j n * PowerSeries.coeff n (ℓ i)))
    (hΛ : ∀ j, ∑ i, κ i * ∑' n, c i j n * PowerSeries.coeff n (ℓ i) = 0)
    (hrank : ∀ x : (Σ i, cols i) → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j, ‖∑ col, κ col.1 * c col.1 j col.2 * x col‖ = 1) :
    ∀ i, Δ i = 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨n0, hn0⟩ : ∃ n, PowerSeries.coeff n (Δ i0) ≠ 0 := by
    by_contra h; push Not at h; exact hi0 (PowerSeries.ext fun n => by simpa using h n)
  -- the largest coefficient norm, over the columns
  set S : Finset (Σ _ : ι, ℕ) := Finset.univ.sigma cols
  have hS0 : (⟨i0, n0⟩ : Σ _ : ι, ℕ) ∈ S := by
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and]
    by_contra h; exact hn0 (hsupp i0 n0 h)
  obtain ⟨⟨i1, n1⟩, h1S, hmax⟩ := S.exists_max_image
    (fun col => ‖PowerSeries.coeff col.2 (Δ col.1)‖) ⟨_, hS0⟩
  set z := PowerSeries.coeff n1 (Δ i1) with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have := hmax _ hS0
    simp only [h0, norm_zero] at this
    exact hn0 (norm_le_zero_iff.1 this)
  set v := z.valuation
  have hzn : ‖z‖ = (p : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hz0
  have hv1 : 1 ≤ v := by
    have h := hΔ1 i1 n1
    rw [← hz, hzn, ← zpow_neg_one] at h
    have := (zpow_le_zpow_iff_right₀ hp1).1 h
    omega
  set μ := v.toNat
  have hμv : (μ : ℤ) = v := Int.toNat_of_nonneg (by omega)
  have hμ1 : 1 ≤ μ := by omega
  -- every coefficient is bounded by `p^{-μ}`
  have hbdd : ∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (Δ i) := by
    intro i n
    by_cases hn : n ∈ cols i
    · have := hmax ⟨i, n⟩ (by simp [S, hn])
      rw [hμv, ← hzn]; exact this
    · rw [hsupp i n hn, norm_zero]; exact zpow_nonneg hp0.le _
  have hcg := hcong μ hμ1 hbdd
  -- the column vector `p^μ Δ`
  set x : (Σ i, cols i) → ℚ_[p] := fun col =>
    (p : ℚ_[p]) ^ (-(μ : ℤ)) * PowerSeries.coeff (col.2 : ℕ) (Δ col.1) with hx
  have hpμ : ‖(p : ℚ_[p]) ^ (-(μ : ℤ))‖ = (p : ℝ) ^ (μ : ℤ) := by
    rw [Padic.norm_p_zpow, neg_neg]
  have hxle : ∀ col, ‖x col‖ ≤ 1 := by
    intro col
    rw [hx, norm_mul, hpμ]
    have := hbdd col.1 col.2
    calc (p : ℝ) ^ (μ : ℤ) * ‖PowerSeries.coeff (col.2 : ℕ) (Δ col.1)‖
        ≤ (p : ℝ) ^ (μ : ℤ) * (p : ℝ) ^ (-(μ : ℤ)) :=
          mul_le_mul_of_nonneg_left this (zpow_nonneg hp0.le _)
      _ = 1 := by rw [← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
  have hxeq : ‖x ⟨i1, ⟨n1, by simpa [S] using h1S⟩⟩‖ = 1 := by
    simp only [hx, norm_mul, hpμ]
    rw [← hz, hzn, ← hμv, ← zpow_add₀ hp0.ne', add_neg_cancel, zpow_zero]
  obtain ⟨j, hj⟩ := hrank x hxle ⟨_, hxeq⟩
  -- the same sum, from `Λ_j = 0`, is small
  have hsplit : ∀ i, ∑' n, c i j n * PowerSeries.coeff n (ℓ i) =
      ∑' n, c i j n * PowerSeries.coeff n (ℓ i + Δ i) -
        ∑ n ∈ cols i, c i j n * PowerSeries.coeff n (Δ i) := by
    intro i
    have hfin : Summable (fun n => c i j n * PowerSeries.coeff n (Δ i)) :=
      summable_of_ne_finset_zero (s := cols i) (fun n hn => by rw [hsupp i n hn, mul_zero])
    have hts : ∑' n, c i j n * PowerSeries.coeff n (Δ i) =
        ∑ n ∈ cols i, c i j n * PowerSeries.coeff n (Δ i) :=
      tsum_eq_sum (fun n hn => by rw [hsupp i n hn, mul_zero])
    rw [← hts]
    have e : (fun n => c i j n * PowerSeries.coeff n (ℓ i + Δ i)) =
        fun n => c i j n * PowerSeries.coeff n (ℓ i) + c i j n * PowerSeries.coeff n (Δ i) := by
      funext n; rw [map_add]; ring
    rw [e, Summable.tsum_add (hsum i j) hfin]; ring
  have hsmall : ∀ i, ‖κ i * ∑' n, c i j n * PowerSeries.coeff n (ℓ i + Δ i)‖ ≤
      (p : ℝ) ^ (-((μ : ℤ) + 1)) := by
    intro i
    rw [norm_mul, hκ, one_mul]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun n => ?_)
    rw [norm_mul]
    calc ‖c i j n‖ * ‖PowerSeries.coeff n (ℓ i + Δ i)‖ ≤ 1 * (p : ℝ) ^ (-((μ : ℤ) + 1)) :=
          mul_le_mul (hc i j n) (hcg i n) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hcol : ∑ col : (Σ i, cols i), κ col.1 * c col.1 j col.2 * x col =
      (p : ℚ_[p]) ^ (-(μ : ℤ)) * ∑ i, κ i * ∑ n ∈ cols i, c i j n * PowerSeries.coeff n (Δ i) := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (cols i)]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hx]; ring
  have hΛj := hΛ j
  simp only [hsplit, mul_sub, Finset.sum_sub_distrib] at hΛj
  have heq : ∑ i, κ i * ∑ n ∈ cols i, c i j n * PowerSeries.coeff n (Δ i) =
      ∑ i, κ i * ∑' n, c i j n * PowerSeries.coeff n (ℓ i + Δ i) := by
    linear_combination -hΛj
  have hle : ‖∑ i, κ i * ∑ n ∈ cols i, c i j n * PowerSeries.coeff n (Δ i)‖ ≤
      (p : ℝ) ^ (-((μ : ℤ) + 1)) := by
    rw [heq]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg hp0.le _)
      (fun i _ => hsmall i)
  rw [hcol, norm_mul, hpμ] at hj
  have : (p : ℝ) ^ (μ : ℤ) * (p : ℝ) ^ (-((μ : ℤ) + 1)) < 1 := by
    rw [← zpow_add₀ hp0.ne', show (μ : ℤ) + -((μ : ℤ) + 1) = -1 by ring, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ hp1
  have := mul_le_mul_of_nonneg_left hle (zpow_nonneg hp0.le (μ : ℤ))
  linarith

end Risch.JacK
