import Risch.JacK.Unram
import Risch.GC.Places.Hensel

/-!
# ADR 0027 K6 (F7): branches and roots over `𝒪_r`, generically

* `exists_branch_gen`: the branch `Y ∈ R⟦t⟧`, `Y² = F`, `Y(0) = η`, over any commutative ring with
  `2η` a unit (Hensel in `R⟦t⟧`, `Risch.GC.exists_isRoot_of_isAdicComplete`);
* `norm_lt_one_of_root_dist_gen`: the roots of a distinguished polynomial over a local subring
  `S ⊆ ℚ̄_p` (maximal ideal of norm `< 1`) lie in the open unit disc (`DistRoots.lean`'s `ℤ_p`
  lemma, made generic).
-/

open Polynomial

namespace Risch.JacK.Unram

/-- **The branch** `Y ∈ R⟦t⟧`, `Y² = F`, `Y(0) = η`, when `F(0) = η²` and `2η` is a unit (any ring). -/
theorem exists_branch_gen {R : Type*} [CommRing R] (F : PowerSeries R) (η : R)
    (h0 : PowerSeries.constantCoeff F = η ^ 2) (hu : IsUnit (2 * η)) :
    ∃ Y : PowerSeries R, Y ^ 2 = F ∧ PowerSeries.constantCoeff Y = η := by
  have hI : ∀ s : PowerSeries R, s ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} ↔
      PowerSeries.constantCoeff s = 0 := fun s => by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  obtain ⟨Y, hY, hY0⟩ := Risch.GC.exists_isRoot_of_isAdicComplete
    (Ideal.span {PowerSeries.X}) (X ^ 2 - C F) (PowerSeries.C η)
    ((hI _).2 (by simp [h0])) (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have h2 : PowerSeries.constantCoeff (2 : PowerSeries R) = 2 := map_ofNat _ 2
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_pow, eval_X, Nat.cast_ofNat, map_mul, map_pow, PowerSeries.constantCoeff_C]
      rw [h2, show 2 - 1 = 1 from rfl, pow_one]; exact hu)
  refine ⟨Y, ?_, ?_⟩
  · have := hY; simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  · have := (hI _).1 hY0
    rwa [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at this

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **Roots of a distinguished polynomial over a local subring `S ⊆ 𝕂` lie in the open disc.** -/
theorem norm_lt_one_of_root_dist_gen {S : Subring 𝕂} [IsLocalRing S]
    (hS : ∀ x : S, x ∈ IsLocalRing.maximalIdeal S → ‖(x : 𝕂)‖ < 1) {Z : S[X]}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal S)) {β : 𝕂}
    (hβ : (Z.map S.subtype).eval β = 0) : ‖β‖ < 1 := by
  by_contra hge
  push Not at hge
  set k := Z.natDegree
  have hev : (Z.map S.subtype).eval β = β ^ k + ∑ i ∈ Finset.range k, ((Z.coeff i : S) : 𝕂) * β ^ i := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ, hZ.monic.coeff_natDegree, map_one,
      one_mul, add_comm]; rfl
  have hsmall : ‖∑ i ∈ Finset.range k, ((Z.coeff i : S) : 𝕂) * β ^ i‖ < ‖β ^ k‖ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range k) ⟨0, Finset.mem_range.2 hk⟩ (fun i => ((Z.coeff i : S) : 𝕂) * β ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_pow, norm_pow]
    have h1 := hS _ (hZ.mem (Finset.mem_range.1 hi))
    have hk0 : 0 < ‖β‖ ^ k := pow_pos (by linarith) _
    calc ‖((Z.coeff i : S) : 𝕂)‖ * ‖β‖ ^ i ≤ ‖((Z.coeff i : S) : 𝕂)‖ * ‖β‖ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (Finset.mem_range.1 hi).le)
            (norm_nonneg _)
      _ < 1 * ‖β‖ ^ k := mul_lt_mul_of_pos_right h1 hk0
      _ = ‖β‖ ^ k := one_mul _
  have hβk : ‖β ^ k‖ ≠ 0 := by rw [norm_pow]; exact pow_ne_zero _ (by linarith)
  have heq : ‖(Z.map S.subtype).eval β‖ = ‖β ^ k‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero] at heq
  exact hβk heq.symm

end Risch.JacK.Unram
