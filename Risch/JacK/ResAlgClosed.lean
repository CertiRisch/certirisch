import Risch.JacK.UnramLift

/-!
# ADR 0027 K6 (re-review L-1): the residue field of `ℚ̄_p` is algebraically closed

Not on the pinned Mathlib. A monic polynomial over `𝓀[𝕂]` lifts to a monic one over `𝒪[𝕂]`
(the residue map is surjective); that has a root in `𝕂 = ℚ̄_p`, integral (`norm_le_one_of_root_int`),
whose reduction is a root of the original (`rd_eval`). So F1–F6 work over `k = 𝓀[𝕂]`, where F7's
reductions land.
-/

open Polynomial Valued

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => algebraMap 𝒪[𝕂] 𝕂

/-- Roots of a monic polynomial with integral coefficients are integral. -/
lemma norm_le_one_of_root_int {Q : 𝕂[X]} (hQ : Q.Monic) (hint : IntPoly Q) {β : 𝕂}
    (hβ : Q.eval β = 0) : ‖β‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  set n := Q.natDegree
  have hev : Q.eval β = β ^ n + ∑ i ∈ Finset.range n, Q.coeff i * β ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hQ.coeff_natDegree, one_mul, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range n, Q.coeff i * β ^ i‖ < ‖β ^ n‖ := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range n) ⟨0, Finset.mem_range.2 hn⟩ (fun i => Q.coeff i * β ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖Q.coeff i‖ * ‖β‖ ^ i ≤ 1 * ‖β‖ ^ i := mul_le_mul_of_nonneg_right (hint i) (by positivity)
      _ = ‖β‖ ^ i := one_mul _
      _ < ‖β‖ ^ n := pow_lt_pow_right₀ hgt (Finset.mem_range.1 hi)
  have hβn : ‖β ^ n‖ ≠ 0 := by rw [norm_pow]; exact pow_ne_zero _ (by linarith)
  have heq : ‖Q.eval β‖ = ‖β ^ n‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero] at heq
  exact hβn heq.symm

lemma resK_surjective : Function.Surjective (resK (p := p)) := Ideal.Quotient.mk_surjective

/-- **`𝓀[ℚ̄_p]` is algebraically closed.** -/
instance isAlgClosed_residue : IsAlgClosed 𝓀[𝕂] := by
  refine IsAlgClosed.of_exists_root _ fun q hq hirr => ?_
  obtain ⟨W, hW, hWdeg, hWm⟩ := lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective _ resK_surjective q) hq
  set Q := W.map ι
  have hQm : Q.Monic := hWm.map ι
  have hqpos : 0 < q.natDegree := Irreducible.natDegree_pos hirr
  have hQdeg : Q.natDegree = q.natDegree := by rw [hWm.natDegree_map, hWdeg]
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root Q (by
    rw [degree_eq_natDegree hQm.ne_zero, hQdeg]; exact_mod_cast hqpos.ne')
  have hint : IntPoly Q := fun j => norm_coeff_map_le W j
  have hθ1 := norm_le_one_of_root_int hQm hint hθ
  refine ⟨rd θ, ?_⟩
  have hred : redP Q = q := by
    ext j; rw [coeff_redP, rd_coeff_map, hW]
  rw [← hred, ← rd_eval hint hθ1, hθ.eq_zero]
  exact (rd_eq_zero_iff (by simp)).2 (by simp)

end Risch.JacK
