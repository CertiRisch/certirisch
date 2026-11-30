import Risch.AlgC.M2.RB.Answer
import Risch.AlgC.M1.TragerSuper

/-!
# ADR 0058 part B, B3: M2-S9 `trager_span` (Trager's step for a ℚ-linear functional)

M1-S9 `trager_super` with its rationality step replaced by any ℚ-linear `λ : Ck → ℚ`: from an
elementary integral `r = Σ γᵢ·uᵢ′/uᵢ + v′` (Liouville with new constants), `res_p r = Σ γᵢ·ord_p uᵢ`, so
`λ(res_p r) = Σ ord_p uᵢ·λ(γᵢ)`; with a common denominator `m` of the `λ(γᵢ)`, `u = Π uᵢ^{m·λ(γᵢ)}` has
`ord_p u = m·λ(res_p r)` at every `DPlace`.
-/

namespace Risch.AlgC.M2

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Polynomial Laurent CompPoly
open scoped Differential Risch

set_option linter.unusedVariables false in
/-- **M2-S9 (v1 text; Trager for ℚ-linear functionals).** -/
theorem trager_span {inp : AlgInput} (hS : S2 inp) (hlen : inp.num.length ≤ inp.C.n)
    {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) (lam : Ck →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res (R.gVal - g0Val R)) := by
  classical
  set r := R.gVal - g0Val R with hrdef
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ := liouville_anyConstants (constantsAlgClosed_of R.const R.constants) hel
  choose γ hγ using fun i => R.constants (cc i) (hcc i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  have hfF : r = ∑ i, algebraMap Ck L (γ i) * Differential.logDeriv (u' i) + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [hlu i, hγ i]
  have hres : ∀ q : DPlace Ck L, q.res r = ∑ i, γ i * (((q.φ (u' i)).order : ℤ) : Ck) := fun q => by
    rw [hfF, DPlace.res_add, DPlace.res_deriv, add_zero, DPlace.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [DPlace.res_const_mul]
    congr 1
    show q.res ((u' i)′ / u' i) = _
    rw [q.res_logDeriv (hu' i)]
  have hlint : ∀ n : ℤ, ∀ z : Ck, lam (z * (n : Ck)) = n * lam z := fun n z => by
    rw [show (z * (n : Ck)) = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  obtain ⟨D, hD, hn⟩ := exists_common_den Finset.univ fun i => lam (γ i)
  choose nn hnn using fun i => hn i (Finset.mem_univ i)
  refine ⟨D, ∏ i, u' i ^ nn i, hD, Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu' i), fun p => ?_⟩
  have hord : (p.φ (∏ i, u' i ^ nn i)).order = ∑ i, nn i * (p.φ (u' i)).order := by
    rw [map_prod, order_prod' _ _ fun i _ => by rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hu' i))]
    apply Finset.sum_congr rfl; intro i _
    rw [map_zpow₀, order_zpow' ((_root_.map_ne_zero _).2 (hu' i))]
  rw [hord, hres p, map_sum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [hlint, mul_comm ((D : ℕ) : ℚ), mul_assoc, ← hnn i, mul_comm]

end Risch.AlgC.M2
