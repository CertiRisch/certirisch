import Risch.G5.Base.RankLeftInv

/-! Moved verbatim from `Risch.G5.S1Prep` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Risch.GC Polynomial CompPoly IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

lemma mem_holoIdx {n d i j : ℕ} (h : (i, j) ∈ holoIdx n d) :
    1 ≤ j ∧ j < n ∧ n * i + n + 1 ≤ j * d := by
  unfold holoIdx at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨j', hj', i', -, hcond, rfl, rfl⟩ := h
  exact ⟨by omega, by omega, hcond⟩

lemma dist_of_isDist {W : ℤ_[p][X]} (hW : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) :
    Risch.Jac.Padic.Dist W := by
  refine ⟨hW.monic, ?_⟩
  rw [Ideal.mem_map_C_iff]
  intro i
  rw [coeff_sub, coeff_X_pow]
  show _ ∈ Ideal.span {(p : ℤ_[p])}
  rw [← PadicInt.maximalIdeal_eq_span_p]
  split_ifs with h
  · subst h; rw [hW.monic.coeff_natDegree, sub_self]; exact zero_mem _
  · rw [sub_zero]
    rcases Nat.lt_or_gt_of_ne h with h | h
    · exact hW.mem h
    · rw [coeff_eq_zero_of_natDegree_lt h]; exact zero_mem _

lemma ps_eq_map (Q : ℤ_[p][X]) :
    Risch.Jac.Padic.ps Q = PowerSeries.map ι (Q : PowerSeries ℤ_[p]) := by
  ext k
  rw [Risch.Jac.Padic.coeff_ps, PowerSeries.coeff_map, Polynomial.coeff_coe]
  rfl

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

end Risch.G5
