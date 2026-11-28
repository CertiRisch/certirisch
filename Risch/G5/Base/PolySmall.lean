import Risch.G5.Base.ShiftSmall

/-! Moved verbatim from `Risch.G5.PolySmall` (debt 21 S4, pure moves): the declarations of that module the generic
`Risch.G5.K` chain reuses, so that the chain does not import a module whose ℚ proofs become wrappers. -/

namespace Risch.G5

open Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

/-- Composition preserves "all coefficients in `I`". -/
lemma comp_mem_map_C {R : Type*} [CommRing R] (I : Ideal R) {H : R[X]} (hH : H ∈ Ideal.map C I)
    (q : R[X]) : H.comp q ∈ Ideal.map C I := by
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  exact Ideal.mem_map_C_iff.1 hH e

/-- The top coefficient survives the shift. -/
lemma coeff_comp_X_add_C_top {R : Type*} [CommRing R] [IsDomain R] (P : R[X]) (a : R) (K : ℕ)
    (h : P.natDegree ≤ K) : (P.comp (X + C a)).coeff K = P.coeff K := by
  have hq : (X + C a : R[X]).natDegree = 1 := natDegree_X_add_C a
  have hdeg : (P.comp (X + C a)).natDegree = P.natDegree := by rw [natDegree_comp, hq, mul_one]
  rcases h.lt_or_eq with hlt | heq
  · rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hlt)]
  · subst heq
    have := leadingCoeff_comp (p := P) (by rw [hq]; exact one_ne_zero)
    rw [leadingCoeff, leadingCoeff, hdeg, (monic_X_add_C a).leadingCoeff, one_pow, mul_one] at this
    exact this

end Risch.G5
