import Mathlib
open Polynomial
open scoped Differential

namespace Spike

theorem aeval_mem_adjoin {F₀ L : Type*} [Field F₀] [Field L] [Algebra F₀ L]
    (F : IntermediateField F₀ L) (t : L) (q : F[X]) : aeval t q ∈ IntermediateField.adjoin F {t} := by
  exact IntermediateField.algebra_adjoin_le_adjoin F {t} (Polynomial.aeval_mem_adjoin_singleton F t)

/-- An algebraic adjunction to a `′`-closed intermediate field keeps `t′` inside `F⟮t⟯`. -/
theorem deriv_mem_adjoin_of_isAlgebraic {F₀ L : Type*} [Field F₀] [Field L] [CharZero L]
    [Differential L] [Algebra F₀ L] (F : IntermediateField F₀ L) (hF : ∀ x ∈ F, x′ ∈ F)
    {t : L} (ht : IsAlgebraic F t) : t′ ∈ IntermediateField.adjoin F {t} := by
  have : CharZero F := inferInstance
  have hint : IsIntegral F t := ht.isIntegral
  set p := minpoly F t
  set pL : L[X] := p.map (algebraMap F L)
  have h0 := Differential.deriv_aeval_eq (A := L) t pL
  have hpL : aeval t pL = 0 := by
    simp only [pL, aeval_map_algebraMap]; exact minpoly.aeval F t
  rw [hpL, Derivation.map_zero] at h0
  have hlift : Differential.mapCoeffs pL ∈ Polynomial.lifts (algebraMap F L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Differential.coeff_mapCoeffs]
    simp only [pL, coeff_map]
    exact ⟨⟨_, hF _ (p.coeff n).2⟩, rfl⟩
  obtain ⟨q, hq⟩ := hlift
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have hd : aeval t (derivative p) ≠ 0 := hsep.aeval_derivative_ne_zero (minpoly.aeval F t)
  have hdL : aeval t (derivative pL) = aeval t (derivative p) := by
    simp [pL, derivative_map, aeval_map_algebraMap]
  have hqL : aeval t (Differential.mapCoeffs pL) = aeval t q := by
    rw [← hq]; simp [aeval_map_algebraMap]
  have ht' : t′ = -(aeval t q) / aeval t (derivative p) := by
    rw [hdL, hqL] at h0
    rw [eq_div_iff hd]
    linear_combination -h0
  rw [ht']
  exact div_mem (neg_mem (aeval_mem_adjoin F t q)) (aeval_mem_adjoin F t _)

end Spike
