import Risch.AlgC.M4.P6.OrdRows
import Risch.AlgC.M1.OrdRedSeries
import Risch.AlgC.M4.TopDefs

/-!
# ADR 0062 P6-D8: the rows' series, after evaluation

For `φ = oEv θ` killing a monic `μ`, `oCompX` and `oEvalF` give the first `c` coefficients of `P(X(t))` and of
`F(X(t), Y(t))` (`evalSerL` of the bivariate `bivL F`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial CompPoly Risch.GC Risch.AlgC.M1 Risch.AlgC.M4

variable {p : ℕ} [Fact p.Prime]

/-- The bivariate polynomial of a coefficient list. -/
noncomputable def bivL (F : List (PF p)) : (ZMod p)[X][X] :=
  ∑ k ∈ Finset.range F.length, Polynomial.C (CPolynomial.toPoly (F.getD k 0)) * Polynomial.X ^ k

variable {L : Type*} [Field L] [Algebra (ZMod p) L] (θ : L) (μ : PF p)
  (hμ : (CPolynomial.toPoly μ).Monic) (hφ : oEv θ μ = 0)

/-- `F` over `L`. -/
noncomputable abbrev bivLL (F : List (PF p)) : L[X][X] := (bivL F).map (mapRingHom (algebraMap (ZMod p) L))

lemma evalSerL_bivLL (F : List (PF p)) (Xs Ys : PowerSeries L) :
    evalSerL (bivLL F) Xs Ys = ∑ k ∈ Finset.range F.length,
      ((CPolynomial.toPoly (F.getD k 0)).map (algebraMap (ZMod p) L)).eval₂ PowerSeries.C Xs * Ys ^ k := by
  simp [evalSerL, bivLL, bivL, Polynomial.map_sum, Polynomial.eval_finset_sum, Polynomial.eval₂_map]

include hμ hφ

/-- `oCompX` is `P(X(t))`. -/
lemma oCompX_spec (c : ℕ) (P : PF p) (Xl : List (PF p)) :
    ∀ i < c, oEv θ ((oCompX p c μ P Xl).getD i 0) =
      PowerSeries.coeff i (((CPolynomial.toPoly P).map (algebraMap (ZMod p) L)).eval₂ PowerSeries.C
        (oSer (oEv θ) Xl)) := by
  intro i hi
  set G := (CPolynomial.toPoly P).map (algebraMap (ZMod p) L) with hG
  have hGdeg : G.natDegree < P.natDegree + 1 := by
    have := natDegree_map_le (f := algebraMap (ZMod p) L) (p := CPolynomial.toPoly P)
    rw [← CPolynomial.natDegree_toPoly] at this
    rw [hG]
    omega
  rw [eval₂_eq_sum_range' PowerSeries.C hGdeg, map_sum, oCompX, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, List.getElem_range, φ_modByMonic _ μ _ hμ hφ, map_list_sum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_mul, oEv_C]
  rw [oPow_spec (oEv θ) μ hμ hφ c _ j i hi, PowerSeries.coeff_C_mul, hG, coeff_map,
    ← CPolynomial.coeff_toPoly]

/-- `oEvalF` is `F(X(t), Y(t))`. -/
lemma oEvalF_spec (c : ℕ) (F Xl Yl : List (PF p)) :
    ∀ i < c, oEv θ ((oEvalF p c μ F Xl Yl).getD i 0) =
      PowerSeries.coeff i (evalSerL (bivLL F) (oSer (oEv θ) Xl) (oSer (oEv θ) Yl)) := by
  intro i hi
  rw [evalSerL_bivLL, map_sum, oEvalF, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_range, φ_modByMonic _ μ _ hμ hφ, map_list_sum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply]
  rw [oMul_spec (oEv θ) μ hμ hφ c _ _ i hi]
  refine coeff_mul_congr c (fun j hj => ?_) (fun j hj => ?_) i hi
  · rw [coeff_oSer, oCompX_spec θ μ hμ hφ c _ _ j hj]
  · rw [coeff_oSer, oPow_spec (oEv θ) μ hμ hφ c _ k j hj]

end Risch.AlgC.M4.P6
