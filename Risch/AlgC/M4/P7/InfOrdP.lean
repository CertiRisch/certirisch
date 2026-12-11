import Risch.AlgC.M4.P7.InfChartP
import Risch.AlgC.M4.P6.Inf

/-!
# ADR 0062 P7 (A3, step 8a): the order at infinity is an affine order on the chart

Over a field: `vStar M b U = B*(s, U)` with `B* = Fst M (bivOfVec b)` (`vStar_eq_evalSerL`), so at a simple root `u` of
`F_n(1, ·)` the order at infinity is `ord_{(0,u)}(B*)` on `F* = Fst n F`, minus `M` (`ordInf_eq_ordAff`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M3

namespace Risch.AlgC.M4.P7

variable {E : Type} [Field E]

/-- The coordinate vector of `Q` (its first `n` `y`-coefficients). -/
noncomputable def vecOf (n : ℕ) (Q : E[X][X]) : Fin n → E[X] := fun k => Q.coeff k

lemma bivOfVec_vecOf (n : ℕ) (Q : E[X][X]) (hQ : Q.natDegree < n) : bivOfVec (vecOf n Q) = Q := by
  unfold bivOfVec vecOf
  rw [Fin.sum_univ_eq_sum_range (fun k => monomial k (Q.coeff k)) n]
  exact (as_sum_range' Q n hQ).symm

lemma vStar_eq_evalSerL {n : ℕ} (M : ℕ) (b : Fin n → E[X]) (hM : ∀ k : Fin n, (b k).natDegree + k ≤ M)
    (U : PowerSeries E) : vStar M b U = evalSerL (Fst M (bivOfVec b)) PowerSeries.X U := by
  classical
  have hn : ∀ k : Fin n, (k : ℕ) < M + 1 := fun k => by have := hM k; omega
  rw [vStar, Fst, evalSerL_eq, map_sum]
  simp only [← evalSerL_eq, evalSerL_monomial]
  rw [← Finset.sum_subset (s₁ := (Finset.univ : Finset (Fin n)).map Fin.valEmbedding) (s₂ := Finset.range (M + 1))
    (fun j hj => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hj
      exact Finset.mem_range.2 (hn k))
    (fun j _ hj => by
      have : (bivOfVec b).coeff j = 0 := by
        rw [bivOfVec, finsetSum_coeff]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [coeff_monomial, if_neg]
        intro h; exact hj (Finset.mem_map.2 ⟨k, Finset.mem_univ _, h⟩)
      rw [this, reflect_zero, eval₂_zero, zero_mul]), Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.valEmbedding_apply, coeff_bivOfVec]

lemma evalAt_derivative_Fst_zero (n : ℕ) (F : E[X][X]) (u : E) :
    evalAt (derivative (Fst n F)) 0 u = (topF n F).derivative.eval u := by
  rw [evalAt, ← derivative_map, Fst_map_eval_zero]

/-- **The order at infinity on the chart.** -/
theorem ordInf_eq_ordAff (n : ℕ) (F : E[X][X]) (u : E) (hu : (topF n F).derivative.eval u ≠ 0) (M : ℕ)
    (b : Fin n → E[X]) (hM : ∀ k : Fin n, (b k).natDegree + k ≤ M) :
    ordInfDatum (infDatumP n F) b u =
      Risch.G5.ofENat (ordAff (Fst n F) (Fst M (bivOfVec b)) 0 u) - (M : ℤ) := by
  rw [ordInf_eq n F u M b hM, vStar_eq_evalSerL M b hM, ordAff, parP,
    if_pos (by rw [evalAt_derivative_Fst_zero]; exact hu), brInf, map_zero, zero_add]

end Risch.AlgC.M4.P7
