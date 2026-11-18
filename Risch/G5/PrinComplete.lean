import Risch.G5.RepExt

/-!
# ADR 0038 amendment C, C4-S1 and C4-S2: `checkPrin` complete at sufficient precision

* the canonical certificate: `δ = Π π^K` clears `a`'s poles (they lie over listed fibres, and a
  listed `π` has valuation `≤ exp(−1)` at its places), coordinates of `δ·a` and `δ·a⁻¹` in the
  checked basis (`span_eq_integralClosure`), unique (`bv_indepA`);
* the readings: `ordFin`/`ordInf` return *some* order once the witness is longer than a bound that
  depends on the places only (C0-S1: every re-witnessing names the same places); the soundness
  lemmas (`ord_of_ordFin`, `ord_inf_exact`) then pin it to `D − E`.
-/

namespace Risch.G5

open Risch.GC CompPoly IsDedekindDomain

section Coords

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- Every integral element has coordinates (a list of length `n`) in the checked basis. -/
lemma exists_coords (hB : checkMax C B mc = true) (z : FF C) (hz : z ∈ integralClosure (Polynomial ℚ) (FF C)) :
    ∃ u : List PQ, u.length = C.n ∧ vecL B C u = z := by
  have hspan := span_eq_integralClosure C B mc hB
  have hz' : z ∈ B.span C := by rw [hspan]; exact hz
  rw [OrderBasis.span, Submodule.mem_span_range_iff_exists_fun] at hz'
  obtain ⟨β, hβ⟩ := hz'
  have hmax := checkMaxAt_of_checkMax hB
  refine ⟨(List.range C.n).map fun i => if h : i < C.n then
      CPolynomial.ringEquiv.symm (β ⟨i, h⟩) else 0, by simp, ?_⟩
  rw [← hβ, ← bv_eq_elem hmax, vecL]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : ∀ p : Polynomial ℚ, CPolynomial.toPoly (CPolynomial.ringEquiv.symm p) = p := fun p => by
    have := CPolynomial.ringEquiv_apply (R := ℚ) (CPolynomial.ringEquiv.symm p)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  simp [lget, List.getD_eq_getElem?_getD, i.2, e]

/-- Coordinates are unique below `n`. -/
lemma lget_eq_of_vecL_eq (hmax : checkMaxAt C B mc = true) {u v : List PQ}
    (h : vecL B C u = vecL B C v) : ∀ i < C.n, lget u i = lget v i := by
  have hli := bv_indepA hmax
  rw [Fintype.linearIndependent_iff] at hli
  have h0 := hli (fun i => CPolynomial.toPoly (lget u i) - CPolynomial.toPoly (lget v i)) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • bv B C i) = vecL B C u from rfl,
      show (∑ i : Fin C.n, CPolynomial.toPoly (lget v i) • bv B C i) = vecL B C v from rfl, h, sub_self])
  intro i hi
  apply CPolynomial.toPoly_injective
  exact sub_eq_zero.1 (h0 ⟨i, hi⟩)

end Coords

end Risch.G5
